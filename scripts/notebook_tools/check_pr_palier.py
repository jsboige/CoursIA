#!/usr/bin/env python3
"""Per-PR advisory check for the "palier manquant" (missing intermediate step).

[#31426 trou T5, issue #32039 proposition 2] Le depot mesure le NOMBRE
d'exercices (`count_exercises.py`) et la PERTE d'exemples credites
(`check_credited_examples.py`), mais aucun organe ne mesure l'ETAPE qui relie
deux niveaux : un exemple guide ou une cellule intermédiaire qui précède le
premier exercice non résolu d'une section. C'est le « palier » : le pas
pédagogique entre la théorie et le travail de l'élève.

Cet organe est ADVISORY par conception (comme `check_pr_exercises.py`) : il
sort toujours 0. Le signal REELLEMENT livre par cette PR est le payload JSON
(`labels.palier_manquant` : nom + compte) et la sortie texte, consommes par la
garde advisory TRANCHE52 de la voie rapide -- jamais la conclusion verte du
job, verte par construction. La pose d'un LABEL GitHub sur la PR n'est PAS
cablee par cette PR (promesse retiree a la review ai-01 du 16/12, point 2) :
le nom `palier-manquant` est un contrat de nommage pour un consommateur
aval, pas une publication ; la pose eventualle est un grain separe.

Détection (spec littérale de #32039)
------------------------------------
Pour chaque section contenant un exercice non résolu, exiger qu'un **exemple
guidé avec corps** (en-tête markdown « Exemple » SUIVI d'un contenu non vide --
un titre « Exemple » NU, sans corps, ne satisfait PAS le palier, review ai-01
du 16/12 point 1) **ou** une **cellule intermédiaire** (cellule de code
travaillée : ni stub, ni exercice, ni import pur) précède le premier exercice
non résolu de la section. Si aucun des deux ne précède le premier exercice ->
finding `palier-manquant`. Le critère est le CONTENU sous le titre, pas une
attribution `#NNNN` : la convention d'attribution (`check_credited_examples`)
porte sur la traçabilité des exemples issus de PR, pas sur la valeur pédagogique
d'un guide.

Deux formes additionnelles, decision coordinateur du 24/12 (#32500) : un
exemple deja present dans la section est credite quand il prend la forme d'une
**cellule de code travaillee suivie immediatement de sa lecture** (cellule
markdown de lecture : entete ou entree en gras suivie d'un corps non vide --
les `#eval` Lean de 3-4 lignes, classes stubs par `is_stub_code`, y sont
credites par la paire, pas par la cellule seule) ou d'un **pas a pas redige
dans la cellule de consigne elle-meme** (contenu substantiel -- lecture ou
sequence numerotee -- AVANT le titre « Exercice » dans la meme cellule
markdown). Sans ces deux formes, un carnet qui montre le calcul puis le
commente etait signale a tort (mesure : Compression-01b, SC-07c).

La portée du « précède » est ORDONNÉE (n'importe où dans le carnet, avant le
premier exercice de la section), pas restreinte à la section : un exemple
guidé vit typiquement dans une section « Concept » placée avant la section
« Exercices ». Restreindre à la section produirait un taux de faux positifs
proche de 100 % (le signal noierait le verdict), ce que le calibrage mesuré
(#32039 acceptation 2) doit pouvoir affiner une fois le lexique calibré.

Consommation, jamais réimplémentation
-------------------------------------
* la classification du corpus (`classify_notebook`) et la détection d'exercices
  (`decide_exercises` + `_credited_example_code_indices`) viennent de
  `count_exercises.py` / `exercises_count_decision.py` ;
* la détection d'un en-tête « Exemple » vient de `check_credited_examples`
  (`_is_example_header`) et le titre attribué de `_markdown_headings`
  (`first_attribution_title_line`) ; le corps = contenu non vide sous ce titre
  (review ai-01 16/12 point 1) ; `_read_git_blob`, `_read_nb` et
  `_blob_absent_from_ref` viennent de `check_credited_examples` ;
* les helpers de stub (`is_stub_code`, `code_cell_mentions_exercise`) et de
  section (`section_header`) viennent de `exercises_count_decision`.

Ratchet base-vs-tête
--------------------
`--ratchet` (avec `--base` obligatoire) ne rapporte que les findings NOUVEAU :
un palier-manquant déjà présent à la base (même titre de section + même
aperçu d'exercice) est du stock hérité et n'est pas attribué à la PR ; un
carnet ajouté (absent de la base) ou une section d'exercice ajoutée est
rapporté. Identité d'un finding = (titre de section, aperçu du premier
exercice) -- stable quand des cellules sont insérées (les index de cellule
glissent, le titre et l'aperçu non). Les `parse_errors` ne sont jamais
filtrés par un ratchet.

Usage:
    python check_pr_palier.py --paths a.ipynb b.ipynb
    python check_pr_palier.py --paths a.ipynb --json
    git diff --name-only BASE HEAD -- '*.ipynb' | python check_pr_palier.py --stdin
    python check_pr_palier.py --paths a.ipynb --base origin/main --head HEAD --ratchet
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path

# Import the canonical classification + decision layers rather than
# re-implementing them (the two must not diverge, cf. #8814 acceptance 4).
_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from count_exercises import (  # noqa: E402
    _credited_example_code_indices,
    classify_notebook,
)
from exercises_count_decision import (  # noqa: E402
    code_cell_mentions_exercise,
    decide_exercises,
    is_stub_code,
    section_header,
)
from check_credited_examples import (  # noqa: E402
    _blob_absent_from_ref,
    _is_example_header,
    _read_git_blob,
    _read_nb,
)
from prose._markdown_headings import first_attribution_title_line  # noqa: E402

LABEL_PALIER = "palier-manquant"
# A SECOND, distinct label for notebooks the checker could NOT READ (cf.
# #8819 : « je n'ai pas pu mesurer » != « j'ai mesuré, palier manquant »).
LABEL_UNPARSEABLE = "palier-unparseable"


# ---------------------------------------------------------------------------
# Le palier : ce qui le satisfait avant le premier exercice.
# ---------------------------------------------------------------------------


# `is_stub_code` n'est Fiable QUE pour Python : son gate
# `_body_computes_result` (qui saute un placeholder incident -- `return None`
# d'un controle de bornes, `pass` d'un fallback -- dans une cellule qui calcule
# un resultat) ne reconnait pas le calcul de resultat des autres langages.
# Mesure : Rust, Search-03d cellule 2, 106 lignes effectives, `return None`
# d'un controle de bornes, `_body_computes_result` False -> `is_stub_code`
# True sur une cellule TRAVAILLEE. Pour le non-Python, une cellule a code
# substantiel dont le seul signal stub est un placeholder incident est une
# cellule travaillee (palier), pas un stub. Un espace d'ecriture de stub est
# compact dans toute langue (la porte de compaction d'`is_stub_code`,
# EMPTY_RETURN_PATTERNS, utilise <= 4 lignes). Pour Python, `is_stub_code`
# est fiable tel quel : une garde de setup (`try: X=True except: X=None`) est
# correctement « pas travaillee » et ne doit PAS etre surchargee (mesure :
# SC-26, gardes d'import 8-12 lignes, vrai positif preserve).
_STUB_COMPACT_MAX_LINES = 4


def _is_non_python(language: str) -> bool:
    """True quand la langue du carnet est connue et differente de Python.

    Une langue vide/inconnue est traitee comme Python (conservateur : pas de
    surcharge de stub), aligne sur le comportement antecedent a #32039.
    """
    lang = (language or "").strip().lower()
    return bool(lang) and lang != "python"


def _is_intermediate_cell(source: str, language: str = "") -> bool:
    """True when a code cell is a WORKED cell bridging theory and exercise.

    A palier can also be a non-stub code cell that demonstrates the concept
    before the student is asked to do it. Exclusions, each a measured false
    positive of the broad shape:

    * a STUB (`is_stub_code`) is the exercise's own write-space, not a bridge
      -- fiable pour Python ; pour le non-Python, un placeholder incident
      (`return None` d'un controle de bornes) dans une cellule a code
      substantiel ne fait pas d'elle un stub (mesure : Search-03d, cellules
      travaillees 2/4/6/7), sauf si elle est compacte (espace d'ecriture) ;
    * a cell that MENTIONS an exercise (`code_cell_mentions_exercise`) is an
      exercise statement, not a worked demo ;
    * a PURE IMPORT cell (only `import`/`from`/`using` lines) carries no
      computation -- it is setup, not a palier. At least one effective
      (non-import, non-comment) line is required.
    """
    if not source.strip():
        return False
    if code_cell_mentions_exercise(source):
        return False
    lines = [
        ln.strip()
        for ln in source.split("\n")
        if ln.strip()
        and not ln.strip().startswith("#")
        and not ln.strip().startswith("//")
        and not ln.strip().startswith("--")
    ]
    code_lines = [
        ln
        for ln in lines
        if not ln.startswith("import ")
        and not ln.startswith("from ")
        and not ln.startswith("using ")
    ]
    if len(code_lines) < 1:
        return False  # pure imports/comments -- setup, not a palier
    if is_stub_code(source):
        # Python : is_stub_code est fiable, un stub reste un stub.
        # Non-Python a code substantiel : le signal placeholder est incident
        # (_body_computes_result ne reconnait pas la langue), la cellule est
        # un palier -- sauf si elle est compacte (write-space d'un stub).
        substantial_worked = (
            _is_non_python(language) and len(code_lines) > _STUB_COMPACT_MAX_LINES
        )
        if not substantial_worked:
            return False
    return True


def _section_title(cells: list[dict], idx: int) -> str:
    """Normalized title of the markdown section governing cell ``idx``.

    Consumes `section_header` (the public section-attribution of
    `exercises_count_decision`), then strips the ``#`` markers and an optional
    leading number. Returns "" when the exercise has no governing header (a
    cell with no markdown title above it) -- such exercises group under the
    empty title rather than being dropped.
    """
    header = section_header(cells, idx)
    if header is None:
        return ""
    src = "".join(header.get("source", []))
    for line in src.split("\n"):
        s = line.strip()
        if s.startswith("#"):
            t = re.sub(r"^#{1,6}\s*", "", s)
            t = re.sub(r"^\d+\.\s*", "", t)
            return re.sub(r"\s+", " ", t).strip()
    return ""


def _example_with_body(cell: dict) -> bool:
    """True when the markdown cell is an « Exemple » header WITH a non-empty body.

    A bare title (header line followed by nothing but blank lines) does NOT
    count as a worked example -- review ai-01 16/12 (PR #32434, point 1), with
    the negative witness « titre sans corps ». The criterion is the CONTENT
    under the title, not a `#NNNN` attribution (the credit convention owns
    provenance, not pedagogical value).
    """
    if cell.get("cell_type") != "markdown":
        return False
    src = "".join(cell.get("source", []))
    if not _is_example_header(src):
        return False
    title = first_attribution_title_line(src)
    if not title:
        return False
    lines = src.split("\n")
    for i, ln in enumerate(lines):
        if ln.strip() == title:
            return bool("\n".join(lines[i + 1:]).strip())
    return False


def _is_reading_cell(cell: dict) -> bool:
    """True when a markdown cell is a LECTURE of a preceding code cell.

    Forme 1 de la decision coordinateur du 24/12 (#32500) : la lecture qui
    suit un calcul (`**Lecture** — ...`, `### Lecture de la trace`, ...).
    Les filets horizontaux initiaux sont ignores ; un titre n'est une lecture
    que s'il nomme une lecture, une interprétation, une analyse ou ce qu'une
    sortie montre. Un titre de section ordinaire ne suffit pas.
    """
    if cell.get("cell_type") != "markdown":
        return False
    lines = [ln.strip() for ln in "".join(cell.get("source", [])).split("\n")]
    non_blank = [
        ln for ln in lines
        if ln and not re.fullmatch(r"(?:\*\s*){3,}|(?:-\s*){3,}|(?:_\s*){3,}", ln)
    ]
    if not non_blank:
        return False
    first = non_blank[0]
    if first.startswith("**"):
        # Entree en gras : le libelle doit nommer une lecture/analyse.
        match = re.match(r"^\*\*([^*]+)\*\*\s*(?:—|:|-)?", first)
        if not match or not _is_reading_title(match.group(1)):
            return False
        # Corps sur la meme ligne apres le libelle, ou sur les lignes suivantes.
        remainder = first[match.end():].strip()
        if remainder:
            return True
        return any(not ln.startswith("#") for ln in non_blank[1:])
    if first.startswith("#"):
        title = re.sub(r"^#+\s*", "", first).strip()
        if not _is_reading_title(title):
            return False
        return any(not ln.startswith("#") for ln in non_blank[1:])
    return False


def _is_reading_title(title: str) -> bool:
    """Recognize pedagogical reading labels, not arbitrary section titles."""
    normalized = title.casefold()
    return bool(
        re.search(r"\b(?:lecture|interprétation|interpretation|analyse)\b", normalized)
        or re.match(r"^ce que montre\b", normalized)
    )


def _worked_code_with_reading(
    cells: list[dict], i: int, target_idx: int, exercise_indices: set[int]
) -> bool:
    """True when ``cells[i]`` (code) is followed IMMEDIATELY by its reading.

    Forme 1 (#32500) : une cellule de code avec au moins une ligne effective
    (ni commentaire, ni import pur) et non classée comme exercice par
    `decide_exercises`, suivie de sa cellule de lecture (`_is_reading_cell`),
    les deux strictement avant `target_idx`. Le test `is_stub_code` n'est PAS
    applique ici : c'est lui qui classe les `#eval` Lean de demonstration en
    stubs (3-4 lignes), alors que la paire code + lecture est exactement le palier.
    """
    if i + 1 >= target_idx:
        return False
    code_cell = cells[i]
    if code_cell.get("cell_type") != "code":
        return False
    src = "".join(code_cell.get("source", []))
    if i in exercise_indices:
        return False
    if not src.strip() or code_cell_mentions_exercise(src):
        return False
    # `#eval` / `#check` / `#print` sont des COMMANDES Lean, pas des
    # commentaires : un commentaire commence par `# ` (ou est un `#` seul).
    effective = [
        ln.strip()
        for ln in src.split("\n")
        if ln.strip()
        and not (ln.strip().startswith("# ") or ln.strip() == "#")
        and not ln.strip().startswith("//")
        and not ln.strip().startswith("--")
        and not ln.strip().startswith("import ")
        and not ln.strip().startswith("from ")
        and not ln.strip().startswith("using ")
    ]
    return bool(effective) and _is_reading_cell(cells[i + 1])


def _in_cell_pas_a_pas(cell: dict) -> bool:
    """True when the instruction cell itself carries a worked pas-a-pas.

    Forme 2 (#32500) : contenu substantiel AVANT le titre « Exercice » dans
    la MEME cellule markdown -- une lecture (`**Lecture**`, entete
    Lecture/Interpretation) avec corps, ou une sequence numerotee / un
    paragraphe de plusieurs lignes. Une seule ligne d'instruction avant le
    titre ne satisfait pas le palier.
    """
    if cell.get("cell_type") != "markdown":
        return False
    lines = "".join(cell.get("source", [])).split("\n")
    head: list[str] = []
    for ln in lines:
        s = ln.strip()
        if s.startswith("#") and "exercice" in s.lower():
            break
        if s.lower().startswith("exercice "):
            break
        head.append(s)
    substantive = [ln for ln in head if ln and not ln.startswith("#")]
    if not substantive:
        return False
    first = substantive[0]
    is_reading_lead = first.startswith("**") and (
        "lecture" in first.lower() or "interprétation" in first.lower()
        or "interpretation" in first.lower()
    )
    has_numbered_steps = any(re.match(r"^\d+[.)]\s", ln) for ln in substantive)
    return bool(is_reading_lead or has_numbered_steps or len(substantive) >= 3)


def _palier_before(
    cells: list[dict],
    target_idx: int,
    language: str = "",
    exercise_indices: set[int] | None = None,
) -> tuple[int | None, int | None]:
    """First guided-example cell and first intermediate cell before ``target_idx``.

    Order-based scan over ``cells[:target_idx]``: returns the cell index of the
    first markdown « Exemple » header whose body is non-empty (`_example_with_body`
    -- a bare title without body does NOT count, review ai-01 16/12 point 1) and
    the first worked code cell (`_is_intermediate_cell`), either or both None.
    `exercise_indices` comes from the canonical `decide_exercises` result, so a
    code exercise cannot be credited merely because it is followed by a heading.
    A palier is satisfied when at least one is found. ``language`` is
    the notebook kernelspec language, threaded to `_is_intermediate_cell` so
    the non-Python stub override applies only where `_body_computes_result`
    is measured to fail. A worked code cell immediately followed by its
    reading also counts as intermediate (forme 1, #32500).
    """
    example_idx: int | None = None
    intermediate_idx: int | None = None
    exercise_indices = exercise_indices or set()
    for i in range(target_idx):
        cell = cells[i]
        ctype = cell.get("cell_type")
        if ctype == "markdown":
            if example_idx is None:
                # Un titre « Exemple » NU ne suffit pas : la branche exemple
                # exige un contenu non vide SOUS le titre (`_example_with_body`).
                # Review ai-01 du 16/12 (PR #32434, point 1) : dans le temoin
                # negatif « titre sans corps », le titre seul doit produire un
                # finding, pas OK. Le critère est le contenu pédagogique, pas
                # l'attribution #NNNN (traçabilité, valeur distincte).
                if _example_with_body(cell):
                    example_idx = i
        elif ctype == "code":
            if intermediate_idx is None and i not in exercise_indices:
                src = "".join(cell.get("source", []))
                if _is_intermediate_cell(src, language) or _worked_code_with_reading(
                    cells, i, target_idx, exercise_indices
                ):
                    intermediate_idx = i
    return example_idx, intermediate_idx


# ---------------------------------------------------------------------------
# Le verdict d'un carnet.
# ---------------------------------------------------------------------------


@dataclass
class PalierVerdict:
    """One notebook's advisory palier verdict, with the evidence the label needs."""

    path: str
    kind: str = ""
    status: str = ""  # 'palier_manquant' | 'ok' | 'out_of_corpus' | 'parse_error'
    # Evidence for a palier-manquant finding:
    section_title: str = ""
    first_exercise_cell: int = -1
    first_exercise_preview: str = ""
    detail: str = ""


@dataclass
class PalierResult:
    """Aggregate verdict over all PR-modified notebooks."""

    paliers_manquants: list[PalierVerdict] = field(default_factory=list)
    ok: list[PalierVerdict] = field(default_factory=list)
    out_of_corpus: list[PalierVerdict] = field(default_factory=list)
    parse_errors: list[PalierVerdict] = field(default_factory=list)
    ratchet_active: bool = False
    ratchet_inherited: list[PalierVerdict] = field(default_factory=list)

    def as_payload(self) -> dict:
        """Machine-readable payload for the workflow to decide the labels."""
        n_palier = len(self.paliers_manquants)
        n_parse = len(self.parse_errors)
        return {
            "labels": {
                "palier_manquant": {"name": LABEL_PALIER, "count": n_palier},
                "unparseable": {"name": LABEL_UNPARSEABLE, "count": n_parse},
            },
            "summary": {
                # unverified FIRST (cf. #8819): a glance makes the gap obvious.
                "unverified": n_parse,
                "total": n_palier + len(self.ok) + len(self.out_of_corpus) + n_parse,
                "paliers_manquants": n_palier,
                "ok": len(self.ok),
                "out_of_corpus": len(self.out_of_corpus),
                "parse_errors": n_parse,
            },
            "paliers_manquants": [asdict(v) for v in self.paliers_manquants],
            "ok": [asdict(v) for v in self.ok],
            "out_of_corpus": [asdict(v) for v in self.out_of_corpus],
            "parse_errors": [asdict(v) for v in self.parse_errors],
            "ratchet": {
                "active": self.ratchet_active,
                "new": n_palier,
                "inherited": len(self.ratchet_inherited),
                "inherited_paths": [v.path for v in self.ratchet_inherited],
            },
        }


def _finding_identity(v: PalierVerdict) -> tuple[str, str]:
    """Stable identity of a palier finding (survives cell-index shifts).

    A finding is the same across base/head when its section title and its
    first-exercise preview match -- both are content, not position, so an
    insertion above the exercise does not turn an inherited stock into a new
    finding.
    """
    return (v.section_title, v.first_exercise_preview)


def _load_nb(path: Path) -> dict:
    """Read a notebook JSON (utf-8-sig, like `count_exercises_in_notebook`)."""
    with open(path, "r", encoding="utf-8-sig") as f:
        return json.load(f)


def _notebook_palier_findings(
    nb_path: Path,
) -> tuple[list[PalierVerdict], int]:
    """Findings + number of exercise sections for one notebook (path or blob).

    Consumes the canonical exercise detection (`decide_exercises` with the
    credited-example exclusion from `count_exercises`), groups the hits by
    section, and for each section checks the palier before its first exercise.
    Raises on an unparseable notebook (the caller buckets it as parse_error).
    """
    nb = _load_nb(nb_path)
    cells = nb.get("cells", [])
    if not cells:
        return [], 0
    # Langue du carnet (kernelspec) : threadee a `_is_intermediate_cell` pour
    # que la surcharge de stub non-Python ne s'applique que la ou
    # `_body_computes_result` est mesure défaillant. Absente -> "" -> Python
    # (conservateur, comportement antecedent a #32039).
    language = (
        nb.get("metadata", {}).get("kernelspec", {}).get("language", "") or ""
    )
    credited = _credited_example_code_indices(cells)
    decision = decide_exercises(cells, credited)
    hits = decision.exercises
    if not hits:
        return [], 0
    # Group hits by governing section title.
    sections: dict[str, list] = {}
    for hit in hits:
        title = _section_title(cells, hit.cell_index)
        sections.setdefault(title, []).append(hit)
    findings: list[PalierVerdict] = []
    for title, sec_hits in sections.items():
        first = min(sec_hits, key=lambda h: h.cell_index)
        exercise_indices = {hit.cell_index for hit in hits}
        example_idx, intermediate_idx = _palier_before(
            cells, first.cell_index, language, exercise_indices
        )
        # Forme 2 (#32500) : le pas a pas est redige dans la cellule de
        # consigne elle-meme, avant le titre « Exercice ».
        if (
            example_idx is None
            and intermediate_idx is None
            and _in_cell_pas_a_pas(cells[first.cell_index])
        ):
            continue
        if example_idx is None and intermediate_idx is None:
            sec_label = title or "(sans titre)"
            findings.append(
                PalierVerdict(
                    path=str(nb_path),
                    status="palier_manquant",
                    section_title=title,
                    first_exercise_cell=first.cell_index,
                    first_exercise_preview=first.preview,
                    detail=(
                        f"section '{sec_label}' : aucun exemple guide ni cellule "
                        f"intermediaire avant le premier exercice "
                        f"(cellule {first.cell_index})"
                    ),
                )
            )
    return findings, len(sections)


def _base_findings(path: Path, base_ref: str) -> list[PalierVerdict]:
    """Palier findings of ``path`` at ``base_ref``, or [] (added / illisible).

    Fail-CLOSED toward reporting: an added notebook (absent from base) and an
    unreadable base both yield [] -- the head findings are then all NEW (a
    ratchet that hid new findings behind an illegible base would be green for
    the wrong reason, cf. #8814 control and `_base_exercise_count`).
    """
    posix = str(path).replace("\\", "/")
    if _blob_absent_from_ref(base_ref, posix):
        return []
    try:
        blob = _read_git_blob(base_ref, posix)
        return _notebook_palier_findings(blob)[0]
    except (
        subprocess.CalledProcessError,
        OSError,
        json.JSONDecodeError,
        UnicodeDecodeError,
    ):
        return []


def check_notebooks(
    paths: list[Path],
    base_ref: str = "",
    head_ref: str = "",
    ratchet: bool = False,
) -> PalierResult:
    """Classify + detect the palier for each path, bucketing by advisory status.

    A notebook is exempt (``out_of_corpus``) when `classify_notebook` places it
    outside the pedagogical corpus (threshold None): a setup/Lean/archive
    notebook carries no exercise budget, so no palier is required of it.

    ``head_ref`` -- when given, the head side is read from that git ref (a
    feature branch) instead of the working tree, so the check is reproducible
    without a checkout. ``ratchet`` (with ``base_ref``) filters the
    paliers_manquants bucket down to NEW findings (cf. `_base_findings`).
    """
    result = PalierResult()
    result.ratchet_active = bool(ratchet and base_ref)

    for path in paths:
        kind, threshold = classify_notebook(path)
        if threshold is None:
            result.out_of_corpus.append(
                PalierVerdict(
                    path=str(path), kind=kind, status="out_of_corpus",
                    detail=f"out of corpus (kind={kind}) -- convention does not apply",
                )
            )
            continue

        # HEAD side: working tree by default, or an explicit git ref.
        head_path = path
        if head_ref:
            try:
                head_path = _read_git_blob(head_ref, str(path).replace("\\", "/"))
            except (subprocess.CalledProcessError, OSError):
                head_path = path  # blob absent from head: keep the working tree
        try:
            findings, n_sections = _notebook_palier_findings(head_path)
        except (json.JSONDecodeError, UnicodeDecodeError, ValueError) as exc:
            result.parse_errors.append(
                PalierVerdict(
                    path=str(path), kind=kind, status="parse_error",
                    detail=f"Failed to parse notebook: {exc}",
                )
            )
            continue

        for f in findings:
            f.kind = kind

        if not findings:
            result.ok.append(
                PalierVerdict(
                    path=str(path), kind=kind, status="ok",
                    detail=f"{n_sections} section(s) d'exercice, palier present",
                )
            )
            continue

        # Ratchet: a finding is attributed to the PR only when NEW vs base.
        if result.ratchet_active:
            base_ids = {_finding_identity(f) for f in _base_findings(path, base_ref)}
            new_findings = [f for f in findings if _finding_identity(f) not in base_ids]
            inherited = [f for f in findings if _finding_identity(f) in base_ids]
            result.ratchet_inherited.extend(inherited)
            if new_findings:
                result.paliers_manquants.extend(new_findings)
            else:
                result.ok.append(
                    PalierVerdict(
                        path=str(path), kind=kind, status="ok",
                        detail="palier-manquant herite de la base (ratchet)",
                    )
                )
        else:
            result.paliers_manquants.extend(findings)

    return result


def _render_text(result: PalierResult) -> str:
    """Human-readable summary (the workflow log; the labels are separate)."""
    s = result.as_payload()["summary"]
    lines = [
        f"Notebooks checked   : {s['total']}",
        f"Out of corpus       : {s['out_of_corpus']}",
        f"Palier manquant     : {s['paliers_manquants']}",
        f"OK (palier present) : {s['ok']}",
        f"Unverified (parse)  : {s['unverified']}",
    ]
    if result.ratchet_active:
        lines.append(
            f"Ratchet (base)       : {s['paliers_manquants']} new, "
            f"{len(result.ratchet_inherited)} inherited (not attributed)"
        )
    if result.paliers_manquants:
        lines.append(f"\n--- Palier manquant (label: {LABEL_PALIER}) ---")
        for v in result.paliers_manquants:
            lines.append(f"  {v.path}: {v.detail}")
    if result.parse_errors:
        lines.append(
            f"\n--- Unverified: could not parse (label: {LABEL_UNPARSEABLE}) ---"
        )
        for v in result.parse_errors:
            lines.append(f"  {v.path}: {v.detail[:120]}")
    # Assert only what was measured (cf. #8819 criterion 2).
    if s["unverified"] > 0:
        lines.append(
            f"\n{s['unverified']} notebook(s) could not be parsed -- NOT verified."
        )
    elif not result.paliers_manquants:
        lines.append("\nAll in-corpus modified notebooks have a palier before their exercises.")
    return "\n".join(lines)


def _collect_paths(argv_paths: list[str], from_stdin: bool) -> list[Path]:
    """Resolve paths from CLI args and/or stdin (one per line).

    Blank lines and duplicates are dropped; non-existent paths are warned and
    skipped (a deleted notebook has nothing to check); non-`.ipynb` is ignored.
    """
    raw: list[str] = list(argv_paths)
    if from_stdin:
        raw += [ln.strip() for ln in sys.stdin if ln.strip()]
    seen: set[str] = set()
    paths: list[Path] = []
    for r in raw:
        if r in seen:
            continue
        seen.add(r)
        p = Path(r)
        if not p.exists():
            print(f"warning: {r} does not exist (deleted?), skipping", file=sys.stderr)
            continue
        if p.suffix != ".ipynb":
            continue
        paths.append(p)
    return paths


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Per-PR advisory check for the missing intermediate step "
            "(palier) before the first exercise (#32039). "
            "Always exits 0 (advisory): the signal is the payload's "
            f"'{LABEL_PALIER}' count, not this exit code (no GitHub label "
            "is applied by this organ)."
        ),
    )
    parser.add_argument(
        "--paths", nargs="*", default=[],
        help="Notebook paths modified by the PR.",
    )
    parser.add_argument(
        "--stdin", action="store_true",
        help="Also read paths from stdin (one per line; e.g. git diff output).",
    )
    parser.add_argument(
        "--json", dest="json_out", action="store_true",
        help="Emit machine-readable JSON (the workflow parses this for the label).",
    )
    parser.add_argument(
        "--base", default="",
        help="Ref git de la base (requis pour --ratchet).",
    )
    parser.add_argument(
        "--head", default="",
        help="Ref git de la tete (sinon le fichier de travail est lu).",
    )
    parser.add_argument(
        "--ratchet", action="store_true",
        help="Ne rapporte que les findings NOUVEAU vs la base (--base requis). "
             "Le stock herite n'est pas attribue a la PR.",
    )
    args = parser.parse_args(argv)
    if args.ratchet and not args.base:
        parser.error("--ratchet requiert --base (le ratchet se mesure contre une base)")

    paths = _collect_paths(args.paths, args.stdin)
    if not paths:
        msg = "No modified notebooks to check."
        if args.json_out:
            payload = PalierResult().as_payload()
            payload["note"] = msg
            print(json.dumps(payload, indent=2, ensure_ascii=False))
        else:
            print(msg)
        return 0

    result = check_notebooks(
        paths, base_ref=args.base, head_ref=args.head, ratchet=args.ratchet,
    )
    if args.json_out:
        print(json.dumps(result.as_payload(), indent=2, ensure_ascii=False))
    else:
        print(_render_text(result))
    # Advisory: NEVER exit non-zero (cf. #8814 acceptance 5).
    return 0


if __name__ == "__main__":
    sys.exit(main())