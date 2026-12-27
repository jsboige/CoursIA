"""Ledger de qualite des carnets -- organe en lecture seule (#34401, tranche T1).

Rend, pour chaque carnet, les 17 criteres de la grille, la note, le plafond
eventuel (defaut visible nomme), le grade et ce qui manque. La note informe,
elle ne bloque aucune fusion. Aucun statut publie ne change en T1.

Les organes existants sont reutilises tels quels (comptage d'exercices,
blocs de fin, fuites de solutions, introduction, ordre des cellules,
rendu des figures, code non commente, exemples credites, reponses de fin,
chiffres de prose, accord H1/nom, chemins machine, tableaux, formules,
graphiques ASCII) ; les criteres sans organe dedie sont mesures ici avec les
mêmes regles que le prototype ``feature/34401-notebook-ledger``.

Grades : Depose (< 1/3 des criteres applicables), Structure (>= 1/3),
Etaye (>= 10/17, soit 58 %), Complet (>= 15/17, soit 83 %). Un defaut
visible plafonne le grade a Structure ; un format hors bande plafonne a
Etaye. Les criteres 3, 4 et 5 sont sans objet hors des carnets standard
(Lean, mise en place, ...) : ils sortent du denominateur.

Usage :
    python scripts/notebook_tools/notebook_ledger.py --notebook <chemin> [--json]
    python scripts/notebook_tools/notebook_ledger.py --all [--json] [--series <nom>]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import statistics
import subprocess
import sys
import unicodedata
from pathlib import Path
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"
TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

# ---------------------------------------------------------------------------
# Helpers de texte (mêmes règles que le prototype)
# ---------------------------------------------------------------------------

def plat(s: str) -> str:
    return unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode().lower()


_HEADING = re.compile(r"^\s{0,3}(#{1,6})\s+(.*)$")


def headings(source: str) -> list[tuple[int, str]]:
    """(niveau, titre aplati) hors blocs de code fences."""
    out: list[tuple[int, str]] = []
    fence = False
    for line in source.splitlines():
        if line.lstrip().startswith(("```", "~~~")):
            fence = not fence
            continue
        m = _HEADING.match(line)
        if m and not fence:
            out.append((len(m[1]), plat(re.sub(r"<[^>]+>", "", m[2])).strip()))
    return out


_LINK = re.compile(r"\]\(([^)\s]+?\.ipynb)(?:#[^)]*)?\)")
_IDREF = re.compile(
    r'(10\.\d{4,9}/[^\s)\]>"]+|arxiv[:./ ]+(?:abs/|pdf/)?\d{4}\.\d{4,5}'
    r'|arxiv\.org/abs/[\w./-]+|isbn[ :-]*[\d-]{9,})', re.I)
_AUTAN = re.compile(
    r"[A-Z][\w'’\-]+(?:\s+(?:et al\.?|&|et|and)\s*[A-Z]?[\w'’\-]*)?,?\s*"
    r"\(?(?:19[3-9]\d|20[0-2]\d)\)?")


def _load(path: Path) -> dict | None:
    try:
        return json.loads(path.read_text(encoding="utf-8-sig"))
    except Exception:
        return None


def _cell_sources(nb: dict) -> list[str]:
    return ["".join(c.get("source", "")) for c in nb.get("cells", [])]


def _cell_types(nb: dict) -> list[str]:
    return [c.get("cell_type", "") for c in nb.get("cells", [])]


def _output_text(cell: dict) -> str:
    parts: list[str] = []
    for out in cell.get("outputs") or []:
        text = out.get("text") or ""
        if isinstance(text, list):
            text = "".join(text)
        data = out.get("data") or {}
        plain = data.get("text/plain") or ""
        if isinstance(plain, list):
            plain = "".join(plain)
        parts.append(text)
        parts.append(plain)
    return "\n".join(parts)


def _word_count(text: str) -> int:
    return len(re.findall(r"\w+", text))


def _declared_duration_minutes(head_text: str) -> int | None:
    """Duree annoncee dans la tete du carnet (ex. « 30 min », « 2 h »).

    Les declarations reelles portent les accents (« Durée estimée ») et les
    unites completes (« 45 minutes », « ~1 h ») ; on cherche donc sur le texte
    aplati (accents retires, minuscules)."""
    flat = plat(head_text).replace("*", "")
    m = re.search(
        r"(?:duree|temps estime)\s*(?:estimee?)?\s*[:\-]?\s*~?\s*"
        r"(?:(\d+)\s*(?:h|heures?)\s*(?:(\d+)\s*(?:min|minutes?)?)?|(\d+)\s*(?:min|minutes?))",
        flat)
    if not m:
        return None
    hours = int(m.group(1)) if m.group(1) else 0
    extra = int(m.group(2)) if m.group(2) else 0
    minutes = int(m.group(3)) if m.group(3) else 0
    return hours * 60 + extra + minutes


# ---------------------------------------------------------------------------
# Index de corpus : liens entrants, taxonomie, registres de recoupement
# ---------------------------------------------------------------------------

def _series_of(rel_posix: str) -> str:
    # Seulement des dossiers : un carnet a la racine de sa serie
    # (MyIA.AI.Notebooks/<serie>/<carnet>.ipynb) ne doit pas rendre le nom
    # du carnet comme serie ; on garde au plus deux niveaux de dossier,
    # comme l'ancienne forme pour les carnets en sous-serie.
    parts = rel_posix.split("/")
    return "/".join(parts[1:-1][:2]) if len(parts) >= 3 and parts[0] == "MyIA.AI.Notebooks" else ""


class Corpus:
    """Index construit une fois pour un balayage : liens entrants par cible,
    citations de taxonomie, carnets declares par les registres de jumeaux."""

    def __init__(self, root: Path = REPO_ROOT):
        self.root = root
        self.incoming: dict[str, set[str]] = {}
        self.tax_citations: dict[str, int] = {}
        self.declared_recoupement: set[str] = set()
        self.format_median: float | None = None
        self.format_p95: float | None = None

    def build(self, files: list[str] | None = None) -> "Corpus":
        if files is None:
            files = self._tracked_files()
        self._build_incoming(files)
        self._build_taxonomy()
        self._build_recoupement()
        self._build_format_thresholds(files)
        return self

    def _tracked_files(self) -> list[str]:
        r = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files"],
                           cwd=self.root, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        return [line for line in r.stdout.split("\n") if line]

    def _build_incoming(self, files: list[str]) -> None:
        link_re = re.compile(r"\]\(<?([^)\s>#]+?\.ipynb)")
        for rel in files:
            if not rel.endswith((".ipynb", ".md")):
                continue
            try:
                text = (self.root / rel).read_text(encoding="utf-8-sig", errors="replace")
            except OSError:
                continue
            if rel.endswith(".ipynb"):
                try:
                    nb = json.loads(text)
                    text = "\n".join(
                        "".join(c.get("source", "")) for c in nb.get("cells", [])
                        if c.get("cell_type") == "markdown")
                except Exception:
                    continue
            for target in set(link_re.findall(text)):
                target = unquote(target)
                if target.startswith("http"):
                    m = re.search(r"MyIA\.AI\.Notebooks/.*", target)
                    if not m:
                        continue
                    target = m.group(0)
                else:
                    target = os.path.normpath(
                        os.path.join(os.path.dirname(rel), target)).replace("\\", "/")
                if target != rel:
                    self.incoming.setdefault(target, set()).add(rel)

    def _build_taxonomy(self) -> None:
        tax_dir = self.root / "docs" / "curriculum" / "taxonomy"
        if not tax_dir.is_dir():
            return
        for path in tax_dir.glob("*.json"):
            if path.name.endswith("schema.json"):
                continue
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
            except Exception:
                continue
            for concept in data.get("concepts", []):
                for citation in concept.get("citations", []):
                    notebook = citation.get("notebook")
                    if notebook:
                        self.tax_citations[notebook] = self.tax_citations.get(notebook, 0) + 1

    def _collect_ipynb_paths(self, node: object, out: set[str]) -> None:
        if isinstance(node, dict):
            for value in node.values():
                self._collect_ipynb_paths(value, out)
        elif isinstance(node, list):
            for value in node:
                self._collect_ipynb_paths(value, out)
        elif isinstance(node, str) and node.endswith(".ipynb"):
            out.add(node.replace("\\", "/"))

    def _build_recoupement(self) -> None:
        try:
            import check_rust_conformance as rc
            self.declared_recoupement.update(rc.twin_paths())
        except Exception:
            pass
        twin_dir = TOOLS_DIR / "twin_pairs.d"
        if twin_dir.is_dir():
            try:
                import yaml
                for path in sorted(twin_dir.rglob("*.yaml")):
                    if path.name.startswith("_"):
                        continue
                    try:
                        data = yaml.safe_load(path.read_text(encoding="utf-8"))
                    except Exception:
                        continue
                    self._collect_ipynb_paths(data, self.declared_recoupement)
            except ImportError:
                pass

    def _build_format_thresholds(self, files: list[str]) -> None:
        charges = []
        for rel in files:
            if not rel.endswith(".ipynb") or rel.startswith("MyIA.AI.Notebooks/_archive"):
                continue
            nb = _load(self.root / rel)
            if nb is None:
                continue
            charges.append(charge_of(nb))
        if charges:
            self.format_median = statistics.median(charges)
            self.format_p95 = sorted(charges)[int(0.95 * (len(charges) - 1))]


def charge_of(nb: dict) -> float:
    """Charge d'un carnet : mots du texte + 8 par ligne de code."""
    total = 0.0
    for cell in nb.get("cells", []):
        source = "".join(cell.get("source", ""))
        if cell.get("cell_type") == "code":
            total += 8.0 * len(source.splitlines())
        else:
            total += _word_count(source)
    return total


# ---------------------------------------------------------------------------
# Criteres 1 a 11 : mesures locales et organes reutilises
# ---------------------------------------------------------------------------

def _deb_but(cells: list[dict]) -> bool:
    try:
        import check_notebook_introduction as ni
        return not ni.analyze(cells)
    except Exception:
        return False


def _head_text(nb: dict) -> tuple[str, str]:
    """(texte brut, texte aplati) de la tete : jusqu'a la premiere cellule de code."""
    sources = _cell_sources(nb)
    types = _cell_types(nb)
    first = next((i for i, t in enumerate(types) if t == "code"), len(types))
    head = "\n".join(s for i, s in enumerate(sources[:max(first, 1)]) if types[i] == "markdown")
    return head, plat(head)


def _guided_examples(nb: dict) -> tuple[bool, bool]:
    """(un exemple guide existe, un exemple precede un exercice)."""
    cells = nb.get("cells", [])
    sources = _cell_sources(nb)
    types = _cell_types(nb)
    examples: list[int] = []
    exercises: list[int] = []
    try:
        from check_credited_examples import is_credited_example_header
    except Exception:
        is_credited_example_header = lambda cell: False  # noqa: E731
    for i, source in enumerate(sources):
        if types[i] == "markdown":
            for _level, title in headings(source):
                if re.search(r"exemple (?:guide|resolu|corrige|travaille|detaille)|\bexemple\b",
                             title) and "exercice" not in title.split("exemple")[0]:
                    examples.append(i)
                elif re.search(r"\bexercices?\b|a vous de jouer", title):
                    exercises.append(i)
            if is_credited_example_header(cells[i]):
                examples.append(i)
            elif re.search(r"\*\*exemple (?:guide|resolu|corrige)", plat(source)):
                examples.append(i)
        elif types[i] == "code" and re.search(
                r"^\s*(?:#|//|--)\s*exemple (?:guide|resolu|corrige)", plat(source), re.M):
            examples.append(i)
    return bool(examples), bool(examples and exercises and min(examples) < max(exercises))


def _figure_count(nb: dict) -> int:
    count = 0
    for cell in nb.get("cells", []):
        found = False
        for out in cell.get("outputs") or []:
            data = out.get("data") or {}
            if any(m in data for m in ("image/png", "image/svg+xml", "image/jpeg",
                                       "image/gif", "application/vnd.plotly.v1+json")):
                found = True
            html = data.get("text/html") or ""
            if isinstance(html, list):
                html = "".join(html)
            if "<svg" in html or "<img" in html or "plotly" in html.lower() or "<canvas" in html:
                found = True
        count += found
    return count


def _wall_length(nb: dict) -> int:
    """Longueur du plus gros bloc de prose (hors fences, maths, tableaux)."""
    worst = 0
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        source = re.sub(r"(?s)```.*?```|\$\$.*?\$\$|<svg.*?</svg>|<table.*?</table>",
                        "", "".join(cell.get("source", "")))
        for block in re.split(r"\n\s*\n", source):
            lines = [l for l in block.splitlines() if l.strip() and not re.match(
                r"\s*(\||[-*+] |\d+[.)] |>|#|< |!\[)", l)]
            length = len(" ".join(lines))
            worst = max(worst, length)
    return worst


def _evaluate_local(path: Path, nb: dict, rel: str) -> tuple[dict, list[str]]:
    """Criteres 1-11. Renvoie (valeurs, erreurs d'organes)."""
    values: dict[str, bool | None] = {}
    errors: list[str] = []
    cells = nb.get("cells", [])
    sources = _cell_sources(nb)
    types = _cell_types(nb)
    md_sources = [s for i, s in enumerate(sources) if types[i] == "markdown"]
    all_md = "\n".join(md_sources)
    head, head_flat = _head_text(nb)

    # 1 - Debut
    first_three = "\n".join(sources[:3])
    values["1 debut"] = bool(
        _LINK.search(first_three) or re.search(r"\]\([^)]*README\.md", first_three)) \
        and (_deb_but(cells) or bool(re.search(
            r"objectif|competence|ce que vous (?:allez|saurez)|a la fin de ce|"
            r"vous apprendrez|vous saurez", head_flat))) \
        and bool(re.search(r"prerequis|pre-requis|connaissances (?:requises|attendues)|"
                           r"avant de commencer", head_flat)) \
        and bool(re.search(r"duree|temps estime|\b\d+\s*(?:min|h)\b", head_flat))

    # 2 - Fin
    try:
        import check_series_finish as sf
        canonique = sf.check_notebook_blocks(str(path))["canonique"]
        values["2 fin"] = bool(canonique.get("a_retenir") and canonique.get("verifiez")
                               and canonique.get("aller_plus_loin"))
    except Exception as exc:
        errors.append(f"check_series_finish: {exc}")
        values["2 fin"] = None  # organe en panne : non mesure, hors denominateur

    # 3 - Exercices
    try:
        import count_exercises as ce
        kind, seuil = ce.classify_notebook(path)
        values["_kind"] = kind  # type: ignore[assignment]
        values["_seuil"] = seuil  # type: ignore[assignment]
        count = ce.count_exercises_in_notebook(path)
        leaks = 0
        leaks_unmeasured = False
        try:
            import solution_leaks_detect as sl
            leaks = sum(1 for f in sl.scan_cells(cells, str(path))
                        if f.get("severity") in ("HIGH", "MEDIUM", "MED"))
        except Exception as exc:
            errors.append(f"solution_leaks_detect: {exc}")
            leaks_unmeasured = True
        values["3 exercices"] = None if leaks_unmeasured else (
            len(count.exercises) >= (seuil or 3) and leaks == 0)
    except Exception as exc:
        errors.append(f"count_exercises: {exc}")
        values["3 exercices"] = None

    # 4 - Exemple guide
    has_example, before = _guided_examples(nb)
    values["4 exemple guide"] = has_example and before

    # 5 - Figures
    try:
        import check_figure_rendering as fr
        defects = len(fr.analyze(nb))
        values["5 figures"] = (_figure_count(nb) + len(re.findall(
            r"```mermaid|!\[[^\]]*\]\(|<img ", all_md))) >= 1 and defects == 0
    except Exception as exc:
        errors.append(f"check_figure_rendering: {exc}")
        values["5 figures"] = None

    # 6 - References
    values["6 references"] = bool(
        re.search(r"\breferences?\b|bibliographie|\bsources\b",
                  " ".join(t for s in md_sources for _lv, t in headings(s)))
        and _IDREF.findall(all_md))

    # 7 - Prerequis nommes et lies
    match = re.search(r"(?:pr[ée]-?requis)(.{0,900})", all_md, re.I | re.S)
    values["7 prerequis"] = bool(match and re.search(r"\]\([^)]+\)", match.group(1))
                                 and len(re.findall(r"\w+", match.group(1).split("\n#")[0])) >= 4)

    # 8 - Liens croises (valides, au moins un vers une autre serie)
    here = path.parent
    ok: list[str] = []
    broken = 0
    for target in set(_LINK.findall(all_md)):
        if target.startswith("http"):
            continue
        resolved = os.path.normpath(here / unquote(target)).replace("\\", "/")
        if os.path.exists(resolved):
            rel_target = os.path.relpath(resolved, REPO_ROOT).replace("\\", "/")
            if not rel_target.startswith("../"):
                ok.append(rel_target)
        else:
            broken += 1
    values["8 liens croises"] = broken == 0 and any(
        _series_of(q) != _series_of(rel) for q in ok)

    # 10 - Lisibilite
    unmeasured = False
    try:
        import scan_cell_ordering as so
        findings = so.scan_notebook(path)["findings"]
        bad_order = any(f.get("severity") in ("HIGH", "MED") for f in findings)
    except Exception as exc:
        errors.append(f"scan_cell_ordering: {exc}")
        bad_order = True
        unmeasured = True
    try:
        import check_uncommented_code as uc
        uncommented = len(uc.analyse_notebook(nb)) > 0
    except Exception as exc:
        errors.append(f"check_uncommented_code: {exc}")
        uncommented = True
        unmeasured = True
    values["10 lisibilite"] = None if unmeasured else (
        not bad_order and _wall_length(nb) <= 1200 and not uncommented)

    # 11 - Chiffres ancres
    try:
        import check_prose_output_numbers as pon
        values["11 chiffres ancres"] = len(pon.scan_notebook(path, REPO_ROOT).findings) == 0
    except Exception as exc:
        errors.append(f"check_prose_output_numbers: {exc}")
        values["11 chiffres ancres"] = None

    return values, errors


# ---------------------------------------------------------------------------
# Defauts visibles : plafonnent le grade a Structure
# ---------------------------------------------------------------------------

_WARNING_RE = re.compile(
    r".*(?:Deprecation|Future|User|Runtime|Convergence)Warning.*"
    r"|.*warning CS\d+.*|.*warning: unused.*", re.I)
_SEED_RE = re.compile(r"\b(?:seed|random_state)\s*(?:=|\()", re.I)
_RANDOM_USE_RE = re.compile(
    r"\bnp\.random\.|\brandom\.(?:random|randint|choice|shuffle|sample|randrange)"
    r"|\.sample\(|shuffle\(")


def _defects(path: Path, nb: dict, rel: str,
             unmeasured: list[str] | None = None) -> list[str]:
    """Defauts visibles ; les organes en panne sont consignes dans
    ``unmeasured`` (et non avales en « aucun defaut »)."""
    defects: list[str] = []

    def _note_unmeasured(module: str, exc: Exception) -> None:
        if unmeasured is not None:
            unmeasured.append(f"defaut non mesure ({module}): {exc}")
    cells = nb.get("cells", [])
    output_texts = "\n".join(_output_text(c) for c in cells)
    if _WARNING_RE.search(output_texts):
        defects.append("avertissement en sortie")
    if any(len(_output_text(c).splitlines()) > 100 for c in cells):
        defects.append("sortie > 100 lignes")
    if "Traceback (most recent call last)" in output_texts:
        defects.append("echec d'outil en sortie")
    try:
        import check_h1_ordinal_agreement as h1
        record = h1.classify(path, nb)
        if record and record.get("kind") in ("drift", "missing_h1"):
            defects.append("titre != nom")
    except Exception as exc:
        _note_unmeasured("check_h1_ordinal_agreement", exc)
    try:
        import scan_machine_path_outputs as smp
        if smp.scan_notebook(path):
            defects.append("chemin machine")
    except Exception as exc:
        _note_unmeasured("scan_machine_path_outputs", exc)
    try:
        import scan_md_table_syntax as st
        result = st.scan_notebook(str(path))
        if isinstance(result, dict) and result.get("findings"):
            defects.append("tableau casse")
    except Exception as exc:
        _note_unmeasured("scan_md_table_syntax", exc)
    try:
        import check_math_render as mr
        if mr.scan_notebook(path, with_katex=False):
            defects.append("formule cassee")
    except Exception as exc:
        _note_unmeasured("check_math_render", exc)
    try:
        import detect_ascii_workaround as da
        if da.scan_notebook(path).get("hits"):
            defects.append("graphique ASCII")
    except Exception as exc:
        _note_unmeasured("detect_ascii_workaround", exc)
    code = "\n".join("".join(c.get("source", "")) for c in cells if c.get("cell_type") == "code")
    if _RANDOM_USE_RE.search(code) and not _SEED_RE.search(code):
        defects.append("hasard sans graine")
    md_types = _cell_types(nb)
    for i in range(len(md_types) - 1):
        if md_types[i] == md_types[i + 1] == "markdown":
            first_i = headings("".join(cells[i].get("source", "")))
            first_next = headings("".join(cells[i + 1].get("source", "")))
            if first_i and first_next and first_i[0][1].startswith("lecture") \
                    and first_next[0][1].startswith("lecture"):
                defects.append("lectures scindees")
                break
    return defects


# ---------------------------------------------------------------------------
# Evaluation complete
# ---------------------------------------------------------------------------

CRITERIA_NAMES = [f"{i} {name}" for i, name in enumerate([
    "debut", "fin", "exercices", "exemple guide", "figures", "references",
    "prerequis", "liens croises", "taxonomie", "lisibilite", "chiffres ancres",
    "recoupement", "format", "duree juste", "reponses", "place dans la serie",
    "repris ailleurs"], start=1)]


def grade_from(criteria: dict[str, bool | None], defects: list[str]) -> str:
    """Grade d'un carnet a partir de ses criteres et de ses defauts visibles.

    Un defaut visible plafonne a Structure ; un format hors bande plafonne a
    Etaye (un carnet hors format ne peut pas etre Complet)."""
    applicable = [value for value in criteria.values() if value is not None]
    ratio = sum(1 for value in applicable if value) / len(applicable) if applicable else 0.0
    if ratio < 1 / 3:
        grade = "Depose"
    elif ratio < 10 / 17:
        grade = "Structure"
    elif ratio < 15 / 17:
        grade = "Etaye"
    else:
        grade = "Complet"
    order = ["Depose", "Structure", "Etaye", "Complet"]
    if defects:
        grade = order[min(order.index(grade), 1)]
    elif grade == "Complet" and criteria.get("13 format") is False:
        grade = "Etaye"
    return grade


def evaluate(path: Path, corpus: Corpus | None = None) -> dict:
    try:
        rel = path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        rel = path.name
    nb = _load(path)
    if nb is None:
        return {"notebook": rel, "error": "carnet illisible"}
    if corpus is None:
        corpus = Corpus().build()
    values, errors = _evaluate_local(path, nb, rel)
    kind = values.pop("_kind", "standard")
    seuil = values.pop("_seuil", None)
    if kind in ("artifact", "template", "vendored", "archive", "legacy",
                "tooling", "student"):
        return {"notebook": rel, "kind": kind, "error": "hors corpus"}
    non_standard = kind != "standard"
    criteria: dict[str, bool | None] = {}
    for name in CRITERIA_NAMES:
        criteria[name] = None if (non_standard and name in
                                  ("3 exercices", "4 exemple guide", "5 figures")) else values.get(name, False)

    sources = _cell_sources(nb)
    types = _cell_types(nb)
    charge = charge_of(nb)
    code_lengths = [len("".join(c.get("source", "")).splitlines())
                    for c in nb.get("cells", []) if c.get("cell_type") == "code"]
    # 9 - Taxonomie
    criteria["9 taxonomie"] = corpus.tax_citations.get(rel, 0) > 0
    # 12 - Recoupement
    criteria["12 recoupement"] = rel in corpus.declared_recoupement
    # 13 - Format
    too_short = (corpus.format_median is not None and charge <= corpus.format_median / 3) \
        or len(sources) <= 12
    too_long = (corpus.format_p95 is not None and charge > corpus.format_p95) \
        or len(sources) >= 75
    criteria["13 format"] = not too_short and not too_long and not any(
        length > 120 for length in code_lengths)
    # 14 - Duree juste
    head, _flat = _head_text(nb)
    declared = _declared_duration_minutes(head)
    criteria["14 duree juste"] = bool(declared) and 60 <= charge / declared <= 300
    # 15 - Reponses
    try:
        import check_series_finish as sf
        canonique = sf.check_notebook_blocks(str(path))["canonique"]
        import check_end_block_answers as eba
        criteria["15 reponses"] = bool(canonique.get("verifiez")) \
            and eba.scan_notebook(str(path)) is None
    except Exception as exc:
        errors.append(f"check_end_block_answers: {exc}")
        criteria["15 reponses"] = None
    # 16 - Place dans la serie ; 17 - Repris ailleurs
    incoming = corpus.incoming.get(rel, set())
    criteria["16 place dans la serie"] = bool(
        any(src.lower().endswith("readme.md") for src in incoming)
        and any(_series_of(src) == _series_of(rel) and src != rel for src in incoming)
        and any(src.startswith("docs/curriculum/") for src in incoming))
    # 17 - un carnet d'une autre serie : seules les sources .ipynb comptent
    # (le catalogue cite presque tout et acquitterait le critere d'office).
    criteria["17 repris ailleurs"] = any(
        src.lower().endswith(".ipynb") and _series_of(src) != _series_of(rel)
        for src in incoming)

    unmeasured_defects: list[str] = []
    defects = _defects(path, nb, rel, unmeasured=unmeasured_defects)
    errors.extend(unmeasured_defects)
    applicable = {name: value for name, value in criteria.items() if value is not None}
    acquired = sum(1 for value in applicable.values() if value)
    grade = grade_from(criteria, defects)
    if errors:
        # Une panne d'organe sort un critere du denominateur : le grade
        # calcule sur les restants peut monter sans que le carnet ait
        # change. Une panne rend le grade non mesure, jamais un grade.
        grade = "Non mesure"
    result = {
        "notebook": rel,
        "kind": kind,
        "criteria": criteria,
        "acquired": acquired,
        "applicable": len(applicable),
        "ratio": round(acquired / len(applicable), 4) if applicable else 0.0,
        "defects": defects,
        "grade": grade,
        "missing": [name for name, value in criteria.items() if value is False],
        "charge": round(charge, 1),
        "declared_minutes": declared,
        "max_code_cell_lines": max(code_lengths, default=0),
    }
    if errors:
        result["organ_errors"] = errors
    return result


def _iter_notebooks(root: Path, series: str | None) -> list[Path]:
    base = NOTEBOOKS_ROOT if not series else NOTEBOOKS_ROOT / series
    return sorted(p for p in base.rglob("*.ipynb")
                  if "_archive" not in p.parts and not p.name.endswith("_output.ipynb"))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--notebook", help="evaluer un seul carnet")
    parser.add_argument("--all", action="store_true", help="balayer tout le corpus")
    parser.add_argument("--series", help="restreindre --all a une serie")
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    parser.add_argument("--workers", type=int, default=8,
                        help="processeurs pour --all (defaut 8)")
    args = parser.parse_args(argv)
    if args.notebook:
        path = Path(args.notebook)
        if not path.is_absolute():
            path = (REPO_ROOT / path).resolve()
        result = evaluate(path)
        if args.json:
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            print(f"{result.get('notebook')} : {result.get('grade')} "
                  f"({result.get('acquired')}/{result.get('applicable')})")
            for name in CRITERIA_NAMES:
                print(f"  {name}: {result['criteria'].get(name)}")
            if result.get("defects"):
                print("  defauts:", ", ".join(result["defects"]))
            if result.get("missing"):
                print("  manques:", ", ".join(result["missing"]))
            if result.get("organ_errors"):
                print(f"  pannes d'organes: {len(result['organ_errors'])}")
                for err in result["organ_errors"]:
                    print(f"    - {err}")
        return 1 if result.get("organ_errors") else 0
    if args.all:
        paths = _iter_notebooks(NOTEBOOKS_ROOT, args.series)
        if args.workers and args.workers > 1:
            from multiprocessing import Pool
            with Pool(args.workers, initializer=_worker_init) as pool:
                results = pool.map(_evaluate_worker, [str(p) for p in paths])
        else:
            # Meme index que les workers (git ls-files complet, .md inclus) :
            # un index limite aux carnets ferait echouer les criteres 16 et 17.
            corpus = Corpus().build()
            results = [evaluate(p, corpus) for p in paths]
        panics = sum(len(r.get("organ_errors", [])) for r in results
                     if isinstance(r, dict))
        if args.json:
            print(json.dumps(results, ensure_ascii=False, indent=2))
        else:
            from collections import Counter
            counts = Counter(r.get("grade") for r in results)
            print(f"{len(results)} carnets")
            for grade in ("Depose", "Structure", "Etaye", "Complet", "Non mesure"):
                print(f"  {grade}: {counts.get(grade, 0)}")
            for name in CRITERIA_NAMES:
                applicable = [r for r in results if isinstance(r, dict)
                              and r.get("criteria", {}).get(name) is not None]
                if applicable:
                    print(f"  {name}: {100 * sum(1 for r in applicable if r['criteria'][name]) / len(applicable):.1f} % "
                          f"({len(applicable)} applicables)")
            if panics:
                print(f"  pannes d'organes: {panics}")
        return 1 if panics else 0
    parser.error("--notebook ou --all requis")
    return 2


_WORKER_CORPUS: Corpus | None = None


def _worker_init() -> None:
    global _WORKER_CORPUS
    _WORKER_CORPUS = Corpus().build()


def _evaluate_worker(path_str: str) -> dict:
    return evaluate(Path(path_str), _WORKER_CORPUS)


if __name__ == "__main__":
    raise SystemExit(main())
