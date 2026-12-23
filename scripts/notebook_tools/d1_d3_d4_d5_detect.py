"""Couche de detection pure des derivees D1, D3, D4 et D5 (EPIC #9768).

Ce module est la couche de DECISION extraite de l'organe
scripts/notebook_tools/scan_d1_d3_d4_d5.py (#26364, tranche T7). Il recoit du
texte ou des structures deja lues et rend des structures : aucune lecture de
fichier, aucun appel reseau, aucune ecriture, aucun code de sortie, aucune
lecture de l'horloge, aucune journalisation, aucun print.

L'organe garde la LECTURE (git, BlobReader, repertoire), le CLI et la sortie ;
il re-exporte les noms definis ici pour que son espace de noms et son
comportement observable restent inchanges.

Configuration, dataclasses, extraction des nombres (outputs et prose),
classification des commits, detecteurs D1/D3/D4/D5, contraction des revisions
et mise en forme texte : tout ce qui se decide sans effet de bord vit ici.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Sequence


# --------------------------------------------------------------------------- #
#  Configuration
# --------------------------------------------------------------------------- #

# Prefixes de commit consideres "non-substantiels" -- ne sont PAS censes
# modifier les outputs numeriques. Heuristique conservatrice : si tu changes
# du code ou des donnees, le prefixe est feat()/fix(major)/perf() etc.,
# JAMAIS docs/chore/style/...
NON_SUBSTANTIAL_PREFIXES: tuple[str, ...] = (
    "docs(",
    "chore(",
    "refactor(",
    "style(",
    "test(",
    "build(",
    "ci(",
)

# Verbes "restore" / "revert" identifies comme declencheurs D3 (restauration
# partielle). On regarde le sujet du commit (lowercase, premiere ligne).
RESTORE_VERBS: tuple[str, ...] = (
    "restore",
    "revert",
    "rollback",
    "resurrect",
)

# Verbes "rename" / "move" identifies comme declencheurs D4.
RENAME_VERBS: tuple[str, ...] = (
    "relocate",
    "rename",
    "reorganize",
    "move",
    "homogenize",
    "repackage",
)

# Marqueurs d'un commit qui documente SA PROPRE re-execution des outputs
# (sujet du commit, lowercase). Un tel commit invalide la premisse D5 : le
# changement de signature des sorties est le produit attendu du commit, pas
# une anomalie. Famille de FP mesuree le 2026-10-11 (EPIC #9768, tranches 10
# a 10-quater : ex chore(smt,#14169) "reexecute ... after .deploy DLL bump").
REEXEC_MARKERS: tuple[str, ...] = (
    "reexec",    # reexecute, reexecution, reexecuted
    "re-exec",   # re-execute, re-execution
    "réexec",    # réexecution (graphie sans accent interne)
    "réexécut",  # réexécution, réexécuté, réexécuter
    "re-exécut", # re-exécution
)

# Seuil de saut relatif sur la mediane des outputs pour D5.
RELATIVE_JUMP_THRESHOLD: float = 0.20  # 20%

# Tolerance signature numerique entre 2 revisions consecutives (median+std+count).
SIGNATURE_CHANGE_THRESHOLD: float = 0.05  # 5%

# Bornes des nombres extraits : en-dessous c'est trivial (0, indices de boucle),
# au-dessus c'est probablement un timestamp Unix ou un numero de build.
MIN_NUMBER_VALUE: float = 1e-6
MAX_NUMBER_VALUE: float = 1e9

# Pour le detecteur D1 : seuil en-dessous duquel un nombre de prose est
# considere comme non-candidat (identifiants, indices, references comme
# "ICT-1", "#4588", "-1"). On vise les nombres "mesurables" -- typiquement
# entre 1e-3 et 1000.
D1_PROSE_MIN: float = 1e-3
D1_PROSE_MAX: float = 1e3

# Tolerance de proximite prose <-> outputs pour D1. 5% relatif OU exactement
# egal (pour gerer les cas ou la prose arrondit a 1e-2 et l'output a 1e-3).
D1_PROXIMITY_REL: float = 0.05
D1_PROXIMITY_ABS: float = 1e-6

# Ratio minimal d'orphelins pour classer D1+. En-dessous, on considere que
# les "orphelins" sont des references croisees (#4588, ICT-3, etc.) et non
# des mesures -- le bruit depasse le signal.
D1_ORPHAN_RATIO_THRESHOLD: float = 0.30

# Taille minimale de la mediane pour considerer un saut relatif (evite les
# divisions par ~zero sur des sorties tres petites).
MEDIAN_FLOOR_FOR_JUMP: float = 1e-6


# --------------------------------------------------------------------------- #
#  Dataclasses
# --------------------------------------------------------------------------- #


@dataclass
class NotebookRevision:
    """Une revision (= un commit) d'un notebook."""
    sha: str
    subject: str
    is_non_substantial: bool
    numbers_in_outputs: list[float] = field(default_factory=list)
    cells_count: int = 0


@dataclass
class NumericSignature:
    """Signature compacte des outputs numeriques d'un notebook."""
    median: float = 0.0
    std: float = 0.0
    count: int = 0

    @classmethod
    def from_numbers(cls, numbers: Sequence[float]) -> "NumericSignature":
        if not numbers:
            return cls()
        sorted_n = sorted(numbers)
        median = sorted_n[len(sorted_n) // 2]
        if len(sorted_n) > 1:
            mean = sum(sorted_n) / len(sorted_n)
            var = sum((x - mean) ** 2 for x in sorted_n) / len(sorted_n)
            std = var ** 0.5
        else:
            std = 0.0
        return cls(median=float(median), std=float(std), count=len(sorted_n))

    def changed_from(self, prev: "NumericSignature") -> bool:
        """Vrai si la signature a change au-dela de SIGNATURE_CHANGE_THRESHOLD."""
        if prev.count == 0 or self.count == 0:
            return False
        # Mediane
        if prev.median != 0 and abs(self.median - prev.median) / abs(prev.median) > SIGNATURE_CHANGE_THRESHOLD:
            return True
        if prev.median == 0 and self.median != 0:
            return True
        # Ecart-type
        if prev.std > 0 and abs(self.std - prev.std) / abs(prev.std) > SIGNATURE_CHANGE_THRESHOLD:
            return True
        return False


@dataclass
class ForensicFinding:
    """Un finding individuel d'un des 4 detecteurs."""
    # "D1" / "D3" / "D4" / "D5" / "D5-EXEC" (saut attendu sous commit de
    # re-execution documente -- visible dans le rapport, NON pathologique).
    category: str
    sha: str
    subject: str
    detail: str


@dataclass
class NotebookForensic:
    """Verdict complet d'un notebook sur l'ensemble de ses revisions."""
    path: str
    total_revisions: int
    # "SAIN" / "D1+" / "D3+" / "D4+" / "D5+" / "D5-EXEC+" / "MIXED" / "INDETERMINE"
    verdict: str
    findings: list[ForensicFinding] = field(default_factory=list)
    notes: str = ""

    @property
    def is_pathological(self) -> bool:
        """Vrai si le verdict signale une degeneration.

        D1+ (provenance orpheline) est pathologique MEME sur verdict global
        INDETERMINE, car il ne depend pas de l'historique du notebook -- un
        seul commit suffit pour le signaler.

        "D5-EXEC+" seul n'est PAS pathologique : le saut observe est le
        produit attendu d'un commit qui documente sa propre re-execution.
        Un vrai D5 a cote le fait passer MIXED -> pathologique (fail-closed).
        """
        if self.verdict in ("D3+", "D4+", "D5+", "MIXED"):
            return True
        if any(f.category == "D1" for f in self.findings):
            return True
        return False


# --------------------------------------------------------------------------- #
#  Extraction des nombres depuis les outputs Jupyter
# --------------------------------------------------------------------------- #


_NUMBER_RE = re.compile(r"[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?")

# Nombres a virgule decimale francaise ("15,33") : les sorties .NET Interactive
# en culture FR (Infer/DecInfer, ML/) les deposent dans text/html. La virgule
# decimale n'a PAS d'espace apres elle -- le separateur de liste FR en a un.
_FR_NUMBER_RE = re.compile(
    r"[-+]?\d+,\d+(?=[^\d]|$)|[-+]?\d*\.?\d+(?:[eE][-+]?\d+)?"
)
_HTML_TAG_RE = re.compile(r"<[^>]+>")


def _extract_numbers_from_text(text: str) -> list[float]:
    """Extrait tous les nombres d'une chaine. Filtre les valeurs triviales."""
    nums: list[float] = []
    for m in _NUMBER_RE.finditer(text):
        try:
            v = float(m.group(0))
        except ValueError:
            continue
        if abs(v) < MIN_NUMBER_VALUE or abs(v) > MAX_NUMBER_VALUE:
            continue
        nums.append(v)
    return nums


def _extract_numbers_from_html(html: str) -> list[float]:
    """Extrait les nombres d'un fragment HTML, virgule decimale FR incluse.

    Les sorties text/html des notebooks .NET (culture FR) deposent les valeurs
    mesurees sous forme "Gaussian(15,33, 1,32)" : la virgule COLLEE entre deux
    groupes de chiffres est decimale, celle suivie d'un espace est un separateur
    de liste. L'alternative FR est essayee en premier pour ne pas couper
    "15,33" en deux entiers.
    """
    text = _HTML_TAG_RE.sub(" ", html)
    nums: list[float] = []
    for m in _FR_NUMBER_RE.finditer(text):
        raw = m.group(0)
        try:
            v = float(raw.replace(",", ".") if "," in raw else raw)
        except ValueError:
            continue
        if abs(v) < MIN_NUMBER_VALUE or abs(v) > MAX_NUMBER_VALUE:
            continue
        nums.append(v)
    return nums


def extract_output_numbers(notebook_json: str) -> tuple[int, list[float]]:
    """Parse un notebook Jupyter, retourne (n_cells_code, liste_nombres_outputs).

    Couvre les formats de sortie varies :
    - outputs[*].text : str OU liste de str (les sorties Jupyter "stream"
      stockent leur texte en LISTE de str, quasi systematiquement)
    - outputs[*].data."text/plain" : str OU liste de str
    Les erreurs (output_type == "error") sont ignorees (l'erreur ne produit
    pas de nombre significatif).
    """
    try:
        nb = json.loads(notebook_json)
    except json.JSONDecodeError:
        return 0, []
    cells = nb.get("cells", [])
    code_cells = [c for c in cells if c.get("cell_type") == "code"]
    nums: list[float] = []

    def _extract_from(chunk: object) -> None:
        """Ajoute les nombres d'un morceau de texte (str) ou de chunk (str)."""
        for item in ([chunk] if isinstance(chunk, str) else chunk):
            if isinstance(item, str):
                nums.extend(_extract_numbers_from_text(item))

    for c in code_cells:
        outputs = c.get("outputs") or []
        for out in outputs:
            if not isinstance(out, dict):
                continue
            if out.get("output_type") == "error":
                continue
            if "text" in out:
                # nbformat stocke le texte des sorties "stream" en LISTE de str.
                # L'ancien code ne lisait que le cas str -> 0 nombre pour tout
                # notebook dont les valeurs vivent dans stdout -> faux D1+.
                _extract_from(out["text"])
            elif "data" in out and isinstance(out["data"], dict):
                t = out["data"].get("text/plain")
                if isinstance(t, (str, list)):
                    _extract_from(t)
                # data['text/html'] : canal des sorties riches .NET Interactive
                # (tables rendues, valeurs formatees culture FR). Moitie
                # text/html du finding instrument 2026-08-19 (#9790).
                h = out["data"].get("text/html")
                if isinstance(h, (str, list)):
                    for item in ([h] if isinstance(h, str) else h):
                        if isinstance(item, str):
                            nums.extend(_extract_numbers_from_html(item))
    return len(code_cells), nums


def extract_prose_numbers(notebook_json: str) -> list[tuple[int, float]]:
    """Extrait les nombres publies dans les cellules markdown d'un notebook.

    Retourne [(cell_index, valeur), ...]. Sert au detecteur D1 (provenance
    orpheline) : comparer la prose aux outputs de la version actuelle.

    Note : on ne tente PAS de comprendre le contexte semantique du nombre
    (label "Phi = 0.69" vs "alpha = 0.69"). Cette detection est DELIBEREMENT
    conservatrice -- on extrait les nombres "mesurables" de toutes les cellules
    md (dans la plage [D1_PROSE_MIN, D1_PROSE_MAX]), et on verifie la presence
    dans les outputs avec tolerance D1_PROXIMITY_REL.
    """
    try:
        nb = json.loads(notebook_json)
    except json.JSONDecodeError:
        return []
    cells = nb.get("cells", [])
    out: list[tuple[int, float]] = []
    for i, c in enumerate(cells):
        if c.get("cell_type") != "markdown":
            continue
        src = c.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        for m in _NUMBER_RE.finditer(src):
            try:
                v = float(m.group(0))
            except ValueError:
                continue
            if abs(v) < D1_PROSE_MIN or abs(v) > D1_PROSE_MAX:
                continue
            # D1 vise les valeurs mesurables positives. Les nombres negatifs
            # (-1, -2) sont generalement des sentinelles / indices / erreurs
            # codes, pas des mesures publiees.
            if v <= 0:
                continue
            out.append((i, v))
    return out


# --------------------------------------------------------------------------- #
#  Classification d'un commit
# --------------------------------------------------------------------------- #


def _is_non_substantial(subject: str) -> bool:
    s = subject.lower().strip()
    return any(s.startswith(p) for p in NON_SUBSTANTIAL_PREFIXES)


def _has_restore_verb(subject: str) -> bool:
    s = subject.lower().strip()
    return any(v in s for v in RESTORE_VERBS)


def _has_rename_verb(subject: str) -> bool:
    s = subject.lower().strip()
    return any(v in s for v in RENAME_VERBS)


def _documents_reexecution(subject: str) -> bool:
    """Vrai si le sujet du commit documente SA PROPRE re-execution des outputs.

    Ex : "chore(smt,#14169): reexecute ... after .deploy DLL bump". Un tel
    commit void la premisse D5 ("un commit non-substantiel ne devrait pas
    changer la signature des sorties") : le saut observe est le produit
    attendu du commit. Le finding devient D5-EXEC (visible, non pathologique)
    -- jamais supprime silencieusement.
    """
    s = subject.lower().strip()
    return any(m in s for m in REEXEC_MARKERS)


# --------------------------------------------------------------------------- #
#  Detecteurs (D1, D3, D4, D5)
# --------------------------------------------------------------------------- #


def detect_d1_in_notebook_json(notebook_json: str) -> list[ForensicFinding]:
    """D1 : provenance orpheline, sur le contenu JSON HEAD deja lu.

    Un nombre publie dans la prose (cellule markdown) n'est PAS present dans
    les outputs HEAD. Strategie : extraire (a) tous les nombres des cellules
    markdown HEAD, (b) tous les nombres des outputs code HEAD, puis verifier
    que chaque nombre prose a un candidat proche dans outputs (tolerance 1%
    relatif ou absolu 1e-6).
    """
    findings: list[ForensicFinding] = []
    prose_numbers = extract_prose_numbers(notebook_json)
    if not prose_numbers:
        return findings

    _, output_numbers = extract_output_numbers(notebook_json)
    if not output_numbers:
        # Pas d'output du tout : tous les nombres prose sont orphelins.
        findings.append(
            ForensicFinding(
                category="D1",
                sha="HEAD",
                subject="<current>",
                detail=(
                    f"{len(prose_numbers)} nombre(s) dans la prose, "
                    f"0 nombre dans les outputs (notebook non execute ?)"
                ),
            )
        )
        return findings

    # Ensemble des outputs pour recherche rapide (tolerance D1_PROXIMITY_REL).
    orphans: list[tuple[int, float]] = []
    for cell_idx, v in prose_numbers:
        candidate_found = False
        for ov in output_numbers:
            if abs(ov) < D1_PROXIMITY_ABS:
                # Output quasi-nul : n'est PAS un candidat raisonnable pour
                # un nombre "mesurable" de la prose. On ignore cette branche.
                continue
            if abs(v) < D1_PROXIMITY_ABS:
                # Nombre de prose quasi-nul : candidat uniquement si un output
                # est egalement quasi-nul.
                candidate_found = True
                break
            if abs(v - ov) / abs(ov) <= D1_PROXIMITY_REL:
                candidate_found = True
                break
        if not candidate_found:
            orphans.append((cell_idx, v))

    if not orphans:
        return findings

    # Garde-fou : on ne signale D1 QUE si la proportion d'orphelins est
    # substantielle. Sinon les "orphelins" sont probablement des references
    # croisees (#4588, ICT-3, ...) et non des mesures -- bruit > signal.
    orphan_ratio = len(orphans) / len(prose_numbers) if prose_numbers else 0
    if orphan_ratio < D1_ORPHAN_RATIO_THRESHOLD:
        return findings

    # Limite le bruit : on signale les 5 premiers orphelins.
    sample = orphans[:5]
    findings.append(
        ForensicFinding(
            category="D1",
            sha="HEAD",
            subject="<current>",
            detail=(
                f"{len(orphans)}/{len(prose_numbers)} ({orphan_ratio:.0%}) nombre(s) "
                f"mesurables de la prose sans candidat proche dans les outputs. "
                f"Exemples : "
                + ", ".join(f"cell[{c}]={v:.4g}" for c, v in sample)
            ),
        )
    )
    return findings


def detect_d3(revisions: list[NotebookRevision]) -> list[ForensicFinding]:
    """D3 : restauration partielle.

    Un commit dont le sujet contient un verbe "restore/revert" ET dont la
    signature numerique differe de la revision precedente (donc ne retablit
    pas exactement l'etat anterieur).
    """
    findings: list[ForensicFinding] = []
    for i in range(1, len(revisions)):
        r = revisions[i]
        if not _has_restore_verb(r.subject):
            continue
        prev = revisions[i - 1]
        prev_sig = NumericSignature.from_numbers(prev.numbers_in_outputs)
        cur_sig = NumericSignature.from_numbers(r.numbers_in_outputs)
        if cur_sig.changed_from(prev_sig):
            findings.append(
                ForensicFinding(
                    category="D3",
                    sha=r.sha,
                    subject=r.subject,
                    detail=(
                        f"Restore numerique : mediane {prev_sig.median:.4g} -> "
                        f"{cur_sig.median:.4g} (n {prev_sig.count} -> {cur_sig.count})"
                    ),
                )
            )
    return findings


def detect_d4(revisions: list[NotebookRevision]) -> list[ForensicFinding]:
    """D4 : rename/move transportant une valeur.

    Un commit dont le sujet contient un verbe "relocate/rename/reorganize" ET
    dont la signature numerique a change (donc le contenu numerique a ete
    transporte ou modifie en parallele du rename).
    """
    findings: list[ForensicFinding] = []
    for i in range(1, len(revisions)):
        r = revisions[i]
        if not _has_rename_verb(r.subject):
            continue
        prev = revisions[i - 1]
        prev_sig = NumericSignature.from_numbers(prev.numbers_in_outputs)
        cur_sig = NumericSignature.from_numbers(r.numbers_in_outputs)
        if cur_sig.changed_from(prev_sig):
            findings.append(
                ForensicFinding(
                    category="D4",
                    sha=r.sha,
                    subject=r.subject,
                    detail=(
                        f"Relocate numerique : mediane {prev_sig.median:.4g} -> "
                        f"{cur_sig.median:.4g}"
                    ),
                )
            )
    return findings


def detect_d5(revisions: list[NotebookRevision]) -> list[ForensicFinding]:
    """D5 : saut numerique sous commit non-substantiel.

    Un commit classifie non-substantiel (docs/chore/style/...) sous lequel la
    mediane des outputs a bouge de plus de RELATIVE_JUMP_THRESHOLD (20%).
    """
    findings: list[ForensicFinding] = []
    for i in range(1, len(revisions)):
        cur = revisions[i]
        if not cur.is_non_substantial:
            continue
        prev = revisions[i - 1]
        prev_nums = prev.numbers_in_outputs
        cur_nums = cur.numbers_in_outputs
        if not prev_nums or not cur_nums:
            continue
        prev_median = sorted(prev_nums)[len(prev_nums) // 2]
        cur_median = sorted(cur_nums)[len(cur_nums) // 2]
        if abs(prev_median) < MEDIAN_FLOOR_FOR_JUMP:
            continue
        rel = abs(cur_median - prev_median) / abs(prev_median)
        if rel >= RELATIVE_JUMP_THRESHOLD:
            # Un commit qui documente SA PROPRE re-execution rend le saut
            # attendu : la premisse "non-substantiel ne touche pas aux
            # outputs" est voide par le commit lui-meme. Le finding reste
            # visible (categorie D5-EXEC) mais n'est pas pathologique --
            # un vrai D5 sur une autre revision fait passer le verdict MIXED.
            is_reexec = _documents_reexecution(cur.subject)
            category = "D5-EXEC" if is_reexec else "D5"
            suffix = (
                " -- re-execution documentee dans le commit, saut attendu"
                if is_reexec
                else ""
            )
            findings.append(
                ForensicFinding(
                    category=category,
                    sha=cur.sha,
                    subject=cur.subject,
                    detail=(
                        f"Saut mediane {prev_median:.4g} -> {cur_median:.4g} "
                        f"(relatif {rel:.1%}) sous commit non-substantiel"
                        f"{suffix}"
                    ),
                )
            )
    return findings


# --------------------------------------------------------------------------- #
#  Contraction des revisions et verdict
# --------------------------------------------------------------------------- #


def parse_git_log(output: str) -> list[tuple[str, str]]:
    """Decoupe la sortie de git log --format=%H%x1f%s en paires (sha, subject)."""
    revs: list[tuple[str, str]] = []
    for line in output.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split("\x1f", 1)
        if len(parts) != 2:
            continue
        revs.append((parts[0], parts[1]))
    return revs


def build_revisions(
    entries: Iterable[tuple[str, str, str | None]],
) -> list[NotebookRevision]:
    """Construit les NotebookRevision depuis des contenus deja lus.

    Chaque entree porte (sha, subject, contenu JSON du notebook ou None si la
    lecture a echoue). Le noyau ne fait que compter les cellules de code et
    extraire les nombres des outputs ; l'organe, lui, mesure git.
    """
    revs: list[NotebookRevision] = []
    for sha, subject, nb_json in entries:
        if nb_json is None:
            cells_count, nums = 0, []
        else:
            cells_count, nums = extract_output_numbers(nb_json)
        revs.append(
            NotebookRevision(
                sha=sha,
                subject=subject,
                is_non_substantial=_is_non_substantial(subject),
                numbers_in_outputs=nums,
                cells_count=cells_count,
            )
        )
    return revs


def forensic_verdict(
    path: str, total_revisions: int, findings: list[ForensicFinding]
) -> NotebookForensic:
    """Contraction pure du verdict d'un notebook a partir de ses findings."""
    if total_revisions == 0:
        verdict = "INDETERMINE"
        notes = "Aucune revision accessible"
    elif total_revisions < 2:
        verdict = "INDETERMINE"
        notes = "Une seule revision -- comparaison impossible"
    elif not findings:
        verdict = "SAIN"
        notes = (
            f"{total_revisions} revision(s), aucune degenerescence detectee "
            f"(D1, D3, D4, D5)"
        )
    else:
        # Determine verdict : MIXED si plusieurs categories, sinon la categorie unifie.
        cats = sorted({f.category for f in findings})
        if len(cats) > 1:
            verdict = "MIXED"
        else:
            verdict = f"{cats[0]}+"
        notes = f"{len(findings)} finding(s) sur categorie(s) {', '.join(cats)}"

    return NotebookForensic(
        path=path,
        total_revisions=total_revisions,
        verdict=verdict,
        findings=findings,
        notes=notes,
    )


# --------------------------------------------------------------------------- #
#  Sortie texte
# --------------------------------------------------------------------------- #


def render_text(results: list[NotebookForensic]) -> str:
    """Format texte : table + detail par notebook."""
    lines: list[str] = []
    lines.append("| Notebook | Revisions | Verdict | Findings | Note |")
    lines.append("|---|---|---|---|---|")
    for r in results:
        nb_name = Path(r.path).name
        n_findings = len(r.findings)
        first_cat = r.findings[0].category if r.findings else "-"
        lines.append(
            f"| `{nb_name}` | {r.total_revisions} | **{r.verdict}** | "
            f"{n_findings} ({first_cat}) | {r.notes[:60]} |"
        )
    lines.append("")
    lines.append("## Detail")
    for r in results:
        if not r.findings:
            continue
        lines.append(f"### `{Path(r.path).name}` -- verdict **{r.verdict}**")
        for f in r.findings[:5]:
            lines.append(
                f"- **{f.category}** `{f.sha[:8]}` {f.subject[:70]}\n"
                f"  {f.detail}"
            )
        lines.append("")
    return "\n".join(lines)
