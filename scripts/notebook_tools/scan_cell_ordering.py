#!/usr/bin/env python3
"""Scan notebooks for cell-ordering and enchainement (flow) problems.

Productionises the throwaway audit script of Epic #2639 (#3240). The class
friction it targets: "certaines choses n'etaient pas a leur place" -- canonical
order slippage and forgotten/misplaced cells that slip through upstream review.

It reads the BEGINNING and the END of every cell and looks for:

  HIGH   SECTION_ORDER      numbered markdown headers going backwards
                            (e.g. "## 3." then "## 2." under the same parent)
  HIGH   EXERCISE_ORDER     "Exercice N" / "Exemple N" labels out of order
  MED    DANGLING_INTRO     a markdown cell ends by announcing imminent code
                            ("executons", "ci-dessous", "le code suivant"...)
                            but the next cell is NOT code -> forgotten/misplaced
  MED    INTERP_BEFORE_CODE an interpretation markdown ("on observe", "le
                            resultat montre", OR a canonical density header
                            "### Lecture du résultat" / "### Interprétation :")
                            sits directly BEFORE the code it comments instead
                            of after its output
  LOW    SECTION_GAP        a numbered header skips a value (possible omission)
  LOW    CONSECUTIVE_CODE   > 3 code cells in a row with no markdown between

The semantic "interp anchored to the WRONG code cell" misplacement (Epic #10678,
the PyMC-15 bug) is NOT auto-detected here: a precise, low-FP structural signal
does not exist (measured ~99% FP, see scan_interp_output_anchor). The durable
fix is the rule .claude/rules/cell-interpretation-ordering.md + human review of
enrichment PRs. The opt-in --check-interp-anchor flag runs the noisy triage
helper for auditors who want candidate leads to eyeball (NOT a verdict).

The opt-in --check-class-distance flag (#29923) triages a markdown cell that
names, in backticks, a class defined in a code cell of the same notebook when
neither neighbouring code cell defines it and the definition comes LATER: the
description has drifted ahead of its class (the QC-Py-10 pattern). Advisory
only, never part of the default pipeline, never affects the exit code.

The #2639 scanner flagged EVERY "## N." header (~100% false positives). The
fix here: legitimate numbering is never flagged -- only a genuine DECREASE at a
given numbering depth under the same parent prefix is reported as HIGH. A normal
increment (1 -> 2), a sub-section start (3 -> 3.1) and a sub-section close
(3.2 -> 4) are all silent.

Every finding cites the offending text so it is spot-checkable.

Usage:
    python scan_cell_ordering.py <notebook.ipynb>
    python scan_cell_ordering.py --family SymbolicAI/SymbolicLearning
    python scan_cell_ordering.py --all
    python scan_cell_ordering.py --all --json
    python scan_cell_ordering.py --all --severity HIGH   # filter

Exit codes:
    0 - no findings at or above --fail-on (default HIGH)
    1 - findings at or above --fail-on
    2 - usage / IO error
"""

import argparse
import json
import re
import sys
import unicodedata
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
NOTEBOOKS_DIR = REPO_ROOT / "MyIA.AI.Notebooks"

EXCLUDE_DIRS = {
    ".ipynb_checkpoints", ".git", "__pycache__", "obj", "bin",
    "_output", "research", "archive", "partner-course", "examples",
    ".venv", "node_modules",
}

SEVERITY_ORDER = {"LOW": 0, "MED": 1, "HIGH": 2}

# A numbered markdown header: leading #'s, then a dotted number, then a label.
# Accepts "## 3. Titre", "### 3.2 Titre", "## 3 - Titre".
_HEADER_RE = re.compile(r"^(#{1,6})\s+(\d+(?:\.\d+)*)\b[.\)\-:]?\s*(.*)$")

# "Exercice 2" / "Exemple 3" used as a LABEL: anchored to the start of a
# header (#...) or a bold (**...) line, so a prose mention of "exercice 3"
# buried mid-sentence (e.g. inside an "**Indice** : ..." line) is NOT taken
# for a section label.
_EXO_RE = re.compile(
    r"^(?:#{1,6}\s+|\*\*\s*)(exerc\w*|exemple|example)\s*(?:n[o°]?\s*)?(\d+)\b", re.I)

# Announce-imminent-code detection, precision-first (two tiers):
#  - a code-NOUN phrase ("le code suivant", "la cellule ci-dessous", "voici le
#    code"...) always counts as an announcement;
#  - a bare imperative verb ("executons", "implementons"...) counts ONLY when
#    the line ends with a colon -- real code intros read "Executons le code
#    suivant :", whereas prose like "nous implementons les concepts a la main"
#    (period, no colon, no code noun) must not trigger.
_CODE_NOUN_RE = re.compile(
    r"(le code (?:qui suit|suivant|ci[- ]?dessous|ci[- ]?apr[eè]s)"
    r"|la cellule (?:suivante|ci[- ]?dessous|qui suit)"
    r"|dans la cellule (?:suivante|ci[- ]?dessous)"
    r"|la fonction ci[- ]?dessous"
    r"|le script (?:suivant|ci[- ]?dessous)"
    r"|voici (?:le code|la fonction|l'impl[eé]mentation))",
    re.I,
)
_IMPERATIVE_RE = re.compile(
    r"\b(ex[eé]cutons|lan[cç]ons|codons|impl[eé]mentons|d[eé]finissons|"
    r"cr[eé]ons|testons|essayons)\b",
    re.I,
)


def _announces_code(line: str) -> bool:
    line = line.strip()
    if _CODE_NOUN_RE.search(line):
        return True
    return bool(_IMPERATIVE_RE.search(line)) and line.endswith(":")

# A markdown cell that BEGINS interpreting an output.
_INTERP_RE = re.compile(
    r"^(on (observe|constate|voit|remarque|note)|le r[eé]sultat|"
    r"ces r[eé]sultats|la sortie|l'output|comme (le montre|on (le )?voit)|"
    r"on peut (voir|constater|observer)|cette sortie|ces sorties)",
    re.I,
)

# Canonical post-output interpretation headers introduced by the density
# enrichment Epic #10488 ("### Lecture du résultat : …", "### Interprétation : …").
# These exist ONLY as cells meant to comment the immediately-preceding code
# output, so a header match is a high-precision anchor. Distinct from
# _INTERP_RE (prose openers); both are recognised.
_INTERP_HEADER_RE = re.compile(
    r"^#{1,6}\s*(Lecture du r[ée]sultat|Interpr[ée]tation)\b",
    re.I,
)

# Salient DECIMAL values cited in an interp cell -- measured scores (3.192,
# 4.988, 0.892) printed verbatim by exactly the code cell that computes them.
# Two decimal places minimum: "3.192" is salient, "5.0" (a rating) is not.
_DECIMAL_SALIENT_RE = re.compile(r"\b\d+[.,]\d{2,}\b")

# Version triples (0.8.28, 1.16.0, 3.0.0) must NOT count as measured scores --
# they are library/pragma versions cited in prose, unrelated to code output.
# We null them out of the body BEFORE extracting salient decimals, so "8.28"
# inside "0.8.28" disappears (the \d+[.,]\d{2,} match it would otherwise feed).
_VERSION_TRIPLE_RE = re.compile(r"\b\d+\.\d+\.\d+\b")

# Minimum adjacent code-output length to attempt anchor verification. A tiny
# output (a connection banner, a one-line ack) does not carry measured scores,
# so requiring the cited score there would only false-positive.
_MIN_OUTPUT_LEN = 120


def _interp_header_source(source) -> str | None:
    """Return the canonical #10488 interp header line if the cell opens with one.

    Recognises both '### Lecture du résultat : …' and '### Interprétation : …'.
    Returns None for prose-style interp (handled by _INTERP_RE elsewhere).
    """
    text = source if isinstance(source, str) else "".join(source)
    for ln in _lines(text):
        s = ln.strip()
        if s.startswith("#"):
            return s if _INTERP_HEADER_RE.match(s) else None
        if s:  # first non-empty non-header line -> not a header interp
            return None
    return None


def _cell_output_text(cell: dict) -> str:
    """Concatenated text output (stdout + text/plain data) of a code cell."""
    parts = []
    for o in cell.get("outputs", []) or []:
        if "text" in o:
            parts.append(o["text"] if isinstance(o["text"], str) else "".join(o["text"]))
        elif "data" in o and "text/plain" in o["data"]:
            d = o["data"]["text/plain"]
            parts.append(d if isinstance(d, str) else "".join(d))
    return "\n".join(parts)


def scan_interp_output_anchor(cells: list[dict]) -> list[dict]:
    """Flag canonical interp headers whose cited DECIMAL score is absent from the
    adjacent code output -- the #10488 enrichment misplacement bug (Epic #10678).

    A 'Lecture du résultat : …' cell is meant to comment the output of the code
    cell immediately above it. When an enrichment PR anchors it to the wrong code
    cell (by id, without checking semantics), the unique measured score it cites
    (e.g. 4.988) appears nowhere in the adjacent output -- that absence is a
    high-precision MISPLACED signal.

    Precision-first: only DECIMAL scores count as anchors (unique measured values
    printed verbatim). Count-based interps ('163 divergences') and conceptual
    interps are NOT flagged here -- they legitimately reference prior-section
    results, so requiring their value in the adjacent output would false-positive.
    Recall is intentionally partial; the decimal signal catches the most egregious
    cases (a unique score floating dozens of cells from its source).

    Skipped (cannot conclude): interp with no decimal token, or whose adjacent
    code cell produced no text output (plot-only / empty).
    """
    findings = []
    n = len(cells)
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        header = _interp_header_source(cell.get("source", []))
        if not header:
            continue
        body = "".join(cell.get("source", []))
        # Drop version triples before extracting salient decimals: "0.8.28" must
        # not yield "8.28" as a measured-score candidate.
        body_nover = _VERSION_TRIPLE_RE.sub(" ", body)
        cited = set(_DECIMAL_SALIENT_RE.findall(body_nover))
        # Strip the header's own numbering noise; keep only >=2dp decimals.
        cited = {c.replace(",", ".") for c in cited}
        if not cited:
            continue  # conceptual / count-based interp -- not anchorable here
        # Adjacent code cell = nearest code cell above.
        adj_code = None
        for j in range(i - 1, -1, -1):
            if cells[j].get("cell_type") == "code":
                adj_code = cells[j]
                break
        if adj_code is None:
            continue  # interp at top, no code above -- out of scope
        out_text = _cell_output_text(adj_code)
        if len(out_text.strip()) < _MIN_OUTPUT_LEN:
            continue  # adjacent output too small to carry a measured score -- skip
        # Normalise the adjacent output's decimals the same way for comparison.
        out_decimals = {m.replace(",", ".") for m in _DECIMAL_SALIENT_RE.findall(out_text)}
        if cited & out_decimals:
            continue  # at least one cited score is in the adjacent output -> anchored, OK
        findings.append({
            "cell_index": i, "category": "INTERP_OUTPUT_MISMATCH", "severity": "HIGH",
            "evidence": header[:120],
            "message": (
                f"interp cites measured score(s) {sorted(cited)[:3]} not found in the "
                f"adjacent code output -- the interpretation cell is likely anchored to "
                f"the wrong code cell (density-enrichment misplacement, Epic #10678)"
            ),
        })
    return findings


# ---- INTERP_SEMANTIC_ORPHAN (triage opt-in, Epic #10678 Phase 1b) ----
# Ported from _scan_interp_orphans.py (c.240, PR #10714): a position-blind
# semantic heuristic for the c.237 "blind spot" (closing interps that
# semantically belong to an EARLIER code cell, not the adjacent one).
#
# ADVISORY ONLY -- measured 100% false-positive rate on origin/main
# (2026-08-15, 0/25 true positives on a random 25-sample of the 117
# candidates): a legitimately-placed interp almost always shares <2
# significant tokens with the code above it (plot-only cells, concept-only
# prose, identifier renames between code and prose). The one real orphan the
# original audit found (02-SK-Advanced cell[34]) is NOT caught by this
# keyword-overlap heuristic either -- it is a structural tool, not a recall
# fix. Triages candidates to eyeball; NEVER a verdict; never in the default
# pipeline; never affects --fail-on / exit code (same contract as
# INTERP_OUTPUT_MISMATCH above).

_INTERP_TOKEN_RE = re.compile(r"\b[A-Za-z_]\w{3,}\b")

# Stopwords (EN from the original heuristic + FR prose frequentatives). Kept
# small on purpose: stripping too much would remove the code-identifier signal
# the heuristic keys on. Stored accent-free: tokens are accent-folded before
# comparison, so "modèle" hits "modele" (see _interp_fold).
_INTERP_STOPWORDS = frozenset({
    'this', 'that', 'with', 'from', 'have', 'they', 'them', 'will', 'been',
    'each', 'which', 'their', 'there', 'these', 'those', 'were', 'what',
    'pour', 'avec', 'dans', 'sur', 'plus', 'est', 'sont', 'ces', 'cette',
    'leur', 'entre', 'apres', 'avant', 'aussi', 'comme', 'mais', 'donc',
    'quand', 'etre', 'avoir', 'faire', 'fait', 'peut', 'bien', 'tre',
    'ainsi', 'resume', 'conclusion', 'resultat', 'sortie', 'figure',
    'cellule', 'section', 'exemple', 'valeur', 'donnees', 'modele', 'code',
    'affiche', 'montre', 'observe', 'voit', 'voir', 'suivant', 'precedent',
    'notebook', 'tableau', 'partie', 'page', 'ligne', 'etape', 'ensemble',
    'deux', 'tout', 'tous', 'toute', 'toutes', 'chaque', 'autre', 'autres',
    'alors', 'sous', 'tres', 'peu', 'ici', 'sont',
})


def _interp_fold(w: str) -> str:
    """Accent-fold a token to lower-case without diacritics ('modèle' -> 'modele')."""
    return "".join(c for c in unicodedata.normalize("NFD", w.lower())
                   if not unicodedata.combining(c))


def interp_matches_code(interp_src: str, code_src: str) -> bool:
    """Check if an interpretation cell semantically matches the code above it
    by keyword overlap.

    Returns True if the interp shares >=2 significant tokens with the code
    (significant = >=4 chars, accent-folded, not a stopword). False means the
    interp talks about something else -- candidate semantic orphan. A vacuous
    interp (no significant tokens) is accepted (no signal to judge on).
    """
    interp_words = {_interp_fold(w) for w in _INTERP_TOKEN_RE.findall(interp_src)}
    interp_words -= _INTERP_STOPWORDS
    if not interp_words:
        return True  # vacuous interp, accept
    code_words = {_interp_fold(w) for w in _INTERP_TOKEN_RE.findall(code_src)}
    code_words -= _INTERP_STOPWORDS
    return len(interp_words & code_words) >= 2


def scan_interp_semantic_orphan(cells: list[dict]) -> list[dict]:
    """Position-blind orphan triage for interpretation cells (Epic #10678).

    For every interp cell (prose opener or canonical #10488 header), compare
    its significant tokens with those of the code cell immediately above. If
    they share <2 tokens, the interp likely comments an EARLIER code cell --
    the c.237 blind spot that gap-based audits missed.

    ADVISORY ONLY (high FP -- see module docstring of this section): triages
    candidates for a human to eyeball, never a verdict.
    """
    findings = []
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        header = _interp_header_source(cell.get("source", []))
        body = "".join(cell.get("source", []))
        if not header and not _INTERP_RE.search(body):
            continue  # not an interpretation cell
        if header:
            # The canonical header ('### Interprétation : …') carries no
            # semantic signal -- strip its own token ('interpretation') so it
            # cannot inflate the interp's significant-word set. Only the
            # header PREFIX is removed: prose on the same line survives.
            body = _INTERP_HEADER_RE.sub("", body, count=1)
        adj_code = None
        for j in range(i - 1, -1, -1):
            if cells[j].get("cell_type") == "code":
                adj_code = cells[j]
                break
        if adj_code is None:
            continue  # interp at top, no code above -- out of scope
        code_src = "".join(adj_code.get("source", []))
        if interp_matches_code(body, code_src):
            continue
        findings.append({
            "cell_index": i, "category": "INTERP_SEMANTIC_ORPHAN", "severity": "LOW",
            "evidence": (header or body.strip())[:120],
            "message": (
                f"interp shares <2 significant tokens with the code cell immediately "
                f"above -- likely comments an EARLIER code cell (semantic orphan, "
                f"Epic #10678; eyeball before acting)"
            ),
        })
    return findings


# ---- CLASS_DESC_DISTANT (triage opt-in, #29923) ----
# A markdown cell names a class (`ClassName` in backticks) that a code cell of
# the same notebook defines (`class ClassName(` or `class ClassName:`), yet
# neither the nearest code cell before it nor the nearest after it defines
# that class, and the definition comes LATER. The prose describes code the
# reader has not reached yet: the QC-Py-10 pattern of #29922, invisible to
# the other checks because each cell is locally plausible.
#
# Precision guards, measured on main 1f2bf2fbe68 (#29923):
#   - forward only: a backward mention ("la classe `X` vue plus haut") is a
#     legitimate recall -- the symmetric variant flags 393 cells in 175
#     notebooks, the forward-only one 58 in 42;
#   - a mention that also names a class defined EARLIER is a recall, skipped;
#   - a markdown cell before the first code cell is an introduction that
#     announces the notebook's classes, skipped -- 58 -> 40 cells in 27
#     notebooks, without losing any of the nine QC-Py-10 candidates.
# Still ADVISORY: an exercise statement naming the class its stub defines a
# few cells later, or a section overview, remain legitimate. Severity grows
# with the distance (in cells) between the description and the definition.

_CLASS_DEF_RE = re.compile(r"^\s*class\s+([A-Za-z_]\w*)\s*[(:]", re.M)
_BACKTICK_NAME_RE = re.compile(r"`([A-Za-z_]\w*)`")
CLASS_DESC_MED_DISTANCE = 10


def scan_class_description_distance(cells: list[dict]) -> list[dict]:
    """Triage markdown cells that describe a class defined further down.

    ADVISORY ONLY (see the section comment): candidates to eyeball, never a
    verdict. Severity: MED when the definition is at least
    CLASS_DESC_MED_DISTANCE cells away, LOW otherwise.
    """
    defs: dict[str, int] = {}
    code_idx: list[int] = []
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "code":
            continue
        code_idx.append(i)
        src = cell.get("source", [])
        for m in _CLASS_DEF_RE.finditer(src if isinstance(src, str) else "".join(src)):
            defs.setdefault(m.group(1), i)
    if not defs:
        return []
    findings = []
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        body = "\n".join(_lines(cell.get("source", [])))  # fenced blocks dropped
        names = set(_BACKTICK_NAME_RE.findall(body)) & set(defs)
        if not names:
            continue
        prev_code = max((j for j in code_idx if j < i), default=None)
        if prev_code is None:
            continue  # introduction before any code -- out of scope
        next_code = min((j for j in code_idx if j > i), default=None)
        if any(defs[n] in (prev_code, next_code) for n in names):
            continue  # the description sits next to its class
        if any(defs[n] < i for n in names):
            continue  # recalls a class already defined -- legitimate
        name = min(names, key=lambda n: defs[n])
        distance = defs[name] - i
        findings.append({
            "cell_index": i, "category": "CLASS_DESC_DISTANT",
            "severity": "MED" if distance >= CLASS_DESC_MED_DISTANCE else "LOW",
            "evidence": " ".join(body.split())[:120],
            "message": (
                f"describes `{name}`, defined {distance} cell(s) further down "
                f"(cell #{defs[name]}); neither neighbouring code cell defines it "
                f"(#29923; eyeball before acting)"
            ),
        })
    return findings


def find_notebooks(family: str | None = None) -> list[Path]:
    """Discover pedagogical notebooks (same convention as audit_c1_c3.py)."""
    root = NOTEBOOKS_DIR / family if family else NOTEBOOKS_DIR
    if not root.exists():
        return []
    out = []
    for p in root.rglob("*.ipynb"):
        # #8858-class guard: ``root.rglob`` yields ABSOLUTE paths, so
        # filtering on ``p.parts`` (absolute components) would match the
        # repo's own parent if it sits under an EXCLUDE_DIRS-name dir (e.g.
        # a checkout cloned at ``archive/repo/``). That matches EVERY path
        # and silences the whole scan — worse than a false positive for a
        # cell-ordering CI guard. Filter on the path RELATIVE to ``root``
        # (the in-repo SKIP_DIRS semantics), with a fallback to ``p.parts``
        # when ``p`` is not under ``root``.
        try:
            rel_parts = p.relative_to(root).parts
        except ValueError:
            rel_parts = p.parts
        if any(part in EXCLUDE_DIRS for part in rel_parts):
            continue
        out.append(p)
    return sorted(out)


_FENCE_RE = re.compile(r"^\s*(```+|~~~+)")


def _lines(source) -> list[str]:
    """All lines, EXCLUDING those inside fenced code blocks (``` or ~~~).

    A markdown cell can embed a shell/code snippet whose comment lines start
    with '#'; those are NOT section headers, so everything between matching
    fences is dropped before any header / exercise / enchainement analysis.
    """
    text = source if isinstance(source, str) else "".join(source)
    out, in_fence = [], False
    for ln in text.splitlines():
        if _FENCE_RE.match(ln):
            in_fence = not in_fence
            continue
        if not in_fence:
            out.append(ln.rstrip("\n"))
    return out


def _nonempty(lines: list[str]) -> list[str]:
    return [ln for ln in lines if ln.strip()]


def head_tail(source, n: int = 2) -> tuple[list[str], list[str]]:
    """Return (first n non-empty lines, last n non-empty lines) of a cell."""
    ne = _nonempty(_lines(source))
    if not ne:
        return [], []
    return ne[:n], ne[-n:]


def _num_tuple(s: str) -> tuple[int, ...]:
    return tuple(int(x) for x in s.split("."))


def scan_section_order(cells: list[dict]) -> list[dict]:
    """Flag numbered headers that regress, under the same parent prefix.

    last_child[parent_tuple] = highest child number seen for that parent.
    A header (parent, child) regresses iff child < last_child[parent].
    A gap is child > last_child[parent] + 1.
    """
    findings = []
    # key = (heading_level, parent_number_tuple). Keying on the heading level
    # keeps an H1 title like "# 13. ..." (the notebook's series number) in a
    # separate namespace from its "## 0.", "## 1." ... H2 sections, so the
    # title number never looks like a section regression.
    last_child: dict[tuple, int] = {}
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        for ln in _lines(cell.get("source", [])):
            m = _HEADER_RE.match(ln.strip())
            if not m:
                continue
            level = len(m.group(1))
            num = _num_tuple(m.group(2))
            parent, child = num[:-1], num[-1]
            key = (level, parent)
            prev = last_child.get(key)
            parent_label = ".".join(map(str, parent)) or "<root>"
            if prev is None:
                last_child[key] = child
            elif child < prev and child == 1:
                # Reset to 1 = legitimate new numbering group (new part, items
                # after a table-of-contents cell, multi-section notebook).
                # Start a fresh group and clear any deeper nested counters.
                last_child[key] = 1
                for k in [k for k in last_child if len(k[1]) > len(parent) and k[1][:len(parent)] == parent]:
                    del last_child[k]
            elif child < prev:
                # Genuine mid-sequence backwards jump (e.g. 4 then 2) = real slippage.
                findings.append({
                    "cell_index": i, "category": "SECTION_ORDER", "severity": "HIGH",
                    "evidence": ln.strip()[:120],
                    "message": f"section {m.group(2)} appears after {'.'.join(map(str, parent + (prev,))) if parent else prev} "
                               f"(numbering goes backwards under parent {parent_label})",
                })
                last_child[key] = max(prev, child)
            elif child > prev + 1:
                findings.append({
                    "cell_index": i, "category": "SECTION_GAP", "severity": "LOW",
                    "evidence": ln.strip()[:120],
                    "message": f"section {m.group(2)} skips from {prev} to {child} under parent "
                               f"{parent_label} (possible omitted section)",
                })
                last_child[key] = child
            else:
                last_child[key] = child
    return findings


def scan_exercise_order(cells: list[dict]) -> list[dict]:
    """Flag Exercice/Exemple labels whose number decreases (separate sequences).

    A single markdown cell that lists >= 2 labels of the same kind is treated as
    a table-of-contents / overview cell and skipped for sequencing -- otherwise
    a TOC enumerating "Exercice 2..5" before the exercises themselves restart at
    2 would read as a backwards jump (false positive).
    """
    findings = []
    last = {"exerc": 0, "exemp": 0}  # exercices and exemples cohabit -> separate
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        labels = []  # (kind, n, line) in document order
        for ln in _lines(cell.get("source", [])):
            m = _EXO_RE.match(ln.strip())
            if not m:
                continue
            kind = "exemp" if m.group(1).lower().startswith(("exemple", "example")) else "exerc"
            labels.append((kind, int(m.group(2)), ln.strip()))
        per_kind = {"exerc": 0, "exemp": 0}
        for kind, _, _ in labels:
            per_kind[kind] += 1
        for kind, n, stripped in labels:
            if per_kind[kind] >= 2:
                continue  # TOC / overview cell -> not a sequence point
            if last[kind] and n < last[kind] and n == 1:
                last[kind] = 1  # restart, legitimate
            elif last[kind] and n < last[kind]:
                findings.append({
                    "cell_index": i, "category": "EXERCISE_ORDER", "severity": "HIGH",
                    "evidence": stripped[:120],
                    "message": f"{'Exemple' if kind == 'exemp' else 'Exercice'} {n} appears after "
                               f"{'Exemple' if kind == 'exemp' else 'Exercice'} {last[kind]} (out of order)",
                })
                last[kind] = max(last[kind], n)
            else:
                last[kind] = max(last[kind], n)
    return findings


def scan_enchainement(cells: list[dict]) -> list[dict]:
    """Read begin/end of cells: dangling intros and misplaced interpretations."""
    findings = []
    n = len(cells)
    for i, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        head, tail = head_tail(cell.get("source", []))
        nxt = cells[i + 1] if i + 1 < n else None
        prev = cells[i - 1] if i > 0 else None

        # DANGLING_INTRO: ends announcing code, but next cell is not code.
        if tail and _announces_code(tail[-1]) and nxt is not None and nxt.get("cell_type") != "code":
            findings.append({
                "cell_index": i, "category": "DANGLING_INTRO", "severity": "MED",
                "evidence": tail[-1].strip()[:120],
                "message": "markdown announces imminent code but the next cell is not code "
                           "(forgotten or misplaced code cell?)",
            })

        # INTERP_BEFORE_CODE: begins interpreting output, sits before code rather
        # than after. Recognises BOTH prose openers ("on observe", "le résultat")
        # and the canonical density-enrichment headers ("### Lecture du résultat",
        # "### Interprétation :") introduced by Epic #10488 -- so the structural
        # misplacement of a #10488 interp cell is caught here (MED), even though
        # the semantic "anchored to the wrong code cell" case is not (that needs
        # human review -- see scan_interp_output_anchor, a triage tool, + rule
        # .claude/rules/cell-interpretation-ordering.md).
        if head and (_INTERP_RE.search(head[0].strip()) or _INTERP_HEADER_RE.match(head[0].strip())):
            prev_is_code = prev is not None and prev.get("cell_type") == "code"
            next_is_code = nxt is not None and nxt.get("cell_type") == "code"
            if not prev_is_code and next_is_code:
                findings.append({
                    "cell_index": i, "category": "INTERP_BEFORE_CODE", "severity": "MED",
                    "evidence": head[0].strip()[:120],
                    "message": "interpretation markdown precedes the code it comments "
                               "(interpretation should follow the output)",
                })
    return findings


def scan_consecutive_code(cells: list[dict], threshold: int = 3) -> list[dict]:
    findings = []
    streak = 0
    start = None
    for i, cell in enumerate(cells):
        if cell.get("cell_type") == "code":
            if streak == 0:
                start = i
            streak += 1
        else:
            if streak > threshold:
                findings.append({
                    "cell_index": start, "category": "CONSECUTIVE_CODE", "severity": "LOW",
                    "evidence": f"cells {start}..{i - 1}",
                    "message": f"{streak} consecutive code cells with no markdown between",
                })
            streak = 0
    if streak > threshold:
        findings.append({
            "cell_index": start, "category": "CONSECUTIVE_CODE", "severity": "LOW",
            "evidence": f"cells {start}..{len(cells) - 1}",
            "message": f"{streak} consecutive code cells with no markdown between",
        })
    return findings


def scan_notebook(path: Path) -> dict:
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError, OSError) as exc:
        return {"path": str(path), "error": str(exc), "findings": []}
    cells = nb.get("cells", [])
    findings = (
        scan_section_order(cells)
        + scan_exercise_order(cells)
        + scan_enchainement(cells)
        + scan_consecutive_code(cells)
    )
    # NOTE: INTERP_OUTPUT_MISMATCH is NOT in the default pipeline. Measured at
    # ~99% false positives (164 FP vs ~1 TP on origin/main, G.9 audit #10678):
    # a cited decimal usually lives in a plot/DataFrame/neighbour cell, not the
    # adjacent text output, so correctly-placed interps fire massively. It stays
    # available as scan_interp_output_anchor() -- an opt-in TRIAGE helper for
    # auditors (CLI: --check-interp-anchor), never a CI gate. A noisy gate trains
    # reviewers to ignore the signal; precision-first means shipping less.
    findings.sort(key=lambda f: (f["cell_index"], -SEVERITY_ORDER[f["severity"]]))
    return {"path": str(path), "findings": findings}


def _rel(path: str) -> str:
    try:
        return str(Path(path).resolve().relative_to(REPO_ROOT))
    except ValueError:
        return path


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Scan notebooks for cell-ordering / enchainement problems.")
    ap.add_argument("notebook", nargs="?", help="single notebook path")
    ap.add_argument("--family", help="scan a family dir under MyIA.AI.Notebooks/ (e.g. SymbolicAI/SymbolicLearning)")
    ap.add_argument("--all", action="store_true", help="scan all pedagogical notebooks")
    ap.add_argument("--json", action="store_true", help="JSON output")
    ap.add_argument("--severity", choices=["LOW", "MED", "HIGH"], help="only show findings at/above this severity")
    ap.add_argument("--fail-on", choices=["LOW", "MED", "HIGH"], default="HIGH",
                    help="exit 1 if any finding at/above this severity (default HIGH)")
    ap.add_argument("--check-interp-anchor", action="store_true",
                    help="ALSO run the INTERP_OUTPUT_MISMATCH triage helper (Epic #10678). "
                         "ADVISORY ONLY, ~99%% false-positive rate -- a cited decimal usually "
                         "lives in a plot/DataFrame/neighbour cell. Outputs candidates to "
                         "eyeball, never a verdict, never affects --fail-on / exit code.")
    ap.add_argument("--check-interp-semantic", action="store_true",
                    help="ALSO run the INTERP_SEMANTIC_ORPHAN triage helper (Epic #10678 "
                         "Phase 1b, ported from _scan_interp_orphans.py c.240). ADVISORY "
                         "ONLY, high false-positive rate (see module docstring -- measured "
                         "on main): a legit interp often shares <2 tokens with the code "
                         "above it. Outputs candidates to eyeball, never a verdict, never "
                         "affects --fail-on / exit code.")
    ap.add_argument("--check-class-distance", action="store_true",
                    help="ALSO run the CLASS_DESC_DISTANT triage helper (#29923): a "
                         "markdown cell names a class defined LATER, away from both "
                         "neighbouring code cells. ADVISORY ONLY (exercise statements "
                         "and section overviews remain legitimate). Outputs candidates "
                         "to eyeball, never a verdict, never affects --fail-on / exit code.")
    args = ap.parse_args(argv)

    if args.notebook:
        targets = [Path(args.notebook)]
    elif args.family:
        targets = find_notebooks(args.family)
    elif args.all:
        targets = find_notebooks()
    else:
        ap.error("provide a notebook path, --family, or --all")
        return 2

    if not targets:
        print("No notebooks found.", file=sys.stderr)
        return 2

    min_show = SEVERITY_ORDER[args.severity] if args.severity else -1
    fail_at = SEVERITY_ORDER[args.fail_on]

    reports = []
    worst = -1
    triage = []
    for path in targets:
        rep = scan_notebook(path)
        rep["findings"] = [f for f in rep["findings"] if SEVERITY_ORDER[f["severity"]] >= min_show]
        if rep["findings"]:
            worst = max(worst, max(SEVERITY_ORDER[f["severity"]] for f in rep["findings"]))
        if args.check_interp_anchor:
            try:
                cells = json.loads(Path(path).read_text(encoding="utf-8")).get("cells", [])
                for f in scan_interp_output_anchor(cells):
                    f["_triage"] = True
                    triage.append((path, f))
            except (json.JSONDecodeError, UnicodeDecodeError, OSError):
                pass
        if args.check_interp_semantic:
            try:
                cells = json.loads(Path(path).read_text(encoding="utf-8")).get("cells", [])
                for f in scan_interp_semantic_orphan(cells):
                    f["_triage"] = True
                    triage.append((path, f))
            except (json.JSONDecodeError, UnicodeDecodeError, OSError):
                pass
        if args.check_class_distance:
            try:
                cells = json.loads(Path(path).read_text(encoding="utf-8")).get("cells", [])
                for f in scan_class_description_distance(cells):
                    f["_triage"] = True
                    triage.append((path, f))
            except (json.JSONDecodeError, UnicodeDecodeError, OSError):
                pass
        reports.append(rep)

    if args.json:
        print(json.dumps({"reports": [r for r in reports if r.get("findings") or r.get("error")]},
                         ensure_ascii=False, indent=2))
    else:
        total = 0
        for rep in reports:
            if rep.get("error"):
                print(f"  ERROR {_rel(rep['path'])}: {rep['error']}")
                continue
            if not rep["findings"]:
                continue
            print(f"\n{_rel(rep['path'])}")
            for f in rep["findings"]:
                total += 1
                print(f"  [{f['severity']:4}] cell#{f['cell_index']:<3} {f['category']:18} {f['message']}")
                print(f"         > {f['evidence']}")
        scanned = len(targets)
        clean = sum(1 for r in reports if not r.get("findings") and not r.get("error"))
        print(f"\nScanned {scanned} notebook(s): {clean} clean, {total} finding(s).")

    if triage and not args.json:
        print(f"\n{'='*70}")
        n_anchor = sum(1 for _, f in triage if f["category"] == "INTERP_OUTPUT_MISMATCH")
        n_sem = sum(1 for _, f in triage if f["category"] == "INTERP_SEMANTIC_ORPHAN")
        n_cls = sum(1 for _, f in triage if f["category"] == "CLASS_DESC_DISTANT")
        print("Triage (ADVISORY only -- eyeball, never a verdict):")
        if n_anchor:
            print(f"  INTERP_OUTPUT_MISMATCH: {n_anchor} candidate(s) "
                  f"(~99% FP -- cited decimal usually in a plot/neighbour cell).")
        if n_sem:
            print(f"  INTERP_SEMANTIC_ORPHAN: {n_sem} candidate(s) "
                  f"(high FP -- legit interp often shares <2 tokens with code above).")
        if n_cls:
            print(f"  CLASS_DESC_DISTANT: {n_cls} candidate(s) "
                  f"(exercise statements and section overviews stay legitimate).")
        for path, f in triage:
            print(f"  {_rel(str(path))} cell#{f['cell_index']} [{f['category']}] {f['evidence'][:60]}")

    return 1 if worst >= fail_at else 0


if __name__ == "__main__":
    sys.exit(main())
