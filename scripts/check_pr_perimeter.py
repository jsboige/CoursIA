#!/usr/bin/env python3
"""check_pr_perimeter.py -- perimeter truth-source for PR reviews (#11268).

Why this exists
---------------
On PR #11227 (merged ``4f5354f25``) the Hermes review asserted:

    « Périmètre : 2 fichiers twins uniquement, aucune autre modification. »

The effective file list (``gh pr view 11227 --json files``) had **3** files,
one of them ``.github/workflows/lean-knot.yml`` moving ``sorry-baseline:
"16" -> "14"``. The change itself was good (it ratchets a reduction down),
but the *class* of defect is not: a reviewer who certifies "nothing else"
without reading the file list would let the same review pass over a
**loosened** baseline -- and a loosened gate never goes red, that is its
entire effect. A perimeter assertion not derived from the effective file
list is a null instrument: "nothing else found" and "did not look" render
the same sentence.

What it does (issue #11268 acceptance 1-3)
------------------------------------------
1. Enumerates the effective file list of a PR (``gh pr view --json files``).
2. Names every ``.github/workflows/**`` file in a dedicated section -- that
   surface changes what CI applies to every subsequent PR, so it is always
   called out, even when the change is benign.
3. Detects baseline / threshold / ratchet moves in the diff and reports
   their direction. ``sorry-baseline`` (lower = tighter) and
   ``DENSITY_THRESHOLD`` (higher = tighter) get an automatic verdict;
   other numeric keys matching the generic pattern are reported with
   ``DIRECTION-A-QUALIFIER`` for the reviewer to judge. A removal of a
   baseline line counts as LOOSEN (gate gone), an addition as TIGHTEN.
4. ``--assert "<review sentence>"`` confronts a draft perimeter assertion
   with the effective list: a claimed file count that mismatches, or an
   exclusivity claim ("uniquement", "only", ...) that does not name a
   touched workflow, FAILS (exit 1). This is the non-regression property:
   a review claiming "2 files only" over a 3-file PR with a workflow can
   no longer be produced unnoticed.
5. ``--scan-thread`` (the wiring into the review path, acceptance 4): fetches
   the PR body + top-level reviews and confronts EVERY perimeter assertion
   found there with the effective list. Wired by
   ``.github/workflows/perimeter-review-guard.yml`` on ``pull_request`` +
   ``pull_request_review`` -- the moment such a review is submitted or
   edited, the check re-runs on the same head and goes red on a false
   assertion, so the PR cannot stand merged with one. Baseline moves are
   reported with direction but do not block in this mode (the reviewer
   applies #11268-3 on unjustified loosening; the output names the move).
6. (#13637) The API's file list is base-tip -> head, so a branch that merged
   ``main`` gets ``main``'s own changes attributed to it (measured on #13601:
   04-7 showed ``+2708/-2708`` although the PR did not touch it). Files the
   head already agrees with main on are subtracted from the effective list
   and reported separately ("dont M charriés d'une base vieille de X") --
   the perimeter is the PR's OWN contribution. ``is_pr_own_file`` exposes the
   predicate for the collision checks that re-implement it by hand.

Exit codes
----------
0 = perimeter reported, assertion (if any) consistent, no unjustified
    loosening detected.
1 = assertion mismatch, unnamed workflow under an exclusivity claim, or a
   LOOSEN move without ``--baseline-justified`` (the reviewer must either
   write the justification in the PR or post CHANGES_REQUESTED).
2 = gh/API error (missing PR, network...). Never silently pass: a perimeter
   check that succeeds when it could not look is the original defect again.

Usage
-----
    python scripts/check_pr_perimeter.py 11334
    python scripts/check_pr_perimeter.py 11227 --assert "2 fichiers twins uniquement"
    python scripts/check_pr_perimeter.py <PR#> --scan-thread
    python scripts/check_pr_perimeter.py <PR#> --baseline-justified "accepted debt, see #N"

The pure core (assertion checking, baseline parsing, perimeter extraction) is
unit-tested without network in ``scripts/tests/test_check_pr_perimeter.py``;
the gh wiring is exercised on real PRs (see the PR that introduced this file).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
import unicodedata
from dataclasses import dataclass, field
from typing import Optional

# #26364 (tranche T7) : la COUCHE DE DECISION de la confrontation
# d'assertion (le compte revendique, la somme additive, la voie en mots, la
# frontiere d'exclusivite, la forme des messages) sort dans
# `scripts/ci/pr_perimeter_assertion.py` : l'organe ne doit pas grossir
# (cliquet de taille `scripts/ci/script_size_ceilings.d/`).
try:
    import pr_perimeter_assertion
except ImportError:  # meme shim que nit_markers (tests hors scripts/ci/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_perimeter_assertion

# Le vocabulaire et les predicats que la couche de decision partage avec
# l'organe sont RELUS ici, depuis le module pur : une seule definition, deux
# consommateurs -- jamais deux copies qui divergeraient.
from pr_perimeter_assertion import (  # noqa: E402
    COMPARISON_PREFIX,
    COUNT_CLAIM,
    WORKFLOW_PREFIX,
    WORD_FORM_TRIGGERS,
    _additive_line_sum,
    _count_has_incidental_qualifier,
    _count_is_exempt,
    _count_is_provenance_sha,
    _fence_mask,
    _has_exclusivity,
    _has_strong_scope,
    _word_form_count,
    _word_form_is_indef_non_pr_subject,
)

# Keys whose direction is known by construction. value: "lower" means a lower
# number is tighter (sorry-baseline: accepting MORE sorries = looser);
# "higher" means a higher number is tighter (a density floor).
KNOWN_BASELINE_KEYS: dict[str, str] = {
    "sorry-baseline": "lower",
    "DENSITY_THRESHOLD": "higher",
}

# Generic safety net: any other line that looks like a tunable gate knob and
# carries a number is reported for the reviewer to qualify by hand. NB: no
# leading \b on the alternatives — `_cap` sits mid-word (`parallel_cap:`) and
# `_` is itself a word char, so a leading boundary can never match there.
GENERIC_KNOB = re.compile(r"(?i)(baseline|threshold|ratchet|_cap\b|\bcap\b)")

# Assertion vocabulary: the exclusivity markers. The file-count claim
# vocabulary (`COUNT_CLAIM`) moved to `scripts/ci/pr_perimeter_assertion.py`
# (#26364, tranche T7) -- one definition, two consumers.
EXCLUSIVITY_MARKERS = (
    "uniquement",
    "seulement",
    "aucune autre",
    "only",
    "nothing else",
    "no other",
)


@dataclass
class BaselineMove:
    file: str
    key: str
    old: Optional[int]
    new: Optional[int]
    direction: str  # TIGHTEN | LOOSEN | DIRECTION-A-QUALIFIER

    def render(self) -> str:
        rng = f"{self.old} -> {self.new}" if (self.old is not None and self.new is not None) else (
            f"{self.old} -> (absent)" if self.old is not None else f"(absent) -> {self.new}"
        )
        return f"  {self.file}: {self.key} = {rng}  [{self.direction}]"


@dataclass
class Report:
    files: list[dict] = field(default_factory=list)
    moves: list[BaselineMove] = field(default_factory=list)
    problems: list[str] = field(default_factory=list)
    # #13637: files the API attributes to the PR but that main itself changed
    # and the branch merged -- NOT the PR's own work. They are subtracted from
    # `files` (the effective perimeter) and named separately so a cardinal that
    # changes is explained, not silently masked.
    carried: Optional["CarriedNote"] = None


@dataclass
class CarriedNote:
    """#13637: partition of the API file list between the PR's own contribution
    and files carried from a stale main the branch merged.

    ``propres`` is what the PR actually changes; ``charries`` is what the API
    reports but the head already agrees with main on. ``base_age_hours`` is the
    age of the branch's divergence point from main (stale-base indicator, None
    when unresolvable).
    """

    propres: list[dict] = field(default_factory=list)
    charries: list[dict] = field(default_factory=list)
    base_age_hours: Optional[int] = None


def partition_propres(files: list[dict], carried_paths: set[str]) -> tuple[list[dict], list[dict]]:
    """#13637: partition ``files`` (the API list) into the PR's own contributions
    and the carried files. Pure -- ``carried_paths`` is the set of paths already
    classified by the caller (``_classify_carried``). Order-preserving: a
    rounding of the perimeter reorders nothing, so diff-reading reviewers keep
    their anchors.
    """
    propres: list[dict] = []
    charries: list[dict] = []
    for f in files:
        (charries if f.get("path") in carried_paths else propres).append(f)
    return propres, charries


def extract_baseline_moves(diff_text: str) -> list[BaselineMove]:
    """Parse a unified diff into baseline moves.

    Works per-file section (``diff --git a/X b/Y`` header), pairing removed
    and added lines that carry the same key. Kept deliberately line-based:
    baseline knobs are single-line assignments in both yml and py.
    """
    moves: list[BaselineMove] = []
    current_file = ""
    per_file: dict[str, dict[str, list[int]]] = {}

    for line in diff_text.splitlines():
        m = re.match(r'^diff --git a/(.+?) b/(.+)$', line)
        if m:
            current_file = m.group(2)
            continue
        if line.startswith(("+++", "---")) or not line.startswith(("+", "-")):
            continue
        sign = "+" if line.startswith("+") else "-"
        content = line[1:]
        for key, _direction in KNOWN_BASELINE_KEYS.items():
            km = re.search(re.escape(key) + r'[^\d]*(\d+)', content)
            if not km:
                continue
            bucket = per_file.setdefault(current_file, {}).setdefault(key, [])
            bucket.append((sign, int(km.group(1))))
        # generic knob net (unknown direction), only for lines NOT already a known key
        if not any(k in content for k in KNOWN_BASELINE_KEYS) and GENERIC_KNOB.search(content):
            gm = re.search(r'(\d+)', content)
            if gm:
                bucket = per_file.setdefault(current_file, {}).setdefault(
                    f"(generic) ligne: {content.strip()[:70]}", []
                )
                bucket.append((sign, int(gm.group(1))))

    for file, keys in per_file.items():
        for key, entries in keys.items():
            removed = [v for s, v in entries if s == "-"]
            added = [v for s, v in entries if s == "+"]
            known = key in KNOWN_BASELINE_KEYS and not key.startswith("(generic)")
            if removed and added:
                old, new = removed[0], added[0]
                if not known:
                    direction = "DIRECTION-A-QUALIFIER"
                elif KNOWN_BASELINE_KEYS[key] == "lower":
                    direction = "TIGHTEN" if new < old else ("LOOSEN" if new > old else "NO-CHANGE")
                else:
                    direction = "TIGHTEN" if new > old else ("LOOSEN" if new < old else "NO-CHANGE")
                moves.append(BaselineMove(file, key, old, new, direction))
            elif removed and not added:
                # a baseline line deleted without replacement: the gate is gone
                moves.append(BaselineMove(file, key, removed[0], None, "LOOSEN" if known else "DIRECTION-A-QUALIFIER"))
            elif added and not removed:
                moves.append(BaselineMove(file, key, None, added[0], "TIGHTEN" if known else "DIRECTION-A-QUALIFIER"))
    return moves


def check_assertion(
    files: list[dict], assertion: str, block: str = "", body_hint: str = ""
) -> list[str]:
    """Confront a perimeter assertion with the effective file list.

    #26364 (tranche T7) : la DECISION vit dans
    `scripts/ci/pr_perimeter_assertion.py` -- le compte revendique, la somme
    additive, la voie en mots, la frontiere d'exclusivite et la forme des
    messages. Cette fonction n'en est plus que le point d'entree : elle
    passe les memes arguments et rend les memes messages, octet pour octet.
    """
    return pr_perimeter_assertion.evaluate_assertion(
        files, assertion, block, body_hint
    )


# ---------------------------------------------------------------------------
# #11712 — incidental counts. The founding asymmetry: the count branch retained
# ANY "N fichiers" in prose, so an inventory ("22 fichiers MP3"), a scan scope
# ("grep ... sur 73 fichiers"), a cited threshold ("< 15 fichiers", the G.4
# rule itself) or a zero-attestation ("0 fichier machine-path") was confronted
# with len(files) and failed necessarily -- 11/120 PRs carried >= 2 distinct
# counts, making a red GUARANTEED regardless of the real perimeter. The fix
# follows #11648's path: detection is UNCHANGED (the line is still extracted,
# confronted and printed), only the consequence moves -- an incidental count is
# a SIGNAL, not a blocking problem. Do not "fix" a false positive by narrowing
# extract_perimeter_assertions: that would also silence the printed report.
#
# FN safety is structural: every rule below first requires the line to carry
# NO strong scope word and NO diffstat neighborhood (+N/-N, insertions,
# deletions, lignes) -- the two shapes the corpus identifies as genuine
# assertions (40 diffstat lines and 30 scope-word lines, all preserved).
#
# Les predicats PAR-COMPTE de cette famille (liste des qualificatifs
# incidentiels, seuil cite, scope locatif, queue de diff niegue) sont dans
# `scripts/ci/pr_perimeter_assertion.py` (#26364, tranche T7) : l'organe
# garde le ROUTAGE (signal ou blocage), le module garde la LECTURE.
# ---------------------------------------------------------------------------
# #11985 -- counts that describe ANOTHER OBJECT than the PR's head. Measured
# on the 20/08 corpus: 7 of 9 perimeter-red PRs were false positives, and the
# founding asymmetry is that the guard's EQUALITY confrontation (claimed ==
# len(files)) can never validate these shapes -- it confronts a sub-sum, an
# inventory, a past revision or a rejected alternative. Same path as #11712:
# detection UNCHANGED (the line is still extracted and printed), only the
# consequence moves.
# ---------------------------------------------------------------------------
# Forme 5, past self-description: an imparfait + a commit SHA or a #PR ref on
# the same line describe a SUPERSEDED version of the PR. The diffstat in that
# line measures the old commit, not the head -- so this rule overrides the
# diffstat guard (#11790: "couvrait 160 fichiers / +31502/-80470", real PR = 1
# file). The imparfait is closed-list: genuine perimeter assertions are in the
# present tense.
PAST_REFERENCE = re.compile(
    r"\b(?:couvrait|contenait|comprenait|comportait|touchait)\b", re.IGNORECASE
)
HASH_OR_PR_REF = re.compile(r"\b[0-9a-f]{7,40}\b|#\d+")
# Forme 6, counterfactual: the count describes the PR that was NOT written.
# The marker must sit BEFORE the first count -- "3 fichiers plutot que 15"
# keeps its authorial 3. Measured on #11963: "> 1 PR composite (15 fichiers /
# >3000 lignes)".
COUNTERFACTUAL_MARKER = re.compile(
    r"(?:au lieu de|plut[oô]t que|plut[oô]t d'|contrefactuel|\bcomposite\b)",
    re.IGNORECASE,
)
# Forme 1, enumeration component: "X.py (...) + N fichiers de tests" -- the
# body enumerates 1 + 2 = 3 (exact), the guard reads the sub-sum 2 and can
# never validate it (#11935). Requires a NAMED file before the "+ N fichiers
# de tests" tail: the shape is an enumeration of components, not a total.
# #14384 (A) : l'exemption tenait a la ponctuation, pas a la semantique --
# le meme inventory avec ", plus" / ", et" / ", ainsi que" restait bloquant.
# Jeu fermé de connecteurs additifs, l'ancre nom de fichier reste exigée.
ENUMERATION_TAIL = re.compile(
    r"(?:\+|,\s*(?:plus|et|ainsi\s+que))\s*\d+\s*fichiers?\s+de\s+tests?\b",
    re.IGNORECASE,
)
NAMED_FILE = re.compile(
    r"\b[\w.-]+\.(?:py|cs|yml|yaml|json|md|ipynb|ts|js|sh|toml|cfg|ini)\b",
    re.IGNORECASE,
)

DIFFSTAT_NEIGHBORHOOD = re.compile(
    r"\+\d+\s*/\s*[-−]?\d+|insertions?|deletions?|\blignes?\b|\blines?\b",
    re.IGNORECASE,
)


def _count_is_incidental(line: str, ante_context: str = "") -> bool:
    """True when every count on the line denotes something other than the PR's
    file list. Caller-facing guarantee: a line with a scope word or a diffstat
    neighborhood is NEVER incidental via the qualifier/locative rules (FN
    safety, #11712 acceptance). Four shapes override even those guards, because
    they can never be validated by the guard's EQUALITY confrontation anyway:
    a zero count (a PR never has 0 files), a comparison-prefixed count
    ("< 15 fichiers" cites a threshold), and -- #11985 -- a count describing
    ANOTHER object than the head (a table row, a superseded revision, a
    rejected alternative, an enumeration sub-sum). #13335: `ante_context`
    (paragraph prefix) feeds only the MEASUREMENT_ANTECEDENT exemption -- see
    _count_is_exempt."""
    low = line.lower()
    # #11985 forme 4 (table case): a markdown table row is a report structure
    # (the tube separates the qualifier from its number -- no cell pairing is
    # a perimeter claim). Extraction already skips rows; this pins the
    # classification for any direct caller.
    if line.lstrip().startswith("|"):
        return True
    matches = list(COUNT_CLAIM.finditer(line))
    if not matches:
        return False
    first = matches[0]
    first_before = line[: first.start()].rstrip()
    if int(first.group(1)) == 0 or COMPARISON_PREFIX.search(first_before):
        return True
    # #11985 formes 5/6/1 -- the count describes another object than the head:
    # its diffstat and scope words belong to that object, so these rules sit
    # BEFORE the guards below.
    if PAST_REFERENCE.search(low) and HASH_OR_PR_REF.search(line):
        return True  # superseded revision: "couvrait 160 fichiers" (#11790)
    marker = COUNTERFACTUAL_MARKER.search(low)
    if marker and first.start() > marker.start():
        return True  # rejected alternative: "1 PR composite (15 fichiers)" (#11963)
    if ENUMERATION_TAIL.search(line) and NAMED_FILE.search(line):
        return True  # enumeration sub-sum: "X.py + 2 fichiers de tests" (#11935)
    if _has_strong_scope(low):
        return False
    if DIFFSTAT_NEIGHBORHOOD.search(line):
        # A qualifier-exempt count ("N fichiers neufs : file (330 lignes)")
        # overrides the diffstat guard -- the "lignes" is a per-file size and
        # the qualifier marks a sub-claim, not the whole-PR perimeter. A
        # provenance relay ("8 fichiers de `fe04e1f37`, ~793 lignes de
        # contexte") overrides too (#16085 cas B): the lignes belong to the
        # borrowed measurement's own context, not to this PR's diffstat. An
        # antecedent-exemption (locative "sur 2 fichiers", measurement
        # parent, snapshot) does NOT override: "+307 lignes / −0 sur
        # 2 fichiers" names what the diffstat measured (#11935 FN control
        # stays blocking).
        if all(
            _count_has_incidental_qualifier(line, m)
            or _count_is_provenance_sha(line, m)
            for m in matches
        ):
            return True
        return False
    for m in matches:
        if not _count_is_exempt(line, m, ante_context):
            return False  # this count looks authorial -> the line stays blocking
    return True


def _exclusivity_marker_in_parens(line: str) -> bool:
    """True when every exclusivity marker on the line sits inside a
    parenthetical group. #11616 forme B: "(SL-8/SL-9 only, scope minimal)"
    co-presents 'only' and 'scope' by lexical coincidence -- a phase plan,
    not a perimeter assertion. Outside parens, "Aucune autre modification."
    and "N fichiers X uniquement" remain authorial (measured on the corpus:
    no genuine exclusivity-only assertion carries its marker in parens)."""
    low = line.lower()
    open_paren = False
    outside_hits = 0
    i = 0
    while i < len(line):
        ch = line[i]
        if ch == "(":
            open_paren = True
        elif ch == ")":
            open_paren = False
        else:
            for marker in EXCLUSIVITY_MARKERS:
                if low.startswith(marker, i) and not open_paren:
                    outside_hits += 1
        i += 1
    # every marker inside parens <=> no marker outside
    return outside_hits == 0 and any(low.find(mk) >= 0 for mk in EXCLUSIVITY_MARKERS)


def _is_incidental_assertion(text: str, ante_context: str = "") -> bool:
    """#11712: kept in candidates (found + printed), excluded from blocking.
    #13335: `ante_context` (enclosing paragraph, see _count_is_exempt) makes
    the measurement-antecedent exemption wrap-invariant."""
    if COUNT_CLAIM.search(text):
        return _count_is_incidental(text, ante_context)
    if _has_exclusivity(text.lower()):
        return _exclusivity_marker_in_parens(text)
    return False


def _quote_spans(line: str) -> list[tuple[int, int]]:
    """Char spans of quoted speech on a single line (« ... » and " ... ").

    A trigger that sits inside a quotation is REPORTED SPEECH -- the author
    quoting someone else's assertion (an incident writeup, an anti-FP test
    description) -- not the author's own claim. Spans are intra-line: a quote
    opened but not closed on the line counts to end of line.
    """
    spans: list[tuple[int, int]] = []
    for open_c, close_c in (("«", "»"), ('"', '"')):
        start = 0
        while True:
            i = line.find(open_c, start)
            if i < 0:
                break
            j = line.find(close_c, i + 1)
            if j < 0:
                spans.append((i, len(line)))
                break
            spans.append((i, j + 1))
            start = j + 1
    return spans


def _trigger_quoted(line: str, pos: int, length: int) -> bool:
    return any(a <= pos and pos + length <= b for a, b in _quote_spans(line))


def _codespan_spans(line: str) -> list[tuple[int, int]]:
    """Char spans of inline code on a single line (`` `...` ``, ````...````).

    A trigger that sits inside a backtick code-span is CITED content -- the
    author using code formatting to *show* an example (or to escape a
    technical word), not making their own assertion. Same class as quoted
    speech (see _quote_spans): the marker carries intent to be displayed,
    not claimed.

    CommonMark rules: `` `code` `` is a single-backtick span;
    `` ``code with ` inside`` `` is the double-backtick variant. We handle
    both, plus the case where a longer backtick run opens but no matching
    closer appears on the line -- the span then runs to end of line
    (CommonMark behaviour for unterminated inline code, and what GitHub
    renders).

    Measured on #12024 body v3 -- a 6-line snippet "(\\`trois fichiers\\` /
    \\`five files\\`)" flagged 4 lines as `trois fichiers` / `five files`
    candidates even though backticks clearly showed them as examples. The
    pre-fix extractor had no code-span awareness; the founder case here
    is "citer un exemple en l'écrivant comme du code n'est pas en faire
    une assertion".
    """
    spans: list[tuple[int, int]] = []
    i = 0
    while i < len(line):
        if line[i] != "`":
            i += 1
            continue
        n = 0
        while i + n < len(line) and line[i + n] == "`":
            n += 1
        close_pat = "`" * n
        j = line.find(close_pat, i + n)
        if j < 0:
            spans.append((i, len(line)))
            break
        spans.append((i, j + n))
        i = j + n
    return spans


def _trigger_in_codespan(line: str, pos: int, length: int) -> bool:
    return any(a <= pos and pos + length <= b for a, b in _codespan_spans(line))


def _trigger_in_quoted_or_codespan(line: str, pos: int, length: int) -> bool:
    return _trigger_quoted(line, pos, length) or _trigger_in_codespan(line, pos, length)


def _counts_all_quoted_or_codespan(line: str) -> bool:
    """Every numeric COUNT_CLAIM on the line sits inside a quotation OR a code-span.

    Wraps the original _counts_all_quoted with code-span awareness: a count
    cited as `` `trois fichiers` `` (the founder case on #12024 body v3) is
    displayed, not claimed. A line that only carries quoted / code-spanned
    counts is not a perimeter assertion.
    """
    return all(
        _trigger_in_quoted_or_codespan(line, m.start(), m.end() - m.start())
        for m in COUNT_CLAIM.finditer(line)
    )


def _counts_all_quoted(line: str) -> bool:
    """Every file-count claim on the line sits inside a quotation."""
    return all(
        _trigger_quoted(line, m.start(), m.end() - m.start())
        for m in COUNT_CLAIM.finditer(line)
    )


def _markers_all_quoted(line: str) -> bool:
    """Every exclusivity marker on the line sits inside a quotation."""
    low = line.lower()
    for marker in EXCLUSIVITY_MARKERS:
        start = 0
        while True:
            i = low.find(marker, start)
            if i < 0:
                break
            if not _trigger_quoted(line, i, len(marker)):
                return False
            start = i + len(marker)
    return True


def _fence_line_indices(text: str) -> tuple[set[int], int | None]:
    """Return (in_fence_indices, orphan_opener_line).

    The set contains the 0-based indices of lines that sit INSIDE a markdown
    fence. The int is the 0-based index of the orphan opener line -- the
    delimiter that was opened but never closed, so the fence runs to EOF --
    and None when every fence is closed (#11723). In CommonMark terms the
    fence running to EOF is the correct rendering behaviour (and what GitHub
    does), but it has a perverse downstream consequence: every line after
    the orphan opener is excluded from the scan, and the gate becomes a
    silent no-op for the rest of the body. Localizing the opener lets
    `--scan-thread` distinguish "no candidates found" from "no candidates
    read" AND point the author at the exact line to close, which is exactly
    the false-negative shape #11678's founder case measured.

    Mirrors the existing _quote_spans exemption idea: a fence is transcription,
    never an author's own claim. Workers document their L898 cross-lane
    verification in fences (command output verbatim), and that transcription
    carries file counts ("0 fichiers en commun") that would otherwise be
    mis-extracted as authorial perimeter assertions. Issue #11670 founder
    case: PR #11664 body contains L898 proof in a fenced block; the line
    "0 fichiers en commun avec les autres PR" sits inside the fence without
    the fence delimiters on the line itself, so the line-level scanner used
    by `--scan-thread` would otherwise surface it. The check is line-based
    and O(n) once per text.

    Fence delimiters are lines starting with three or more backticks OR
    three or more tildes. The closing delimiter matches either family.
    Delimiter lines themselves are NOT in the returned set (only the lines
    they enclose).
    """
    indices: set[int] = set()
    in_fence = False
    orphan_opener: int | None = None
    for idx, raw_line in enumerate(text.splitlines()):
        stripped = raw_line.lstrip()
        # A closing delimiter closes the fence BEFORE we record this line:
        # the delimiter itself is not part of the fenced body.
        if in_fence and (stripped.startswith("`" * 3) or stripped.startswith("~" * 3)):
            in_fence = False
            orphan_opener = None
            continue
        if not in_fence:
            # Open the fence on the next iteration.
            if (stripped.startswith("`" * 3) and len(stripped) >= 3) or (
                stripped.startswith("~" * 3) and len(stripped) >= 3
            ):
                in_fence = True
                orphan_opener = idx
            continue
        # We're inside a fence (opening was on a previous line, no closing on
        # this one). Add this line to the set.
        indices.add(idx)
    return indices, orphan_opener



_EXCLUDED_SCOPE_HEADING = re.compile(
    r"^(?:hors[ -]+(?:périmètre|perimetre|scope)|"
    r"out[ -]+of[ -]+scope|excluded[ -]+from[ -]+scope|"
    r"outside[ -]+(?:the[ -]+)?scope)\s*:?$", re.IGNORECASE,
)


def _strip_closed_inline_comments(line: str) -> str:
    """Retire les commentaires HTML ouverts ET fermés sur la ligne (sans regex, #31270)."""
    out, pos = [], 0
    while True:
        start = line.find("<!--", pos)
        end = line.find("-->", start + 4) if start >= 0 else -1
        if start < 0 or end < 0:
            out.append(line[pos:])
            return "".join(out)
        out.append(line[pos:start])
        pos = end + 3


def _mask_excluded_sections(text: str) -> str:
    """Masque les rubriques explicitement exclues, sans décaler les lignes."""
    lines = text.splitlines(keepends=True)
    fenced, _ = _fence_line_indices(text)
    excluded_level = None
    in_comment = False
    html_block = None
    out = []
    for idx, line in enumerate(lines):
        heading = None
        # Seuls les commentaires blocs affectent les lignes suivantes ; un
        # marqueur cité en prose ou en code inline ne les ouvre pas.
        literal_comment = in_comment or html_block is not None
        if idx not in fenced and html_block is not None:
            if re.search(r"</" + html_block + r"\s*>", line, re.IGNORECASE):
                html_block = None
        elif idx not in fenced:
            html_open = re.match(r"^ {0,3}<(pre|script|style|textarea)(?:\s|>|$)", line, re.IGNORECASE)
            if html_open:
                literal_comment = True
                tag = html_open.group(1)
                if not re.search(r"</" + tag + r"\s*>", line, re.IGNORECASE):
                    html_block = tag
        # #30267: the closure check must run while in_comment is True, but
        # literal_comment is itself in_comment (assigned above) -- the old
        # `and not literal_comment` guard made the `if in_comment` branch
        # unreachable, so a multi-line comment was never closed and every
        # later heading was swallowed (the guard "stayed in the comment").
        # The elif already scopes opener detection to the not-in_comment
        # case, so the guard is dropped.
        if idx not in fenced and html_block is None:
            if in_comment:
                if "-->" in line:
                    in_comment = False
            elif re.match(r"^ {0,3}<!--", line):
                literal_comment = True
                if "-->" not in line:
                    in_comment = True
        # Un commentaire inline fermé sur un titre laisse son texte visible.
        visible_line = _strip_closed_inline_comments(line)
        if idx not in fenced and not literal_comment:
            match = re.match(r"^ {0,3}(#{1,6})(?:\s+|$)(.*)$", visible_line.rstrip("\r\n"))
            if match:
                titre = re.sub(r"\s+#+\s*$", "", match.group(2)).strip()
                heading = (len(match.group(1)), titre)
            elif idx + 1 < len(lines) and idx + 1 not in fenced:
                underline = re.fullmatch(r" {0,3}(=+|-+)\s*", lines[idx + 1].rstrip("\r\n"))
                if (underline and line.strip() and (idx == 0 or not lines[idx - 1].strip())
                        and re.match(r"^ {0,3}\S", line)
                        and not re.match(r"^ {0,3}(?:[-+*]\s|\d+[.)]\s|>)", line)):
                    heading = (1 if underline.group(1)[0] == "=" else 2, line.strip())
        if heading:
            level, title = heading
            title = re.sub(r"^(?:\*\*|__)(.*?)(?:\*\*|__)$", r"\1", title).strip()
            if excluded_level is not None and level <= excluded_level:
                excluded_level = None
            # Un sous-titre reste dans la rubrique exclue de son parent.
            if excluded_level is None and _EXCLUDED_SCOPE_HEADING.fullmatch(title):
                excluded_level = level
        if excluded_level is not None:
            out.append("\n" if line.endswith(("\n", "\r")) else "")
        else:
            out.append(line)
    return "".join(out)

def _paragraph_prefix(text: str, idx: int) -> str:
    """#13335: the markdown paragraph ABOVE line `idx` -- contiguous non-empty
    lines joined by newlines, read top-down. A blank line is a paragraph
    boundary (the acceptance's explicit cut: without it the window would climb
    the whole body and a stray "scan" three pages up would exempt everything).
    A fence delimiter line is also a boundary: a fenced block is transcription,
    never part of a prose paragraph (#11670 rationale)."""
    lines = text.splitlines()
    out: list[str] = []
    j = idx - 1
    while j >= 0:
        stripped = lines[j].strip()
        if not stripped:
            break  # blank line: paragraph boundary
        if stripped.startswith("`" * 3) or stripped.startswith("~" * 3):
            break  # fence delimiter: transcription boundary
        out.append(stripped)
        j -= 1
    return "\n".join(reversed(out))


def _paragraph_block(text: str, idx: int) -> str:
    """#13791: the markdown paragraph CONTAINING line `idx` -- the prefix of
    `_paragraph_prefix` PLUS the line PLUS the contiguous non-empty lines
    below it. Same boundaries (blank line, fence delimiter): a block is the
    maximal run of prose lines an author would read as one unit, which is the
    unit an additive enumeration spans ("- 1 fichier modifie (...)" /
    "- 1 fichier de test modifie (...)" on two bullets, founder #13736). The
    #13335 prefix alone could not see the lines BELOW the candidate -- and an
    additive enumeration lists downward."""
    lines = text.splitlines()
    if not 0 <= idx < len(lines):
        return ""
    low, hi = idx, idx
    while low - 1 >= 0:
        s = lines[low - 1].strip()
        if not s or s.startswith("`" * 3) or s.startswith("~" * 3):
            break
        low -= 1
    while hi + 1 < len(lines):
        s = lines[hi + 1].strip()
        if not s or s.startswith("`" * 3) or s.startswith("~" * 3):
            break
        hi += 1
    return "\n".join(l.strip() for l in lines[low:hi + 1])


def _extract_line_candidates(text: str, *, masked: bool = False) -> list[tuple[int, str]]:
    """Index-carrying core of extract_perimeter_assertions: returns
    (line_index, stripped_line) pairs so callers can re-attach body context
    (#13335 paragraph prefix) without re-parsing."""
    if not masked:
        text = _mask_excluded_sections(text)
    fence_indices, _unterminated = _fence_line_indices(text)
    candidates: list[tuple[int, str]] = []
    for idx, raw_line in enumerate(text.splitlines()):
        if idx in fence_indices:
            continue  # Issue #11670 founder case: L898 transcription, not an authorial claim
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("|"):
            continue  # markdown table row: report structure, not an assertion
        low = line.lower()
        if COUNT_CLAIM.search(line):
            if _counts_all_quoted_or_codespan(line):
                continue  # citing a count (reported speech / code example), not claiming it
            candidates.append((idx, line))
            continue
        # #12024 / #11985 word-form extension: a body can declare its
        # perimeter with a spelled-out cardinal ("trois fichiers",
        # "five files"). Without this branch, the word form never enters
        # the candidate list and body_declares_effective_count is never
        # set for word-only declarations. Closed list FR/EN cardinals
        # 1-10 (see COUNT_WORDS rationale at line ~98).
        word_triggers = [
            (m, word)
            for word, _n, trig in WORD_FORM_TRIGGERS
            for m in trig.finditer(line)
        ]
        if word_triggers:
            # Same exclusion as numeric form: a word-form count cited inside
            # a code-span (`` `trois fichiers` ``) is an example, not an
            # authorial perimeter declaration. Founder case #12024: body v3
            # listed two illustrative examples between backticks, the
            # perimeter-review-guard flagged them as unverifiable assertions.
            # An all-in-codespan word-form pattern is reported display.
            if all(
                _trigger_in_quoted_or_codespan(line, m.start(), m.end() - m.start())
                for m, _ in word_triggers
            ):
                continue
            candidates.append((idx, line))
            continue
        # #15833/#15846: the scope-word test goes through `_has_strong_scope`,
        # NOT a plain substring scan. The whole-word guard already exists and is
        # already used by the two other call sites (l.~1168, l.~1257); this one
        # was never migrated, so it kept matching scope words INSIDE longer
        # words. Two measured misfires, both on a line whose subject is not the
        # PR perimeter at all:
        #   #15833 l.45 "`--dist loadscope`, jamais `load` [...] il est sur
        #     **uniquement** grace a ce groupement" -- 'scope' inside
        #     "loadscope". #12718 added the `(?<![-\w])scope(?![-\w])`
        #     lookbehind to `_has_strong_scope` for exactly this shape.
        #   #15846 l.44 "cette ligne ne peut pas **changer** le comportement de
        #     build" (marker "seulement" earlier on the line) -- 'change'
        #     inside "changer". #11800 added the `\b` boundary to
        #     `_has_strong_scope` for exactly this shape ("inchanges").
        # Both guards were built, tested, and then bypassed here. Same failure
        # family as the "read-only" (#11654) and "pas seulement" (#12547)
        # misfires above: the marker is present, its force is not.
        if _has_exclusivity(low) and _has_strong_scope(low):
            if _markers_all_quoted(line):
                continue  # quoting an exclusivity claim, not making one
            candidates.append((idx, line))
    return candidates


def extract_perimeter_assertions_with_context(text: str) -> list[tuple[str, str]]:
    """#13335: candidates paired with their enclosing paragraph prefix, for
    wrap-invariant classification. Same candidate set as
    extract_perimeter_assertions -- only the context differs."""
    text = _mask_excluded_sections(text)
    return [
        (line, _paragraph_prefix(text, idx))
        for idx, line in _extract_line_candidates(text, masked=True)
    ]


def extract_perimeter_assertions_with_block(text: str, *, _masked: bool = False) -> list[tuple[str, str, str]]:
    """#13791: candidates paired with (paragraph prefix, enclosing paragraph
    BLOCK). The block extends the #13335 prefix to the lines BELOW the
    candidate -- the unit an additive enumeration ("- 1 fichier modifie" /
    "- 1 fichier de test modifie" on two bullets, founder #13736) spans.
    Same candidate set; only the carried context differs."""
    if not _masked:
        text = _mask_excluded_sections(text)
    return [
        (line, _paragraph_prefix(text, idx), _paragraph_block(text, idx))
        for idx, line in _extract_line_candidates(text, masked=True)
    ]


def extract_perimeter_assertions(text: str) -> list[str]:
    """Pull candidate perimeter assertions from review/PR prose.

    Line-based by design: perimeter statements sit on their own line (the
    report template's ``**Fichiers:** N fichiers modifiés``, the founding
    ``**Périmètre** : 2 fichiers twins uniquement, aucune autre
    modification.``). A line is a candidate when it carries a file-count
    claim, or an exclusivity marker AND a strong scope word. Lines with
    neither are not perimeter assertions and are skipped.

    Two citation shapes are skipped (measured on this tool's own PR #11635,
    dogfooded 2026-08-18 -- its evidence table quotes the founding sentence
    and the guard flagged its own PR against its own 4-file list):

    1. **Markdown table rows** (lines starting with ``|``): tables are
       report/summary structures (evidence matrices, status boards); a
       perimeter assertion is prose. The review template's line is a bullet,
       not a cell.
    2. **Candidacy fully quoted**: the trigger that made the line a
       candidate (count claim, or exclusivity markers) sits inside
       ``« ... »`` / ``" ... "`` -- the line quotes someone else's
       assertion instead of making one. One unquoted trigger keeps the line
       live.

    A ``#N`` backlink in the line is NOT an exemption: the founding #11227
    Hermes sentence carries an inline issue ref (#2874) in the same line and
    must stay caught -- a backlink exemption would also be a trivial
    evasion.
    """
    # #13335: core moved to _extract_line_candidates (index-carrying) so the
    # paragraph context can be attached without changing this public shape.
    return [line for _, line in _extract_line_candidates(text)]


def _check_unterminated_fence(text: str) -> bool:
    """Return True iff a fence was opened but never closed before EOF.

    CommonMark renders an unterminated fence to EOF, which is correct
    behaviour at the rendering layer. Downstream of the perimeter scan, it
    is a silent-no-op: every line after the orphan opener is excluded from
    candidacy, and the gate becomes a no-op for the rest of the body. Issue
    #11678 makes this distinction visible: "no candidates found" is no
    longer indistinguishable from "no candidates read". This wraps
    `_fence_line_indices` and discards the index set AND the opener line
    (#11723), keeping the boolean for callers that only need "is there an
    orphan" -- callers that need to localize it read `_fence_line_indices`
    directly.
    """
    _, unterminated = _fence_line_indices(text)
    return unterminated is not None


def _format_signal_explanation(candidates: list[Candidate]) -> str:
    """#11796: the trailing explanation of a SIGNAL block must match the
    composition of the candidates. The original wording printed "assertion
    d'un tiers : a lever par son auteur" UNCONDITIONALLY -- which is wrong
    when every signal is an INCIDENTAL count from the AUTHOR's own body
    (PRs #11786 / #11775): the author cannot "lever" their own incidental
    count, the count is what it is.

    Three shapes:

    - body+incidental only -> the author wrote it, but the count is not a
      perimeter claim (LOCATIVE_PREP, threshold, zero, etc.). Nothing to
      lever; the reviewer notes it.
    - thread only -> a reviewer/bot posted a false perimeter claim. The
      reviewer is the only one who can correct their own review.
    - mixed -> both shapes, each cited with its actual reason.

    FN safety: this function only formats; it does not change which
    candidates are blocking (that's `Candidate.blocking`). A candidate that
    is `blocking=True` never enters `signals` in `main()` -- so by
    construction, every candidate here is either body+incidental or thread.
    """
    has_body_incidental = any(
        c.source == "body" for c in candidates
    )
    has_thread = any(c.source == "thread" for c in candidates)

    if has_body_incidental and not has_thread:
        return (
            "Compte(s) INCIDENTAL du body de l'auteur (inventaire, scan scope, "
            "seuil cite, attestation de zero -- #11712) : pas une assertion "
            "de perimetre. Le reviewer qui merge le considere. Ne tient "
            "pas la PR."
        )
    if has_thread and not has_body_incidental:
        return (
            "Assertion d'un tiers (reviewer ou bot) non editable par "
            "l'auteur : a lever par son auteur (poster une assertion "
            "corrigee). Ne tient pas la PR."
        )
    # Mixed: name both shapes with their actual reason.
    return (
        "Mix : compte(s) INCIDENTAL du body de l'auteur (ci-dessus, pas "
        "une assertion de perimetre) + assertion(s) d'un tiers (a lever "
        "par leur auteur). Ne tient pas la PR."
    )


def _render_carried_note(carried: Optional[CarriedNote]) -> list[str]:
    """#13637 step 1+3: explain the subtracted carried files and surface the
    stale-base signal. A cardinal that changes must say WHY, not move silently
    -- otherwise the defect is displaced, not closed. The stale-base note is
    free signal: API count − propre count is a more direct stale-base indicator
    than `base-stale-14d`."""
    if carried is None or not carried.charries:
        return []
    m = len(carried.charries)
    age = carried.base_age_hours
    if age is not None:
        age_txt = f"~{age} h" if age < 48 else f"~{age // 24} j"
        note = f"  — dont {m} charrié(s) d'une base vieille de {age_txt}, non compté(s)"
    else:
        note = f"  — dont {m} charrié(s) de main, non compté(s)"
    lines = [note]
    lines.append(
        "  — charrié(s) de main (la tête est déjà d'accord avec main, la PR ne les "
        "modifie pas) : " + ", ".join(f["path"] for f in carried.charries)
    )
    lines.append(
        "  -> STALE-BASE : l'écart liste API − périmètre propre ("
        f"{m}) signale une base en retard sur un main actif ; la liste effective "
        "ci-dessus ne compte que les fichiers que la PR modifie réellement."
    )
    return lines


def format_report(report: Report, assertion: Optional[str], carried: Optional[CarriedNote] = None) -> str:
    # Default to the field the report carries; an explicit override lets callers
    # display a partition they computed themselves (e.g. in tests).
    if carried is None:
        carried = report.carried
    lines = []
    head = f"Périmètre effectif : {len(report.files)} fichier(s)"
    lines.append(head)
    lines.extend(_render_carried_note(carried))
    for f in sorted(report.files, key=lambda x: x["path"]):
        lines.append(f"  {f.get('additions', '?')}+/{f.get('deletions', '?')}-  {f['path']}")
    wf = [f for f in report.files if f["path"].startswith(WORKFLOW_PREFIX)]
    lines.append("")
    if wf:
        lines.append("WORKFLOWS CI TOUCHÉS (s'appliquent à toutes les PRs suivantes) :")
        for f in wf:
            lines.append(f"  - {f['path']}")
    else:
        lines.append("Workflows CI touchés : aucun.")
    lines.append("")
    if report.moves:
        lines.append("MOUVEMENTS DE BASELINE / SEUIL :")
        lines.extend(m.render() for m in report.moves)
    else:
        lines.append("Mouvements de baseline/seuil : aucun.")
    if assertion:
        lines.append("")
        lines.append(f"Assertion confrontée : « {assertion} »")
        if report.problems:
            lines.append("ÉCARTS :")
            lines.extend(f"  !! {p}" for p in report.problems)
        else:
            lines.append("Assertion cohérente avec la liste effective.")
    return "\n".join(lines)


def _run_gh_rc(args: list[str]) -> tuple[int, str, str]:
    """Run ``gh`` and return ``(returncode, stdout, stderr)`` without exiting.

    Callers that must inspect a failure (rather than lose the guard to it)
    use this; ``_run_gh`` keeps the fail-closed past behaviour for everything
    else.
    """
    gh = shutil.which("gh")
    if not gh:
        print("gh introuvable", file=sys.stderr)
        sys.exit(2)
    proc = subprocess.run(
        [gh, *args], capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    return proc.returncode, proc.stdout, proc.stderr


# Signatures of a TRANSIENT, positively recognised `gh` transport failure.
#
# The budget is shared by account, so a fleet burst exhausts it for every
# caller at once (measured 2026-09-21: four `perimeter review guard` runs on
# four distinct heads in three hours, all refused). `#17229` measured the
# `user ID` spelling and the `installation` one, this file's runs the
# `site ID installation` one -- one regex covers the three.
#
# NARROW ON PURPOSE. Only a recognised signature downgrades; any other `gh`
# failure stays fail-closed (exit 2). A guard that downgrades on "something
# went wrong" is indistinguishable from a disarmed guard.
_TRANSIENT_GH_SIGNATURES = (
    re.compile(r"API rate limit (?:already )?exceeded", re.IGNORECASE),
)


def _is_transient_gh_failure(stderr: str) -> bool:
    """True when ``stderr`` PROVES a transient transport failure.

    Proves, not suspects: an unrecognised failure must not downgrade, or the
    fail-closed contract documented on ``_run_gh_rc`` silently disappears.
    """
    return any(p.search(stderr or "") for p in _TRANSIENT_GH_SIGNATURES)


# Signature of a `gh` RENDERING refusal -- NOT a transport failure.
#
# Newer `gh` refuses to PRINT a diff whose payload carries terminal escape
# sequences ("the diff contains terminal escape sequences; pass
# --allow-escape-sequences to output it anyway"). One committed artefact
# carrying ANSI colour codes is enough to trigger it -- measured 2026-10-29
# on #22341: 11 ESC bytes in the diff, all of them from a captured CI log
# (`scripts/results/3d_enveloppe_8go/traces/3d02-enveloppe.log`, a raw
# papermill trace kept as evidence).
#
# The refusal is a limit of the RENDERER: the diff exists, GitHub computes
# it, and the very same bytes are readable over a transport that has no
# renderer. Treating that refusal like an unreadable PR made the guard
# answer "PERIMETRE NON MESURABLE" on a PR whose perimeter it could read
# perfectly well -- an UNKNOWN verdict produced by a PRINTING limit.
#
# NARROW ON PURPOSE, like the transient signatures above: only this
# recognised signature opens a fallback transport. Every other `gh pr diff`
# failure stays fail-closed (exit 2).
_ESCAPE_SEQUENCE_GH_SIGNATURE = re.compile(
    r"contains terminal escape sequences", re.IGNORECASE
)


# Signature of a `gh pr diff` SIZE refusal -- the sibling of the 300-FILE cap
# handled in `_pr_diff_text` (#14911), on the SIZE axis.
#
# GitHub refuses to COMPUTE a diff that exceeds its size budget and answers
# `HTTP 406: PullRequest.diff too_large` -- measured 2026-11-07 on #24992, whose
# full patch was 20 988 lines, over the 20 000-line budget of the REST diff.
#
# The two caps were treated ASYMMETRICALLY: the file-count cap returned an
# empty diff + a warning (the guard continued), the size cap fell through to
# `sys.exit(2)` ("PERIMETRE NON MESURABLE") -- so the guard LOST a measurement
# it could make by another route. The blocking perimeter checks read the
# paginated `/pulls/<pr>/files` list, which carries no size cap; the unified
# diff only serves baseline-move detection, which is ADVISORY (it never blocks
# in `--scan-thread`, the CI wiring). Losing it costs the reader one line of
# context, not a verdict.
#
# NARROW ON PURPOSE, like its siblings: only these recognised signatures
# degrade to an empty diff. Every other `gh pr diff` failure stays
# fail-closed (exit 2).
_DIFF_SIZE_CAP_SIGNATURES = (
    "too_large",
    "diff too large",
    "diff is too large",
    "exceeded the maximum diff size",
)


# Signature of a `gh pr diff` COMPUTATION refusal -- the third member of the
# family, after the 300-FILE cap (#14911) and the SIZE cap (#25085).
#
# GitHub declines to COMPUTE the diff at all and answers
# `HTTP 422: Server Error: Sorry, this diff is taking too long to generate`,
# with `PullRequest.diff not_available` in the payload -- measured 2026-11-27
# on #28393 (97 files, 30 audio notebooks renamed, base64 outputs sitting on
# single lines of 850 KB to 3.84 MB; blobs up to 23.5 MB). The SAME command
# surfaces under a second spelling on a runner (`stream error: stream ID 3;
# CANCEL; received from peer`): three attempts, two heads, same refusal, so a
# mere re-run does not lift it.
#
# The refusal says nothing about the PERIMETER: `GET /pulls/N/files` returned
# all 97 files in 0.9 s while the diff was still refused. The blocking
# perimeter checks read that paginated list; the unified diff only serves the
# baseline-move detection, which is ADVISORY in `--scan-thread` (the CI
# wiring, l.2876). So the guard degrades exactly like its two siblings instead
# of answering "PERIMETRE NON MESURABLE" on a PR whose perimeter it reads
# perfectly well.
#
# The TRANSPORT spelling is deliberately NOT recognised: `stream error ...
# CANCEL; received from peer` names the stream that closed, not the failure
# that closed it -- it can carry this refusal or another one, and recognising
# it would widen the net past what was measured.
_DIFF_TIME_CAP_SIGNATURES = (
    "is taking too long to generate",
    "PullRequest.diff not_available",
)


def _exit_unmeasurable(reason: str) -> None:
    """Exit with the non-measurable verdict, mirroring ``#14292``.

    An unreadable PR is the ABSENCE of measurement, not a measurement of
    zero: confronting a body count against a read that never happened can
    only fabricate a verdict. ``#14576`` ratified exactly this consequence
    for the EMPTY-list cause (verdict named, exit 0, detection kept visible);
    a refused read is the same absence by a different cause, so it takes the
    same consequence. Printing it as "your assertion contradicts your files"
    (what the workflow wrapper used to do with any non-zero code) sends the
    author to debug a defect that was never measured.
    """
    print("")
    print(f"PERIMETRE NON MESURABLE: {reason}")
    print("  -> verdict UNKNOWN, pas une contradiction de perimetre ;")
    print("     aucune assertion n'a ete confrontee (lecture refusee).")
    sys.exit(0)


def _run_gh(args: list[str]) -> str:
    rc, stdout, stderr = _run_gh_rc(args)
    if rc != 0:
        print(f"gh error: {stderr.strip()[:400]}", file=sys.stderr)
        if _is_transient_gh_failure(stderr):
            _exit_unmeasurable(
                "le budget d'API GitHub est epuise (lecture refusee, "
                "aucune mesure effectuee)"
            )
        sys.exit(2)
    return stdout


def _pr_diff_text(pr: int) -> str:
    """The PR unified diff, for baseline-move detection only.

    ``gh pr diff`` asks GitHub to compute the whole diff, which is capped at
    300 files (HTTP 406) -- a hard crash on legitimate large PRs such as a
    data migration that touches >1000 registry files (#14911). Baseline moves
    are ADVISORY (they never block in ``--scan-thread``, the CI wiring): when
    the diff is unavailable because of the size cap we return an empty diff
    (moves == []) and warn -- the blocking perimeter checks run off the
    paginated ``/pulls/<pr>/files`` list, which has no such cap and is
    unaffected. Any other ``gh pr diff`` failure stays fail-closed.

    The SIZE cap is the sibling of the file-count cap, and is degraded the same
    way (#25085): GitHub refuses to compute a diff beyond its size budget
    (``HTTP 406: PullRequest.diff too_large`` -- measured 2026-11-07 on
    #24992, 20 988 lines), and the guard used to answer "PERIMETRE NON
    MESURABLE" on a PR whose perimeter it could read perfectly well through
    the paginated file list. Only the advisory baseline-move detection is lost,
    and the warning says so.

    The COMPUTATION refusal is the third member of the family, degraded the
    same way (#28874): GitHub declines to compute the diff at all and answers
    ``HTTP 422: this diff is taking too long to generate`` /
    ``PullRequest.diff not_available`` -- measured 2026-11-27 on #28393, where
    ``/pulls/28393/files`` returned all 97 files in 0.9 s. A re-run does not
    lift it (three attempts, two heads). Its transport-level spelling
    (``stream error ... CANCEL``) is left unrecognised on purpose: see
    ``_DIFF_TIME_CAP_SIGNATURES``.

    One failure is a RENDERING refusal, not an unreadable diff: a payload
    carrying terminal escape sequences (ANSI colour codes inside a committed
    artefact -- measured 2026-10-29 on #22341). The bytes are readable over a
    transport that has no renderer, so the measurement is retried there
    instead of being declared impossible (#22341).
    """
    rc, stdout, stderr = _run_gh_rc(["pr", "diff", str(pr)])
    if rc == 0:
        return stdout
    if "maximum number of files" in (stderr or ""):
        print(
            f"::warning::gh pr diff {pr} indisponible (diff > 300 fichiers) : "
            "detection des baseline-moves retractee a vide ; le perimetre est lu "
            f"via /pulls/{pr}/files pagine (sans ce plafond).",
            file=sys.stderr,
        )
        return ""
    if any(sig in (stderr or "") for sig in _DIFF_SIZE_CAP_SIGNATURES):
        print(
            f"::warning::gh pr diff {pr} indisponible (diff au-dela du plafond de "
            "TAILLE de l'API) : detection des baseline-moves retractee a vide ; "
            f"le perimetre est lu via /pulls/{pr}/files pagine (sans ce plafond).",
            file=sys.stderr,
        )
        return ""
    if any(sig in (stderr or "") for sig in _DIFF_TIME_CAP_SIGNATURES):
        print(
            f"::warning::gh pr diff {pr} indisponible (GitHub a refuse de "
            "CALCULER le diff) : detection des baseline-moves retractee a vide ; "
            f"le perimetre est lu via /pulls/{pr}/files pagine (la liste des "
            "fichiers reste lisible et sans ce plafond).",
            file=sys.stderr,
        )
        return ""
    if _ESCAPE_SEQUENCE_GH_SIGNATURE.search(stderr or ""):
        diff = _pr_diff_text_without_renderer(pr)
        if diff is not None:
            print(
                f"::warning::gh pr diff {pr} refuse d'imprimer un diff porte par des "
                "sequences d'echappement ; diff relu par un transport sans rendu.",
                file=sys.stderr,
            )
            return diff
    print(f"gh error: {(stderr or '').strip()[:400]}", file=sys.stderr)
    if _is_transient_gh_failure(stderr):
        _exit_unmeasurable(
            "le budget d'API GitHub est epuise pendant la lecture du diff "
            "(aucune mesure effectuee)"
        )
    sys.exit(2)


def _pr_diff_text_without_renderer(pr: int) -> Optional[str]:
    """The same unified diff, over transports that have NO renderer.

    Two of them, in order:

    1. ``gh pr diff --allow-escape-sequences`` -- the flag newer ``gh``
       offers for exactly this refusal. Older ``gh`` does not know it and
       answers "unknown flag", which is a miss, not a failure.
    2. ``gh api repos/<owner>/<repo>/pulls/<pr>`` with the diff Accept
       header -- the raw unified diff, no ``pr diff`` renderer.

       Whether THAT transport needs ``--allow-escape-sequences`` depends
       on the ``gh`` version, and both cases are measured (2026-10-29,
       #22341) rather than assumed:

       - ``gh`` 2.102.0 (new, the CI runner): refuses the API call too
         ("the response contains terminal escape sequences; pass
         --allow-escape-sequences to output it anyway") and honours the
         same flag -- with it, rc=0 and a diff byte-identical to
         transport 1;
       - ``gh`` 2.83.2 (old): does NOT know the flag ("unknown flag"),
         but does NOT refuse either -- the flag-less API call returns
         rc=0 with the 69 672-byte diff and its 11 ESC bytes.

       So the flag is tried FIRST (new ``gh``), and the flag-less call
       is the fallback for an old ``gh`` that answers "unknown flag" --
       a MISS, not a failure, exactly like transport 1.

    Returns None when every transport misses: the caller then keeps the
    fail-closed verdict (exit 2) it would have had without this function.
    """
    attempts = [["pr", "diff", "--allow-escape-sequences", str(pr)]]
    try:
        repo = json.loads(
            _run_gh(["repo", "view", "--json", "nameWithOwner"])
        )["nameWithOwner"]
    except (SystemExit, ValueError, KeyError, TypeError):
        repo = None
    if repo:
        api_base = [
            "api",
            f"repos/{repo}/pulls/{pr}",
            "-H",
            "Accept: application/vnd.github.v3.diff",
        ]
        attempts.append([*api_base, "--allow-escape-sequences"])
        attempts.append(list(api_base))
    for args in attempts:
        rc, stdout, stderr = _run_gh_rc(args)
        if rc == 0:
            return stdout
        print(
            f"gh error ({' '.join(args[:3])}): {(stderr or '').strip()[:200]}",
            file=sys.stderr,
        )
    return None


def _normalize_rest_files(items: list[dict]) -> list[dict]:
    """Map REST pulls/files items onto the ``path``/``additions``/``deletions``
    shape the rest of the guard reads (``gh pr view --json files`` field names)."""
    return [
        {
            "path": it.get("filename"),
            "additions": it.get("additions"),
            "deletions": it.get("deletions"),
        }
        for it in (items or [])
    ]


def _branch_ref_exists(ref: str) -> bool:
    """True when ``ref`` (e.g. ``origin/main``) resolves locally."""
    proc = subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", ref],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    return proc.returncode == 0


def _pr_head_sha(pr: int) -> Optional[str]:
    try:
        return json.loads(_run_gh(["pr", "view", str(pr), "--json", "headRefOid"]))["headRefOid"]
    except SystemExit:
        return None


def _pr_base_ref(pr: int) -> Optional[str]:
    try:
        return json.loads(_run_gh(["pr", "view", str(pr), "--json", "baseRefName"]))["baseRefName"]
    except SystemExit:
        return None


def _resolve_base_pair(pr: int) -> tuple[Optional[str], Optional[str]]:
    """Return (head_sha, base_ref) or (None, None). ``base_ref`` is the local
    ``origin/<baseRefName>``, fetched if the checkout lacks it (a PR runner
    checks out the merge ref but may not have the base branch fetched)."""
    head = _pr_head_sha(pr)
    base = _pr_base_ref(pr)
    if not head or not base:
        return None, None
    ref = f"origin/{base}"
    if not _branch_ref_exists(ref):
        subprocess.run(
            ["git", "fetch", "origin", base],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if not _branch_ref_exists(ref):
            return None, None
    return head, ref


def _base_age_hours(base_ref: str, head: str) -> Optional[int]:
    """Age in whole hours of the branch's divergence point from main (the
    merge-base date). None when unresolvable -- the carried note then omits the
    age rather than inventing one."""
    mb = subprocess.run(
        ["git", "merge-base", base_ref, head],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if mb.returncode != 0 or not mb.stdout.strip():
        return None
    d = subprocess.run(
        ["git", "show", "-s", "--format=%ct", mb.stdout.strip()],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if d.returncode != 0 or not d.stdout.strip():
        return None
    try:
        ts = int(d.stdout.strip())
    except ValueError:
        return None
    return max(0, (int(time.time()) - ts)) // 3600


def _decode_nul_paths(raw: bytes) -> set[str]:
    """Decode ``git ... --name-only -z`` output without quotePath escaping.

    Git's line-oriented output quotes non-ASCII paths when ``core.quotePath`` is
    enabled (the Linux default). Comparing those escaped lines with UTF-8 paths
    returned by the GitHub API wrongly classifies the files as carried from
    main. NUL-delimited output preserves the path bytes; invalid UTF-8 is an
    error so the caller can retain every API path via its fail-safe.
    """
    if not raw:
        return set()
    return {
        item.decode("utf-8")
        for item in raw.split(b"\0")
        if item
    }


# #28843 : Windows borne la ligne de commande de CreateProcess a 32 767
# caracteres. Au-dela, Popen leve OSError (WinError 206) AVANT tout code de
# retour : la liste des chemins d'une PR de renommage (~360 fichiers suffisent,
# mesuree a 46 718 caracteres sur 508 chemins) rendait donc l'organe inutilisable
# sur un siege Windows. Budget sous la limite, avec la marge des prefixes.
_PATHSPEC_BUDGET_WINDOWS = 30_000
_DIFF_PATHSPEC_PREFIX = ["git", "diff", "--name-only", "-z"]


def _chunk_pathspecs(base_ref: str, head: str, paths: list[str], budget: int) -> list[list[str]]:
    """#28843: split ``paths`` into chunks whose command line stays under ``budget``.

    ``subprocess.list2cmdline`` is the function ``Popen`` applies itself on
    Windows, so the measured length is the one the kernel sees. A single path
    longer than the budget stays alone in its chunk: the caller's ``OSError``
    fail-safe then covers it rather than silently dropping it.
    """
    prefix = _DIFF_PATHSPEC_PREFIX + [base_ref, head, "--"]
    chunks: list[list[str]] = []
    current: list[str] = []
    for path in paths:
        if current and len(subprocess.list2cmdline(prefix + current + [path])) > budget:
            chunks.append(current)
            current = [path]
        else:
            current.append(path)
    if current:
        chunks.append(current)
    return chunks


def _changed_paths(base_ref: str, head: str, paths: list[str]) -> Optional[set[str]]:
    """#28843: union of ``git diff --name-only -z`` over command-line-sized chunks.

    None on any failure (git error, ``OSError`` from an over-long command line,
    undecodable output) so the caller keeps its documented fail-safe.
    """
    if sys.platform == "win32":
        chunks = _chunk_pathspecs(base_ref, head, paths, _PATHSPEC_BUDGET_WINDOWS)
    else:
        chunks = [paths]
    changed: set[str] = set()
    try:
        for chunk in chunks:
            proc = subprocess.run(
                _DIFF_PATHSPEC_PREFIX + [base_ref, head, "--"] + chunk,
                capture_output=True,
            )
            if proc.returncode != 0:
                return None
            changed |= _decode_nul_paths(proc.stdout)
    except (OSError, UnicodeDecodeError):
        return None
    return changed


def _classify_carried(pr: int, files: list[dict]) -> CarriedNote:
    """#13637: partition ``files`` (the API list) into the PR's own contribution
    and the carried files.

    GitHub's ``/pulls/N/files`` diffs the base tip -> head, so a branch that
    merged ``main`` has ``main``'s own changes attributed to it (#13601: 04-7
    showed as ``+2708/-2708`` although the PR did not touch it). A file is the
    PR's OWN work iff the head differs from main on it; ``git diff
    origin/<base> <head> -- p`` empty => carried.

    Fail-safe: on any resolution failure (base ref unfetchable, head unknown,
    git error, ``OSError`` raised by an over-long command line) returns an
    empty ``charries`` -- no file is ever wrongly excluded, the fallback is the
    pre-fix behaviour. The pathspec list is chunked on Windows so that a large
    PR is measured instead of falling back (#28843).
    """
    if not files:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    head, base_ref = _resolve_base_pair(pr)
    if not head:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    api_paths = sorted({f["path"] for f in files if f.get("path")})
    if not api_paths:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    changed = _changed_paths(base_ref, head, api_paths)
    if changed is None:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    carried = set(api_paths) - changed
    propres, charries = partition_propres(files, carried)
    return CarriedNote(
        propres=propres, charries=charries, base_age_hours=_base_age_hours(base_ref, head)
    )


def is_pr_own_file(pr: int, path: str, head: Optional[str] = None, base_ref: str = "origin/main") -> Optional[bool]:
    """#13637 step 2: the exposed callable predicate.

    True when ``path`` is the PR's OWN contribution (the head differs from main
    on it); False when carried (the head already agrees with main -- main
    changed it and the branch merged it); None when the predicate cannot be
    resolved. This is what collision checks re-implement by hand on
    ``--json files`` today; call this instead.
    """
    if head is None:
        head = _pr_head_sha(pr)
    if head is None:
        return None
    if not _branch_ref_exists(base_ref):
        refreshed = _resolve_base_pair(pr)
        if parsed := refreshed[1]:
            base_ref = parsed
        else:
            return None
    proc = subprocess.run(
        ["git", "diff", "--quiet", base_ref, head, "--", path],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode == 1:
        return True
    if proc.returncode == 0:
        return False
    return None


def unmeasurable_perimeter(
    files: list[dict], carried: Optional[CarriedNote]
) -> Optional[str]:
    """#14292: when the effective file list is EMPTY, no count can be true.

    An empty list is the ABSENCE of measurement (closed/emptied PR, base that
    absorbed the whole diff), not a measurement of zero -- confronting body
    counts against it can only fabricate a verdict (#11956's honest "5
    fichiers" failed against a non-measurement). Distinguishes the two causes
    `_classify_carried` already separates:

    - the API list itself is empty (PR fermée/vidée, base qui a tout absorbé);
    - the API list is NOT empty but every file is carried from main
      (``carried.charries`` non-empty, ``propres == []``) -- the STALE-BASE
      extreme.

    Returns the reason when unmeasurable, None when the perimeter is
    measurable (negative control: a real list never yields a reason).
    """
    if files:
        return None
    if carried is not None and carried.charries:
        return (
            "liste API non vide mais tout charrié de main (périmètre propre vide, "
            "cf. STALE-BASE) : la tête est déjà d'accord avec main sur chaque fichier"
        )
    return (
        "liste API vide (PR fermée ou vidée, base qui a tout absorbé) : "
        "aucune confrontation de compte n'est possible"
    )


def fetch_report(pr: int) -> Report:
    # ``gh pr view --json files`` caps at 100 entries (single page), so the
    # guard used to confront bodies against a TRUNCATED list on >100-file PRs:
    # #13357 carries 148 real files, the capped list read 100, and the honest
    # body count failed against the truncation -- an unwinnable guard. The
    # REST endpoint paginates; ``--paginate`` without ``-q`` merges the pages
    # into one JSON array (same pattern as candidate_delivered.py, #10488).
    repo = json.loads(
        _run_gh(["repo", "view", "--json", "nameWithOwner"])
    )["nameWithOwner"]
    items = json.loads(_run_gh([
        "api", f"repos/{repo}/pulls/{pr}/files", "--paginate",
    ]))
    files = _normalize_rest_files(items)
    # #13637: subtract files carried from a stale main the branch merged. The
    # effective perimeter is the PR's OWN contribution. A cardinal that changes
    # is explained in the rendered output (see _render_carried_note), not
    # silently masked.
    carried = _classify_carried(pr, files)
    if carried.charries:
        files = carried.propres
    diff = _pr_diff_text(pr)
    return Report(files=files, moves=extract_baseline_moves(diff), carried=carried)


def fetch_review_thread(pr: int) -> list[dict]:
    """PR body + top-level review bodies -- the surfaces that carry perimeter assertions.

    Inline review comments are deliberately not scanned (v1): the perimeter
    statement lives in the review body or the PR body. ``gh pr view --json
    reviews`` returns the review objects with body/state/author.

    Each item carries ``source`` -- "body" or "thread" -- which decides whether
    a false assertion BLOCKS or merely SIGNALS (#11648-b2), and ``ts`` so that
    an author's later assertion can supersede their earlier one (#11648-b1).
    """
    meta = json.loads(
        _run_gh(["pr", "view", str(pr), "--json", "body,reviews,author"])
    )
    pr_author = (meta.get("author") or {}).get("login", "pr-author")
    items: list[dict] = [{
        "kind": "PR body",
        "author": pr_author,
        "body": meta.get("body") or "",
        "source": "body",
        "ts": "",
    }]
    for rv in meta.get("reviews") or []:
        items.append({
            "kind": f"review ({rv.get('state')})",
            "author": rv.get("author", {}).get("login", "?"),
            "body": rv.get("body") or "",
            "source": "thread",
            "ts": rv.get("submittedAt") or "",
        })
    return items


def _first_confrontable_count(text: str) -> Optional[int]:
    """The count `check_assertion` would confront for this text: the first
    non-zero file-count claim outside fences (None when there is none)."""
    scan_target = _fence_mask(text)
    mm = next(
        (m for m in COUNT_CLAIM.finditer(scan_target) if int(m.group(1)) != 0),
        None,
    )
    return int(mm.group(1)) if mm else None


# A count-mismatch problem starts with this prefix (the wording is ours, in
# check_assertion). Used by the #11985 body-level downgrade to reclassify ONLY
# count mismatches -- exclusivity violations (#11268-2) and unverifiable
# wordings keep their blocking force in every case.
COUNT_MISMATCH_PREFIX = "l'assertion pretend"


def is_downgradable_mismatch(cand: "Candidate", problem: str) -> bool:
    """#11985 regle 1: a blocking count-mismatch from a body that ALSO
    declares the effective count elsewhere is reclassified to SIGNAL. The
    rule never disarms: it fires only on count mismatches (never on the
    #11268-2 workflow criterion) and only when a DECLARATIVE candidate of the
    same body states the effective count -- an incidental scan scope carrying
    the right number by coincidence does not validate a wrong header."""
    return (
        cand.blocking
        and cand.body_declares_effective_count
        and problem.startswith(COUNT_MISMATCH_PREFIX)
    )


@dataclass
class Candidate:
    """One perimeter assertion, with what decides its consequence."""

    text: str
    kind: str
    author: str
    source: str  # "body" (author-controlled -> blocking) | "thread" (signal)
    ts: str = ""
    # #11985 regle 1: True when the SAME body carries another, DECLARATIVE
    # candidate whose count EQUALS the effective file count. The body then
    # asserts its perimeter correctly somewhere; its other count mismatches
    # (atomicity arguments, produced artifacts, scan residues) are reclassified
    # from blocking to signal by the caller. Filled by `select_candidates`
    # when given `n_files`; the `blocking` property below is untouched.
    body_declares_effective_count: bool = False
    # #13335: enclosing paragraph prefix (see _paragraph_prefix), filled by
    # select_candidates from the full body text. Feeds only the
    # MEASUREMENT_ANTECEDENT exemption -- wrap-invariance of the verdict.
    context: str = ""
    # #13791: enclosing paragraph BLOCK (see _paragraph_block) -- prefix +
    # line + the contiguous lines below. Feeds only the additive-enumeration
    # confrontation in check_assertion: an enumeration spanning two bullets
    # sums across the block, not the single line.
    block: str = ""
    # #13946: the full body text -- the hors-scope forecast line and the
    # positive perimeter declaration can sit in DIFFERENT paragraphs (the
    # forecast annotates « (hors scope PR) », the perimeter names
    # « touche N » elsewhere), and the block is then useless for the
    # cross-paragraph scan. Filled by select_candidates when given
    # ``n_files``; consumed only by the ``_first_touche_n`` fallback
    # inside check_assertion.
    body_text: str = ""

    @property
    def blocking(self) -> bool:
        """Only the PR body blocks.

        #11648-b2: a gate blocks on what its target can fix. The PR author owns
        the body and can edit it -- and since #11654 an edit re-triggers the
        workflow, so the green is reachable. A third-party review is NOT
        editable by the author, and a COMMENTED review cannot even be
        dismissed (dismissal applies to APPROVED/CHANGES_REQUESTED only), so
        blocking there leaves no lever at all -- measured on #11642 and #11646.

        #11712: an INCIDENTAL count from the body does not block either --
        inventory ("22 fichiers MP3"), scan scope ("grep ... sur 73 fichiers"),
        cited threshold ("< 15 fichiers") or zero-attestation ("0 fichier
        machine-path"). It stays extracted, confronted and printed as a
        SIGNAL; only the exit code moved (the #11648 path). 11/120 PRs
        carried >= 2 distinct counts, making a red guaranteed regardless
        of the real perimeter.
        """
        return self.source == "body" and not _is_incidental_assertion(
            self.text, self.context
        )


def select_candidates(
    items: list[dict], n_files: Optional[int] = None
) -> tuple[list[Candidate], int | None]:
    """Extract assertions, keeping only each thread author's LAST ones.

    #11648-b1 (supersession). The founding measurement: on #11646 the guard
    confronted three assertions, two of which their own author had already
    corrected -- ai-01 said "5 fichiers" at 14:29 then "7" (correct) at 14:48,
    and the stale one still held the PR red. An author who corrects themselves
    must extinguish their own red; that is the one lever that acts only on
    oneself, so it is safe to grant.

    "Last" means the most recent review of that author which actually carries
    an assertion -- a later review that says nothing about the perimeter is
    silence, not a retraction. The PR body is never superseded: there is only
    one of it, and it is always the current text.

    Returns (candidates, orphan_opener_line). The latter is the 0-based line
    index of the FIRST body-scanning-order body that had a fence opened but
    never closed before EOF (None when every body is clean) -- the
    silent-no-op shape #11678 measured on #11675/serde, localized per #11723.
    The flag does NOT change the gate's verdict (CommonMark-fence-to-EOF is
    correct rendering); it makes the false-negative shadow visible to the
    reviewer AND actionable (the author is told which line to close).

    #11985 regle 1: when `n_files` is given, each body's candidates get
    `body_declares_effective_count` set iff a DECLARATIVE (non-incidental)
    candidate of that same body states the effective count. The body then
    asserts its perimeter correctly somewhere, and the caller reclassifies
    that body's other count mismatches as signals.
    """
    body_items = [i for i in items if i.get("source") != "thread"]
    thread_items = [i for i in items if i.get("source") == "thread"]

    out: list[Candidate] = []
    orphan_opener: int | None = None
    for item in body_items:
        body = item["body"]
        if orphan_opener is None:
            _, opener = _fence_line_indices(body)
            if opener is not None:
                orphan_opener = opener
        masked_body = _mask_excluded_sections(body)
        body_candidates = [
            Candidate(
                text, item["kind"], item["author"], "body",
                context=ctx, block=blk, body_text=masked_body,
            )
            for text, ctx, blk in extract_perimeter_assertions_with_block(masked_body, _masked=True)
        ]
        if n_files is not None and any(
            not _is_incidental_assertion(c.text, c.context)
            and _first_confrontable_count(c.text) == n_files
            for c in body_candidates
        ):
            for c in body_candidates:
                c.body_declares_effective_count = True
        # #11985 / #12024 rule 1 word-form extension: a body can declare its
        # perimeter with a spelled-out cardinal ("trois fichiers", "five
        # files"). The numeric scan above misses this entirely (false
        # negative: a PR body that says "Trois fichiers (+184/-3)" never
        # gets body_declares_effective_count set). Mirror the numeric check
        # for COUNT_WORDS (closed list FR/EN cardinals 1-10 -- see line ~98
        # rationale).
        if n_files is not None and not any(
            c.body_declares_effective_count for c in body_candidates
        ):
            for word, n, pat in WORD_FORM_TRIGGERS:
                if n != n_files:
                    continue
                if any(
                    not _is_incidental_assertion(c.text, c.context)
                    and pat.search(c.text)
                    for c in body_candidates
                ):
                    for c in body_candidates:
                        c.body_declares_effective_count = True
                    break
        out.extend(body_candidates)

    # Per thread author, keep the latest assertion-carrying review.
    latest: dict[str, tuple[str, int, dict, list[str]]] = {}
    for pos, item in enumerate(thread_items):
        body = item["body"]
        found = extract_perimeter_assertions(body)
        if not found:
            continue
        author = item["author"]
        key = (item.get("ts") or "", pos)
        if author not in latest or key > (latest[author][0], latest[author][1]):
            latest[author] = (key[0], key[1], item, found)

    for author in sorted(latest):
        _, _, item, found = latest[author]
        for text in found:
            out.append(
                Candidate(text, item["kind"], author, "thread", item.get("ts") or "")
            )
    return out, orphan_opener


def main() -> int:
    ap = argparse.ArgumentParser(description="Perimeter truth-source for PR reviews (#11268)")
    ap.add_argument("pr", type=int, help="PR number")
    ap.add_argument("--assert", dest="assertion", help="draft perimeter assertion to confront")
    ap.add_argument(
        "--scan-thread",
        action="store_true",
        help="scan the PR body + top-level reviews for perimeter assertions and "
             "confront each with the effective file list (the wiring that makes "
             "a false assertion -- #11227's '2 fichiers twins uniquement' -- "
             "impossible to leave unblocked, #11268-4). Baseline moves are "
             "reported with direction but do NOT block here: the output names "
             "them and the reviewer applies CHANGES_REQUESTED on unjustified "
             "loosening.",
    )
    ap.add_argument(
        "--baseline-justified",
        dest="justified",
        help="written justification accepting a LOOSEN move (else exit 1)",
    )
    args = ap.parse_args()

    report = fetch_report(args.pr)
    if args.assertion:
        report.problems.extend(check_assertion(report.files, args.assertion))
    signals: list[str] = []
    orphan_opener: int | None = None
    if args.scan_thread:
        candidates, body_orphan = select_candidates(
            fetch_review_thread(args.pr), n_files=len(report.files)
        )
        if body_orphan is not None:
            orphan_opener = body_orphan
        for cand in candidates:
            # #13946: pass the candidate's full body text as ``body_hint``
            # so the « touche N » fallback can search across paragraphs --
            # the perimeter declaration often sits in a SEPARATE paragraph
            # from the hors-scope forecast the body uses to disambiguate.
            # The fallback is only consulted when COUNT_CLAIM + word-form
            # fall through after the hors-scope filter.
            for p in check_assertion(
                report.files, cand.text, block=cand.block, body_hint=cand.body_text
            ):
                line = f"[{cand.kind} / {cand.author}] {p}"
                # Every catch stays visible either way -- the detector is not
                # disarmed, only its consequence is placed where it can be
                # acted on (#11648). #11985 regle 1: a count mismatch from a
                # body that declares the effective count elsewhere is a
                # signal, not a block -- the body asserts its perimeter
                # correctly; the mismatched count denotes another object
                # (atomicity argument, produced artifact, scan residue).
                if cand.blocking and not is_downgradable_mismatch(cand, p):
                    report.problems.append(line)
                else:
                    signals.append(line)

    # #14292: an EMPTY effective list is the absence of measurement, not a
    # zero. Count problems confronting a body against it are fabricated --
    # reclassify them as signals (the detection stays visible, only the exit
    # code moves -- same safety order as #11985/#11712).
    unmeasurable = unmeasurable_perimeter(report.files, report.carried)
    if unmeasurable:
        signals.extend(report.problems)
        report.problems = []

    blocking = list(report.problems)
    if not args.justified and not args.scan_thread:
        for m in report.moves:
            if m.direction == "LOOSEN":
                blocking.append(
                    f"desserrement de {m.key} ({m.old} -> {m.new}) sans --baseline-justified "
                    "=> CHANGES_REQUESTED sauf justification ecrite dans la PR (#11268-3)"
                )

    print(format_report(report, args.assertion))
    if unmeasurable:
        print("")
        print(f"PERIMETRE NON MESURABLE: {unmeasurable}")
        print("  -> les comptes du body restent visibles sous SIGNAL ci-dessous ;")
        print("     seule la consequence bouge, pas la detection (#14292).")
    if signals:
        print("")
        print("SIGNAL (non bloquant -- assertion d'un tiers non editable par l'auteur,")
        print("        ou compte INCIDENTAL du body : inventaire, perimetre de scan,")
        print("        seuil cite, attestation de zero -- #11712) :")
        for sg in signals:
            print(f"  ~~ {sg}")
        # #11796: the trailing explanation must match the composition of the
        # signals. All body+incidental -> "not a perimeter claim, just a
        # note"; all thread -> "tier to correct"; mixed -> both. The old
        # blanket phrase was wrong for the all-body case (#11786 / #11775).
        # #14292: candidates n'existe que sous --scan-thread ; la voie
        # --assert d'une PR non mesurable produit des signals sans lui.
        if args.scan_thread:
            print(f"  -> {_format_signal_explanation(candidates)}")
    if orphan_opener is not None:
        # #11678: the body scanned had an unterminated fence. CommonMark
        # renders it to EOF (correct behaviour, what GitHub does), but the
        # downstream perimeter scan sees an empty second half. Emit a
        # non-blocking notice so the reviewer can ask the author to close
        # the fence or split the body. A scan with 0 candidates and an
        # unterminated fence is a different shape from a scan with 0
        # candidates and a clean read -- the former is suspect, the latter
        # is just clean. #11723: the notice names the orphan opener's line
        # (1-based for the human reading the PR body in a browser/editor) --
        # a signal that does not localize gets watched, not acted on.
        print("")
        print(f"UNFINISHED_FENCE: orphan opener at line {orphan_opener + 1} (1-based)")
        print("  -> le body de la PR contient une fence ``` ou ~~~ non fermee,")
        print(f"     ouverte a la ligne {orphan_opener + 1} et jamais fermee.")
        print("     CommonMark la rend jusqu'en fin de body, ce qui est correct ;")
        print("     mais le scan de perimetre a ignore toutes les lignes qu'elle")
        print("     enferme. Demander a l'auteur de fermer la fence (ou de la")
        print("     supprimer) avant de considerer la PR comme scannee.")
    if blocking:
        print("")
        print("VERDICT: FAIL")
        for b in blocking:
            print(f"  !! {b}")
        return 1
    print("")
    print("VERDICT: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
