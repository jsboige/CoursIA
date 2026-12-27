#!/usr/bin/env python3
"""La couche de DECISION des CANDIDATS de l'organe de perimetre (#26364, tranche T7).

`scripts/check_pr_perimeter.py` parle au reseau (les lectures `gh`), au
disque (les commandes `git`) et au journal (stdout, stderr). Ce qui
concerne les CANDIDATS -- ce qui est, dans la prose d'une PR ou d'une
revue, une REVENDICATION de perimetre, et ce qui la rend BLOQUANTE ou
SIGNALE -- y etait melange a la lecture du reseau.

Ce module ne parle a PERSONNE : il calcule des DECISIONS a partir de
donnees recues en parametre et rend la liste des candidats -- la meme
liste, au meme octet, qu'avant l'extraction.

Ce qui est decide ici
---------------------
* l'EXTRACTION : une ligne porte une revendication quand elle annonce un
  COMPTE de fichiers, ou quand elle porte un MARQUEUR d'exclusivite ET un
  mot de portee forte ; les formes CITEES (guillemets, code inline, ligne
  de tableau) sont ecartees, comme les lignes de fence (#11670) ;
* le CONTEXTE : le paragraphe qui precede la ligne (#13335) et le BLOC
  qui la contient (#13791) ;
* l'INCIDENTALITE d'un compte (#11712) : un inventaire, une portee de
  scan, un seuil cite ou une attestation de zero ne bloquent pas ;
* la SUPERSESSION (#11648-b1) : pour un auteur de revue, seule sa
  DERNIERE revue porteuse d'une revendication compte ;
* la REGLE #11985 : un body qui declare AILLEURS le compte effectif voit
  ses autres comptes discordants reclasses en signal ;
* l'OUVERTURE DE FENCE ORPHELINE (#11678, #11723) : la ligne a fermer.

Ce qui reste dans l'organe
--------------------------
Le parseur argparse, les lectures reseau (`fetch_report`,
`fetch_review_thread`), les confrontations (`check_assertion`) et les
IMPRESSIONS : ce module rend des CANDIDATS, il ne les affiche pas.
`check_pr_perimeter.main` reste le seul a parler au journal.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN
verdict de PR a lui seul -- il rend une decision que l'organe applique,
et il ne connait ni le reseau, ni l'horloge, ni le disque, ni le journal.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Optional

# Le LEXIQUE du compte revendique et le MASQUE des rubriques exclues sont
# RELUS ici, depuis les modules purs jumeaux : une seule definition, deux
# consommateurs -- jamais deux copies qui divergeraient.
from pr_perimeter_assertion import (
    COMPARISON_PREFIX,
    COUNT_CLAIM,
    WORD_FORM_TRIGGERS,
    _count_value,
    _count_has_incidental_qualifier,
    _count_is_exempt,
    _count_is_provenance_sha,
    _fence_mask,
    _has_exclusivity,
    _has_strong_scope,
)
from pr_perimeter_mask import _fence_line_indices, _mask_excluded_sections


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
    if _count_value(first.group(1)) == 0 or COMPARISON_PREFIX.search(first_before):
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


def _first_confrontable_count(text: str) -> Optional[int]:
    """The count `check_assertion` would confront for this text: the first
    non-zero file-count claim outside fences (None when there is none)."""
    scan_target = _fence_mask(text)
    mm = next(
        (m for m in COUNT_CLAIM.finditer(scan_target) if _count_value(m.group(1)) != 0),
        None,
    )
    return _count_value(mm.group(1)) if mm else None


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
