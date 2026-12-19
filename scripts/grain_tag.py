#!/usr/bin/env python3
"""Shared `Grain:` tag extractor (variation-protocol §1, fix #9485).

THE single reader of the `Grain: <TIER>/<GENRE> -- lane <machine:workspace>`
tag, AND of the short-header trio `Quoi: / Preuve: / Perimetre:` introduced
by issue #9861 (one-line answers to "what does this PR change?", "what
attests it?", "what does it touch? -- and what is explicitly out of scope?").

Consumed by:

  - scripts/variation_light_cap.py  (G-VAR-2 organ, via import)
  - .github/workflows/variation-tag-guard.yml (CI guard, via CLI `--check-body`)

#9485 -- why this module exists. The guard (bash `grep '^Grain:'`) and the
organ (Python `Grain:\\s*`) were TWO divergent implementations, and BOTH
required the colon form. A body titled `## Grain` with the tag on the next
line matched NEITHER: 38% of the 2026-08-05 merges were invisible to the
G-VAR-2 cap (counted in no lane's numerator nor denominator). This module
unifies the two readers and tolerates the observed presentational variants,
WITHOUT tolerating the absence of substance: a body with no `<TIER>/<GENRE>`
anywhere still returns None (the guard keeps flagging `variation-tag-missing`).

Recognised forms (after markdown noise -- * ` # > -- is stripped):
    Grain: LIGHT/guard -- lane myia-po-2023:CoursIA       (canonical)
    **Grain:** LIGHT/guard - lane ...                     (bold)
    ## Grain\n\nLIGHT/guard ... lane ...                  (title + next line)
    `Grain` LIGHT/guard ...                               (no colon)
    **Grain** : DEEP/research-code -- ...                 (bold, space before :)
    lane declared elsewhere: `**Lane** : myia-...`        (extracted independently)

#9861 -- short-header trio (added in the same module, same source-of-truth
discipline). Each key is a single line, anywhere after the Grain tag:

    Quoi:       <one-line -- what the PR changes>
    Preuve:     <one-line -- command or run that attests it>
    Perimetre:  <one-line -- files/domain touched, and what is explicitly
                         out of scope>

Tolerant to bold (`**Quoi** :`), case, and extra whitespace. c.10330 / PR
retired the `check-short-header` CI job that labelled `variation-short-header-missing`
on 69 % of PRs without the convention ever being promulgated in the harness
(#10330). The parser stays in place (pure function, no cost when no caller
invokes it); a future convention rollout would re-cable a job and pair it
with a harnais rule.

`parse_short_header` returns {quoi, preuve, perimetre} (each | None).
`parse_grain_tag` is unchanged (back-compat for the variation_light_cap organ).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

# --- noise ------------------------------------------------------------------
#
# Markdown decoration that wraps or prefixes the tag in the wild. Stripped
# before matching so the regex sees a clean `Grain TIER/GENRE ... lane mw`.
# Two kinds of noise:
#
#   - **Inline decoration** (`*`, `` ` ``, `>`): stripped GLOBALLY. These are
#     visual wrappers around tokens -- `**Grain** : DEEP/lean` becomes
#     `Grain : DEEP/lean` after the strip, and the regex matches. Stripping
#     them globally is safe because they do not appear inside literal values
#     (a `#` in `#9861` is NOT decoration, it is a GitHub issue reference).
#
#   - **Line-leading title hashes** (`## Grain`, `### Grain`): stripped ONLY
#     on a line that begins with hash(es) followed by `Grain` (or any of the
#     short-header keys). This is what `## Grain` needs to read as `Grain` so
#     the next line can carry the tag. Stripping `#` GLOBALLY would BREAK
#     issue references (`#9861` -> `9861`) and the test suite caught it:
#     the short-header trio is supposed to capture `Quoi: fix for #9861`
#     verbatim, not `Quoi: fix for 9861`. The fix is to strip `#` only at
#     the start of a line that begins with one or more `#` followed by a
#     recognised key word -- see `_strip_title_hashes` below.
_NOISE = str.maketrans({"*": "", "`": "", ">": ""})

# Words that, when they appear at the start of a line after one or more `#`
# or a single `-`, justify stripping the line-leading decoration. Anything
# else (a `-` mid-line, an `#` in `Quoi: fix #9861`) is preserved.
_TITLE_HASH_WORDS = ("Grain", "Quoi", "Preuve", "Perimetre", "Lane")
# Compiled once: `^[ \t]*(-|#+)\s*(?=<word>\b)` in multiline mode. The
# lookahead `(?=...)` does NOT consume the key word -- it only confirms the
# line looks like a title, then `_strip_title_hashes` cuts the line BEFORE
# the key word so the regex (`_GRAIN_FULL_RE` etc.) still sees it.
_TITLE_LINE_RE = re.compile(
    r"^[ \t]*(?:-|\#+)\s*(?=" + "|".join(_TITLE_HASH_WORDS) + r")\b",
    re.IGNORECASE | re.MULTILINE,
)


def _strip_title_hashes(flat: str) -> str:
    r"""Strip line-leading markdown decoration only on lines that begin with a
    recognised key.

    Splitting into lines is cheap and gives us byte-level control. Three
    decorations are stripped on key lines:

      * `## Grain` / `### Quoi: ...` -- the title-hash form (#9485).
      * `- Grain \`MED/...\`` -- a Markdown list bullet, observed in the
        founder tag of PR #12530 (#12719). Without this strip the new
        line-anchored `_GRAIN_FULL_RE` (added by #13633) would not see the
        tag -- the bullet stands BEFORE the key word.

    Other lines are kept intact: a `-` mid-line (em-dash separator in
    prose), `#` mid-line (`#9861`), backticks inside a value. The KEY WORD
    is preserved by construction (lookahead in the regex, cut at
    `m.end()`).
    """
    out_lines = []
    for line in flat.splitlines():
        m = _TITLE_LINE_RE.match(line)
        if m:
            out_lines.append(line[m.end():])
        else:
            out_lines.append(line)
    return "\n".join(out_lines)

# --- extraction -------------------------------------------------------------

# `Grain` (line-anchored after the global markdown-noise strip and the
# title-hash strip) then a REQUIRED separator (colon and/or whitespace,
# incl. newlines), then TIER / GENRE. `[:\\s]+` (one-or-more, #11771) keeps
# the whole #9485 tolerance while refusing a ZERO-width separator: with `*`,
# the word `Graine` matched as `Grain` + `e / Tag` and a conformant PR was
# labelled variation-tag-malformed + variation-tag-genre-offlist. It accepts
# `Grain:`, `Grain `, `Grain\\n\\n`, `Grain :` (space then colon). TIER is
# the alphabetic word before `/`; GENRE is the token after (letters, digits,
# _,-).
#
# #13633 -- `^Grain` (with `re.MULTILINE`) rejects a token TIER/GENRE
# preceded by prose -- a body that *describes* another grain in plain text
# ("le grain MED/tooling suivant") was parsed as if it carried the tag,
# yielding a confident but wrong attribution. The body MUST lead the line
# with the tag (the canonical form is "Grain: TIER/GENRE ..." in L0; the
# tolerated variants from the docstring above all share this invariant --
# `**Grain:**`, `` `Grain` ``, `**Grain**`, and `## Grain\n\n<TIER>/<GENRE>`
# all become "Grain" at the start of a line once the markdown noise is
# stripped). Measured on 34 open PRs (2026-08-30): 0/34 hit the previous
# `null` path that #9465 had been introduced to make visible -- every PR
# without a tag got a confident parse instead.
_GRAIN_FULL_RE = re.compile(
    r"^Grain[:\s]+([A-Za-z]+)\s*/\s*([A-Za-z0-9_-]+)",
    re.IGNORECASE | re.MULTILINE,
)

# `lane` (case-insensitive), optional whitespace, optional colon, whitespace,
# then machine:workspace. Tolerates `lane:`, `lane :`, `lane ` (no colon),
# and `**Lane** :` (after `*` is stripped -> `Lane :`). The lane is structural
# (the worker's workspace) and may sit anywhere in the body -- extracted
# independently of the Grain line (#9485 point 4).
# A workspace name MAY contain spaces (`myia-po-2025:Microsoft VS Code`, the
# Mistral lane). Truncating at the first blank made that lane DIFFERENT FROM
# ITSELF for `check_lane_claim`: it read `myia-po-2025:Microsoft` from the
# lane's own claim, compared it to the untruncated `--lane`, and reported the
# lane as blocked by itself (#12145). Continuation words are admitted under
# three constraints, each of which is a false positive the pattern must NOT
# produce:
#   * `(?-i:[A-Z0-9])` -- a continuation starts with an upper-case letter or
#     a digit. IGNORECASE is disabled LOCALLY, otherwise the flag would make
#     that class match lower case and the pattern would swallow running prose
#     ("lane myia-x:W and it works"). This is what separates a workspace name
#     from a sentence.
#   * `(?![A-Za-z0-9._-])` -- forces maximal munch on the word, so the
#     `(?![:@])` that follows cannot be defeated by backtracking into it
#     (`prev` would otherwise match as `pre` with a lookahead on `v`).
#   * `{0,3}` -- bounds the reach. No cluster workspace needs more, and the
#     bound keeps a malformed marker from eating a paragraph.
# Dash annotations (" -- ", em dash, en dash) and parenthetical ones stop the
# match by construction: none of their opening characters is in the
# continuation class -- the same bounds `_extract_paths_clause` already uses
# in check_lane_claim.py.
#
# #12719 -- the continuation class admits `[A-Z0-9]`, therefore a DIGIT,
# therefore a bare date: `myia-po-2023:CoursIA 2026-08-23` parsed as the lane
# `myia-po-2023:CoursIA 2026-08-23` (a lane that exists nowhere), and
# `check_lane_claim` then blocked the declaring lane on its OWN claim -- five
# times in one night. A full ISO timestamp (`2026-08-23T00:52Z`) was already
# rejected by the `(?![:@])` guard; only the BARE date passes. The negative
# lookahead below refuses the bare-date form as a continuation while keeping
# every legitimate one (a workspace word never starts `NNNN-NN-NN`).
#
# #13830 -- the workspace name and its continuation words now admit Latin-1
# letters (`myia-ai-01:LivresAgités`, the real `myia-ai-01:LivresAgités Épisode`
# line) so a lane that writes its name with accents is counted instead of
# truncated to zero grain. The three guards (`(?-i:[A-Z0-9])` case-sensitive
# initial, `(?!\d{4}-\d{2}-\d{2})` bare-date, `(?![:@])` URL/timestamp) all
# survive: the uppercase class is widened to ASCII upper + accented uppercase
# (`À-ÖØ-Þ` = Latin-1 Supplement, the cluster's only observed accents), and the
# body class widens to the corresponding lowercase range (`à-öø-ÿ` + ſ) so the
# maximal-munch `(?![A-Za-z0-9._À-ſ-])` keeps working with the new characters.
# Tested in `test_lane_workspace_accented` + the existing #12145 / #12719 set.
#
# #15864 -- #12719 and #13830 INTERACT: `lane myia-po-2023:CoursIA. Énoncé
# réécrit ...` parsed as the lane `myia-po-2023:CoursIA. Énoncé`. The `.` is
# admitted by the token class (hostnames need it) and `É` is admitted as a
# continuation initial (`À-ÖØ-Þ`), so the period is no longer TRAILING and
# #12719's `rstrip(".")` cannot see it. Since a `[DELIVERED]` marker re-marks
# the claim while its PR is OPEN (#12320), the declaring lane was blocked on
# its OWN claim by a lane token that matches nothing -- the 4th variant of the
# self-block class (#12145, #12719, #13830). A `.` followed by whitespace is
# prose punctuation, never part of `<machine>:<workspace>`; a `.` INSIDE the
# token (a hostname, `Foo.Bar`) is followed by a non-space and survives. The
# negative lookbehind refuses the continuation, so the token ends at the
# period and #12719's strip applies exactly as before.
_LANE_RE = re.compile(
    r"lane\s*:?\s+"
    # #13830 V2 -- union of #13869 (full Latin-1 + Latin Extended-A `À-ſ`)
    # and #13899 (narrow Latin-1 `À-ÖØ-öø-ÿ` -- U+00C0-U+00FF skipping the
    # two non-letter symbols `×` U+00D7 and `÷` U+00F7). The narrow class
    # (#13899) is on main; #13830 widens it with `Ā-ſ` (U+0100-U+017F,
    # i.e. Latin Extended-A) to cover workspace names containing Ł, ő, ā,
    # etc., without ever re-crossing a non-letter symbol: the `Ā-ſ` segment
    # begins at U+0100, immediately after `÷` U+00F7. The resulting class
    # `À-ÖØ-öø-ÿĀ-ſ` admits every Latin-1 + Latin Extended-A letter while
    # keeping both `×` and `÷` outside the token (verified empirically in
    # the comparative comment on #13869 -- union has zero non-letter
    # false positives and 128/128 Latin Extended-A coverage).
    # Body class widens to the corresponding lowercase range
    # (`à-öø-ÿā-ſ`) so the maximal-munch `(?![A-Za-z0-9._À-ÖØ-öø-ÿĀ-ſ-])`
    # keeps working with the new characters. The upper-case-initial
    # constraint on continuation words (`(?-i:[A-Z0-9À-ÖØ-ÞĀ-ſ])`) widens
    # identically so prose from being swallowed is preserved. Tested in
    # `test_lane_workspace_accented` + the existing #12145 / #12719 set
    # + the #13869 comparative table (LivresAgités / Cours×IA / Łódź).
    r"([A-Za-z0-9._-]+:[A-Za-zÀ-ÖØ-öø-ÿĀ-ſ0-9._-]+"
    r"(?:(?<!\.)[ \t]+(?!\d{4}-\d{2}-\d{2})(?-i:[A-Z0-9À-ÖØ-ÞĀ-ſ])[A-Za-z0-9._À-ÖØ-öø-ÿĀ-ſ-]*(?![A-Za-z0-9._À-ÖØ-öø-ÿĀ-ſ-])(?![:@])){0,3})",
    re.IGNORECASE,
)

# Fallback lane token for claim comments that omit the `lane` keyword (#10395
# Variante 1). The repository has `scripts/check_lane_claim.py` parsers, and
# the historical dashboards had legitimate forms like
# `[CLAIMED] #9764 - myia-po-2025:CoursIA 2026-08-07T00:52Z`. Requiring the
# literal `lane` token made those claims invisible (counted as unattributed),
# and the reducer then blocked the author on its own issue. Per
# [variation-protocol.md](../../.claude/rules/variation-protocol.md), the
# decisive check is the SUBSTANCE: a `<machine>:<workspace>` token in the line
# carrying the marker IS a lane attribution.
#
# The fallback regex is intentionally stricter than `_LANE_RE` (no leading
# word-boundary bypass for arbitrary colon-pairs), and the caller MUST scope
# the search to the marker line -- URLs, time stamps and code tokens that
# happen to contain a colon are NOT lane IDs. Token shape: `myia-<slug>:<ws>`
# (lowercase, hyphens allowed) or any single-word `lower:Pascal` pair.
# Same space tolerance as `_LANE_RE` -- the sibling has to move with it, or a
# claim that omits the literal `lane` keyword keeps truncating. Fixing one
# half of a duplicated mechanism and not grepping for the other is the
# recurring shape of this class of bug (#12145). No IGNORECASE on this one,
# so `[A-Z0-9]` already means upper case.
#
# #12719 -- same bare-date guard as `_LANE_RE` above: the five real-world
# malformed markers of the founder night carried NO `lane` keyword, so it is
# THIS regex that swallowed `2026-08-23` into the lane token. The sibling
# moves with the fix.
#
# #13830 -- the accent tolerance added to `_LANE_RE` applies here too:
# the fallback lane token for marker comments that omit `lane` must accept the
# same workspace names. Same widening of body class and continuation initial.
#
# #15864 -- the sentence-period guard above moves here too, for the same
# reason the bare-date guard did: a marker that omits the literal `lane`
# keyword can equally end its token with a period followed by prose
# (`[DELIVERED] myia-po-2023:CoursIA. Énoncé ...`).
_LANE_FALLBACK_RE = re.compile(
    # #13830 V2 -- twin of `_LANE_RE`: the workspace class widens from
    # `[A-Za-z][A-Za-z0-9._-]*` to `[A-Za-zÀ-ÖØ-öø-ÿĀ-ſ][A-Za-zÀ-ÖØ-öø-ÿĀ-ſ0-9._-]*`
    # (Latin-1 letters U+00C0-U+00FF + Latin Extended-A U+0100-U+017F added)
    # so a workspace with accented letters (e.g. `LivresAgités`, `Łódź`)
    # stops truncating at the first non-letter byte. Casse-sensible here
    # (`re.IGNORECASE` absent on this branch), so `[A-Z]` keeps meaning
    # upper case ASCII only; the additional ranges are closed in U+017F.
    # The twin MUST move with the primary or the founder's class of bug
    # (#12145) re-opens on the fallback only.
    r"\b(myia-[A-Za-z0-9._-]+:[A-Za-zÀ-ÖØ-öø-ÿĀ-ſ][A-Za-zÀ-ÖØ-öø-ÿĀ-ſ0-9._-]*"
    r"(?:(?<!\.)[ \t]+(?!\d{4}-\d{2}-\d{2})(?-i:[A-Z0-9À-ÖØ-ÞĀ-ſ])[A-Za-z0-9._À-ÖØ-öø-ÿĀ-ſ-]*(?![A-Za-z0-9._À-ÖØ-öø-ÿĀ-ſ-])(?![:@])){0,3})"
)

# `prev` (case-insensitive), optional colon, whitespace, then the SAME
# TIER/GENRE pair as the leading tag. The `prev:` field traces genre
# adjacency (variation-protocol.md §1) and carries a PR reference right
# after the genre (`prev: MED/refactor #1234 (c.42)`). #10093 -- GitHub
# parses a `prev:` whose GENRE is a closing keyword (`fix #1234`) as an
# auto-close instruction when the text lands in a commit message: a
# squash-merge of #10063 closed #10067 (unintended) this way. The 14
# canonical genres contain NO closing keyword, so a closing-keyword genre
# in `prev:` is ALWAYS a misuse (use `refactor`/`guard`/`tooling`).
_PREV_RE = re.compile(
    r"prev\s*:?\s*([A-Za-z]+)\s*/\s*([A-Za-z0-9_-]+)", re.IGNORECASE
)

# `prev: none (premier grain)` -- the FIRST-grain exemption of a lane
# (#10983, variation-protocol §1). `none` is not a canonical genre: the token
# (followed by an optional parenthetical) marks "this lane has no predecessor
# to cite" and must NOT be flagged as a missing prev: by the guard.
_PREV_NONE_RE = re.compile(r"prev\s*:?\s*none\b", re.IGNORECASE)

# GitHub auto-close keywords (case-insensitive) -- the exact set GitHub
# recognises in commit messages + PR bodies + PR titles
# (https://docs.github.com/en/issues/tracking-your-work-with-issues/using-issues/linking-a-pull-request-to-an-issue).
# A `prev:` genre drawn from this set makes the `genre #N` tail an
# unintended close instruction. Source of truth for the close-keyword gate.
CLOSING_KEYWORDS = frozenset({
    "close", "closes", "closed",
    "fix", "fixes", "fixed",
    "resolve", "resolves", "resolved",
})


def find_prev_close_keywords(text: str | None) -> list[dict]:
    r"""Return `prev:` fields whose genre is a GitHub closing keyword (#10093).

    Scans any text (a PR body OR a commit message) for `prev: <TIER>/<genre>`
    where `<genre>` is one of the 9 GitHub auto-close keywords
    (`CLOSING_KEYWORDS`). Each hit is a `prev:` whose `genre #N` tail GitHub
    parses as a close instruction when the text lands in a commit message --
    the silent-PR-closure failure mode of #10093.

    The 15 canonical genres (variation-protocol.md §1) contain NO closing
    keyword, so a closing-keyword genre in `prev:` is ALWAYS a misuse: the
    worker meant `refactor`, `guard`, `tooling`, etc. -- never `fix`. This
    function does NOT flag a standalone ``Fixes #123`` (an intended close):
    it only flags the genre slot of a `prev:` field, where a closing word
    is structurally wrong, not intended.

    Same noise discipline as ``parse_grain_tag``: bold/backticks/blockquotes
    stripped, title hashes stripped on recognised key lines. Returns a list
    of ``{"tier", "genre"}`` dicts (one per offending `prev:` field, empty
    when the text is clean).
    """
    if not text:
        return []
    flat = _strip_title_hashes(text.translate(_NOISE))
    hits = []
    for m in _PREV_RE.finditer(flat):
        genre = m.group(2).lower()
        if genre in CLOSING_KEYWORDS:
            hits.append({"tier": m.group(1).upper(), "genre": genre})
    return hits


def parse_prev(body: str | None) -> dict:
    """Extract the `prev:` field of a Grain tag (#10983).

    Returns ``{"present", "exempt", "tier", "genre", "pr_number"}``. The
    canonical form is ``prev: <TIER>/<GENRE> #<PR>`` (the PR reference is
    optional but the TIER/GENRE pair is not). ``present`` is False when no
    `prev:` field carries a TIER/GENRE pair; ``exempt`` is True for the
    first-grain exemption ``prev: none (premier grain)`` -- a lane with no
    predecessor to cite must not be flagged. The guard reads this JSON to
    pose `variation-tag-prev-absent` on a tag that declares no predecessor
    at all: without it, G-VAR-3 adjacency is evaluable only by hand
    reconstruction of the lane history (the gap #10983 measures).

    Same noise discipline as ``parse_grain_tag``: bold / backticks /
    blockquotes stripped, title hashes stripped on recognised key lines.
    """
    out = {"present": False, "exempt": False, "tier": None, "genre": None,
           "pr_number": None}
    if not body:
        return out
    flat = _strip_title_hashes(body.translate(_NOISE))
    if _PREV_NONE_RE.search(flat):
        out["exempt"] = True
        return out
    m = _PREV_RE.search(flat)
    if not m:
        return out
    out["present"] = True
    out["tier"] = m.group(1).upper()
    out["genre"] = m.group(2).lower()
    # PR reference: the `#N` right after the genre (`prev: MED/tooling #11021`
    # or `prev: MED/tooling #11021 (c.42)`), scanned in the tail of the field.
    pr_m = re.search(r"#(\d+)", flat[m.end():m.end() + 120])
    if pr_m:
        out["pr_number"] = int(pr_m.group(1))
    return out


# Inline code spans and fenced blocks -- the shared citation-masking surface.
# Text inside backticks is a CITATION (documentation of another grain's tag,
# or of a guard firing on one), never a declaration: the canonical forms
# (`Grain:`, `prev:`, `Closes #N`) are plain text. #14550 measured the cost
# of conflating the two on variation_prev_guard (a lane documenting its
# successor had its own correct tag overruled by its own prose); #14780
# measured the same defect on find_close_keyword_pr_refs (a PR documenting
# the close-keyword guard with a backticked ``fixes #N`` citation tripped the
# guard on its own explanatory text). Masking preserves offsets so the spans
# reported in verdicts stay meaningful.
#
# Backtick runs of ANY length pair up (CommonMark-style): the opening run is
# captured and must be closed by a run of the SAME length, so a double
# backtick ``...`` citation is masked whole -- the previous `` `[^`]*` ``
# matched the adjacent pair as an empty span and left the citation's CONTENT
# bare (measured #14780: ``fixes #10094`` scanned as a live `fixes #10094`).
# Spans wrap across a soft line break (Markdown reflow): `` `closes\n#1234` ``
# is ONE code span, not two (#14700) -- the content class accepts newlines,
# still forbidding a bare backtick. Fenced blocks (```...```) are matched
# first, lazily and across lines, so a fence containing backticked inline
# code is masked as one unit.
CODE_SPAN_RE = re.compile(r"```.*?```|(`+)[^`]*\1", re.DOTALL)


def mask_code_spans(text: str) -> str:
    r"""Blank out inline code spans / fenced blocks, preserving length."""
    return CODE_SPAN_RE.sub(lambda m: " " * len(m.group(0)), text)


def _blank_keeping_shape(line: str) -> str:
    r"""Same length, same line endings, everything else erased."""
    return "".join(c if c in "\r\n" else " " for c in line)


def mask_fenced_blocks(text: str) -> str:
    r"""Blank out FENCED BLOCKS ONLY, keeping inline code spans visible.

    `mask_code_spans` masks the union of both surfaces, which is what a
    ``finditer`` sweep over a whole body needs. The TAG-LINE search needs the
    narrow half instead, and for an asymmetric reason (#15932):

    - a fence is NEVER a declaration. GitHub renders it as code; nobody reads
      a tag line inside a reproduction block as the author's own tag;
    - an inline-backticked tag line IS still a declaration -- it is the
      BLIND-SPOT CONTROL `_declared_prev_pr` exists for, and `parse_prev`
      strips the backticks. Masking it here would hand every lane a trivial
      bypass: wrap the tag line in backticks and every `prev:` invariant goes
      silent.

    So the two masks are NOT interchangeable in this position, and the narrow
    one is what `_first_grain_line` consumes.

    The scan is line-based, not a regex, so a fence that is never closed masks
    to the END of the text -- which is exactly what GitHub renders, and so
    what a human reviewer sees. Both fence characters are honoured (``` and
    ~~~), with a run of any length; a 4-space indented block is deliberately
    NOT masked (`check_lane_claim` measured that indentation also belongs to
    nested lists, where a marker is legitimate).

    Length is preserved character for character, line endings included, so
    the line at index N of the masked text is the line at index N of the
    original: the caller can search masked and still return the ORIGINAL
    line verbatim. Same contract as `check_lane_claim._mask_fenced_blocks`.
    """
    out: list[str] = []
    fence: str | None = None
    for line in text.splitlines(keepends=True):
        stripped = line.lstrip()
        if fence is None:
            opener = None
            for ch in ("`", "~"):
                if stripped.startswith(ch * 3):
                    opener = ch * (len(stripped) - len(stripped.lstrip(ch)))
                    break
            if opener is None:
                out.append(line)
            else:
                fence = opener
                out.append(_blank_keeping_shape(line))
        else:
            out.append(_blank_keeping_shape(line))
            tail = stripped.rstrip()
            if tail.startswith(fence) and not tail.strip(fence[0]):
                fence = None
    return "".join(out)


# Matches `<closing-keyword> #N` (also `<keyword>: #N`) in free prose (#10101).
# The keyword set is
# exactly `CLOSING_KEYWORDS` (the 9 GitHub auto-close words); the `#N` tail is
# what GitHub parses as an auto-close instruction when the text lands in a
# PR description or a commit message. The 9 flexions are anchored with a
# word boundary so `fixed` does not match inside `affixed`, and `\s+` allows
# any whitespace between the keyword and the `#`. The number is captured so
# the caller can resolve it: closing an ISSUE is intended
# (catalog-pr-hygiene HARD 4), closing a PR by keyword never is (one does not
# "resolve" a PR -- one merges or closes it explicitly). #10101.
CLOSE_KW_REF_RE = re.compile(
    r"\b(close[ds]?|fix(?:es|ed)?|resolv(?:e|es|ed))\s*:?\s+#(\d+)\b",
    re.IGNORECASE,
)


def find_close_keyword_pr_refs(text: str | None) -> list[dict]:
    r"""Return ``<closing-keyword> #N`` references found in free prose (#10101).

    The complement of ``find_prev_close_keywords``: that one flags a closing
    keyword in the *genre slot of a `prev:` field* (structurally always wrong).
    This one flags a closing keyword followed by a number **anywhere in the
    text** -- the failure mode #10101 measures: PR #10094's own commit message
    carried a ``CLOSED <PR-number>`` line in prose, which a naive squash would
    have re-closed that PR (the same translation deliverable #10093 protects).

    The scan runs on ``mask_code_spans(text)`` (#14780): a backticked
    ``fixes #N`` is a CITATION of the closing pattern (documentation of the
    guard, of a past incident, of another grain's tag), never a declaration,
    and must not trip the guard on its own explanatory prose -- the same
    citation/declaration split ``variation_prev_guard`` enforces on ``prev:``
    since #14550/#14700. Offsets are preserved, so the spans above still
    point into the original text.

    Each hit is ``{"keyword": <lowercased>, "number": <int>, "span": <tuple>}``:
    the keyword (lowercased for the 9-flexion test), the referenced number
    (the caller resolves it PR-vs-issue), and the match span (so the verdict
    can cite the offending line). Returns an empty list when the text is clean
    or falsy.

    This function is a *finder*, not a *decider*: it does not know whether N is
    a PR or an issue (that needs an API call). The decision lives in the gate
    that calls it (`scripts/ci/pr_close_keyword_guard.py`), with the resolver
    injected so unit tests never touch the network.
    """
    if not text:
        return []
    hits = []
    for m in CLOSE_KW_REF_RE.finditer(mask_code_spans(text)):
        hits.append({
            "keyword": m.group(1).lower(),
            "number": int(m.group(2)),
            "span": m.span(),
        })
    return hits


# Matches NON-closing references in free prose: the "safe syntax" of
# git-workflow.md (``See #N`` / ``Part of #N`` / ``Refs #N``) that links an
# issue without auto-closing it. ``References #N`` is accepted as a spelling
# variant. These are the references an EPIC carries while
# several lanes work it concurrently (#1454, #1027, #3801) -- multi-lane by
# construction, which is why lane_claim_required blocks on CLOSING refs only and
# surfaces a conflict here as an ADVISORY label, never a block (#10223 Tache 4).
NON_CLOSING_REF_RE = re.compile(
    r"\b(see|part\s+of|refs?|references?)\s*:?\s+#(\d+)\b",
    re.IGNORECASE,
)


def find_non_closing_refs(text: str | None) -> list[dict]:
    r"""Return non-closing ``<keyword> #N`` references (See/Part of/Refs).

    The complement of ``find_close_keyword_pr_refs``: that one returns the
    references that auto-close an issue (the blocking discriminant of
    lane_claim_required). This one returns the references that merely LINK an
    issue -- an EPIC's ``See #N`` / ``Part of #N`` -- which are multi-lane by
    construction and must never block, but may still carry an advisory label
    when another lane holds a claim on them (#10223 Tache 4:
    ``lane-claim-conflict``).

    Same hit shape as ``find_close_keyword_pr_refs``:
    ``{"keyword": <lowercased>, "number": <int>, "span": <tuple>}``. Returns an
    empty list when the text is clean or falsy.
    """
    if not text:
        return []
    hits = []
    for m in NON_CLOSING_REF_RE.finditer(text):
        hits.append({
            "keyword": m.group(1).lower(),
            "number": int(m.group(2)),
            "span": m.span(),
        })
    return hits


def parse_grain_tag(body: str | None) -> dict | None:
    """Extract {tier, genre, lane} from a PR body, form-tolerant.

    Returns None when no `Grain <TIER>/<GENRE>` can be read anywhere -- the
    signal that the guard must flag `variation-tag-missing`. `lane` is None
    when the body carries no `lane <machine:workspace>` token at all -- the
    signal that the guard must flag `variation-tag-lane-missing` (and the
    organ leaves the PR unattributed, never guessing a lane).
    """
    if not body:
        return None
    flat = _strip_title_hashes(body.translate(_NOISE))
    m = _GRAIN_FULL_RE.search(flat)
    if not m:
        return None
    lane_m = _LANE_RE.search(flat)
    return {
        "tier": m.group(1).upper(),
        "genre": m.group(2).lower(),
        "lane": lane_m.group(1).rstrip(".") if lane_m else None,
    }


def extract_lane(body: str | None, marker_line: str | None = None) -> str | None:
    """Extract the `<machine>:<workspace>` lane token from any text.

    Same reader as `parse_grain_tag` (the single lane extractor, #9485): shared
    by the Grain tag, the G-VAR-2 organ, and -- via `check_lane_claim` (#9774) --
    by the lane-claim guard. A `[CLAIMED] lane myia-po-2024:CoursIA -- ...`
    comment is not a Grain tag (it carries no `Grain TIER/GENRE`), so it cannot
    go through `parse_grain_tag`; this wrapper reuses the exact same compiled
    `_LANE_RE` so the two contexts never drift on what a lane token is.

    `#10395 Variante 1` fallback: when `marker_line` is supplied (the line of
    the bracketed marker, stripped by the caller) and the primary `lane <x>`
    regex has nothing to say FIRST on that line, the function searches ONLY
    that line for a `<machine>:<workspace>` token matching
    `_LANE_FALLBACK_RE`. The marker line scope is what keeps URLs / time
    stamps / code tokens that contain colons from false-positiving -- the
    marker line is the human-stated intent of the claim, not arbitrary prose.
    `#15918` refines the precedence: a bare token that starts strictly before
    the keyworded match's token ON THE MARKER LINE wins (the reconciliation
    close names its own lane bare while citing the other lane in keyworded
    form). Without `marker_line`, behaviour is unchanged (legacy callers like
    `parse_grain_tag` are unaffected).

    Returns the `machine:workspace` string, or None when no lane token is
    found.

    #12719 -- a trailing sentence period is NOT part of the lane. The token
    class admits `.` (hostnames need it), so `lane myia-po-2023:CoursIA.`
    (the founder Grain tag of PR #12530) parsed as `myia-po-2023:CoursIA.` --
    a lane that matches nothing. No cluster lane ends in a period, so the
    residue is stripped here; `lane_marker_residues` reports it so the organ
    can surface the malformed form instead of silently reinterpreting it.

    #15864 -- and when prose FOLLOWS the period, the regex itself now stops
    at it (see `_LANE_RE`): `lane myia-po-2023:CoursIA. Énoncé réécrit` yields
    the same `myia-po-2023:CoursIA.` here, which this strip then cleans. The
    two halves are complementary -- the lookbehind refuses the accented
    continuation, this strip removes the period it stopped at.
    """
    if not body:
        return None
    flat = _strip_title_hashes(body.translate(_NOISE))
    m = _LANE_RE.search(flat)
    # #15918 -- marker-line proximity beats a keyworded citation further down
    # the line. A reconciliation close names its OWN lane bare ("Claim de
    # myia-po-2026:CoursIA retire") while the parenthetical that credits the
    # winning lane carries the keyword ("(lane myia-po-2023:CoursIA, ouverte
    # 00:19Z)") because that is the claim format itself. The keyworded primary
    # then attributes the close to the CITED lane and the subject's claim stays
    # open (measured on #15798). On the marker's own line, a bare token that
    # starts strictly BEFORE the keyworded match's token is therefore the
    # writer's subject. Position ties (the bare token IS the keyworded one)
    # keep the primary -- unchanged behaviour for every well-formed marker.
    if marker_line is not None:
        flat_line = _strip_title_hashes(marker_line.translate(_NOISE))
        m_bare = _LANE_FALLBACK_RE.search(flat_line)
        m_kw = _LANE_RE.search(flat_line)
        if m_bare is not None and (m_kw is None or m_bare.start() < m_kw.start(1)):
            return m_bare.group(1).rstrip(".")
        # #15864 x #15918 -- a position tie falls through to the primary, but
        # the primary that #15918 kept in scope is the BODY match `m`. When
        # the body is silent (#10395 Variante 1 -- `marker_line` is the
        # human-stated intent searched on its own), that fallthrough hit
        # `if m:` with m=None and returned None even though the marker line
        # names its lane in keyworded form (`lane X. Énoncé ...`, the
        # #15864 phantom). The tie's primary IS m_kw here: return it instead
        # of the absent body match. Both real callers are unaffected -- they
        # pass the marker line as (part of) the body, so m is non-None
        # whenever m_kw is, and this branch stays dead for them.
        if m is None and m_kw is not None:
            return m_kw.group(1).rstrip(".")
    if m:
        return m.group(1).rstrip(".")
    return None


# #12719 -- what the lane regexes REFUSED to swallow but the marker still
# carries: a bare date right after the token (`myia-po-2023:CoursIA
# 2026-08-23 -- ...`, five founder markers), or a trailing sentence period
# (`myia-po-2023:CoursIA.`). The regex fix makes both forms parse to the bare
# lane; this witness lists them so the organ can REPORT the malformed form
# (acceptance #4: "un marqueur presque-juste qui le DIT ne coute rien").
# Modelled on `_unparseable_scope_in` (check_lane_claim.py #12052): a pure
# witness function the claim-event builder calls on the marker line.
_LANE_RESIDUE_BARE_DATE_RE = re.compile(r"^\s+(\d{4}-\d{2}-\d{2})(?![0-9-])")


def lane_marker_residues(marker_line: str | None) -> list[str]:
    """Audit witness (#12719): malformed-lane residues on a marker line.

    Returns a list of human-readable residue descriptions -- empty when the
    line carries a clean lane token (or no lane token at all, which other
    organs already flag as `variation-tag-lane-missing`). Entries:
      * `"bare-date:2026-08-23"` -- a bare date immediately after the lane
        token, which the continuation guard refused and the declaring lane
        did not intend as part of the lane;
      * `"trailing-period:<token>"` -- the token ended in a sentence period
        that `extract_lane` strips before comparing. Since #15864 this also
        covers the period that PROSE follows (`lane X. Énoncé ...`): the
        refused continuation leaves the period trailing, so the writer sees
        why the rest of their sentence was not read as part of the lane.
    """
    if not marker_line:
        return []
    flat = _strip_title_hashes(marker_line.translate(_NOISE))
    residues: list[str] = []
    m = _LANE_FALLBACK_RE.search(flat) or _LANE_RE.search(flat)
    if not m:
        return []
    token = m.group(1)
    if token.endswith("."):
        residues.append("trailing-period:" + token)
    dm = _LANE_RESIDUE_BARE_DATE_RE.match(flat[m.end(1):])
    if dm:
        residues.append("bare-date:" + dm.group(1))
    return residues


# --- short-header trio (#9861) ----------------------------------------------
#
# The convention (per #9861): just after the Grain tag, three one-line answers
# in this exact shape:
#
#     Quoi:       <one line -- what the PR changes>
#     Preuve:     <one line -- command or run that attests it>
#     Perimetre:  <one line -- files/domain touched + explicit out-of-scope>
#
# The detailed body below stays authorised and welcome (audit value) -- the
# goal is NOT to censor the argument, it is to guarantee the reviewer finds
# those three answers AT THE TOP, in three lines.
#
# c.10330 / PR retired the `check-short-header` CI job: the convention was
# voluntarily not promulgated (cf. issue title "pas une nouvelle regle") but
# the organ was cabled and labelled 69 % of PRs without ever discriminating
# anything. The function `parse_short_header` below stays in place as a pure
# parser -- available if a future harness rule ever adopts the convention.
#
# Same noise discipline as `_GRAIN_FULL_RE` / `_LANE_RE`: bold (`**`), backticks
# (`` ` ``), title hashes (`#`), blockquotes (`>`) are stripped BEFORE matching.
# Tolerates `Quoi:`, `Quoi :`, `**Quoi** :`, `Quoi ` (no colon -- rare but seen
# in the wild; matches anything after the key word + at least one whitespace
# before the value).
_SHORT_HEADER_KEYS = ("Quoi", "Preuve", "Perimetre")

# One regex per key: word + optional colon + whitespace + captured value (rest
# of the line). Compiled once, reused. The value is captured non-greedily until
# the line end, which keeps the trio on a single line per key (#9861: "une
# ligne"). Multi-line values would need a different design; the issue rejects
# that explicitly ("juste apres le tag Grain: un en-tete court normalise").
_SHORT_HEADER_RES = {
    k: re.compile(rf"{k}\s*:?\s+(.+?)\s*$", re.IGNORECASE)
    for k in _SHORT_HEADER_KEYS
}


def parse_short_header(body: str | None) -> dict:
    """Extract the {Quoi, Preuve, Perimetre} short-header trio (#9861).

    Each key is independent: a body can carry one, two, or all three -- the
    caller decides what to do with the partial coverage. c.10330 / PR retired
    the `check-short-header` CI job (#10330): the convention was not
    promulgated in the harness, so the label `variation-short-header-missing`
    flagged 69 % of PRs without ever discriminating anything. The function
    stays in place -- pure parser, no cost when no caller invokes it,
    available if the convention is one day promulgated.

    Two presentation forms are recognised (#10163 acceptance):

    - **Inline form** (#9861 reference) -- key + value on the SAME line:
        ``Quoi: fix the parser for #10163``
    - **Section form** (#10163 extension) -- key on its own line (optionally
      titled with `#`, optionally wrapped in `**`), value is the NEXT
      paragraph (lines until next blank-line break):
        ``## Quoi\\n\\nfix the parser for #10163\\n\\n## Context\\n...``

    Both forms tolerate the same noise discipline as `parse_grain_tag`: bold
    (``**``), backticks, title hashes (`#`), blockquotes (`>`) are stripped
    before matching. Each value is stripped of leading/trailing whitespace.
    Keys are case-insensitive. Returns {quoi, preuve, perimetre} with each
    entry `None` when the key is absent and the captured text otherwise.

    Mid-paragraph mentions like ``We discuss Quoi: the convention here`` are
    still rejected -- the key MUST be at the start of the line (after the
    noise strip), and in section form the value is the next PARAGRAPH, not
    the rest of the line.
    """
    out: dict[str, str | None] = {k.lower(): None for k in _SHORT_HEADER_KEYS}
    if not body:
        return out
    flat = _strip_title_hashes(body.translate(_NOISE))

    # Two-pass scan: first, the inline form (a key on a line that also has a
    # value -- captured by the same regex as #9861). Second, the section
    # form (key on its own line, value in the NEXT non-empty paragraph).
    # Pass 1 -- inline form.
    # The inline trio puts Quoi/Preuve/Perimetre on three CONSECUTIVE lines
    # inside ONE paragraph (joined by '\n', no blank line between them); we
    # iterate line-by-line and capture any key whose line yields an inline
    # match. The section-form pass 2 runs on paragraphs, not lines.
    for raw_line in flat.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        for k in _SHORT_HEADER_KEYS:
            if out[k.lower()] is not None:
                continue
            if not line.lower().startswith(k.lower()):
                continue
            m = _SHORT_HEADER_RES[k].search(line)
            if m:
                out[k.lower()] = m.group(1).strip()

    # Pass 2 -- section form. Walk paragraphs in order. A paragraph whose
    # FIRST line is a key (anchored, no inline value) takes the NEXT
    # non-empty paragraph as its value. We only fall back here for keys
    # still unfilled after pass 1 -- so a body that uses inline for Quoi
    # and section for Preuve still works (see
    # `test_short_header_section_form_mixed_inline_and_section`).
    paragraphs = flat.split("\n\n")
    for pi, para in enumerate(paragraphs):
        if not para.strip():
            continue
        first = para.splitlines()[0].strip()
        if not first:
            continue
        for k in _SHORT_HEADER_KEYS:
            if out[k.lower()] is not None:
                continue
            if not first.lower().startswith(k.lower()):
                continue
            # Already have inline value? pass 1 won.
            m = _SHORT_HEADER_RES[k].search(first)
            if m:
                continue
            # Section form: key alone on the line, value is the next
            # non-empty paragraph (any number of subsequent paragraphs,
            # skipping blanks -- matches the documented #10163 form where
            # the body has `## Key\n\nAnswer paragraph\n\n## NextKey\n...`).
            value_lines: list[str] = []
            for next_para in paragraphs[pi + 1:]:
                pstripped = next_para.strip()
                if not pstripped:
                    continue
                # Stop at a paragraph that itself starts with a known key
                # -- that paragraph belongs to the next key, not to ours.
                pfirst = pstripped.splitlines()[0].strip().lower()
                if any(pfirst.startswith(other.lower()) for other in _SHORT_HEADER_KEYS):
                    break
                value_lines.append(pstripped)
                # Take the first non-empty answer paragraph only.
                break
            if value_lines:
                out[k.lower()] = " ".join(
                    ln.strip() for ln in value_lines[0].splitlines() if ln.strip()
                )

    return out


# --- CLI (guard consumer) ---------------------------------------------------

# The §1 enumeration is the guard's business (which labels to pose), not the
# extractor's. The extractor reports WHAT it read; the guard decides if it is
# admissible. Kept here only so `--check-body` can emit a convenience flag for
# the bash, which would otherwise re-implement the case statement.
TIERS = ("DEEP", "MED", "LIGHT")
GENRES = (
    "lean", "qc", "training", "genai", "notebook-python", "notebook-dotnet",
    "notebook-lean", "slides", "docs", "guard", "refactor", "ledger", "readme",
    "test", "tooling", "research-code",
)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="Read a Grain tag from a PR body (shared extractor, #9485)."
    )
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--body", metavar="TEXT", help="the PR body inline")
    src.add_argument("--body-file", metavar="FILE", help="path to the PR body")
    args = p.parse_args(argv)

    body = args.body if args.body is not None else Path(args.body_file).read_text(
        encoding="utf-8"
    )
    g = parse_grain_tag(body)
    # Short-header trio (#9861) is parsed independently of the Grain tag: a
    # body can carry it (or part of it) even when the Grain tag is absent.
    # The guard reads both and applies separate labels.
    sh = parse_short_header(body)
    short_complete = all(sh[k] is not None for k in ("quoi", "preuve", "perimetre"))
    # `prev:` close-keyword scan (#10093): runs on the body the same way the
    # blocking job runs on commit messages. Reported as a field so the
    # advisory job can label without re-implementing the scan.
    prev_hits = find_prev_close_keywords(body)
    if g is None:
        # No TIER/GENRE anywhere: the one substance the protocol will not
        # relax. The guard poses `variation-tag-missing`. Short-header is
        # reported anyway (its own job consumes it).
        print(json.dumps({"present": False, "tier": None, "genre": None,
                          "lane": None, "tier_valid": False, "genre_valid": False,
                          "prev_present": False, "prev_exempt": False,
                          "prev_tier": None, "prev_genre": None, "prev_pr": None,
                          "quoi": sh["quoi"], "preuve": sh["preuve"],
                          "perimetre": sh["perimetre"],
                          "short_header_complete": short_complete,
                          "prev_close_keyword_hits": prev_hits}))
        return 0
    tier_valid = g["tier"] in TIERS
    genre_valid = g["genre"] in GENRES
    pv = parse_prev(body)
    print(json.dumps({
        "present": True,
        "tier": g["tier"],
        "genre": g["genre"],
        "lane": g["lane"],
        "tier_valid": tier_valid,
        "genre_valid": genre_valid,
        "prev_present": pv["present"],
        "prev_exempt": pv["exempt"],
        "prev_tier": pv["tier"],
        "prev_genre": pv["genre"],
        "prev_pr": pv["pr_number"],
        "quoi": sh["quoi"],
        "preuve": sh["preuve"],
        "perimetre": sh["perimetre"],
        "short_header_complete": short_complete,
        "prev_close_keyword_hits": prev_hits,
    }, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
