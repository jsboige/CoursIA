"""Couche de detection pure des pathologies de syntaxe des tableaux Markdown.

Module extrait de scan_md_table_syntax.py (tranche T7, #26364) : il recoit du
texte ou des structures deja lues et rend des structures. Aucune lecture de
fichier, aucun appel reseau, aucune ecriture, aucun code de sortie, aucune
lecture de l'horloge, aucune journalisation, aucun print.

Les regles de detection (regexes, decoupage en blocs, comptage de colonnes et
sept pathologies) vivent ici ; l'organe scan_md_table_syntax.py les re-exporte
et garde la marche sur les fichiers et la ligne de commande.
"""
from __future__ import annotations

import pathlib
import re


# ---------------------------------------------------------------------------
# Regexes
# ---------------------------------------------------------------------------

# A fence delimiter (``` or ~~~), possibly indented. Lines inside a fence are
# code -- a `|` there is a shell/pipe operator, NOT a table column, and must
# not be analyzed. We track fence state linearly (a ``` opens, the next ```
# closes; ~~~ mirrors). The opener may carry an info string (```javascript)
# and may be indented to a list item's content indent: GFM fences live inside
# list items at 4-8 spaces (structure-presentation.md charts, #15719), and a
# 4+-space ``` that is NOT a list fence opens an indented code block whose
# lines are code all the same -- opening on any indentation is therefore safe
# for pipe analysis either way.
FENCE_OPEN_RE = re.compile(r'^\s*(`{3,}|~{3,})')

# The closing fence: a bare fence run, whitespace only. CommonMark forbids an
# info string on a closer, so a ```` ```javascript ```` line inside an open
# fence is CONTENT, not a close. Closing on info strings inverted the state
# for the rest of the file (bonnes-pratiques.md #15719: the JS ``||`` lines
# after the phantom close were scanned as table blocks).
FENCE_CLOSE_RE = re.compile(r'^\s*(`{3,}|~{3,})\s*$')

# A line that "looks like a table row": contains a pipe. We do not require
# leading/trailing `|` (GFM tables may omit the outer borders). A lone `|`
# in flowing prose (e.g. "a | b" as an English aside) CAN trip this, so the
# block-grouper additionally requires the run to look table-like (>= 2 rows,
# or a separator present) before reporting pathologies -- a single ``a | b``
# line never forms a block of >= 2 and is thus ignored.
PIPE_LINE_RE = re.compile(r'\|')

# A GFM table separator row: optional leading/trailing pipe, then one or more
# cells of the form `:?-+:?` (dashes, optionally colon-padded for alignment),
# joined by pipes. e.g. `|---|---|`, `|:---:|---:|`, `---|---`.
# An optional blockquote marker ``>`` is tolerated: a GFM table wrapped in a
# blockquote keeps its separator as ``> |---|---|``, and ``^\s*`` alone missed
# the ``>`` and flagged valid blockquote tables as NO_SEP (ICT-0-Annexe, #10097).
SEP_ROW_RE = re.compile(
    r'^\s*>?\s*\|?\s*:?-+:?\s*(\|\s*:?-+:?\s*)+\|?\s*$'
)

# A markdown heading line (`#`..`######`). A heading directly above a table is
# a valid, common pattern that does NOT need a blank line before the table --
# excluding headings from NO_BLANK_BEFORE/AFTER avoids flagging it.
HEADING_RE = re.compile(r'^\s{0,3}#{1,6}\s')

# Spans whose interior `|` must NOT count as a column delimiter (GFM-correct
# column counting). Three classes, all NON-ACTIONABLE (flagging them would tell
# the author to "fix" something that is already correct, or impossible to fix):
#   1. Inline code spans `` `...` `` -- for the LOGICAL column count (COL_MISMATCH)
#      a `|` inside `` `a|b` `` is a literal, not a delimiter; counting it (as
#      the #10097 preliminary ``gh api`` sample did for `` `Crossover | Mutation` ``
#      is a FALSE positive on the count (cmark-gfm / the standard GFM renderer
#      protects code spans). NOTE: this protection does NOT hold on the notebook
#      renderer, which splits cells on raw ``|`` -- so the same bare pipe is also
#      surfaced by the separate CODE_SPAN_PIPE pathology.
#   2. Escaped pipes ``\|`` -- the GFM-correct way to put a literal `|` in a
#      cell. The author did it RIGHT; flagging it is a false positive
#      (e.g. ``P(S=T\|C=T)`` in Infer-4 cell[7]).
#   3. Inline math ``$...$`` -- a `|` there is an absolute-value / norm bar in
#      LaTeX. It CANNOT be escaped (``$\|x\|$`` breaks the math), so flagging it
#      is non-actionable noise; current GitHub renders ``$|x|$`` correctly in
#      tables. Excluded by deliberate conservative choice.
CODE_SPAN_RE = re.compile(r'(`+)[^`]*\1')
# KaTeX-faithful inline-math span. The bare ``\$[^$\n]*\$`` treated two
# currency amounts in a cost table (``$15.00 | ~$0.75``) as ONE math span,
# swallowing the cell-delimiter pipe and false-positive-ing COL_MISMATCH on
# every price column fleet-wide. The real delimiter rule (KaTeX / GFM math):
# the opening ``$`` is NOT preceded by an alnum, and the closing ``$`` is NOT
# followed by an alnum. ``$0.75`` has the ``$`` followed by ``0`` so it cannot
# close a span, while ``$|x|$`` and ``$P(z_t|z_{t-1})$`` keep clean boundaries
# and stay protected. See #10097 (currency-price COL_MISMATCH FP class).
MATH_SPAN_RE = re.compile(r'(?<![A-Za-z0-9])\$[^$\n]*\$(?![A-Za-z0-9])')
ESCAPED_PIPE_RE = re.compile(r'\\\|')

# Conditional-probability / function-call notation: ``P(x|y)``, ``O(|A|*|S|)``,
# ``Cov(a|b)`` -- a ``|`` inside such a ``Letter(...)`` span is a math conditional
# bar, NOT a table column delimiter. Excluding these lines from block grouping
# prevents two consecutive ``P(X|Y)`` prose lines (e.g. an exercise enumerating
# conditional probabilities) from being mistaken for a 2-row table block, which
# was the dominant false-positive source on the Probas family (~71% of the
# NO_BLANK findings were ``P(X|Y)`` math pipes). See #10097.
COND_NOTATION_RE = re.compile(r'[A-Za-z]\([^)]*\|[^)]*\)')

# ORPHAN_TABLE_ROW lookahead bound: how many lines forward from a recognized
# table block's end we scan for an orphan pipe-line. A bound of 30 covers the
# `Figure extraite de ...` paragraph (~6 lines) + an empty line + the orphan
# row, which is the canonical c.770/#10097 pattern; larger values would catch
# more but risk false positives on legitimately-spaced prose later in the doc
# (an unrelated `| a | b |` enumeration).
ORPHAN_LOOKAHEAD = 30

# List-item marker (CommonMark): a line beginning with a bullet (``-``/``*``/
# ``+``) or an ordered-list marker (``1.``/``1)``) after up to 3 leading spaces.
# GFM parses list items BEFORE tables, so a list-item line is never a table row:
# any ``|`` in it is literal content. Excluding list items from table-block
# grouping kills the bare absolute-value math-pipe false positive -- e.g.
# ``- |r| > 0.7`` (Pearson correlation in a sub-list, 7_Code_Interpreter cell
# 36, the root cause of the c.198 #10221 retraction) -- without touching real
# tables: a GFM table row never starts with a list marker. See #10097.
LIST_MARKER_RE = re.compile(r'^ {0,3}(?:[-*+]|[0-9]{1,9}[.)])(?:[ \t]+|$)')

# A navigation strip: ``**Navigation** : [..](..) | [..](..)`` (the space before
# the colon is optional; a bare ``Index`` word may sit in a cell). The pipes
# separate navigation links, never table columns -- GFM parses no table there,
# so an ORPHAN_TABLE_ROW on such a line is a false positive. Killed here at the
# source, never "repaired" by inventing a header: #15719 names this class
# explicitly. The guard is anchored on the bold label at line start, so a real
# bordered row ``| **Navigation** : x | y |`` is untouched.
NAV_STRIP_RE = re.compile(r'^\s*\*\*\s*Navigation\s*\*\*\s*:')

# The unlabelled twin of the above, the QC-Py-Cloud form:
# ``[< Retour au sommaire](../README.md) | [Suivant : Risk Parity >](./x.ipynb)``.
# Requires EVERY pipe-separated segment to be a markdown link AND at least one
# link text to carry navigation vocabulary -- a genuine two-column link table
# row (``| [a](a.md) | [b](b.md) |``) has a leading cell pipe and no nav wording,
# so it is not matched.
NAV_LINK_LINE_RE = re.compile(
    r'^\s*\[[^\]]*\]\([^)]*\)\s*(?:\|\s*\[[^\]]*\]\([^)]*\)\s*)+$'
)
NAV_VOCAB_RE = re.compile(
    r'Pr[ée]c[ée]dent|Suivant|Retour|Sommaire|\bIndex\b|\bNext\b|\bPrev\b|'
    r'\bPrevious\b|\bBack\b|\bHome\b|<\s*\]|\[\s*>',
    re.I,
)
# The arrow forms cover the wordless series footer ``[Risk Parity <](x.ipynb) |
# [MLP Forecasting >](y.ipynb)`` (QC-Py-Cloud-10, #15719 residual): the link
# text's trailing ``<`` / leading ``>`` carries the prev/next semantics that
# the vocabulary words carry elsewhere.

# #15719 names this class explicitly ("métadonnées de forme
# ``**Durée estimée** : ... | **Prérequis** : ...``"). The colon is required
# BEFORE the first pipe, which is what separates a metadata line from a
# borderless table row whose first cell merely starts with such a word
# (``**Durée** | 2h`` has no colon there and stays a table row).
#
# That colon-before-the-pipe IS the property; the label whitelist this rule
# opened with was incidental, and it was the incidental part that broke:
# ``GameTheory/LEAN_INVENTORY.md`` carries seven ``**Compilation** : ``lake
# build`` — SUCCESS | **COMPLET : 0 sorry**`` banners -- structurally identical
# to the ``Durée``/``Prérequis`` ones, and a whitelist cannot foresee the next
# label. The rule is therefore stated on the property itself, anchored on the
# bold label at line start (a real bordered row starts with its cell pipe:
# ``| **Navigation** : x | y |`` is untouched).
META_STRIP_RE = re.compile(r'^\s*\*\*[^|\n]*:', re.I)


def _has_delimiter_pipe(line):
    """True if ``line`` has a pipe that could be a GFM table column delimiter.

    A pipe that survives removal of inline code, inline math, escaped pipes, and
    ``Letter(...|...)`` conditional notation is a candidate delimiter; a line
    whose only pipes live inside those spans is math/prose, not a table row.
    Mirrors the protection already applied by ``_column_count`` (which handles
    code/math/escaped) and extends it to bare ``P(X|Y)`` plain-text conditional
    notation that ``$...$`` stripping does not reach. A list-item line (CommonMark
    marker) is never a table row, so its pipes are content regardless. Same for
    the navigation and metadata strips of #15719 -- their pipes separate links or
    labelled fields, never cells.
    """
    if LIST_MARKER_RE.match(line):
        return False
    if NAV_STRIP_RE.match(line) or META_STRIP_RE.match(line):
        return False
    if NAV_LINK_LINE_RE.match(line) and NAV_VOCAB_RE.search(line):
        return False
    t = CODE_SPAN_RE.sub('', line)
    t = MATH_SPAN_RE.sub('', t)
    t = ESCAPED_PIPE_RE.sub('', t)
    t = COND_NOTATION_RE.sub('', t)
    return '|' in t


# ---------------------------------------------------------------------------
# Core: find table blocks in a list of (1-indexed) source lines
# ---------------------------------------------------------------------------

def _find_table_blocks(lines):
    """Return a list of table blocks.

    A block = dict(start, end, rows, has_sep, sep_index) spanning consecutive
    pipe-lines (1-indexed line numbers), tracked OUTSIDE code fences.
    """
    blocks = []
    in_fence = False
    fence_marker = None
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        stripped = line.strip()
        # Fence state transitions
        if in_fence:
            m = FENCE_CLOSE_RE.match(line)
            if m and m.group(1)[0] == fence_marker:
                in_fence = False
                fence_marker = None
            i += 1
            continue
        m = FENCE_OPEN_RE.match(line)
        if m:
            in_fence = True
            fence_marker = m.group(1)[0]
            i += 1
            continue
        # Not in a fence: is this a pipe-line? (math/conditional pipes excluded)
        if not stripped or not _has_delimiter_pipe(line):
            i += 1
            continue
        # Start of a potential pipe-line run
        start = i
        rows = []
        while i < n:
            l = lines[i]
            ls = l.strip()
            if not ls or not _has_delimiter_pipe(l):
                break
            # stop if a fence opens mid-run
            if FENCE_OPEN_RE.match(l):
                break
            rows.append((i + 1, l))  # 1-indexed line number
            i += 1
        if len(rows) >= 2:
            # Determine if the run contains a separator row (GFM table).
            sep_index = None
            for idx, (lnum, l) in enumerate(rows):
                if SEP_ROW_RE.match(l.strip()):
                    sep_index = idx
                    break
            blocks.append({
                "start": start + 1,   # 1-indexed
                "end": rows[-1][0],
                "rows": rows,
                "has_sep": sep_index is not None,
                "sep_index": sep_index,
            })
        # else: a lone pipe-line (or run of 1) -- not a table, skip
    return blocks


def _build_fence_state(lines):
    """Return a list ``state[i] = True`` iff line ``i`` (0-indexed) is INSIDE a fenced code block.

    A fence opens at line ``i`` (matches ``FENCE_OPEN_RE``) and stays open until
    the next line whose opening fence uses the same character (`` ``` `` or ``~~~``).
    Used by ``detect_md_table_syntax`` to skip pipe-lines that live inside a code
    block -- GFM does not parse tables inside fences, so a ``| grep | wc`` line in
    a ``\\`\\`\\`bash`` block is literal prose, not a table continuation. c.770
    pre-c.771 scanner treated these as orphan continuation rows and produced
    false-positive ORPHAN_TABLE_ROW findings (reproduced 2026-08-31 by po-2025
    adjoint on PR #13843).
    """
    n = len(lines)
    state = [False] * n
    in_fence = False
    marker = None
    for i in range(n):
        if in_fence:
            state[i] = True
            m = FENCE_CLOSE_RE.match(lines[i])
            if m and m.group(1)[0] == marker:
                in_fence = False
                marker = None
            continue
        m = FENCE_OPEN_RE.match(lines[i])
        if m:
            in_fence = True
            marker = m.group(1)[0]
    return state


def _is_padded_delimiter(span, index):
    """True if ``span[index]`` is a ``|`` acting as a table cell delimiter.

    ``MATH_SPAN_RE`` can conservatively bridge two currency markers across a cell
    delimiter (``Input ($/1M) | Output ($/1M)``): a whitespace-padded pipe inside
    such a match is that delimiter, not math content.
    """
    return (
        index > 0
        and index + 1 < len(span)
        and span[index - 1].isspace()
        and span[index + 1].isspace()
    )


def _math_span_filler(match):
    """Replace a ``MATH_SPAN_RE`` match, keeping the delimiters it swallowed.

    The span is neutralized, but a whitespace-padded pipe inside it is preserved
    (see ``_is_padded_delimiter``). Without this, the header
    ``| Modèle | Input ($/1M tokens) | Output ($/1M tokens) | Vitesse |`` loses its
    middle delimiter, counts one column short, and every data row of that table
    is reported as ``COL_MISMATCH``.
    """
    span = ESCAPED_PIPE_RE.sub('', match.group(0))
    return ''.join(
        '|' if char == '|' and _is_padded_delimiter(span, index) else 'X'
        for index, char in enumerate(span)
    )


def _column_count(line):
    """Count GFM table columns in a line.

    Strips protected spans (inline code, escaped pipes, inline math -- see the
    CODE_SPAN_RE / MATH_SPAN_RE / ESCAPED_PIPE_RE block above) so their interior
    pipes are not mistaken for delimiters, then drops the optional outer-border
    empty cells (a borderless ``a | b | c`` row has the same 3 columns as the
    bordered ``| a | b | c |``). Returns the logical column count.
    """
    tmp = CODE_SPAN_RE.sub('X', line)
    tmp = MATH_SPAN_RE.sub(_math_span_filler, tmp)
    tmp = ESCAPED_PIPE_RE.sub('X', tmp)
    parts = tmp.split('|')
    if parts and parts[0].strip() == '':
        parts = parts[1:]
    if parts and parts[-1].strip() == '':
        parts = parts[:-1]
    return len(parts)


def _has_bare_pipe_in_code_span(line):
    """True if an inline code span in ``line`` holds a bare ``|`` (not ``\\|``).

    The notebook renderer splits GFM table cells on raw ``|`` without protecting
    inline code spans, so a bare pipe inside `` `` `...` `` `` in a table cell
    breaks the column layout (the row drifts from the header and the whole table
    is demoted to a paragraph). Escaped ``\\|`` inside the code span is safe on
    every renderer, so only the bare form is flagged.
    """
    for m in CODE_SPAN_RE.finditer(line):
        span = m.group(0)
        if '|' in ESCAPED_PIPE_RE.sub('', span):
            return True
    return False


def _has_bare_pipe_in_math_span(line):
    """True if a real inline-math span holds a raw ``|``.

    ``MATH_SPAN_RE`` can conservatively bridge two currency markers across a cell
    delimiter (``Input ($/1M) | Output ($/1M)``). A whitespace-padded pipe inside
    such a match is the table delimiter, not math content, so it remains excluded.
    Already escaped ``\\|`` forms are safe and excluded too.
    """
    for match in MATH_SPAN_RE.finditer(line):
        span = ESCAPED_PIPE_RE.sub('', match.group(0))
        for index, char in enumerate(span):
            if char != '|':
                continue
            if not _is_padded_delimiter(span, index):
                return True
    return False


def _is_blank(line):
    # A bare blockquote marker ``>`` (optionally followed by whitespace) renders
    # as a blank separator within a blockquote -- it provides the same visual
    # separation between a table and surrounding prose as a true blank line, so
    # for the table-glue checks (NO_BLANK_BEFORE/AFTER) it counts as blank
    # (a ``>`` line does NOT glue a blockquote table to its neighbors).
    s = line.strip()
    return s == "" or s == ">"


# ---------------------------------------------------------------------------
# Pathology detection on a cell/file's lines
# ---------------------------------------------------------------------------

def detect_md_table_syntax(
        lines, source_label="line", detect_math_span_pipes=False):
    """Detect table pathologies in a list of source lines.

    ``detect_math_span_pipes`` is notebook-specific: the notebook renderer splits
    table cells before rendering inline math, while regular GitHub Markdown renders
    raw absolute-value bars inside math spans correctly.

    Returns a list of findings: dict(pathology, line, detail, snippet).
    `line` is 1-indexed within `lines`. `source_label` is used only for the
    human report (e.g. "cell[12]" vs "line").
    """
    findings = []
    n = len(lines)
    blocks = _find_table_blocks(lines)
    fence_state = _build_fence_state(lines)

    for blk in blocks:
        rows = blk["rows"]
        # --- NO_SEP: a run of >= 3 pipe-lines with no separator row ---
        if not blk["has_sep"] and len(rows) >= 3:
            lnum, l = rows[0]
            findings.append({
                "pathology": "NO_SEP",
                "line": lnum,
                "detail": (
                    f"bloc table de {len(rows)} lignes sans ligne separateur "
                    f"('|---|') -> rendu en bloc <pre> au lieu d'une table"
                ),
                "snippet": l.strip()[:80],
            })
            # NO_SEP blocks are not GFM tables, so COL_MISMATCH does not apply
            # (the table is not recognized at all). Continue to blank-line
            # checks below, which still matter (a pre block glued to prose is
            # still ugly) -- but the primary defect here is NO_SEP.
            continue

        # --- COL_MISMATCH: recognized table (has sep), data-row pipe drift ---
        if blk["has_sep"]:
            sep_idx = blk["sep_index"]
            # Header is the row immediately above the separator (GFM layout).
            if sep_idx == 0:
                # Separator with no header above -- malformed; NO_SEP-like.
                lnum, l = rows[0]
                findings.append({
                    "pathology": "NO_SEP",
                    "line": lnum,
                    "detail": "ligne separateur sans en-tete au-dessus",
                    "snippet": l.strip()[:80],
                })
            else:
                header_lnum, header_line = rows[sep_idx - 1]
                header_cols = _column_count(header_line)
                # Check data rows (those below the separator).
                for idx in range(sep_idx + 1, len(rows)):
                    d_lnum, d_line = rows[idx]
                    d_cols = _column_count(d_line)
                    if d_cols != header_cols:
                        findings.append({
                            "pathology": "COL_MISMATCH",
                            "line": d_lnum,
                            "detail": (
                                f"{d_cols} colonnes vs {header_cols} dans l'en-tete "
                                f"-> colonne fantome (un '|' nu non-echappe dans la "
                                f"cellule ? echapper en '\\|')"
                            ),
                            "snippet": d_line.strip()[:80],
                        })

            # --- CODE_SPAN_PIPE: bare | inside an inline code span in a row ---
            # The logical column count (COL_MISMATCH) excludes code-span pipes, so
            # this does not surface there -- but the notebook renderer splits
            # cells on raw | WITHOUT protecting code spans, so a bare pipe inside
            # ``...`` makes the row drift from the header and demotes the whole
            # table to a paragraph. Escape as \| (safe on every renderer).
            for c_lnum, c_line in rows:
                if _has_bare_pipe_in_code_span(c_line):
                    findings.append({
                        "pathology": "CODE_SPAN_PIPE",
                        "line": c_lnum,
                        "detail": (
                            "pipe brute dans un code span (``...``) d'une cellule "
                            "de table -> le renderer notebook decoupe la cellule "
                            "et casse la table ; echapper en '\\|'"
                        ),
                        "snippet": c_line.strip()[:80],
                    })
                if (detect_math_span_pipes
                        and _has_bare_pipe_in_math_span(c_line)):
                    findings.append({
                        "pathology": "MATH_SPAN_PIPE",
                        "line": c_lnum,
                        "detail": (
                            "pipe brute dans un span mathematique ($...$) d'une "
                            "cellule de table -> le renderer notebook decoupe la "
                            "cellule et casse la table ; utiliser \\mid (condition, "
                            "ex. p(a \\mid s)) ou \\vert (valeur absolue), TOUJOURS "
                            "espaces : une commande LaTeX collee a la lettre "
                            "suivante est absorbee et devient non definie"
                        ),
                        "snippet": c_line.strip()[:80],
                    })

        # --- NO_BLANK_BEFORE: line immediately before the block is prose ---
        # block occupies lines [blk['start'] .. blk['end']] (1-indexed) in the
        # ORIGINAL line numbering. rows[0][0] == blk['start'].
        prev_idx = blk["start"] - 2  # 0-indexed of the line before the block
        if prev_idx >= 0:
            prev = lines[prev_idx]
            if (not _is_blank(prev)
                    and not HEADING_RE.match(prev)
                    and not PIPE_LINE_RE.search(prev)):
                findings.append({
                    "pathology": "NO_BLANK_BEFORE",
                    "line": blk["start"],
                    "detail": (
                        "ligne non-vide precede immediatement le bloc table "
                        "-> fusion avec le paragraphe (ajouter une ligne vide)"
                    ),
                    "snippet": prev.strip()[:80],
                })

        # --- NO_BLANK_AFTER: line immediately after the block is prose ---
        next_idx = blk["end"]  # 0-indexed of the line after the block
        if next_idx < n:
            nxt = lines[next_idx]
            if (not _is_blank(nxt)
                    and not HEADING_RE.match(nxt)
                    and not PIPE_LINE_RE.search(nxt)):
                findings.append({
                    "pathology": "NO_BLANK_AFTER",
                    "line": blk["end"],
                    "detail": (
                        "ligne non-vide suit immediatement le bloc table "
                        "-> fusion avec le paragraphe suivant (ajouter une "
                        "ligne vide)"
                    ),
                    "snippet": nxt.strip()[:80],
                })

        # --- ORPHAN_TABLE_ROW: pipe-line that LOST its table header ---
        # For a recognized GFM table (sep present), scan forward from the block
        # end through intervening non-pipe content (prose / image / italic /
        # list / fence). The FIRST pipe-line within ORPHAN_LOOKAHEAD lines
        # whose column count matches the header's (or differs by exactly 1,
        # a common off-by-one when authors trim a trailing |) is an orphan
        # continuation row -- it lost its header/separator, so GFM renders
        # it as literal pipe-prefixed prose. Actionable fix: re-declare the
        # header BEFORE the orphan rows (do NOT just add a `|---|` -- that
        # would make the orphans a brand-new table with their own column
        # count, hiding the realignment the author intended).
        # See #10097 (c.770 user extension, 2026-08-31).
        if blk["has_sep"] and sep_idx > 0:
            header_line = rows[sep_idx - 1][1]
            header_cols = _column_count(header_line)
            end_idx = blk["end"]  # 0-indexed of last pipe-line
            j = end_idx + 1
            gap = 0
            while j < n and gap < ORPHAN_LOOKAHEAD:
                # Skip lines INSIDE fenced code blocks: GFM does not parse tables
                # inside fences, so a `| grep | wc` line in a ```bash block is
                # literal prose, not a table continuation. (c.773 -- po-2025
                # adjoint FP on #13843 reproduced 2026-08-31.)
                if fence_state[j]:
                    gap += 1
                    j += 1
                    continue
                if not _has_delimiter_pipe(lines[j]):
                    # A heading between the table and the candidate orphan is a
                    # hard break (the author started a NEW section -> the
                    # pipe-line that follows is the start of a new table, not
                    # a continuation of the prior one). Without this guard,
                    # the canonical README pattern (a `Famille | Modules | ...`
                    # table, then `### Strate 1`, then `| Document | Contenu |`)
                    # would be misflagged as an orphan.
                    if HEADING_RE.match(lines[j]):
                        break
                    gap += 1
                    j += 1
                    continue
                cand_lnum = j + 1
                cand_line = lines[j]
                cand_cols = _column_count(cand_line)
                # If the candidate is itself a header (followed by a separator
                # row on the next line), it is the START of a new table, not an
                # orphan continuation of the prior one. Skip without flagging.
                if (j + 1) < n and SEP_ROW_RE.match(lines[j + 1].strip()):
                    break
                if abs(cand_cols - header_cols) <= 1:
                    findings.append({
                        "pathology": "ORPHAN_TABLE_ROW",
                        "line": cand_lnum,
                        "detail": (
                            f"ligne pipe apres break (image/italic/prose) suivant "
                            f"une table reconnue (header {header_cols} colonnes, "
                            f"orpheline {cand_cols}) -> rendue comme paragraphe "
                            f"literal ; re-declarer le header avant cette ligne"
                        ),
                        "snippet": cand_line.strip()[:80],
                    })
                    break
                break

    findings.sort(key=lambda f: (f["line"], f["pathology"]))
    return findings


# Out-of-scope zones excluded by DEFAULT (override with --include-all). Per the
# #10097 post-merge re-measure, ~73% of the raw defect count lives in committed
# *agent conversation transcripts* and *generated reports* where "GFM table
# rendering" is meaningless -- fixing them by hand rewrites a journal or a
# machine-generated doc, which is the opposite of the file's purpose. The
# scanner must exclude these zones itself (a rule each worker recalls is not
# applied; a default `--exclude` is). See #10097 comment (re-measure on main).
#
#   (a) Roo-Code/Corrections/**        -- Roo agent task transcripts committed
#                                         as "corriges d'atelier" (a journal,
#                                         not rendered prose). ~238/324 defects.
#   (b) Argumentum/**/*_Report.md      -- machine-generated Git-archaeology /
#                                         validation reports (not authored prose).
#   (c) *_output.ipynb                 -- papermill/execution artefacts (already
#                                         excluded by other gates; kept here for
#                                         a single source of truth).
# Matched by path PARTS (robust to repo layout changes) so the rule is a
# directory-shape / filename pattern, not a fragile absolute path.


def _is_out_of_scope(path_str):
    """True if `path_str` is a committed-transcript / generated-report /
    execution-artefact zone the scanner should exclude by default (#10097).
    Returns (excluded: bool, reason: str|None) so callers can tally the drop."""
    p = pathlib.Path(path_str)
    parts = [str(x) for x in p.parts]
    name = p.name
    # (a) Roo-Code/Corrections/** -- a Corrections dir anywhere under a Roo-Code dir.
    if "Corrections" in parts and "Roo-Code" in parts:
        return True, "Roo-Code/Corrections transcript"
    # (b) Argumentum/**/*_Report.md -- generated report under the Argumentum tree.
    if "Argumentum" in parts and name.endswith("_Report.md"):
        return True, "Argumentum generated report"
    # (c) *_output.ipynb -- execution artefact.
    if name.endswith("_output.ipynb"):
        return True, "execution artefact"
    return False, None
