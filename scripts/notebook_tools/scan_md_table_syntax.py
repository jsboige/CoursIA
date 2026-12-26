#!/usr/bin/env python3
"""Source-level lint for GFM markdown table syntax defects.

Detects seven pathologies that break table rendering in the GitHub preview
(source-level, render-agnostic -- it flags the *convention violation* that
breaks rendering on at least one common renderer, not a post-render check):

  - **COL_MISMATCH**: within a recognized table (one that HAS a `|---|`-shaped
    separator row), a data row's raw ``|`` count differs from the header row's.
    Canonical cause (MGS-03-Eukaryote-CSharp cell[13], #10097): a bare ``|`` inside a
    cell that the author did not escape as ``\\|`` -- e.g. ``| Scope |
    `Crossover | Mutation` | ... |`` reads as 5 columns where the header had 4.
    A source-level lint counts raw pipes (it does not try to honor inline-code
    spans, because not every renderer does either -- the portable convention is
    to escape the pipe as ``\\|``). See #10097 acceptance sample.

  - **CODE_SPAN_PIPE**: a BARE ``|`` inside an inline code span (`` `` `...` `` ``)
    within a recognized table row. The logical column counter (``_column_count``)
    deliberately excludes code-span pipes, so this does NOT show as COL_MISMATCH
    -- but the notebook renderer (notebooks.githubusercontent.com) splits cells on
    raw ``|`` WITHOUT protecting code spans, so a row like
    `` | ceci | `P[|emp-true|>eps]` | ... | `` acquires excess columns, drifts
    from the header, and the WHOLE table is demoted to a paragraph (renders as
    literal pipes + ``\n``). Confirmed on MLC-08c-Borne-Temoin-Concentration-Python cell[12]
    (#12220). Escaping the pipe as ``\\|`` inside the code span is safe on every
    renderer -- this is the actionable fix.

  - **MATH_SPAN_PIPE** (notebooks only): a raw ``|`` inside ``$...$`` within a
    recognized table row. GitHub's notebook renderer splits cells before math
    rendering, so ``$|F_B| / |A|$`` creates phantom columns. Regular ``.md``
    rendering remains out of scope because it handles this notation correctly.
    The portable notebook fix is pipe-free LaTeX: ``\\mid`` for a conditional
    (``p(a \\mid s)``) or ``\\vert`` for an absolute value. Always space the
    operator -- a control word glued to the following letter is absorbed by it,
    which makes the command undefined.

  - **NO_SEP**: a run of 3+ consecutive ``|``-shaped lines with NO
    ``:?-+:?`` separator row among them. GFM does not recognize the block as a
    table without the separator and renders it as a ``pre`` block instead
    (MGS-15-LandscapeAnalysis-CSharp cell[5]/cell[22]). A 3-line floor avoids flagging
    a stray two-line ``| a | b |`` snippet that is not meant to be a table.

  - **NO_BLANK_BEFORE**: a non-blank, non-heading, non-table line immediately
    precedes a table block. GFM (CommonMark) requires a blank line separating a
    paragraph from a following table; without it the table is absorbed into the
    paragraph and does not render as a table (MGS-01-Introduction-CSharp, #10097).

  - **NO_BLANK_AFTER**: the symmetric case -- a non-blank, non-heading,
    non-table line immediately follows a table block, merging the next
    paragraph into it.

  - **ORPHAN_TABLE_ROW** (new, c.770 user extension of #10097, 2026-08-31):
    a pipe-line that appears LATER in the file, AFTER a recognized table
    block (one that HAS a `|---|`-shaped separator row), separated from it
    by intervening prose / image (`![...](...)`) / italic / list / fence
    content. GFM terminates a table at the first non-pipe-line, so any
    pipe-line appearing AFTER that break is no longer part of the table --
    it renders as a literal pipe-prefixed paragraph (column alignment is
    lost, the table effectively ends early).
    The canonical pattern is a `![image](path)` Figure-extraite block
    inserted between the header / separator and the remaining data rows
    (the base scanner catches the symptom -- a NO_SEP block of N orphan
    rows -- but misses the cause: the orphan is a CONTINUATION of the prior
    table that lost its header. Actionable fix differs: re-declare the
    header BEFORE the orphan rows, not add a `|---|` separator).
    A run-of-1 orphan (single pipe-line after the break) is below the
    `len(rows) >= 2` floor and is silently skipped by the base scanner.
    Detected firsthand on `docs/ict/dissociations-matrix.md` L209
    (`Fermeture du lacet` row) and on
    `MyIA.AI.Notebooks/IIT/ICT-Series/README.md` L94/L115/L183 (NO_SEP).
    Detection logic: for each recognized table block, scan forward from
    the block end through intervening non-pipe content; the FIRST
    subsequent pipe-line within ORPHAN_LOOKAHEAD lines whose column count
    matches the header's (or differs by exactly 1, a common off-by-one
    when authors trim a trailing `|`) raises ORPHAN_TABLE_ROW. The
    lookahead is bounded so sparse, never-claimed pipe-lines later in the
    document do not produce noise.

Scope (HORS scope, volontaire):
  - Render aesthetics (column width, padding) -- eye-judgement, not automatable.
  - Prose-vs-table-content coherence -- axe #8052/#8364 (scan_quant_classify).
  - Box-drawing / monospace grids -- axe #3969 (Sudoku grids), already decided
    out.

Usage:
  python scan_md_table_syntax.py <notebook-or-dir-or-md> [...] [--json] [--check]
  --check  exit 1 if >=1 finding (CI-ready); without it, exit 0 always on success.
  A scan that finds NOTHING to scan (no .ipynb/.md/README* under the targets,
  or a missing path) exits 2 with a stderr message -- a vacuous ``0 findings``
  is never printed, so a mistyped ``--root`` cannot masquerade as a clean scan
  (same guard as scan_md_hierarchy.py, #3968).

See #10097, #3966.
"""
import argparse
import json
import sys
import pathlib

from prose.md_table_syntax_detect import (  # noqa: F401 -- re-exporte l'espace de noms
    CODE_SPAN_RE,
    COND_NOTATION_RE,
    ESCAPED_PIPE_RE,
    FENCE_CLOSE_RE,
    FENCE_OPEN_RE,
    HEADING_RE,
    LIST_MARKER_RE,
    MATH_SPAN_RE,
    META_STRIP_RE,
    NAV_LINK_LINE_RE,
    NAV_STRIP_RE,
    NAV_VOCAB_RE,
    ORPHAN_LOOKAHEAD,
    PIPE_LINE_RE,
    SEP_ROW_RE,
    _build_fence_state,
    _column_count,
    _find_table_blocks,
    _has_bare_pipe_in_code_span,
    _has_bare_pipe_in_math_span,
    _has_delimiter_pipe,
    _is_blank,
    _is_out_of_scope,
    _is_padded_delimiter,
    _math_span_filler,
    detect_md_table_syntax,
)


# ---------------------------------------------------------------------------
# Notebook / markdown file walkers
# ---------------------------------------------------------------------------

def scan_notebook(path):
    """Scan a .ipynb: returns {path, findings: [{cell_index, ...pathology...}]}."""
    try:
        nb = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as e:
        return {"path": str(path), "error": str(e), "findings": []}
    findings = []
    for ci, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", [])
        lines = "".join(src).split("\n") if isinstance(src, list) else src.split("\n")
        for f in detect_md_table_syntax(lines, detect_math_span_pipes=True):
            findings.append({"cell_index": ci, **f})
    return {"path": str(path), "error": None, "findings": findings}


def scan_markdown(path):
    """Scan a .md/README file: returns {path, findings: [{line, ...pathology...}]}."""
    try:
        text = pathlib.Path(path).read_text(encoding="utf-8")
    except OSError as e:
        return {"path": str(path), "error": str(e), "findings": []}
    lines = text.split("\n")
    findings = detect_md_table_syntax(lines)
    return {"path": str(path), "error": None, "findings": findings}


def scan_path(path):
    """Dispatch on file type. Returns the per-file result dict."""
    p = pathlib.Path(path)
    s = str(path)
    if s.endswith(".ipynb"):
        return scan_notebook(s)
    if s.endswith(".md") or p.name.upper().startswith("README"):
        return scan_markdown(s)
    return {"path": s, "error": "unsupported file type", "findings": []}


# ---------------------------------------------------------------------------
# Recursive walker (skips .lake/, node_modules/, .git/, _archives/)
# ---------------------------------------------------------------------------

_SKIP_DIRS = {".lake", "node_modules", ".git", "_archives", ".pytest_cache",
              "__pycache__"}


def iter_targets(paths, include_all=False):
    """Yield .ipynb + .md + README* files under the given paths.

    By default out-of-scope zones (transcripts, generated reports, execution
    artefacts -- see `_is_out_of_scope`) are skipped; pass `include_all=True`
    to audit the raw corpus (the count then includes the ~73% journal noise)."""
    seen = set()
    for p in paths:
        pp = pathlib.Path(p)
        if pp.is_file():
            if str(pp) not in seen:
                seen.add(str(pp))
                yield str(pp)
        elif pp.is_dir():
            for f in pp.rglob("*"):
                if any(part in _SKIP_DIRS for part in f.parts):
                    continue
                if not f.is_file():
                    continue
                name = f.name
                if (name.endswith(".ipynb") or name.endswith(".md")
                        or name.upper().startswith("README")):
                    if not include_all and _is_out_of_scope(str(f))[0]:
                        continue
                    if str(f) not in seen:
                        seen.add(str(f))
                        yield str(f)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Source-level lint for GFM markdown table syntax defects. "
                    "See #10097, #3966.")
    ap.add_argument("paths", nargs="+",
                    help="notebook(s) / markdown file(s) / dir(s) to scan")
    ap.add_argument("--json", action="store_true", dest="as_json",
                    help="emit machine-readable JSON instead of a human report")
    ap.add_argument("--check", action="store_true",
                    help="exit 1 if >=1 finding (CI-ready). Without it, "
                         "exit 0 on success regardless of findings.")
    ap.add_argument("--include-all", action="store_true",
                    help="do NOT exclude out-of-scope zones (Roo-Code/Corrections "
                         "transcripts, Argumentum generated reports, *_output.ipynb "
                         "artefacts). By default these are excluded (#10097); use "
                         "this to audit the raw corpus including journal noise.")
    args = ap.parse_args(argv)

    # Count out-of-scope files for the exclusion summary (makes the reduced count
    # explicit -- a silently lower total could hide a regression).
    if args.include_all:
        targets = list(iter_targets(args.paths, include_all=True))
        excluded = []
    else:
        all_targets = list(iter_targets(args.paths, include_all=True))
        excluded = [t for t in all_targets if _is_out_of_scope(t)[0]]
        in_scope = [t for t in all_targets if not _is_out_of_scope(t)[0]]
        targets = in_scope
    if not targets:
        sys.stderr.write(
            "scan_md_table_syntax: rien a scanner sous "
            f"{args.paths} (aucun .ipynb/.md/README*). Exit 2.\n")
        return 2

    results = [scan_path(t) for t in targets]
    total = sum(len(r["findings"]) for r in results)

    if args.as_json:
        print(json.dumps({"total_findings": total, "files": results},
                         ensure_ascii=False, indent=1))
    else:
        flagged = [r for r in results if r["findings"]]
        for r in flagged:
            print(f"\n=== {r['path']} ({len(r['findings'])} defaut(s)) ===")
            for f in r["findings"]:
                loc = f.get("cell_index")
                locstr = f"cell[{loc}]" if loc is not None else f"L{f['line']}"
                if loc is not None:
                    locstr = f"cell[{loc}] L{f['line']}"
                print(f"  [{f['pathology']}] {locstr}: {f['detail']}")
                print(f"      {f['snippet']!r}")
        print(f"\nTotal: {total} defaut(s) sur {len(flagged)}/{len(results)} "
              f"fichier(s) scanne(s).")
        if excluded:
            from collections import Counter
            reasons = Counter(_is_out_of_scope(t)[1] for t in excluded)
            rstr = ", ".join(f"{n} {r}" for r, n in reasons.items())
            print(f"        ({len(excluded)} fichier(s) hors-scope exclus: {rstr}; "
                  f"--include-all pour le corpus brut, #10097)")

    if args.check and total > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
