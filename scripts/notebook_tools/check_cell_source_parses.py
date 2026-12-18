#!/usr/bin/env python3
"""Check that code cells in a notebook compile as valid Python.

Issue #13326 (myia-ai-01:CoursIA, 2026-08-28): no guard parses cell source.
A cell whose source is syntactically invalid (so it cannot have produced the
output it carries) crosses the 60+ checks without one red. Two instances:

  (a) PR #13287 cell -- `print(f"  donne un levier "prononce" (0.746)...")`
      -- double-quote OUTSIDE f-string substitution field: invalid in 3.11
      as in 3.14 (PEP 701 only covers the inside of `{}`).
  (b) `main` Dynamics-09-Biens-Publics-N-Personnes-Python.ipynb cell[7] -- a markdown
      blob typed `code`, carrying an orphan output from another calculation.

This script:
  - parses each code cell whose kernel is Python with `compile(src, flags=ast.PyCF_ALLOW_TOP_LEVEL_AWAIT)`;
  - skips magics `!` / `%` (IPython, non-Python);
  - separates "syntax error" from "markdown-typed-code" (first non-empty line
    starts with `#{1,6} ` or looks like prose -- no leading `import`/`def`/`from`/`class`/`@`/`x =` etc.);
  - reports each occurrence, optionally scoped to a PR diff.

PEP 701 note
------------
Nested-quote f-strings (`print(f"{d["k"]}")`) parse on CPython 3.12+ but raise
`SyntaxError` on 3.10/3.11. The guard targets the project's CI Python
(default `--target-py 3.10`); pass `--target-py 3.12` when scanning a notebook
run on 3.12 (or later). The runtime in which the guard executes is independent
of the runtime the notebook is consumed on; on a 3.11 worker scanning a 3.12
notebook, the latter cells parse-clean only with `--target-py 3.12`.

Usage:
    python check_cell_source_parses.py                          # Whole repo, target 3.10
    python check_cell_source_parses.py --target-py 3.12          # Whole repo, target 3.12
    python check_cell_source_parses.py --path <file.ipynb>      # Single notebook
    python check_cell_source_parses.py --pr-diff origin/main    # Cells touched by a PR diff
    python check_cell_source_parses.py --json                    # JSON output

Exit codes:
    0 -- All cells parse (or only non-Python cells skipped)
    1 -- At least one compile failure (incl. markdown-typed-code)
    2 -- Error (catalog not found, unreadable notebook, etc.)
"""

import argparse
import ast
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Iterable, List, Optional, Tuple

# Shared rename probe (#24068): a notebook staged as a pure rename was only
# MOVED, so the cells it carries pre-date the move -- a consolidation-by-move
# must not be blamed for a parse error it did not introduce. Same family as
# #24039 (scripts/ci/check_subprocess_encoding.py).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# T3-c (#25366) : probe git_index_renames reloge dans scripts/audit/.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit"))
import git_index_renames  # noqa: E402
from git_index_renames import skip_pure_renames  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
NOTEBOOKS_DIR = REPO_ROOT / "MyIA.AI.Notebooks"


def _is_python_kernel(metadata: dict) -> bool:
    """A notebook with kernel Python (any minor) parses for compile(). .NET
    Interactive notebooks are skipped (their 'source' is C#/F#, not Python)."""
    ks = (metadata or {}).get("kernelspec", {}) or {}
    name = (ks.get("name") or "").lower()
    language = (ks.get("language") or "").lower()
    return name.startswith("python") or language == "python"


def _scan_line(line: str, depth: int, in_triple: Optional[str]) -> Tuple[int, Optional[str]]:
    """Fold ONE physical line into the bracket/string state.

    Returns (depth, in_triple) after the line. Bracket changes count only
    outside strings and comments; a comment ends the scan for the line; a
    triple-quoted string may open and/or close across the line; the escape
    ``\\\\`` at end of line inside a single-quote string is irrelevant here
    because splitlines() already made each line a physical unit (a string
    never spans lines unless triple-quoted).
    """
    i, n = 0, len(line)
    while i < n:
        ch = line[i]
        if in_triple is not None:
            if line.startswith(in_triple, i):
                in_triple = None
                i += 3
                continue
            i += 1
            continue
        if ch == "#":
            break  # comment: rest of the line is inert
        if ch in "\"'":
            triple = ch * 3
            if line.startswith(triple, i):
                # Enter (or pass through) a triple-quoted string.
                j = line.find(triple, i + 3)
                if j == -1:
                    return depth, triple
                i = j + 3
                continue
            # Single-quoted string: scan to the closing quote, honouring \".
            j = i + 1
            while j < n:
                if line[j] == "\\":
                    j += 2
                    continue
                if line[j] == ch:
                    break
                j += 1
            i = j + 1
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        i += 1
    return depth, in_triple


def _is_line_continuation(line: str) -> bool:
    """True when the physical line ends with an odd number of backslashes:
    a single trailing backslash continues the logical line, an escaped
    backslash (``\\\\``) does not."""
    n = 0
    for ch in reversed(line.rstrip()):
        if ch == "\\":
            n += 1
        else:
            break
    return n % 2 == 1


def _strip_ipython_magics(src: str) -> str:
    """Drop lines starting with `!` (shell) or `%` (magics incl. `%%`). The
    cell source may legitimately contain `!pip install` or `%%time` -- those
    are IPython, not Python. Naive `compile()` on the raw source would fail
    on the magic prefix and produce a false positive.

    A magic is a LINE-level construct of IPython: it can only start a
    LOGICAL line, never continue one. A line whose first non-space
    character is `%` while brackets are still open (or a triple-quoted
    string is active) is the ordinary string-formatting operator in
    continuation position -- dropping it corrupts the source (PR #13328:
    ``print("..."\\n      % (a, b))`` lost its argument line and the cell
    was flagged "'(' was never closed"). The stripper therefore tracks
    bracket depth and triple-quote state and only drops a magic line at
    logical-line start.

    A dropped magic line may chain physical continuations with trailing
    backslashes (``%pip install a \\\\<newline>    b c``): those physical
    lines belong to the magic's logical line, not to Python. Leaving them
    behind used to compile to "unexpected indent" (TP #21036, install cell).
    The stripper consumes the whole backslash run of a dropped magic.

    A magic may also be INDENTED -- the body of an ``if``/``try`` block
    (TP #21036: ``if run_inflect_nano:`` guarded install). Dropping it
    entirely would leave the block header without a body and compile to
    IndentationError; an indented magic is replaced by ``pass`` at the
    same indentation. At depth 0 a statement can never start with ``%`` or
    ``!`` in valid Python, so the replacement cannot shadow real code."""
    out_lines = []
    depth = 0
    in_triple: Optional[str] = None
    in_continuation = False
    pending_pass_indent: Optional[str] = None
    for line in src.splitlines():
        if in_continuation:
            in_continuation = _is_line_continuation(line)
            continue
        if depth == 0 and in_triple is None:
            stripped = line.lstrip()
            if stripped.startswith("!") or stripped.startswith("%"):
                in_continuation = _is_line_continuation(line)
                if line[: len(line) - len(line.lstrip())]:
                    pending_pass_indent = line[: len(line) - len(line.lstrip())]
                continue
        if pending_pass_indent is not None:
            out_lines.append(pending_pass_indent + "pass")
            pending_pass_indent = None
        depth, in_triple = _scan_line(line, depth, in_triple)
        out_lines.append(line)
    if pending_pass_indent is not None:
        out_lines.append(pending_pass_indent + "pass")
    return "\n".join(out_lines)


# Heuristic for "markdown typed code": the first non-empty line of the cell
# does NOT look like executable Python. Catches the instance (b) pattern
# (a `### Lecture du résultat` cell typed `code`) without false-positiving
# on legitimate code cells whose first line happens to start with `#` (e.g.
# a module docstring). The check is intentionally permissive on `code` and
# restrictive on `markdown-typed-code`: a false negative on a 1-line `#`
# docstring stays a code cell, never a markdown one.
_PROSE_RE = re.compile(r"^\s*(#{1,6}\s|\*\*[^*]|[A-ZÀ-Ž][a-zà-ž]+\s+[a-zà-ž]+.*[.!?:])")
_CODE_START_RE = re.compile(
    r"^\s*(import\s|from\s|def\s|class\s|@|async\s|"
    r"[A-Za-z_]\w*\s*=|"
    r"(?:return|raise|pass|if|for|while|with|try|except|finally)\b|"
    r"print\s*\()"
)


def _looks_like_markdown_typed_code(src: str) -> bool:
    """Return True if the first non-empty line is prose (heading or natural
    language), and the cell carries no Python-shape construct in its first
    ~5 lines. Used to disambiguate 'SyntaxError' from 'markdown typed code'
    on instance (b)."""
    lines = [ln for ln in src.splitlines() if ln.strip()]
    if not lines:
        return False
    head = "\n".join(lines[:5])
    if _PROSE_RE.match(lines[0]):
        # And nothing Python-shape in the first few lines
        if not any(_CODE_START_RE.match(ln) for ln in lines[:5]):
            return True
    return False


def _compile_cell(src: str, target_py: Tuple[int, int] = (3, 10)) -> Tuple[Optional[SyntaxError], str]:
    """Return (None, source) on success, (SyntaxError, source) on failure.
    Uses ast.PyCF_ALLOW_TOP_LEVEL_AWAIT so that `x = await foo()` (legal in
    Jupyter, instance #13326 control #1) does not false-positive. PEP 701
    nested-quote f-strings (`print(f"{d["k"]}")`) parse on 3.12+ only --
    target_py gates which constructs the guard considers valid via
    `ast.parse(feature_version=target_py)`.

    Caveat on PEP 701: feature_version gates *syntactic* acceptance but the
    parser itself is bound to the runtime's grammar tables. On a 3.11
    runtime with --target-py 3.12 the parse succeeds (feature_version
    accepts 3.12 grammar) but constructs introduced post-3.11 that require
    a 3.12+ grammar table still fail. The intended workflow: the CI runner
    is 3.12+ when a notebook uses PEP 701, and the guard runs natively
    with --target-py 3.12; no false positives. (c.672-L42 fix: previously
    target_py was plumbing-mort.)

    Note: `compile()` builtin has no `_feature_version` arg, so we use
    `ast.parse(...)` followed by `compile(ast_module, ...)` to honour the
    target version. Both `ast.PyCF_ALLOW_TOP_LEVEL_AWAIT` and
    `feature_version` apply; PEP 701 accepts the former on any runtime.
    """
    cleaned = _strip_ipython_magics(src)
    try:
        # Round-trip via ast.parse to honour feature_version, then compile
        # the AST (top-level expressions need exec mode on an Expression).
        mod = ast.parse(cleaned, "<cell>", "exec", feature_version=target_py)
        compile(mod, "<cell>", "exec", flags=ast.PyCF_ALLOW_TOP_LEVEL_AWAIT)
        return None, cleaned
    except SyntaxError as e:
        return e, cleaned


def _cells_touched_by_pr(diff_range: Iterable[str]) -> List[Path]:
    """Return the .ipynb paths modified between two refs (merge-base..HEAD)."""
    out: List[Path] = []
    for line in diff_range:
        # `git diff --name-only` line shape: 'MyIA.AI.Notebooks/.../foo.ipynb'
        p = REPO_ROOT / line.strip()
        if p.suffix == ".ipynb" and p.exists():
            out.append(p)
    return out


def _diff_range(base: str, head: str) -> Iterable[str]:
    """`git diff --name-only <base>...<head>`, or [] if no diff available.

    Trois points et non deux (residu de #10403) : `<base>..<head>` compare deux arbres,
    donc sur une PR empilee dont la base a gagne des commits depuis le fork,
    il liste aussi les notebooks que `main` a modifies -- la PR se voit
    imputer des findings sur des fichiers qu'elle n'a pas touches. La forme en
    trois points ne rend que l'apport de la PR (merge-base..head).

    Un echec git (merge-base indeterminable dans un clone superficiel) n'est
    pas rattrape par un repli en deux points : la fonction rend une liste
    vide, et l'appelant doit lire ce vide comme "aucun diff disponible", pas
    comme "aucun notebook touche".
    """
    try:
        cp = subprocess.run(
            # `-c core.quotePath=false` : sans ce drapeau, git cite les chemins
            # non ASCII et le chemin cite n'existe pas sur le disque -- le
            # carnet etait ecarte en silence (faux vert). Precedent :
            # `check_notebook_navlinks.py`.
            ["git", "-c", "core.quotePath=false",
             "diff", "--name-only", f"{base}...{head}"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=True,
        )
        return [ln for ln in cp.stdout.splitlines() if ln.strip()]
    except subprocess.CalledProcessError:
        return []


def _scan_notebook(path: Path, target_py: Tuple[int, int] = (3, 10)) -> List[dict]:
    """Return a list of findings (dicts with cell index, kind, error)."""
    findings: List[dict] = []
    try:
        with open(path, "r", encoding="utf-8") as f:
            nb = json.load(f)
    except (json.JSONDecodeError, OSError) as e:
        return [{
            "kind": "unreadable",
            "cell_index": -1,
            "message": f"cannot read notebook: {e}",
            "path": str(path),
        }]
    if not _is_python_kernel(nb.get("metadata", {})):
        return findings
    cells = nb.get("cells", []) or []
    for idx, cell in enumerate(cells):
        if (cell.get("cell_type") or "") != "code":
            continue
        src = "".join(cell.get("source", []) or [])
        if not src.strip():
            continue
        err, _ = _compile_cell(src, target_py=target_py)
        if err is None:
            continue
        if _looks_like_markdown_typed_code(src):
            findings.append({
                "kind": "markdown_typed_code",
                "cell_index": idx,
                "message": (
                    "cell_type is 'code' but source looks like markdown "
                    f"(prose or heading). compile() failed: {err.msg}"
                ),
                "path": str(path),
            })
        else:
            findings.append({
                "kind": "syntax_error",
                "cell_index": idx,
                "message": (
                    f"{err.msg} (line {err.lineno}, offset {err.offset})"
                ),
                "path": str(path),
            })
    return findings


def _iter_python_notebooks(roots: List[Path]) -> Iterable[Path]:
    for root in roots:
        if not root.exists():
            continue
        for p in root.rglob("*.ipynb"):
            if any(part.startswith(".") or part in {"__pycache__", "_output"} for part in p.parts):
                continue
            yield p


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", type=Path, default=[],
                        help="Notebook(s) to scan. If omitted, scan the whole "
                             "repo (default). pre-commit's pass_filenames:true "
                             "injects the staged file(s) as positional args; "
                             "without this, every commit touching a .ipynb "
                             "would exit 2 on 'unrecognized arguments' "
                             "(c.672-L42 fix).")
    parser.add_argument("--path", type=Path, default=None,
                        help="Single notebook to scan (exclusive with positional `paths`)")
    parser.add_argument("--pr-diff", nargs=2, metavar=("BASE", "HEAD"), default=None,
                        help="Scan only notebooks modified between BASE and HEAD")
    parser.add_argument("--target-py", default="3.10",
                        help="Target Python version (X.Y) for parse. Default 3.10.")
    parser.add_argument("--json", action="store_true",
                        help="JSON output")
    args = parser.parse_args()

    try:
        target_py = tuple(int(x) for x in args.target_py.split("."))
        if len(target_py) != 2:
            raise ValueError
    except ValueError:
        print(f"invalid --target-py {args.target_py!r}; expected X.Y", file=sys.stderr)
        return 2

    if args.path and args.paths:
        print("error: --path is exclusive with positional `paths`", file=sys.stderr)
        return 2
    if args.path:
        paths = [args.path]
    elif args.paths:
        paths = [p for p in args.paths if p.exists()]
        # A notebook staged as a pure rename was only MOVED (#24068): the
        # cells it carries pre-date the move, so a consolidation-by-move must
        # not be reported for a parse error it did not introduce.
        kept, skipped = skip_pure_renames([p.as_posix() for p in paths])
        if skipped:
            print(f"cell-source-parses: {len(skipped)} pure rename(s) "
                  "ignored -- their cells pre-date the move (#24068)",
                  file=sys.stderr)
        paths = [Path(p) for p in kept]
    elif args.pr_diff:
        names = _diff_range(args.pr_diff[0], args.pr_diff[1])
        # CI half (#24068): this mode scans the WHOLE notebook of every
        # changed file, so a notebook that was merely MOVED between the base
        # and the head would resurrect the parse error it inherited -- the
        # same defect as the pre-commit half, on the CI surface. A pure
        # rename (R100) adds no line and changes no cell: it is excluded.
        # A rename WITH edits stays in the target: the lane did touch it.
        pure = git_index_renames.pure_renames_between(
            args.pr_diff[0], args.pr_diff[1])
        if pure:
            kept_names = [n for n in names if n.strip() not in pure]
            skipped_n = len(names) - len(kept_names)
            if skipped_n:
                print(f"cell-source-parses: {skipped_n} pure rename(s) "
                      "ignored -- their cells pre-date the move (#24068)",
                      file=sys.stderr)
            names = kept_names
        paths = _cells_touched_by_pr(names)
    else:
        paths = list(_iter_python_notebooks([NOTEBOOKS_DIR]))

    findings: List[dict] = []
    for p in paths:
        findings.extend(_scan_notebook(p, target_py=target_py))

    if args.json:
        json.dump({"findings": findings, "scanned": len(paths)}, sys.stdout, indent=2)
        sys.stdout.write("\n")
    else:
        for f in findings:
            tag = f["kind"]
            idx = f.get("cell_index", -1)
            print(f"[{tag}] {f['path']} cell[{idx}]: {f['message']}")
        print(f"--- scanned: {len(paths)} notebook(s), findings: {len(findings)}")

    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
