"""Ratchet gate: no NEW ``subprocess`` call with ``text=True`` and no ``encoding=``.

Issue #13140 (generalisation of #12813/#12811): on Windows hosts and runners
whose locale is cp1252, ``subprocess.run(..., text=True)`` without ``encoding=``
decodes child output with the locale codec and raises ``UnicodeDecodeError``
the moment the payload contains UTF-8 bytes undefined in cp1252 (0x81/0x8D/
0x8F/0x90/0x9D -- frequent in the ICT symbols, French prose and notebook JSON
this repository processes). That exact class killed the lane-claim guard in
production (#12811).

This gate enforces the ratchet half only: a defect is reported iff it appears
in a file the change touches. The retroactive sweep (98 sites measured on
main, 2026-08-26) lands tranche by tranche in its own PRs; untouched files
with the defect never enter the diff, so the gate is green on main from day
one (same design as check_papermill_ratchet.py, #11155).

Detection follows the issue's measurement methodology: each
``subprocess.<fn>(`` call is parsed with balanced parentheses, and the call is
a violation iff it sets ``text=True`` (or the legacy alias
``universal_newlines=True``) without any ``encoding=`` kwarg in the same call
-- including when ``encoding=`` sits on a separate line of a multiline call.

Usage (two modes):
    python check_subprocess_encoding.py <file.{py,ipynb}> [file2 ...]
        Scan the given files (pre-commit mode: pre-commit passes the staged
        filenames). For .ipynb inputs, every Python code cell whose source
        contains a violating call is reported as ``path:cell_NN:line``.
        A file staged as a pure rename is skipped, like CI mode does: the
        sites it carries predate the move (#24039). A file staged as a
        rename WITH edits (R<100) is compared to its previous blob and only
        the calls whose normalized text did not exist before are reported --
        the lane sees its own sites, not the ones it inherited (#24066).

    python check_subprocess_encoding.py --base origin/main
        Scan every .py/.ipynb file changed between merge-base(REF, HEAD)
        and HEAD, reading the working tree (in CI the checkout IS the head).
        CI already drops every rename status via ``--diff-filter=AM``, so
        neither rename arm fires there.

Exit code 1 iff at least one violation is reported; exit code 2 if the
Git comparison in --base mode cannot be read. Vendored / external
subtrees (see EXCLUDE_MARKERS) are out of scope in both modes.

# ``.ipynb`` rationale (#19475): the ratchet hook filters on
# ``files: '\\.py$'``, but the defect class (cp1252 host decoding UTF-8
# payload from a subprocess returning ``text=True`` without ``encoding=``)
# lives almost exclusively in notebook code cells -- 19 sites were fixed
# under the #15629 sweep (Lean-03b, 12, 14, 15, 16a, 16b, 17c, 21c, 34, ...),
# every one in source of a cell. The extension reuses ``scan_source``
# unchanged: a code cell's text is extracted
# (``"".join(cell.get("source", []) or [])``), and any violation found
# inside is reported with the cell index for the reviewer's eye. The
# prose-suppression tokenize pass is reused as-is -- a markdown cell
# carries no executable source, but if it were ever scanned the
# suppression would still filter docstrings. The retroactive-clean
# invariant is preserved: only the notebooks a commit touches are
# scanned, so untouched notebooks with the historical defect stay
# invisible to the gate.

Known-good fix forms: ``encoding="utf-8", errors="replace"`` -- or the
single-quote variant ``encoding='utf-8', errors='replace'`` when the call
lives inside an f-string expression, where nested double quotes are a
SyntaxError before Python 3.12.
"""

from __future__ import annotations

import argparse
import io
import os
import re
import subprocess
import sys
import tokenize
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
# T3-c (#25366) : le probe a ete reloge dans scripts/audit/.
# #13737 T6 : ce module vit dans scripts/ci/, le probe est un cran plus haut.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit"))
import git_index_renames  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]

# Vendored / external subtrees: outside the audit of production code
# (same perimeter as lean-i18n.md and the #13140 sweep).
EXCLUDE_MARKERS = (
    "/.lake/", "/_peters/", "/reference_docs/", "/foundry-lib/lib/",
    "/.venv/", "/site-packages/", "/node_modules/",
)

_SUBPROC_CALL = re.compile(
    r"\bsubprocess\.(run|Popen|check_output|check_call|call)\s*\("
)


def excluded(path: str) -> bool:
    norm = path.replace("\\", "/")
    return any(marker in f"/{norm}" for marker in EXCLUDE_MARKERS)


def _prose_spans(src: str) -> list[tuple[int, int]]:
    """Absolute (start, end) offsets of comments and non-f string literals.

    Prose mentioning the pattern (docstrings, comments -- including this
    file's own module docstring) must not be flagged. F-strings are exempt
    from suppression on purpose: a real subprocess call can live inside an
    f-string expression (setup_hooks.py L225, #13140 tranche 2), and that
    site must stay detectable.
    """
    spans: list[tuple[int, int]] = []
    # Absolute offset of the start of each line (tokenize works row/col).
    line_starts = [0]
    for line in src.splitlines(keepends=True):
        line_starts.append(line_starts[-1] + len(line))
    try:
        tokens = tokenize.generate_tokens(io.StringIO(src).readline)
        for tok in tokens:
            if tok.type == tokenize.COMMENT:
                kind = "c"
            elif tok.type == tokenize.STRING:
                kind = "s"
            elif tok.type == getattr(tokenize, "FSTRING_MIDDLE", -1):
                kind = "f"  # 3.12+: literal prose inside f-strings
            else:
                continue
            if kind == "s":
                raw = tok.string.lstrip("rbRBuU")
                if raw[:1] in ("f", "F"):
                    continue  # f-string: scan inside, do not suppress
            start = line_starts[tok.start[0] - 1] + tok.start[1]
            end = line_starts[tok.end[0] - 1] + tok.end[1]
            spans.append((start, end))
    except (tokenize.TokenError, IndentationError, SyntaxError):
        pass  # unparseable source: scan raw, may flag prose (fail-open on prose)
    return spans


def _in_spans(offset: int, spans: list[tuple[int, int]]) -> bool:
    return any(s <= offset < e for s, e in spans)


def scan_source(src: str) -> list[tuple[int, str]]:
    """Return (1-based line, one-line snippet) for each violating call."""
    prose = _prose_spans(src)
    findings: list[tuple[int, str]] = []
    for m in _SUBPROC_CALL.finditer(src):
        if _in_spans(m.start(), prose):
            continue
        i = m.end() - 1
        depth, j = 1, i + 1
        while j < len(src) and depth:
            if src[j] == "(":
                depth += 1
            elif src[j] == ")":
                depth -= 1
            j += 1
        call = src[i:j]
        sets_text = re.search(r"\b(?:text|universal_newlines)\s*=\s*True\b", call)
        if sets_text and not re.search(r"\bencoding\s*=", call):
            line = src.count("\n", 0, m.start()) + 1
            snippet = " ".join(call.split())[:100]
            findings.append((line, snippet))
    return findings


def git_run(*args: str) -> subprocess.CompletedProcess[bytes] | None:
    """Run Git without text conversion, preserving path bytes and status."""
    try:
        return subprocess.run(
            ["git", *args], cwd=REPO_ROOT, capture_output=True, check=False,
        )
    except OSError:
        return None


def git_out_bytes(*args: str) -> bytes | None:
    proc = git_run(*args)
    return proc.stdout if proc is not None and proc.returncode == 0 else None


def git_out(*args: str) -> str | None:
    out = git_out_bytes(*args)
    if out is None:
        return None
    # Match subprocess text mode's UTF-8 replacement and universal newlines.
    return io.TextIOWrapper(io.BytesIO(out), encoding="utf-8", errors="replace").read()


def scan_ipynb(path: str) -> list[tuple[int, int, str]]:
    """Return (cell_index, 1-based line, snippet) for each violating call found
    inside any code-cell of a Jupyter notebook.

    The notebook's ``cells`` list is walked; only cells with
    ``cell_type == "code"`` are scanned (markdown cells carry prose the
    prose-suppression pass would filter anyway, but we skip them to stay
    consistent with the notebook's kernel contract). Each cell's ``source``
    (a list of strings in nbformat) is joined and fed to ``scan_source``
    unchanged -- the predicate is identical to the .py path. Findings are
    reported with the cell index so the reviewer can navigate.

    The retroactive invariant is the same as the .py ratchet: only notebooks
    the commit touches are scanned, so untouched historical defects stay
    invisible to the gate (#19475).
    """
    import json
    findings: list[tuple[int, int, str]] = []
    try:
        nb = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return findings  # unparseable notebook: skip silently (pre-commit path)
    for idx, cell in enumerate(nb.get("cells", []) or []):
        if cell.get("cell_type") != "code":
            continue
        src = "".join(cell.get("source", []) or [])
        if not src.strip():
            continue
        for line, snippet in scan_source(src):
            findings.append((idx, line, snippet))
    return findings


def changed_python_files(base: str) -> list[str] | None:
    """Files changed between merge-base(base, HEAD) and HEAD
    (paths for .py and .ipynb; other extensions are ignored)."""
    merge_base = git_run("merge-base", base, "HEAD")
    if merge_base is None:
        return None
    if merge_base.returncode == 1:
        # Older Git also returns 1 for a missing parent. Only compare tips
        # when both histories can actually be traversed.
        if git_out_bytes("rev-list", "--quiet", base, "HEAD", "--") is None:
            return None
        mb = base
    elif merge_base.returncode == 0:
        mb = merge_base.stdout.decode("utf-8", errors="replace")
    else:
        return None
    out = git_out_bytes("diff", "--name-only", "-z", "--diff-filter=AM", mb.strip(), "HEAD", "--")
    if out is None:
        return None
    paths = (os.fsdecode(path) for path in out.split(b"\0") if path)
    return [path for path in paths
            if path.endswith((".py", ".ipynb")) and not excluded(path)]


def staged_pure_renames() -> set[str]:
    """Backward-compatible shim: the shared probe (scripts/audit/git_index_renames.py,
    extracted from this file by #24068 so four sibling hooks reuse it)."""
    return git_index_renames.staged_pure_renames()


def inherited_sites(old_path: str) -> set[str]:
    """Normalized call texts present in the rename source's blob (HEAD).

    The #24066 delta half: for a rename WITH edits (R<100), the file still
    carries every site it inherited from its previous location; reporting
    them as NEW re-exposes the lane to five sites it did not write. The
    comparison key is the call's normalized snippet -- exactly what
    ``scan_source`` already reports (whitespace collapsed, one line) -- so
    the comparison is text-based, robust to the edit shifting lines, and a
    call moved verbatim counts as inherited, the wanted behaviour per the
    issue. The source blob is read from HEAD at the old path (the index
    already holds the moved content; HEAD is the last committed state of
    the source). An unreadable blob (orphan rename, non-repo call) yields
    an empty set: nothing is proven inherited, everything stays reportable
    -- fail-open.
    """
    blob = git_out("show", f"HEAD:{old_path}")
    if blob is None:
        return set()
    return {snippet for _line, snippet in scan_source(blob)}


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="Refuse NEW subprocess text=True calls without encoding=")
    p.add_argument("files", nargs="*", help="files to scan (pre-commit mode)")
    p.add_argument("--base", default=None, metavar="REF",
                   help="scan .py/.ipynb files changed since merge-base(REF, HEAD)")
    args = p.parse_args(argv)

    if args.base:
        targets = changed_python_files(args.base)
        if targets is None:
            print(f"subprocess-encoding ratchet: cannot read Git comparison for {args.base!r}",
                  file=sys.stderr)
            return 2
        inherited: dict[str, set[str]] = {}
    else:
        renames = git_index_renames.staged_renames_with_old()
        pure = git_index_renames.staged_pure_renames()
        skipped: list[str] = []
        inherited = {}
        targets = []
        for f in args.files:
            key = git_index_renames.repo_relative(f)
            if key in pure:
                skipped.append(f)
                continue  # pure rename: skip like CI does (#24039)
            if not (f.endswith(".py") or f.endswith(".ipynb")) or excluded(f):
                continue
            if key in renames:
                inherited[f] = inherited_sites(renames[key])
            targets.append(f)
        if skipped:
            print(f"subprocess-encoding ratchet: {len(skipped)} pure rename(s) "
                  "ignored -- their sites predate the move (#24039)")

    violations = 0
    py_count = 0
    ipynb_count = 0
    for f in targets:
        path = REPO_ROOT / f if args.base else Path(f)
        if not path.is_file():
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        old_sites = inherited.get(f, set())
        if f.endswith(".ipynb"):
            ipynb_count += 1
            for cell_idx, line, snippet in scan_ipynb(str(path)):
                if snippet in old_sites:
                    continue  # inherited from the rename source (#24066)
                violations += 1
                print(f"{f}:cell_{cell_idx:02d}:{line}: "
                      f"text=True without encoding= :: {snippet}")
        else:
            py_count += 1
            for line, snippet in scan_source(text):
                if snippet in old_sites:
                    continue  # inherited from the rename source (#24066)
                violations += 1
                print(f"{f}:{line}: text=True without encoding= :: {snippet}")

    if violations:
        print(f"\n{violations} subprocess call(s) set text=True without "
              'encoding= -- cp1252 hosts crash on UTF-8 payloads (#12811). '
              'Add encoding="utf-8", errors="replace" (single-quote variant '
              "inside f-string expressions).")
        return 1
    if args.base:
        print(f"subprocess-encoding ratchet: {py_count} .py + {ipynb_count} "
              f".ipynb = {len(targets)} changed file(s), 0 violation(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
