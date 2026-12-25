#!/usr/bin/env python3
"""
Detect solution leaks in Jupyter notebooks.

A "solution leak" is an exercise cell (labeled "Exercice N") that contains
complete working code instead of a stub (pass, print("Exercice a completer"),
return None, # TODO, // TODO).

The DETECTION layer lives in scripts/notebook_tools/curriculum/solution_leaks_detect.py:
this file keeps what is impure (reading a notebook from the disk, decoding its
JSON, printing the results) and re-exports the historical names so that the
public surface of the organ does not shrink.

Usage:
    python detect_solution_leaks.py --scan <path>
    python detect_solution_leaks.py --scan-all
    python detect_solution_leaks.py --scan-all --check  (exit 1 if leaks found)

Severity levels:
    HIGH   = "Exercice N" label + complete solution code (not stub)
    MEDIUM = Duplicate exercise numbering
    LOW    = "Exemple guide" label with stub code (inconsistency)
"""

import argparse
import json
import os
import sys
from pathlib import Path

# The pure detection module is imported WITHOUT touching ``sys.path`` as long as
# it is already importable (a test or a sibling that put scripts/notebook_tools
# on the path). Only when that import FAILS -- this organ run as a script, run
# under ``python -I``, or loaded by its path through ``importlib`` -- is the
# organ's own directory put on ``sys.path``, and only then: an insertion at every
# load would let a neighbour of this directory shadow an already-importable
# module. Same shim as scripts/check_pr_perimeter.py (#26364, T7).
# Import par chemin complet : `from curriculum import solution_leaks_detect`
# emprunterait l'attribut resté sur le paquet meme si le sous-module a ete
# decharge de sys.modules, et masquerait un __path__ de namespace perime
# (#32982 fournee 1, scripts/curriculum est un autre paquet homonyme).
try:
    import curriculum.solution_leaks_detect as _sld  # noqa: F401
except ImportError:
    import importlib

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    # Le paquet `curriculum` est un namespace package : son __path__ deja
    # calcule garde le sys.path d'avant l'insertion. On decharge le
    # namespace et on invalide les caches avant de re-importer.
    sys.modules.pop("curriculum", None)
    sys.modules.pop("curriculum.solution_leaks_detect", None)
    importlib.invalidate_caches()
    import curriculum.solution_leaks_detect as _sld  # noqa: F401

from curriculum.solution_leaks_detect import (  # noqa: E402
    COMMENTED_DEFINITION_RE,
    COMMENTED_PROOF_TACTIC_RE,
    EXAMPLE_CODE_COMMENT_RE,
    EXAMPLE_HEADER_RE,
    EXECUTABLE_DEFINITION_RE,
    EXERCISE_HEADER_RE,
    HEADER_LINE_RE,
    METHODOLOGICAL_HEADER_RE,
    NUMBERED_SUBSECTION_HEADER_RE,
    PROMPT_MARKER_RE,
    SHORT_STUB_MARKER_RE,
    SKELETON_INSTRUCTION_MARKER_RE,
    SOLUTION_MARKER_RE,
    SOUMIS_PAR_RE,
    STUB_PATTERNS,
    _header_level,
    _last_exercise_header_match,
    _numbered_exercise_header_between,
    _numbered_subsection_header_between,
    closest_preceding_header_is_example,
    closest_preceding_header_is_methodological,
    code_cell_first_comment_labels_example,
    commented_template_stub,
    exercise_with_a_completer_minizinc,
    exercise_with_attente_implementation,
    exercise_with_code_subject_string,
    exercise_with_exercice_indice_skeleton,
    exercise_with_none_stub_or_marker,
    exercise_with_run_lean_snippet,
    get_parent_header_key,
    intervening_section_breaks_attribution,
    is_leaky_stub,
    is_stub_code,
    scan_cells,
    skeleton_with_instructions_stub,
)


def scan_notebook(path: str) -> list[dict]:
    """Scan a single notebook for solution leaks.

    The envelope keeps what is impure -- reading the file from the disk and
    decoding its JSON -- and hands the CELLS over to the pure detection
    module, which decides.
    """
    try:
        with open(path, 'r', encoding='utf-8-sig') as f:
            nb = json.load(f)
    except (json.JSONDecodeError, UnicodeDecodeError):
        return [{"path": path, "severity": "ERROR", "message": "Failed to parse notebook"}]

    return scan_cells(nb.get('cells', []), path)


def discover_notebooks(root: str) -> list[str]:
    """Find all .ipynb files under root, excluding _output, .ipynb_checkpoints, and nested git worktrees.

    Nested git worktrees have a `.git` *file* (not directory) pointing to <parent>/.git/worktrees/<name>.
    Descending into them would double-count all notebooks (e.g. orphan worktree `feat/c741-grothendieck-readme`
    inside MyIA.AI.Notebooks/, which shares the same .git dir as the main repo).
    """
    notebooks = []
    for dirpath, dirnames, filenames in os.walk(root):
        # Skip dirs whose `.git` entry is a FILE (git worktree pointer) — descend-bait.
        # Plain `.git` directory is already excluded by the dirnames filter below.
        if '.git' in filenames and not os.path.isdir(os.path.join(dirpath, '.git')):
            dirnames[:] = []
            continue
        dirnames[:] = [d for d in dirnames if d not in ('.ipynb_checkpoints', '_output', '.git', '__pycache__', 'node_modules')]
        for f in filenames:
            if f.endswith('.ipynb') and not f.endswith('_output.ipynb'):
                notebooks.append(os.path.join(dirpath, f))
    return sorted(notebooks)


def display_path(path: str, repo_root: str) -> str:
    """Path to print for a finding: relative to the repo when possible, absolute otherwise.

    ``os.path.relpath`` raises ``ValueError`` when ``path`` and ``repo_root`` sit on
    different Windows volumes ("path is on mount 'D:', start on mount 'C:'"). The scanner
    accepts any ``--scan`` target, so a notebook outside the repo volume is a supported
    input, not an error: without this fallback the scan *counts* its findings, prints the
    "Results: N HIGH" line, then dies while formatting the detail -- the operator gets a
    count with no way to learn *which* finding, and an rc=1 that reads as a failed scan.
    """
    try:
        return os.path.relpath(path, repo_root)
    except ValueError:
        return path


def main():
    parser = argparse.ArgumentParser(description="Detect solution leaks in notebooks")
    parser.add_argument("--scan", help="Scan a specific notebook or directory")
    parser.add_argument("--scan-all", action="store_true", help="Scan all notebooks in repo")
    parser.add_argument("--check", action="store_true", help="Exit 1 if any HIGH findings")
    parser.add_argument("--verbose", action="store_true", help="Show all findings including LOW")
    args = parser.parse_args()

    repo_root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    nb_root = os.path.join(repo_root, "MyIA.AI.Notebooks")

    if args.scan_all:
        notebooks = discover_notebooks(nb_root)
    elif args.scan:
        target = args.scan
        if os.path.isdir(target):
            notebooks = discover_notebooks(target)
        elif os.path.isfile(target):
            notebooks = [target]
        else:
            candidates = discover_notebooks(nb_root)
            notebooks = [n for n in candidates if target.lower() in n.lower()]
            if not notebooks:
                print(f"No notebooks matching '{target}'")
                return 1
    else:
        parser.print_help()
        return 1

    print(f"Scanning {len(notebooks)} notebooks...")

    all_findings = []
    for nb_path in notebooks:
        findings = scan_notebook(nb_path)
        all_findings.extend(findings)

    high = [f for f in all_findings if f.get('severity') == 'HIGH']
    medium = [f for f in all_findings if f.get('severity') == 'MEDIUM']
    low = [f for f in all_findings if f.get('severity') == 'LOW']
    errors = [f for f in all_findings if f.get('severity') == 'ERROR']

    print(f"\nResults: {len(high)} HIGH (leaks), {len(medium)} MEDIUM (duplicates), "
          f"{len(low)} LOW (leaky-stub advisory), {len(errors)} errors")
    print(f"Scanned: {len(notebooks)} notebooks\n")

    if high:
        print("=== HIGH SEVERITY (Solution Leaks) ===")
        for f in high:
            rel = display_path(f['path'], repo_root)
            print(f"  [{f['severity']}] {rel}:cell {f['cell_index']} — {f['message']}")
            if args.verbose and 'preview' in f:
                print(f"    Preview: {f['preview'][:120]}...")
            if 'fix' in f:
                print(f"    Fix: {f['fix']}")
        print()

    if medium:
        print("=== MEDIUM SEVERITY (Duplicate Numbers) ===")
        for f in medium:
            rel = display_path(f['path'], repo_root)
            print(f"  [{f['severity']}] {rel}:cell {f['cell_index']} — {f['message']}")
        print()

    if args.verbose and low:
        print("=== LOW SEVERITY (Leaky-Stub Advisory, #18121) ===")
        print("  --verbose emits these; they do not gate --check.")
        for f in low:
            rel = display_path(f['path'], repo_root)
            print(f"  [{f['severity']}] {rel}:cell {f['cell_index']} — {f['message']}")
            if 'preview' in f:
                print(f"    Preview: {f['preview'][:120]}...")
        print()

    if errors:
        print("=== ERRORS ===")
        for f in errors:
            print(f"  {f['path']}: {f['message']}")
        print()

    if args.check and high:
        return 1

    return 0


if __name__ == '__main__':
    sys.exit(main())
