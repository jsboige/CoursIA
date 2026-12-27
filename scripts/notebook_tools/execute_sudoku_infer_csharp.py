#!/usr/bin/env python
"""Reproducible launch of Sudoku-15-Infer-CSharp with a raised GC heap ceiling.

The notebook's probabilistic model needs roughly 12 GB. Inside a container the
.NET GC caps its own heap at 75 % of the cgroup limit, and model compilation
dies on ``System.OutOfMemoryException`` (measured peak 10.1 GB against the
~12 GB demand; see the "Prerequis memoire" section of the notebook and
``MyIA.AI.Notebooks/Sudoku/README.md``). The documented remedy is
``DOTNET_GCHeapHardLimitPercent`` set BEFORE the .NET kernel starts -- the
runtime reads the variable at launch, so a cell cannot set it in time.

This helper is that launcher (#32211): it sets the variable in the parent
environment -- the kernel inherits it -- and delegates to the canonical
``exec_dotnet_persist`` engine, so the launch is reproducible without a
manual export. The machine-level variable is never written.

Non-contournant : la demande memoire du modele est inchangee ; seul le
plafond du tas GC est releve a l'interieur de la limite reelle du
conteneur (``0x5F`` = 95 %, soit 12.69 GiB sur le conteneur de 13.35 GiB
cite par le carnet).

Usage:
    python execute_sudoku_infer_csharp.py [--timeout 900] [--gc-heap-percent 0x5F]
"""

import argparse
import os
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))

from exec_dotnet_persist import execute_and_persist  # noqa: E402

NOTEBOOK = (REPO_ROOT / "MyIA.AI.Notebooks" / "Sudoku"
            / "Sudoku-15-Infer-CSharp.ipynb")

# 0x5F = 95 %: the value documented in the notebook and the README.
DEFAULT_GC_HEAP_HARD_LIMIT_PERCENT = "0x5F"


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Launch Sudoku-15-Infer-CSharp with a raised GC heap ceiling")
    parser.add_argument("--timeout", type=int, default=900,
                        help="Per-cell timeout in seconds (default 900: the "
                             "Infer.NET compilation cells can take minutes)")
    parser.add_argument("--gc-heap-percent", default=DEFAULT_GC_HEAP_HARD_LIMIT_PERCENT,
                        help="Value for DOTNET_GCHeapHardLimitPercent "
                             "(default 0x5F = 95 %% of the container limit)")
    args = parser.parse_args()

    if not NOTEBOOK.is_file():
        print(f"NOTEBOOK NOT FOUND: {NOTEBOOK}")
        return 1

    # The runtime reads the variable at kernel launch: it must be present in
    # the parent environment before the kernel starts. The kernel inherits
    # the parent env (the engine passes launch kwargs through as-is).
    os.environ["DOTNET_GCHeapHardLimitPercent"] = args.gc_heap_percent
    print(f"  DOTNET_GCHeapHardLimitPercent={args.gc_heap_percent} set for the "
          f"kernel (read at runtime launch)")

    executed, errors = execute_and_persist(str(NOTEBOOK),
                                           timeout_per_cell=args.timeout)
    print(f"\nResult: {executed} cells executed, {errors} errors")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())