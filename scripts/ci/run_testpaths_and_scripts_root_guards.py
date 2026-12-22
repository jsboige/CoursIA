#!/usr/bin/env python3
"""Lance les deux controles absorbes sous le check-run testpaths existant.

La voie rapide conserve le nom canonique `testpaths vs CI coverage` tout en
faisant aussi respecter le plafond T3 de #25366. Les deux controles sont
lances meme si le premier echoue, afin que le rapport garde les deux resultats.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from typing import Callable

REPO_ROOT = Path(__file__).resolve().parents[2]
TESTPATHS_ARGS = [
    "scripts/check_testpaths_coverage.py",
    "--verbose",
    "--inventory",
    "--baseline",
    "scripts/tests/baseline_testpaths_inventory.json",
]
SCRIPTS_ROOT_ARGS = ["scripts/ci/scripts_root_ceiling.py"]


def guard_commands(python_executable: str | None = None) -> list[list[str]]:
    """Construit les commandes de testpaths puis de plafond de scripts."""
    python = python_executable or sys.executable
    return [
        [python, *TESTPATHS_ARGS],
        [python, *SCRIPTS_ROOT_ARGS],
    ]


def run_checks(
    runner: Callable[..., subprocess.CompletedProcess] = subprocess.run,
) -> int:
    """Execute chaque garde et rend 1 si l'une d'elles echoue."""
    return_codes = []
    for command in guard_commands():
        result = runner(command, cwd=REPO_ROOT, check=False)
        return_codes.append(result.returncode)
    return int(any(return_code != 0 for return_code in return_codes))


def main() -> int:
    return run_checks()


if __name__ == "__main__":
    sys.exit(main())
