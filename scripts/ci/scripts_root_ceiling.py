#!/usr/bin/env python3
"""Garde le nombre de scripts Python de premier niveau sous le plafond T3.

Le plafond T3 de #25366 est fixé à 43, mesure de `scripts/*.py` sur la série
#13737 (six déplacements vers scripts/ci/, scripts/audit/ et
scripts/notebook_tools/, puis sortie de `update_navigation.py` vers
scripts/notebook_tools/) le 2026-12-26. La garde est exécutée par la voie
rapide lorsqu'un script racine ou l'un de ses fichiers de contrôle change.
"""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
MAX_ROOT_SCRIPTS = 43


def root_python_scripts(scripts_dir: Path) -> list[Path]:
    """Retourne les fichiers Python directement dans `scripts/`, triés."""
    return sorted(path for path in scripts_dir.glob("*.py") if path.is_file())


def count_root_python_scripts(scripts_dir: Path) -> int:
    """Compte tous les `*.py` de premier niveau, y compris `__init__.py`."""
    return len(root_python_scripts(scripts_dir))


def exceeds_script_ceiling(
    scripts_dir: Path,
    maximum: int = MAX_ROOT_SCRIPTS,
) -> bool:
    """Indique si le nombre de scripts de premier niveau dépasse le plafond."""
    return count_root_python_scripts(scripts_dir) > maximum


def main() -> int:
    count = count_root_python_scripts(SCRIPTS_DIR)
    if exceeds_script_ceiling(SCRIPTS_DIR):
        print(
            f"FAIL: scripts/ contient {count} scripts Python de premier niveau; "
            f"plafond T3 = {MAX_ROOT_SCRIPTS}. Ranger les nouveaux scripts "
            "dans leur famille avant de merger."
        )
        return 1
    print(
        f"OK: scripts/ contient {count}/{MAX_ROOT_SCRIPTS} scripts Python "
        "de premier niveau."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
