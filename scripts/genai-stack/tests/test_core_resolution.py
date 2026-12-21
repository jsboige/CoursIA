"""Le paquet `core` de genai-stack reste le sien quel que soit l'ordre des suites.

Deux paquets du depot portent le nom `core` : `scripts/genai-stack/core` (ces
tests) et `scripts/sudoku/core`. Les modules `scripts/tests/test_sudoku_*.py`
mettent `scripts/sudoku` en tete de `sys.path` des leur collecte ; selon le
worker xdist qui execute quoi, un `from core.auth_manager import ...` de cette
suite resoluvait vers le paquet sudoku et levait « No module named
'core.auth_manager' » (42 echecs, shard 2 de la suite complete).

Deux temoins : le premier rejoue la collision dans un processus neuf (le
poison est un etat de l'interpreteur, il ne se fabrique pas deux fois dans le
meme) ; le second epingle le contrat dans le processus courant.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
_GENAI_ROOT = TESTS_DIR.parent
_CORE_DIR = _GENAI_ROOT / "core"
_REPO_ROOT = _GENAI_ROOT.parent.parent


def test_core_stays_genai_after_a_sudoku_module_collected_first():
    """Controle positif : la collision rejouee dans un processus neuf passe."""
    sudoku = _REPO_ROOT / "scripts" / "tests" / "test_sudoku_prepare_hard_data.py"
    genai = TESTS_DIR / "test_genai_stack_pure.py"
    command = [
        sys.executable, "-X", "utf8", "-m", "pytest", str(sudoku), str(genai),
        "-q", "-p", "no:cacheprovider", "-k", "TestWorkflowManagerValidate",
    ]
    # L'interpreteur courant lance le pytest du depot sur deux fichiers a lui.
    result = subprocess.run(
        command, cwd=_REPO_ROOT, capture_output=True, encoding="utf-8", errors="replace", check=False,
    )
    assert result.returncode == 0, result.stdout[-3000:] + result.stderr[-2000:]


def test_bound_core_is_the_genai_stack_one():
    """Dans le processus courant, `core` et ses sous-modules sont ceux de genai-stack."""
    import core
    import core.auth_manager
    import core.comfyui_client

    assert Path(core.__file__).resolve().parent == _CORE_DIR
    assert Path(core.auth_manager.__file__).resolve().parent == _CORE_DIR
    assert Path(core.comfyui_client.__file__).resolve().parent == _CORE_DIR
