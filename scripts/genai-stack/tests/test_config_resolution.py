"""Le module `config` de genai-stack reste le sien quel que soit l'ordre des suites.

Deux modules du depot repondent a `import config` : `scripts/genai-stack/config.py`
(ces tests) et le paquet `MyIA.AI.Notebooks/ML/OrchestrationAgents/config`. Le
module `sc2b_experience`, importe par `scripts/smartcontracts/tests`, met la
racine OrchestrationAgents en tete de `sys.path` et importe `config.providers` ;
sur le worker xdist qui executait ensuite cette suite, `import config` rendait
le paquet OrchestrationAgents, qui n'a ni `ENV_FILE` ni `SERVICES` (#34737 :
rouge de `main` au commit `ddc1bde004`, shard 1 de la suite complete).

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
_CONFIG_FILE = _GENAI_ROOT / "config.py"
_REPO_ROOT = _GENAI_ROOT.parent.parent


def test_config_stays_genai_after_the_sc2b_module_ran_first():
    """Controle positif : la collision rejouee dans un processus neuf passe."""
    sc2b = _REPO_ROOT / "scripts" / "smartcontracts" / "tests" / "test_sc2b_agentique.py"
    genai = TESTS_DIR / "test_genai_stack_pure.py"
    command = [
        sys.executable, "-X", "utf8", "-m", "pytest", str(sc2b), str(genai),
        "-q", "-p", "no:cacheprovider", "-k", "sc2b or TestLoadEnv",
    ]
    # L'interpreteur courant lance le pytest du depot sur deux fichiers a lui.
    result = subprocess.run(
        command, cwd=_REPO_ROOT, capture_output=True, encoding="utf-8", errors="replace", check=False,
    )
    assert result.returncode == 0, result.stdout[-3000:] + result.stderr[-2000:]


def test_bound_config_is_the_genai_stack_one():
    """Dans le processus courant, `config` est celui de genai-stack."""
    import config

    assert Path(config.__file__).resolve() == _CONFIG_FILE
    assert hasattr(config, "ENV_FILE")
    assert hasattr(config, "SERVICES")


def test_a_foreign_config_is_replaced_by_the_same_genai_object(monkeypatch):
    """Un `config` etranger pose dans `sys.modules` est remplace, sans recharger le module."""
    import types

    import config as before

    # Le conftest de ce dossier tel que pytest l'a charge (son nom de module
    # depend du mode d'import) : le recharger par chemin creerait un second etat.
    conftest_file = TESTS_DIR / "conftest.py"
    loaded = [
        module for module in list(sys.modules.values())
        if getattr(module, "__file__", None) and Path(module.__file__).resolve() == conftest_file
    ]
    assert loaded, "conftest de genai-stack non charge"

    monkeypatch.setitem(sys.modules, "config", types.ModuleType("config"))
    loaded[0].bind_genai_config()

    assert sys.modules["config"] is before


def test_runtest_setup_rebinds_a_foreign_config(monkeypatch):
    """Avant chaque cas, `pytest_runtest_setup` re-attache le `config` de genai-stack.

    Un `config` etranger pose dans `sys.modules` (celui d'un autre paquet du
    depot importe sur le meme worker xdist) est remplace par le module
    genai-stack avant l'execution du cas. L'item porte un `path` situe dans
    ce dossier : vider le crochet `pytest_runtest_setup` laisse le module
    etranger en place et ce temoin echoue.
    """
    import types

    import config as before

    # Le conftest de ce dossier tel que pytest l'a charge (son nom de module
    # depend du mode d'import) : le recharger par chemin creerait un second etat.
    conftest_file = TESTS_DIR / "conftest.py"
    loaded = [
        module for module in list(sys.modules.values())
        if getattr(module, "__file__", None) and Path(module.__file__).resolve() == conftest_file
    ]
    assert loaded, "conftest de genai-stack non charge"

    class _Item:
        path = TESTS_DIR / "test_config_resolution.py"

    foreign = types.ModuleType("config")
    monkeypatch.setitem(sys.modules, "config", foreign)

    loaded[0].pytest_runtest_setup(_Item())

    assert sys.modules["config"] is before
    assert sys.modules["config"] is not foreign
