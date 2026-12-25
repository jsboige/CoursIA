"""Shared fixtures for genai-stack tests."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

# Add genai-stack root to sys.path so imports work
_genai_root = str(Path(__file__).resolve().parent.parent)
if _genai_root not in sys.path:
    sys.path.insert(0, _genai_root)

_GENAI_ROOT = Path(_genai_root)
_CORE_DIR = _GENAI_ROOT / "core"

#: Sous-modules de `core` que les tests importent par `from core.<nom> import ...`.
_CORE_SUBMODULES = ("auth_manager", "comfyui_client", "endpoint_auth", "safe_ssl")


def _is_genai_module(module: object) -> bool:
    """Vrai si `module` a ete charge depuis `scripts/genai-stack/core/`."""
    file = getattr(module, "__file__", None)
    return bool(file) and Path(file).resolve().parent == _CORE_DIR


def bind_genai_core() -> None:
    """Attache a `sys.modules` le paquet `core` de genai-stack et ses sous-modules.

    Deux paquets du depot portent le nom `core` : `scripts/genai-stack/core` et
    `scripts/sudoku/core`. Les tests sudoku mettent `scripts/sudoku` en tete de
    `sys.path` des leur collecte et ne le retirent plus ; la regression
    `test_sudoku_sweep_data_fallback` retire en plus `core` de `sys.modules`.
    Un `from core.auth_manager import ...` execute ensuite resolvait vers le
    paquet sudoku, qui n'a ni `auth_manager` ni `comfyui_client` : 42 echecs
    sur un worker de la suite complete, selon l'ordre de repartition xdist.

    Les modules genai sont charges ici **par chemin**, une seule fois : l'import
    suivant les lit dans `sys.modules` et ne depend ni de l'ordre de `sys.path`
    ni du worker qui execute le test.
    """
    core = sys.modules.get("core")
    if core is None or not _is_genai_module(core):
        spec = importlib.util.spec_from_file_location(
            "core", _CORE_DIR / "__init__.py", submodule_search_locations=[str(_CORE_DIR)]
        )
        core = importlib.util.module_from_spec(spec)
        sys.modules["core"] = core
        spec.loader.exec_module(core)
    for name in _CORE_SUBMODULES:
        qualified = f"core.{name}"
        module = sys.modules.get(qualified)
        if module is None or not _is_genai_module(module):
            sub = importlib.util.spec_from_file_location(qualified, _CORE_DIR / f"{name}.py")
            module = importlib.util.module_from_spec(sub)
            sys.modules[qualified] = module
            sub.loader.exec_module(module)
        setattr(core, name, module)


def _is_genai_config(module: object) -> bool:
    """Vrai si `module` est le `config.py` de genai-stack."""
    file = getattr(module, "__file__", None)
    return bool(file) and Path(file).resolve() == _GENAI_ROOT / "config.py"


def bind_genai_config() -> None:
    """Attache a `sys.modules` le module `config` de genai-stack, charge par chemin.

    Plusieurs modules du depot portent le nom nu `config` (par exemple
    `MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/config.py`). En suite
    complete sous xdist, un autre `config` pouvait occuper `sys.modules`
    avant qu'un test de ce dossier fasse `import config` : `load_env` /
    `ENV_FILE` y sont absents et le test echouait (main-red #34737). Meme
    remede que `bind_genai_core` : charger par chemin, une seule fois.
    """
    module = sys.modules.get("config")
    if module is None or not _is_genai_config(module):
        spec = importlib.util.spec_from_file_location("config", _GENAI_ROOT / "config.py")
        module = importlib.util.module_from_spec(spec)
        sys.modules["config"] = module
        spec.loader.exec_module(module)


def _under_genai_tests(node: object) -> bool:
    """Vrai pour un module de test ou un cas de ce dossier."""
    path = getattr(node, "path", None)
    return path is not None and _GENAI_ROOT in path.parents


def pytest_collectstart(collector: object) -> None:
    """Avant l'import d'un module de test : `from core import ...` en tete de fichier."""
    if getattr(collector, "path", None) is not None and collector.path.suffix == ".py" and _under_genai_tests(collector):
        bind_genai_core()
        bind_genai_config()


def pytest_runtest_setup(item: object) -> None:
    """Avant chaque cas : les imports paresseux `from core.<nom> import ...`."""
    if _under_genai_tests(item):
        bind_genai_core()
        bind_genai_config()
