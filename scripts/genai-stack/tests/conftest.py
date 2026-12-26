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
_CONFIG_FILE = _GENAI_ROOT / "config.py"

#: Le module `config` de genai-stack, charge une seule fois puis re-attache tel quel.
_genai_config = None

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
    """Vrai si `module` a ete charge depuis `scripts/genai-stack/config.py`."""
    file = getattr(module, "__file__", None)
    return bool(file) and Path(file).resolve() == _CONFIG_FILE


def bind_genai_config() -> None:
    """Attache a `sys.modules` le module `config` de genai-stack.

    Deux modules du depot repondent a `import config` : `scripts/genai-stack/config.py`
    et le paquet `MyIA.AI.Notebooks/ML/OrchestrationAgents/config`. Le module
    `sc2b_experience` (suite `scripts/smartcontracts/tests`) met la racine
    OrchestrationAgents en tete de `sys.path` et importe `config.providers` ;
    sur le meme worker, `import config` rendait ensuite ce paquet, qui n'a ni
    `ENV_FILE` ni `SERVICES` (#34737, rouge de `main` au commit `ddc1bde004`).

    Le module genai est charge **par chemin**, une seule fois, puis le meme
    objet est re-attache : les fonctions deja importees (`from config import
    load_env`) et les `patch.object(config, ...)` visent toujours le meme module.
    """
    global _genai_config
    current = sys.modules.get("config")
    if _genai_config is None:
        if current is not None and _is_genai_config(current):
            _genai_config = current
        else:
            spec = importlib.util.spec_from_file_location("config", _CONFIG_FILE)
            module = importlib.util.module_from_spec(spec)
            sys.modules["config"] = module
            try:
                spec.loader.exec_module(module)
            except BaseException:
                if current is None:
                    sys.modules.pop("config", None)
                else:
                    sys.modules["config"] = current
                raise
            _genai_config = module
    if sys.modules.get("config") is not _genai_config:
        sys.modules["config"] = _genai_config


def bind_genai_modules() -> None:
    """Les deux noms en collision dans le depot : `core` et `config`."""
    bind_genai_core()
    bind_genai_config()


def _under_genai_tests(node: object) -> bool:
    """Vrai pour un module de test ou un cas de ce dossier."""
    path = getattr(node, "path", None)
    return path is not None and _GENAI_ROOT in path.parents


def pytest_collectstart(collector: object) -> None:
    """Avant l'import d'un module de test : `from core import ...`, `import config` en tete de fichier."""
    if getattr(collector, "path", None) is not None and collector.path.suffix == ".py" and _under_genai_tests(collector):
        bind_genai_modules()


def pytest_runtest_setup(item: object) -> None:
    """Avant chaque cas : les imports paresseux `from core.<nom> import ...` et `import config`."""
    if _under_genai_tests(item):
        bind_genai_modules()
