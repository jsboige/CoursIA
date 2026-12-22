"""Ancrage du scratch de test hors du volume partage et hors du depot.

pytest ecrit par defaut ses repertoires `tmp_path` dans le `%TEMP%` systeme.
Mais une session qui passe `--basetemp` a la main ecrit souvent a la
**racine du volume partage** : le 27/10/2026, 30 de ces repertoires
(`tmp-pytest-*`, `tmp-c2259-rg*`) etaient poses a la racine de `D:` (mandat
user de rangement du volume, mesure `myia-ai-01:CoursIA-2` : 30 dossiers +
3 fichiers).

Ce `conftest.py` impose un scratch **par session**, sous
`%LOCALAPPDATA%/CoursIA/pytest/<projet>/run-<pid>/` (POSIX :
`$XDG_STATE_HOME/CoursIA/pytest/...`, sinon `~/.local/state/...`), et le
supprime a la fin de la session.

**Pourquoi pas dans le depot** (`<rootdir>/.tmp/pytest`) : le ledger de
dette REFUSE un repertoire d'etat a l'interieur d'un arbre git
(`REPO_PATH_REFUSED`, `scripts/coordination/ledger/debt_ledger.py` -- « ledger
state is not repo content »). Les tests du ledger utilisent `tmp_path`
comme repertoire d'etat : un scratch ancre dans le depot fait echouer 32 de
ces tests. Mesure sur cette machine, `pytest scripts/tests/test_debt_ledger.py` :
**32 failed, 107 passed** avec l'ancrage dans le depot, **1 failed, 138
passed** hors arbre git (le rouge restant est `jupyter-nbconvert` absent de
la machine, independant du scratch).

**Pourquoi un dossier par session** : pytest VIDE le `--basetemp` au
demarrage. Un scratch partage entre deux sessions concurrentes de la meme
machine (le cluster en lance plusieurs) se marcherait dessus. Le `pid`
donne l'unicite, et `pytest_sessionfinish` nettoie.

Un `--basetemp` passe en ligne de commande reste **prioritaire** : c'est lui
qui fait foi quand une execution a besoin d'un scratch particulier (xdist
derive deja le sien par worker : `basetemp/<worker>`,
`xdist/workermanage.py`).

## Restauration des repertoires de bibliotheques (#30138)

Un import tiers peut retirer `site-packages` de `sys.path` sans jamais le
remettre. Le cas mesure : la distribution `quantconnect-stubs` (declaree en
`MyIA.AI.Notebooks/QuantConnect/requirements.txt` pour l'autocompletion IDE)
pose `venv/Lib/site-packages/QuantConnect/__init__.py`, qui fait
`sys.path.remove(<site-packages>)` puis `from clr import AddReference`. Sans
`pythonnet`, l'import leve `ModuleNotFoundError` **avant** la ligne qui
restaure `sys.path` : l'entree reste perdue pour tout le processus, et tout
module importe ensuite perd ses bibliotheques tierces.

Ce paquet est importe pendant la collecte parce que `pytest.ini` porte
`consider_namespace_packages = true` (requis par #22735) : la resolution
derive le nom `QuantConnect.scripts.tests.<module>` et `is_importable`
appelle `importlib.util.find_spec`, qui importe le paquet. L'echec est avale
par `_pytest/pathlib.py` (`except ImportError: return False`), donc pytest
poursuit avec un `sys.path` casse.

Le garde ci-dessous remet les repertoires de bibliotheques du Python courant
des qu'ils manquent, avant chaque collecte et avant chaque test. Il a
d'abord vecu en parade locale, posee par #30078 dans le conftest d'une seule
serie ; il est ici pour toute suite, et cette parade locale a ete retiree.
"""

import os
import shutil
import sys
import sysconfig
from pathlib import Path


def _site_dirs() -> tuple[str, ...]:
    """Repertoires de bibliotheques du Python courant, existants et uniques."""
    paths = sysconfig.get_paths()
    found: list[str] = []
    for key in ("purelib", "platlib"):
        path = paths.get(key)
        if path and os.path.isdir(path) and path not in found:
            found.append(path)
    return tuple(found)


_SITE_DIRS = _site_dirs()


def _restore_sys_path() -> None:
    """Remet les repertoires de bibliotheques qu'un import tiers a retires."""
    for path in _SITE_DIRS:
        if path not in sys.path:
            sys.path.append(path)


def _scratch_base(rootpath: Path) -> Path:
    """Racine machine du scratch de test, hors de tout arbre git."""
    local = os.environ.get("LOCALAPPDATA")
    if local:
        base = Path(local) / "CoursIA" / "pytest"
    else:
        xdg = os.environ.get("XDG_STATE_HOME")
        root = Path(xdg) if xdg else Path.home() / ".local" / "state"
        base = root / "CoursIA" / "pytest"
    return base / (rootpath.name or "racine")


def pytest_configure(config):
    if config.getoption("basetemp", None):
        return
    session = _scratch_base(Path(config.rootpath)) / f"run-{os.getpid()}"
    session.parent.mkdir(parents=True, exist_ok=True)
    config.option.basetemp = str(session)
    config._coursia_scratch = session


def pytest_collectstart(collector):
    """L'import d'un module de test peut casser `sys.path` (#30138)."""
    _restore_sys_path()


def pytest_collection_modifyitems(session, config, items):
    _restore_sys_path()


def pytest_runtest_setup(item):
    _restore_sys_path()


def pytest_sessionfinish(session, exitstatus):
    """Supprime le scratch de la session : il ne laisse pas de trace."""
    scratch = getattr(session.config, "_coursia_scratch", None)
    if scratch is None:
        return
    shutil.rmtree(scratch, ignore_errors=True)
