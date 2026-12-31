"""Rend le paquet ``ict`` importable quand pytest gouverne depuis la racine.

Le ``pytest.ini`` a la racine du depot impose ``--import-mode importlib`` et
``consider_namespace_packages = true``. Quand une selection melange des
tests d'ICT-Series a des tests d'autres familles -- c'est ce que fait le
garde de la voie rapide ``scripts/ci/run_changed_module_tests.py``
(#25510) : il joue ``python -m pytest -q <fichiers>`` **depuis la racine
du depot** -- le ``pytest.ini`` local de ``ict/tests/`` (mode ``prepend``)
est alors ignore, et ``MyIA.AI.Notebooks/IIT/ICT-Series`` ne figure nulle
part dans ``sys.path`` (ni dans ``pythonpath``).

Le paquet s'importe lui-meme en absolu (``from ict.signaling_convention
import mutual_information``, ``ict/symbol_invention.py:75``). pytest importe
alors le paquet sous un **nom derive du rootdir**
(``MyIA.AI.Notebooks.IIT.ICT-Series.ict``) : les imports absolus
``from ict.X import ...`` echouent, parce que ``ict`` n'est pas importable
sous son vrai nom. C'est la panne d'infra documentee en #9387, qui fait
rouge le check ``tests des modules modifies`` sur toute PR touchant un
module ICT (mesure du 30/12/2026 : run 163032029834 sur #35809, run
162988751361 sur #35776, et reproduction sur un checkout sain de ``main``).

La parade deja presente dans ``ict/tests/conftest.py`` (chargement de
``ict/__init__.py`` via ``importlib``) arrive **trop tard** : pytest importe
le paquet *avant* d'executer le corps de ce conftest -- la trace s'arrete
dans ``ict/__init__.py``, le corps du conftest n'est jamais atteint.

Ce conftest se place un niveau AU-DESSUS : pytest le charge avant le
paquet, et il pose le repertoire de la serie sur ``sys.path`` -- le meme
geste que font deja les temoins de ``tests/`` (``sys.path.insert(0,
_PARENT)``). Les jambes dediees ``ict-tests.yml`` (rootdir herite du
``pyproject.toml`` de la serie, ``pip install -e .``) ne sont pas affectees :
le repertoire y est deja importable.

Controle (30/12/2026) : la selection exacte du garde, jouee depuis la
racine dans un environnement sans install editable, passe de
``ModuleNotFoundError: No module named 'ict'`` (exit 4) a
``483 passed, 1 skipped`` (exit 0).
"""

from __future__ import annotations

import sys
from pathlib import Path

_SERIES_DIR = Path(__file__).resolve().parent
if str(_SERIES_DIR) not in sys.path:
    sys.path.insert(0, str(_SERIES_DIR))
