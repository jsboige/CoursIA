"""Le pilote local de Fast Downward se trouve sans unified-planning.

``up-fast-downward`` livre un moteur compile et son pilote ``fast-downward.py``, mais l'
``__init__`` du paquet importe ``unified_planning``, absent de ses dependances declarees.
Les deux organes de la serie Planners (Python et C#) ne se servent que du pilote : ils
doivent donc le localiser sans importer le paquet, faute de quoi la commande qu'ils
conseillent (``pip install up-fast-downward``) ne suffit pas.

Le paquet factice de ces tests leve ``ModuleNotFoundError`` a l'import, comme le vrai dans un
environnement sans unified-planning. Le C# n'est pas compile ici : le script Python qu'il
passe a l'interpreteur est lu dans sa source, puis execute tel quel.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

PLANNERS = Path(__file__).resolve().parents[2] / "MyIA.AI.Notebooks" / "SymbolicAI" / "Planners"


@pytest.fixture
def faux_paquet(tmp_path: Path) -> Path:
    paquet = tmp_path / "up_fast_downward"
    (paquet / "downward").mkdir(parents=True)
    (paquet / "__init__.py").write_text(
        "raise ModuleNotFoundError(\"No module named 'unified_planning'\")\n", encoding="utf-8")
    pilote = paquet / "downward" / "fast-downward.py"
    pilote.write_text("print('Fast Downward 0.0')\n", encoding="utf-8")
    return pilote


def _organe_python():
    spec = importlib.util.spec_from_file_location(
        "fast_downward_backend_sous_test", PLANNERS / "fast_downward_backend.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _script_csharp() -> str:
    source = (PLANNERS / "FastDownwardBackend.cs").read_text(encoding="utf-8")
    bloc = re.search(r"const string script =(.*?);\s*\n", source, re.S)
    assert bloc, "LocateDriver ne porte plus de script Python en ligne"
    litteraux = re.findall(r'"(?:[^"\\]|\\.)*"', bloc.group(1))
    return "".join(json.loads(litteral) for litteral in litteraux)


def _executer(script: str, chemin: Path) -> subprocess.CompletedProcess:
    env = dict(os.environ, PYTHONPATH=str(chemin))
    return subprocess.run([sys.executable, "-c", script], capture_output=True, text=True,
                          encoding="utf-8", env=env, cwd=chemin, timeout=60)


def test_organe_python_sans_unified_planning(faux_paquet, monkeypatch):
    monkeypatch.syspath_prepend(str(faux_paquet.parents[2]))
    monkeypatch.delitem(sys.modules, "up_fast_downward", raising=False)
    assert Path(_organe_python()._locate_driver()) == faux_paquet


def test_organe_python_paquet_sans_moteur(faux_paquet, monkeypatch):
    faux_paquet.unlink()
    monkeypatch.syspath_prepend(str(faux_paquet.parents[2]))
    monkeypatch.delitem(sys.modules, "up_fast_downward", raising=False)
    assert _organe_python()._locate_driver() is None


def test_script_csharp_sans_unified_planning(faux_paquet):
    rendu = _executer(_script_csharp(), faux_paquet.parents[2])
    assert rendu.returncode == 0, rendu.stderr
    assert Path(rendu.stdout.splitlines()[-1]) == faux_paquet


def test_script_csharp_paquet_absent():
    # -S ecarte site-packages : un up-fast-downward installe sur la machine ne compte pas.
    rendu = subprocess.run([sys.executable, "-I", "-S", "-c", _script_csharp()],
                           capture_output=True, text=True, encoding="utf-8", timeout=60)
    assert rendu.returncode == 0, rendu.stderr
    assert rendu.stdout.strip() == ""
