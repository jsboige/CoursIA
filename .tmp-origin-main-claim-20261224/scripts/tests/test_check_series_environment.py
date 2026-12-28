"""Tests du contrôle d'environnement par série (#31231).

Le script `scripts/environment/check_series_environment.py` repond a une
question posee par les etudiants et par le poste de demonstration : « qu'est-ce
qui manque pour executer les carnets de cette serie ? ». Les fonctions pures
testees ici sont celles qui decide de la reponse :

  - la lecture d'un `requirements.txt` (les commentaires, les options pip et
    les URL ne sont pas des distributions) ;
  - l'extraction des imports (seuls les carnets PYTHON comptent, et une chaine
    qui contient du Lean n'est pas un import Python) ;
  - la famille d'un kernelspec, deduite de son nom.

Le reste de l'outil (noyaux installes, conda, .NET) mesure la machine
courante : il n'est pas teste ici, il est verifie en conditions reelles par
la procedure publiee.

Issue : #31231.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "scripts/environment/check_series_environment.py"


def _charger():
    spec = importlib.util.spec_from_file_location("check_series_environment", SCRIPT)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    # `@dataclass` relit `sys.modules[cls.__module__]` : le module doit y
    # etre enregistre AVANT l'execution, sinon l'attributation echoue.
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


cse = _charger()


# --------------------------------------------------------------- requirements --

def test_lire_requirements_ignore_commentaires_et_options(tmp_path):
    f = tmp_path / "requirements.txt"
    f.write_text(
        "# un commentaire\n"
        "\n"
        "numpy>=1.24\n"
        "ortools>=9.8                 # solveur CP-SAT\n"
        "pulp>=2.8.0,<4.0\n"
        "scikit-learn>=1.3\n"
        "-e .\n"
        "--index-url https://example.invalid/simple\n"
        "pkg @ https://example.invalid/pkg.whl\n",
        encoding="utf-8",
    )
    noms = cse.lire_requirements(f)
    assert noms == ["numpy", "ortools", "pulp", "scikit-learn"]


def test_lire_requirements_accepte_extras(tmp_path):
    f = tmp_path / "requirements.txt"
    f.write_text("requests[socks]>=2.31\n", encoding="utf-8")
    assert cse.lire_requirements(f) == ["requests"]


def test_normaliser_forme_pep503():
    assert cse.normaliser("Z3-Solver") == "z3-solver"
    assert cse.normaliser("scikit_learn") == "scikit-learn"
    assert cse.normaliser("python-sat") == "python-sat"


# ------------------------------------------------------------------ imports --

def test_nettoyer_source_python_retire_les_chaines():
    source = (
        "import numpy\n"
        "snippet = '''\n"
        "import Mathlib\n"
        "import Astar.Graph\n"
        "'''\n"
        "# un commentaire import faux\n"
        "import scipy\n"
    )
    nettoyee = cse.nettoyer_source_python(source)
    assert "numpy" in nettoyee
    assert "scipy" in nettoyee
    assert "Mathlib" not in nettoyee
    assert "Astar" not in nettoyee
    assert "faux" not in nettoyee


def _carnet(tmp_path: Path, nom: str, kernel: str, langage: str, sources: list[str]) -> Path:
    nb = {
        "cells": [
            {"cell_type": "code", "source": [s], "metadata": {}, "outputs": []}
            for s in sources
        ],
        "metadata": {
            "kernelspec": {"name": kernel, "language": langage, "display_name": kernel},
            "language_info": {"name": langage},
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    chemin = tmp_path / nom
    chemin.write_text(json.dumps(nb), encoding="utf-8")
    return chemin


def test_imports_des_ignore_les_carnets_non_python(tmp_path):
    py = _carnet(tmp_path, "py.ipynb", "python3", "python", ["import numpy\n", "from scipy import linalg\n"])
    _carnet(tmp_path, "cs.ipynb", ".net-csharp", "C#", ["using Mathlib;\n", "import Astar.Graph;\n"])
    imports = cse.imports_des([py])
    assert set(imports) == {"numpy", "scipy"}
    assert "Mathlib" not in imports
    assert "Astar" not in imports


def test_imports_des_ignore_les_chaines(tmp_path):
    py = _carnet(tmp_path, "lean.ipynb", "python3", "python", ["s = '''\nimport Mathlib\n'''\n"])
    assert cse.imports_des([py]) == {}


def test_kernelspecs_des_compte_les_appelants(tmp_path):
    a = _carnet(tmp_path, "a.ipynb", "python3", "python", ["print(1)"])
    b = _carnet(tmp_path, "b.ipynb", "python3", "python", ["print(2)"])
    c = _carnet(tmp_path, "c.ipynb", ".net-csharp", "C#", ["var x = 1;"])
    comptes = cse.kernelspecs_des([a, b, c])
    assert comptes == {"python3": 2, ".net-csharp": 1}


# ------------------------------------------------------------------ familles --

@pytest.mark.parametrize("nom,famille", [
    (".net-csharp", "dotnet"),
    ("rust", "rust"),
    ("lean4-wsl", "lean"),
    ("python3-lean", "lean"),
    ("python3-wsl", "wsl"),
    ("python3", "python"),
    ("coursia-argumentanalysis", "env"),
])
def test_famille_du_noyau(nom, famille):
    assert cse.famille_du_noyau(nom) == famille


# -------------------------------------------------------------------- rapport --

def test_rapport_json_expose_les_manquants():
    rapport = cse.Rapport(serie="Search", perimetre="MyIA.AI.Notebooks/Search")
    rapport.ajouter("OK", "Python", "3.12.0")
    rapport.ajouter("MANQUE", "Noyau rust", "27 carnets", "installer evcxr")
    rapport.ajouter("A VERIFIER", "Lean", "WSL")
    charge = rapport.json()
    assert charge["manque"] == 1
    assert charge["verdaicts"][1]["remede"] == "installer evcxr"
    assert "MANQUE" in rapport.rendu()


def test_resoudre_perimetre_leve_sur_partie_inconnue():
    with pytest.raises(FileNotFoundError):
        cse.resoudre_perimetre("Search", "Part99-Inexistante")


def test_est_local_cherche_dans_le_depot():
    # `notebook_ids` est un module du depot ; `numpy` ne l'est pas.
    assert cse.est_local("notebook_ids", [], REPO)
    assert not cse.est_local("numpy", [], REPO)


# ---------- Lean selon la plateforme ----------------------------------------


def _rapport_lean(monkeypatch, tmp_path, systeme, trouves, code=0):
    """`controler` sur un perimetre reduit aux noyaux Lean et WSL."""
    mod = cse
    monkeypatch.setattr("platform.system", lambda: systeme)
    monkeypatch.setattr(mod.Path, "home", classmethod(lambda cls: tmp_path))
    monkeypatch.setattr(mod, "resoudre_perimetre", lambda serie, part: REPO)
    monkeypatch.setattr(mod, "carnets", lambda perimetre: [])
    monkeypatch.setattr(mod, "kernelspecs_des", lambda c: {"lean4-wsl": 1, "python3-wsl": 1})
    monkeypatch.setattr(mod, "kernels_installes", lambda: {})
    monkeypatch.setattr(mod, "requirements_du_perimetre", lambda perimetre: {})
    monkeypatch.setattr(mod, "conda_envs", lambda: [])
    monkeypatch.setattr(mod.shutil, "which", lambda nom, path=None: trouves.get((nom, path is not None)))
    monkeypatch.setattr(mod.subprocess, "run", lambda args, **kw: mod.subprocess.CompletedProcess(
        args=args, returncode=code, stdout="Lake version 5.0.0\n", stderr=""))
    return mod.controler("SymbolicAI", "Lean")


@pytest.mark.parametrize("trouves,hors_path", [
    ({("lake", False): "/usr/bin/lake"}, False),
    ({("lake", True): "/faux/.elan/bin/lake"}, True),
])
def test_lean_natif_present(monkeypatch, tmp_path, trouves, hors_path):
    rapport = _rapport_lean(monkeypatch, tmp_path, "Linux", trouves)
    lean = next(v for v in rapport.verdaicts if v.sujet == "Lean (elan)")
    assert lean.etat == "OK"
    assert "Lake version 5.0.0" in lean.detail
    assert ("hors du PATH" in lean.detail) is hors_path
    assert not any("wsl --install" in v.remede for v in rapport.verdaicts)


def test_lean_natif_absent(monkeypatch, tmp_path):
    rapport = _rapport_lean(monkeypatch, tmp_path, "Linux", {})
    lean = next(v for v in rapport.verdaicts if v.sujet == "Lean (elan)")
    assert lean.etat == "MANQUE" and "elan" in lean.remede
    assert not any(v.sujet == "WSL" for v in rapport.verdaicts)
    assert all("wsl --install" not in v.remede and "wsl -e" not in v.remede
               and "+ WSL" not in v.remede for v in rapport.verdaicts)


def test_lean_natif_code_retour_non_nul(monkeypatch, tmp_path):
    rapport = _rapport_lean(monkeypatch, tmp_path, "Darwin", {("lake", False): "/usr/bin/lake"}, code=1)
    lean = next(v for v in rapport.verdaicts if v.sujet == "Lean (elan)")
    assert lean.etat == "MANQUE" and "rc=1" in lean.detail


def test_lean_windows_exige_toujours_wsl(monkeypatch, tmp_path):
    rapport = _rapport_lean(monkeypatch, tmp_path, "Windows", {})
    wsl = next(v for v in rapport.verdaicts if v.sujet == "WSL")
    assert wsl.etat == "MANQUE" and wsl.remede == "wsl --install -d Ubuntu"
    noyau = next(v for v in rapport.verdaicts if v.sujet == "Noyau python3-wsl")
    assert "wsl -e python -m ipykernel install" in noyau.remede
