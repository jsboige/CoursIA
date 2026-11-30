"""Tests de `check_python_orphans` (#29031) -- modules Python invisibles.

L'organe mesure une classe : un module `.py` d'une serie qu'aucun carnet ne
rend visible. Les tests couvrent les REGLES de resolution (c'est la qu'ils
se jouent) et les deux controles exiges par l'issue :

- **controle positif** : un module volontairement non expose est signale ;
- **controle negatif** : `cooperative_games`, importe par plusieurs carnets
  de la serie GameTheory, n'est PAS signale.

Le reste des tests joue sur un ARBRE SYNTHETIQUE (`tmp_path`), donc sans
reseau et sans dependre de l'etat du depot.

Aucun litteral de ce fichier ne contient de saut de ligne : les sources des
cellules de carnet sont ecrites en une seule ligne, ce qui evite la
confusion entre le saut de ligne du SOURCE et celui du litteral.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_python_orphans as cpo


def _ecrire(racine: Path, chemin: str, contenu: str) -> None:
    p = racine / chemin
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(contenu, encoding="utf-8")


def _carnet(racine: Path, chemin: str, sources: list[str]) -> None:
    cellules = [
        {
            "cell_type": "code",
            "execution_count": 1,
            "metadata": {},
            "outputs": [],
            "source": src,
        }
        for src in sources
    ]
    _ecrire(
        racine,
        chemin,
        json.dumps(
            {
                "cells": cellules,
                "metadata": {},
                "nbformat": 4,
                "nbformat_minor": 5,
            }
        ),
    )


def _arbre(tmp_path: Path) -> Path:
    racine = tmp_path / "depot"
    racine.mkdir(parents=True, exist_ok=True)
    return racine


def test_un_module_importe_par_un_carnet_n_est_pas_signale(tmp_path):
    """Regle 0 : ce que le carnet expose n'est pas un orphelin."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["from visible import demo"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/visible.py",
            "def demo(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/visible.py" in rapport["exposes"]
    assert rapport["orphelins_total"] == 0


def test_un_module_non_importe_est_signale(tmp_path):
    """Le cas nominal : un module que rien n'atteint est signale."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/cache.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert rapport["orphelins_non_couverts"] == [
        "MyIA.AI.Notebooks/Serie/cache.py"
    ]
    assert rapport["orphelins_fond"] == []
    assert rapport["orphelins_total"] == 1


def test_un_module_atteint_par_un_test_seul_est_classe_fond(tmp_path):
    """Regle `fond` : verifie, mais vu par personne -- distingue du non couvert.

    Le test vit HORS de `scripts/` : un test de l'outillage du depot
    classerait son module en SUPPORT (exclu), ce qui est une autre classe.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/morceau.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/tests/test_morceau.py",
            "from morceau import f")
    rapport = cpo.analyser(racine)
    assert rapport["orphelins_fond"] == [
        "MyIA.AI.Notebooks/Serie/morceau.py"
    ]
    assert rapport["orphelins_non_couverts"] == []


def test_un_module_atteint_par_l_outillage_est_du_support(tmp_path):
    """Regle `support` : le code d'outillage n'est pas un orphelin."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/outil.py", "def f(): return 1")
    _ecrire(racine, "scripts/outillage/outil.py", "from outil import f")
    rapport = cpo.analyser(racine)
    assert rapport["modules_support_exclus"] == 1
    assert rapport["orphelins_total"] == 0


def test_une_serie_a_deux_niveux_est_resolue(tmp_path):
    """Regle 1 : `IIT/ICT-Series` -- la chaine des ancres va jusqu'a la racine.

    Une ancre arretee au premier niveau ne resoudrait jamais le paquet
    `ict` : la chaine des ancres va jusqu'a la racine des notebooks.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/IIT/ICT-Series/Carnet.ipynb",
            ["from ict import spectral"])
    _ecrire(racine, "MyIA.AI.Notebooks/IIT/ICT-Series/ict/__init__.py", "")
    _ecrire(racine, "MyIA.AI.Notebooks/IIT/ICT-Series/ict/spectral.py",
            "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/IIT/ICT-Series/ict/__init__.py" in (
        rapport["exposes"]
    )
    assert "MyIA.AI.Notebooks/IIT/ICT-Series/ict/spectral.py" in (
        rapport["exposes"]
    )


def test_un_nom_ambigu_ne_resout_pas_vers_toute_l_arborescence(tmp_path):
    """Regle 1, MESURE DE PRECISION : l'ancre exacte prime sur le repli.

    Deux series portent un module `helper`. Le carnet de `SerieA` vit dans
    un sous-repertoire : il doit resoudre `helper` vers SON ancetre
    (`SerieA/helper.py`), et non vers tous les `helper` de l'arbre.

    Sans la chaine des ancres, la resolution bascule sur le repli par NOM,
    qui est CONSERVATEUR : les deux `helper` seraient declares visibles, et
    `SerieB/helper.py` disparaitrait de la liste des orphelins. C'est donc
    ce temoin-la qui isole la regle 1.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/SerieA/docs/Carnet.ipynb",
            ["from helper import f"])
    _ecrire(racine, "MyIA.AI.Notebooks/SerieA/helper.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/SerieB/helper.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/SerieA/helper.py" in rapport["exposes"]
    assert "MyIA.AI.Notebooks/SerieB/helper.py" not in rapport["exposes"]
    assert "MyIA.AI.Notebooks/SerieB/helper.py" in (
        rapport["orphelins_non_couverts"]
    )


def test_la_transitivite_est_suivie(tmp_path):
    """Un module atteint par un module atteint reste atteint."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/a.py", "import b")
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/b.py" in rapport["exposes"]


def test_un_import_relatif_est_resolu(tmp_path):
    """`from .frere import g` se resout depuis le PAQUET de l'importeur."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/a.py", "from .frere import g")
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/frere.py", "def g(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/frere.py" in rapport["exposes"]


def test_le_repli_par_nom_trouve_un_module_hors_chemin(tmp_path):
    """Regle 2 : les carnets calculent des racines a `sys.path` (indecidables).

    Le repli resout l'import par son NOM dans tout l'arbre des notebooks.
    C'est un repli CONSERVATEUR : il sous-signale plutot que de crier au
    loup.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["from helpers.genai_helpers import une_aide"])
    _ecrire(racine,
            "MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py",
            "def une_aide(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py" in (
        rapport["exposes"]
    )


def test_une_cellule_illisible_ne_fait_perdre_les_autres(tmp_path):
    """Une cellule qui ne parse pas n'annule pas les imports voisins."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["%%%", "from visible import demo"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/visible.py",
            "def demo(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/visible.py" in rapport["exposes"]


def test_un_carnet_illisible_est_signale_comme_tel(tmp_path):
    """Un carnet illisible est RENDE, pas lu comme un carnet vide."""
    racine = _arbre(tmp_path)
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", "pas du json")
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Autre.ipynb", ["print(1)"])
    rapport = cpo.analyser(racine)
    assert rapport["carnets_illisibles"] == [
        "MyIA.AI.Notebooks/Serie/Carnet.ipynb"
    ]
    assert rapport["carnets_lus"] == 1


def test_le_filtre_de_serie_ne_melange_pas_les_series(tmp_path):
    """`--series` restreint l'univers ET les carnets."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/a.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/Autre/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine, "Serie")
    assert rapport["modules_univers"] == 1
    assert rapport["orphelins_total"] == 0


def test_le_rapport_json_est_exploitable_et_strict_bloque(tmp_path, capsys):
    """`--json` produit une charge exploitable ; `--strict` fait rougir."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/cache.py", "def f(): return 1")
    rc = cpo.main(["--root", str(racine), "--json"])
    charge = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert charge["orphelins_total"] == 1
    assert charge["orphelins_non_couverts"] == [
        "MyIA.AI.Notebooks/Serie/cache.py"
    ]
    rc = cpo.main(["--root", str(racine), "--json", "--strict"])
    capsys.readouterr()
    assert rc == 1


def test_le_controle_negatif_de_l_issue_ne_signale_pas_cooperative_games():
    """CONTROLE NEGATIF (depot reel) : `cooperative_games` est expose.

    Le paquet est importe par plusieurs carnets de la serie GameTheory.
    L'organe ne doit PAS le signaler -- c'est le controle negatif naturel
    de l'issue.

    Ce test joue sur l'arbre REEL du depot (census de la serie GameTheory) ;
    il est le SEUL test qui depende de l'etat du depot.
    """
    racine = Path(__file__).resolve().parents[3]
    if not (racine / "MyIA.AI.Notebooks").is_dir():
        pytest.skip("pas un checkout du depot")
    rapport = cpo.analyser(racine, "GameTheory")
    orphelins = set(rapport["orphelins_fond"]) | set(
        rapport["orphelins_non_couverts"]
    )
    assert (
        "MyIA.AI.Notebooks/GameTheory/cooperative_games/__init__.py"
        not in orphelins
    )
