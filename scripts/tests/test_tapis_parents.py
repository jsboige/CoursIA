"""Tests de `coordination/tapis_rapide_parents.py` (extrait de `tapis_rapide`, T1 #26364).

Les adresses historiques de `tapis_rapide` sont des re-export : ce fichier
epingle la regle sur le module pur, les suites existantes epinglent
l'adresse historique.
"""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_rapide_parents as tp
from coordination import tapis_rapide as tr


def test_parent_de_part_of_du_body():
    assert tp.parent_de({"number": 7, "title": "Grain", "body": "Part of #42"}) == 42
    assert tp.parent_de({"number": 7, "title": "Grain", "body": "part of: #42"}) == 42


def test_parent_de_formes_de_titre():
    assert tp.parent_de({"number": 7, "title": "[EPIC #42] Phase 2"}) == 42
    assert tp.parent_de({"number": 7, "title": "[Epic tranche #42]"}) == 42
    assert tp.parent_de({"number": 7, "title": "[#42 phase 3]"}) == 42
    assert tp.parent_de({"number": 7, "title": "Fix(tooling,#42): refonte"}) == 42


def test_parent_de_soi_meme_ou_absence():
    assert tp.parent_de({"number": 42, "title": "[EPIC #42]"}) is None
    assert tp.parent_de({"number": 7, "title": "Grain sans parent"}) is None
    assert tp.parent_de({"number": 7}) is None


def test_conteneur_de_et_propre():
    assert tp._conteneur_de("Grain", ["epic"]) is True
    assert tp._conteneur_de("[EPIC #42] Phase 2", []) is False  # tranche : pas conteneur
    assert tp._conteneur_de("Grain", []) is False
    assert tp._conteneur_propre({"title": "Grain", "labels": ["umbrella"]}) is True


def test_ancetres_remonte_et_racine():
    parents = {7: 6, 6: 5, 5: None}
    assert tp._ancetres(7, parents) == ([6, 5], 5)
    assert tp._ancetres(5, parents) == ([], 5)


def test_ancetres_boucle_rend_le_plus_petit():
    parents = {7: 6, 6: 7}
    assert tp._ancetres(7, parents) == ([6], 6)


def test_ancetres_profondeur_famille():
    parents = {n: n - 1 for n in range(2, 20)}
    chaine, racine = tp._ancetres(19, parents)
    assert len(chaine) == tp.PROFONDEUR_FAMILLE == 5
    assert racine == chaine[-1]


@pytest.mark.parametrize("nom", ["parent_de", "_conteneur_de", "_conteneur_propre", "_ancetres"])
def test_adresse_historique_tapis_rapide(nom):
    assert getattr(tr, nom) is getattr(tp, nom)
