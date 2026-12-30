"""Témoins de l'étalonnage des reprises sur table finie."""

import importlib.util
from pathlib import Path
import sys

import pytest

CHEMIN = Path(__file__).resolve().parents[1] / "scripts" / "ict_wheeler_reprises.py"
SPEC = importlib.util.spec_from_file_location("ict_wheeler_reprises", CHEMIN)
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


def test_compatibilite_et_contradiction() -> None:
    table = [[0, 0], [1, 1]]
    assert MODULE.compatibles(table, [(0, 0)]) == [0]
    assert MODULE.compatibles(table, [(0, 0), (1, 1)]) == []


def test_decomposition_categories() -> None:
    table = [[0, 0], [1, 1]]
    contradiction = [(0, 0), (1, 1)]
    assert MODULE.classer(table, contradiction, [], []) == "prefixe"
    assert MODULE.classer(table, [], contradiction, []) == "branche_a"
    assert MODULE.classer(table, [], [], contradiction) == "branche_b"
    assert MODULE.classer(table, [], contradiction, contradiction) == "deux_branches"
    assert MODULE.classer(table, [], [(0, 0)], [(1, 1)]) == "inter_branches"
    assert MODULE.classer(table, [], [(0, 0)], [(1, 0)]) == "compatible"


def test_decomposition_rejoue_meme_contradiction() -> None:
    import random

    for joueur, erreur in (("fixe", 0.02), ("coherent", 0.0)):
        rng_detail = random.Random(42)
        rng_total = random.Random(42)
        for _ in range(100):
            categorie = MODULE.partie_detail(rng_detail, 64, 24, 4, 8, joueur, erreur)
            contradictoire = MODULE.partie(rng_total, 64, 24, 4, 8, joueur, erreur)
            assert (categorie != "compatible") == contradictoire
            if joueur == "coherent":
                assert categorie in ("compatible", "inter_branches")


def test_temoin_fixe_sans_erreur() -> None:
    resultat = MODULE.mesurer(100, 11, 4, 8, "fixe")
    assert resultat.contradictions == 0


def test_reproductibilite_et_contradictions() -> None:
    premier = MODULE.mesurer(100, 42, 0, 8, "coherent")
    assert premier == MODULE.mesurer(100, 42, 0, 8, "coherent")
    assert premier.contradictions > 0
    assert MODULE.mesurer(100, 42, 0, 8, "fixe", 0.3).contradictions > 0


def test_parametres_invalides() -> None:
    with pytest.raises(ValueError):
        MODULE.mesurer(1, 0, 10, 8, "fixe")
    with pytest.raises(ValueError):
        MODULE.mesurer(1, 0, 0, 5, "coherent", 0.02)
