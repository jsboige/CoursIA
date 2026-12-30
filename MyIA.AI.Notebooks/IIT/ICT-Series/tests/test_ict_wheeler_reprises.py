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

    for joueur, erreur in (("fixe", 0.02), ("coherent", 0.0), ("fixe_reprise", 0.0)):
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


def test_trois_branches_intersection_globale_vide() -> None:
    # Colonnes : réponses 1 compatibles respectivement avec {a,b}, {b,c}, {a,c}.
    table = [[1, 0, 1], [1, 1, 0], [0, 1, 1]]
    branches = [[(i, 1)] for i in range(3)]
    ensembles = [set(MODULE.compatibles(table, branche)) for branche in branches]
    assert ensembles == [{0, 1}, {1, 2}, {0, 2}]
    assert all(ensembles[i] & ensembles[j] for i in range(3) for j in range(i + 1, 3))
    assert MODULE.intersection_globale(table, [], branches) == set()


def test_premiere_sauvegarde_et_absence_de_monotonie() -> None:
    import random

    table = [[0, 0, 0, 0], [1, 1, 1, 1]]
    for joueur in ("coherent", "fixe_reprise"):
        premiere, compatibles = MODULE.premieres_sauvegardes(
            table, [], [[0], [1], [2]], [0], joueur, random.Random(7))
        assert premiere == (0 if compatibles[0] else None)
        assert len(compatibles) == 1
    class Tirages:
        def __init__(self) -> None:
            self.indices = iter([0, 0, 0, 0, 1, 0])

        def choice(self, candidats: list[int]) -> int:
            return candidats[next(self.indices)]

    table_non_monotone = [[0, 0], [0, 1]]
    assert MODULE.premieres_sauvegardes(
        table_non_monotone, [(0, 0)], [[1], [1], [1]], [0, 1],
        "fixe_reprise", Tirages()) == (0, [True, False])
    table_unique = [[0, 0, 0, 0]]
    assert MODULE.premieres_sauvegardes(
        table_unique, [(0, 0)], [[1], [2], [3]], [0, 1],
        "coherent", random.Random(0)) == (0, [True, True])
    with pytest.raises(ValueError):
        MODULE.premieres_sauvegardes(table_unique, [(0, 1)], [[1]], [1],
                                    "coherent", random.Random(0))


def test_mesure_sauvegardes_reproductible_et_comptable() -> None:
    resultat = MODULE.mesurer_sauvegardes(20, 42)
    assert resultat == MODULE.mesurer_sauvegardes(20, 42)
    assert resultat["longueurs"] == [0, 2, 4, 6]
    for joueur in ("coherent", "fixe_reprise"):
        assert sum(resultat["premiere"][joueur].values()) == 20
        assert all(0 <= n <= 20 for n in resultat["compatibles_par_longueur"][joueur])
    with pytest.raises(ValueError):
        MODULE.mesurer_sauvegardes(0, 42)


def test_loi_reponse_sans_mot_egale_au_tirage_par_reprise() -> None:
    from fractions import Fraction
    from itertools import product

    table = [[0, 0, 1], [0, 1, 0], [1, 0, 1]]
    for reponses in product((0, 1), repeat=3):
        observations = list(enumerate(reponses))
        probabilite = Fraction(1)
        for i in range(3):
            avant = MODULE.compatibles(table, observations[:i])
            apres = MODULE.compatibles(table, observations[:i + 1])
            if not avant:
                probabilite = Fraction(0)
                break
            probabilite *= Fraction(len(apres), len(avant))
        assert probabilite == Fraction(len(MODULE.compatibles(table, observations)), len(table))


def test_parametres_invalides() -> None:
    with pytest.raises(ValueError):
        MODULE.mesurer(1, 0, 10, 8, "fixe")
    with pytest.raises(ValueError):
        MODULE.mesurer(1, 0, 0, 5, "coherent", 0.02)
