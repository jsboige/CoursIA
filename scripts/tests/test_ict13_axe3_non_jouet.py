"""Contrôles du banc ICT-13 : codage, appariement et mesure native."""

from collections import Counter
import importlib.util
import math
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
SCRIPT = RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict13_axe3_non_jouet.py"
SPEC = importlib.util.spec_from_file_location("ict13_axe3_non_jouet", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
banc = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(banc)


def test_codage_unicode_et_bornes() -> None:
    assert banc.symboles("é un abc abcd abcde abcdef abcdefg 42_élève") == [
        0, 0, 1, 1, 2, 2, 3, 2,
    ]


def test_temoin_apparie_et_reproductible() -> None:
    source = [0, 1, 2, 3] * 30 + [2] * 17
    temoin = banc.permutation(source, 0)
    assert temoin == banc.permutation(source, 0)
    assert len(temoin) == len(source)
    assert Counter(temoin) == Counter(source)
    assert temoin != source


def test_cycle_non_degenere_et_effondrement() -> None:
    cycle = [0, 1, 2] * 800
    resultat = banc.mesurer(cycle, 0.30)
    assert resultat["etats"] == 3
    assert resultat["c_mu_bits"] == pytest.approx(math.log2(3), abs=1e-5)
    assert banc.mesurer([0] * len(cycle), 0.30) == {"etats": 1, "c_mu_bits": 0.0}


def test_grille_conserve_mesures_et_graines() -> None:
    source = [0, 1, 2] * 80
    points = banc.comparer(source, 120)
    assert [point["tolerance"] for point in points] == list(banc.TOLERANCES)
    for point in points:
        assert point["taille"] == 120
        assert point["original"] == banc.mesurer(source[:120], point["tolerance"])
        assert [p["graine"] for p in point["permutations"]] == list(banc.GRAINES)
        assert point["permutations"][0] == {
            "graine": 0,
            **banc.mesurer(banc.permutation(source[:120], 0), point["tolerance"]),
        }


@pytest.mark.parametrize("taille", [5, 121])
def test_taille_invalide_refusee(taille: int) -> None:
    with pytest.raises(ValueError, match="incompatible"):
        banc.comparer([0, 1, 2] * 40, taille)
