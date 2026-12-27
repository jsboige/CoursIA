"""Contrôles du protocole observationnel ICT-32."""

import importlib.util
import json
from pathlib import Path

import numpy as np
import pytest

RACINE = Path(__file__).resolve().parents[2]
SCRIPT = RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict32_axe3_non_jouet.py"
SPEC = importlib.util.spec_from_file_location("ict32_axe3_non_jouet", SCRIPT)
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def test_comptage_transitions_histoires() -> None:
    # Une séquence cyclique de De Bruijn d'ordre 3 visite les huit états.
    bits = np.array([0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0])
    matrice, visites = MODULE.matrice_transitions(bits)
    assert visites == [1] * 8
    np.testing.assert_array_equal(matrice.sum(axis=1), np.ones(8))
    assert matrice[0, 1] == 1
    assert matrice[7, 6] == 1


def test_histoires_absentes_ne_sont_pas_inventees() -> None:
    with pytest.raises(ValueError, match="aucune transition"):
        MODULE.matrice_transitions(np.zeros(20))


@pytest.mark.parametrize("bits", [[0, 1, 2, 0], [0, 1, 0.5, 0], [1, 0, 1], [[0, 1, 0, 1]]])
def test_rejette_entrees_invalides(bits: list) -> None:
    with pytest.raises(ValueError):
        MODULE.matrice_transitions(np.array(bits))


def test_instrument_reconnait_identite_et_nul() -> None:
    identite = MODULE.mesurer(np.eye(8))
    nul = MODULE.mesurer(np.full((8, 8), 1 / 8))
    assert identite["micro_effectiveness"] == pytest.approx(1.0)
    assert identite["taille_finale"] == 8
    assert nul["micro_effectiveness"] == pytest.approx(0.0)
    assert nul["taille_finale"] == 8


def test_chevauchement_cree_effectiveness_sans_dependance() -> None:
    # Même avec des bits i.i.d., chaque histoire suivante hérite de deux bits.
    matrice = np.zeros((8, 8))
    for etat in range(8):
        matrice[etat, (etat % 4) * 2] = 0.5
        matrice[etat, (etat % 4) * 2 + 1] = 0.5
    assert MODULE.mesurer(matrice)["micro_effectiveness"] == pytest.approx(2 / 3)


def test_permutations_preservent_les_signes() -> None:
    sequence = np.array([0] * 41 + [1] * 59)
    for graine in MODULE.GRAINES:
        temoin = np.random.default_rng(graine).permutation(sequence)
        assert len(temoin) == len(sequence)
        assert int(temoin.sum()) == 59


def test_artefact_reproductible() -> None:
    chemin = RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series/results/ict32/axe3_non_jouet.json"
    attendu = json.loads(chemin.read_text(encoding="utf-8"))
    obtenu = MODULE.experience()
    # Horodatage et version documentent l'exécution, sans être des résultats.
    for cle in ("date_utc", "numpy"):
        attendu.pop(cle)
        obtenu.pop(cle)

    def comparer(a: object, b: object) -> None:
        if isinstance(a, dict):
            assert isinstance(b, dict) and a.keys() == b.keys()
            for cle in a:
                comparer(a[cle], b[cle])
        elif isinstance(a, list):
            assert isinstance(b, list) and len(a) == len(b)
            for x, y in zip(a, b):
                comparer(x, y)
        elif isinstance(a, float):
            assert a == pytest.approx(b, abs=1e-10)
        else:
            assert a == b

    comparer(attendu, obtenu)
