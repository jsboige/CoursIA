"""Contrôles de la mesure d'intervention ICT-22b sur données réelles."""

import importlib.util
import json
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("torch")
pytest.importorskip("sklearn")

RACINE = Path(__file__).resolve().parents[2]
SERIE = RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series"
SCRIPT = SERIE / "scripts/ict22b_axe3_non_jouet.py"
SPEC = importlib.util.spec_from_file_location("ict22b_axe3_non_jouet", SCRIPT)
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
ARTEFACT = SERIE / "results/ict22b/axe3_non_jouet.json"


def test_correlations_nulles_pour_feature_constante() -> None:
    x = np.column_stack([np.arange(6.0), np.ones(6), -np.arange(6.0)])
    y = np.array([0, 0, 0, 1, 1, 1])
    r = MODULE.correlations(x, y)
    assert r[1] == 0.0
    assert r[0] == pytest.approx(-r[2])
    assert r[0] > 0.8


def test_clamp_pousse_contre_le_signe() -> None:
    signes = np.array([1.0, -1.0, 1.0])
    spec = MODULE.specification(4, (0, 1), signes, graine=0)
    apres = MODULE.apply_intervention(np.zeros((4, 3)), spec)
    np.testing.assert_array_equal(apres[:, :2], np.tile([-2.0, 2.0], (4, 1)))
    np.testing.assert_array_equal(apres[:, 2], np.zeros(4))


def test_controles_apparies_excluent_la_cible() -> None:
    rng = np.random.default_rng(0)
    x = rng.normal(size=(20, 8))
    signes = np.array([1.0, -1.0] * 4)
    spec = MODULE.specification(len(x), (2, 5), signes, graine=1)
    frequences = (np.abs(x) > 1).mean(axis=0) + 0.3
    tires = MODULE.controles(x, spec, signes, x.std(axis=0), frequences, graine=1)
    assert len(tires) == MODULE.N_TIRAGES
    for controle in tires:
        assert not set(controle.features) & {2, 5}
        assert controle.direction == tuple(-signes[j] for j in controle.features)


def mesure(p: float, cible: float, controle: float, exactitude: float = 0.95) -> dict:
    return {"p_permutation": p, "bascules_echange_cible": cible,
            "bascules_echange_controles": controle, "exactitude_test": exactitude}


@pytest.mark.parametrize("graines, verdict", [
    ([], "INCONCLUSIVE"),
    ([mesure(0.02, 0.8, 0.1)] * 5, "NOT_SUPPORTED"),
    ([mesure(0.005, 0.8, 0.1)] * 5, "SUPPORTED"),
    ([mesure(0.005, 0.8, 0.1)] * 4 + [mesure(0.30, 0.8, 0.1)], "NOT_SUPPORTED"),
    ([mesure(0.005, 0.8, 0.1)] * 4 + [mesure(0.005, 0.1, 0.1)], "NOT_SUPPORTED"),
    ([mesure(0.005, 0.8, 0.1)] * 4 + [mesure(0.005, 0.8, 0.1, 0.6)], "INCONCLUSIVE"),
])
def test_jugement_peut_echouer_sur_chaque_critere(graines: list, verdict: str) -> None:
    assert MODULE.juger(graines)["verdict"] == verdict


@pytest.mark.parametrize("graines, informatif", [
    ([mesure(0.005, 0.0, 0.0)] * 5, False),
    ([mesure(0.005, 0.8, 0.0)] * 4 + [mesure(0.005, 0.0, 0.0)], False),
    ([mesure(0.005, 0.0, 0.0)] * 4 + [mesure(0.005, 0.8, 0.0)], False),
    ([mesure(0.005, 0.0, 0.1)] * 5, True),
    ([mesure(0.005, 0.8, 0.0)] * 5, True),
])
def test_contrefactuel_informatif_par_graine(graines: list, informatif: bool) -> None:
    assert MODULE.juger(graines)["contrefactuel_informatif"] is informatif


def test_artefact_couvre_bancs_et_graines() -> None:
    bilan = json.loads(ARTEFACT.read_text(encoding="utf-8"))
    assert set(bilan["bancs"]) == set(MODULE.BANCS)
    for banc in bilan["bancs"].values():
        assert [g["graine"] for g in banc["graines"]] == list(MODULE.GRAINES)
        assert banc["jugement"] == MODULE.juger(banc["graines"])
    # Les deux témoins encadrent l'instrument.
    assert bilan["bancs"]["synthetique"]["jugement"]["verdict"] == "SUPPORTED"
    assert bilan["bancs"]["synthetique"]["jugement"]["contrefactuel_informatif"] is True
    assert bilan["bancs"]["synthetique_cible_bruit"]["jugement"]["verdict"] != "SUPPORTED"
    for nom in ("cancer_sein", "chiffres_3_8"):
        assert bilan["bancs"][nom]["jugement"]["contrefactuel_informatif"] is False


def test_mesure_reproductible_sur_une_graine() -> None:
    attendu = json.loads(ARTEFACT.read_text(encoding="utf-8"))
    obtenu = MODULE.mesurer_graine("cancer_sein", MODULE.GRAINES[0])
    reference = attendu["bancs"]["cancer_sein"]["graines"][0]
    assert obtenu["cible"] == reference["cible"]
    assert obtenu["exactitude_test"] == pytest.approx(reference["exactitude_test"], abs=0.02)
    assert obtenu["chute_marge_cible"] == pytest.approx(
        reference["chute_marge_cible"], rel=0.1, abs=0.1)
