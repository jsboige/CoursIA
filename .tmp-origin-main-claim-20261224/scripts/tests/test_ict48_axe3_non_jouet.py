"""Contrôles de l'expérience ICT-48 sur séries temporelles réelles."""
import importlib.util
import json
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict48_axe3_non_jouet.py"
spec = importlib.util.spec_from_file_location("ict48_axe3", SCRIPT)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


def test_discretisation_identique_carnet():
    valeurs = np.array([3., 1., 6., 2., 4., 5., 7.])
    seuils = np.quantile(valeurs, np.linspace(0, 1, 7)[1:-1])
    assert module.discretiser(valeurs) == np.searchsorted(seuils, valeurs, side="right").tolist()


def test_permutation_preserve_effectifs(monkeypatch):
    vus = []
    monkeypatch.setattr(module, "mesurer", lambda seq: vus.append(seq) or {"sigma_real": 0.0})
    sequence = [0, 1, 1, 2, 2, 2] * 10
    resultat = module.comparer(sequence)
    assert len(resultat["permutations"]) == len(module.GRAINES)
    assert all(sorted(seq) == sorted(sequence) for seq in vus)
    assert any(seq != sequence for seq in vus[1:])


def test_cycle_oriente_et_temoin_constant():
    assert module.mesurer([0, 1, 2] * 200)["sigma_real"] > 1
    assert module.mesurer([0] * 600)["sigma_real"] == pytest.approx(0, abs=1e-10)
    assert module.mesurer([0, 1, 2] * 200)["sigma_reversibilized"] == pytest.approx(0, abs=1e-10)


def test_artefact_reproductible():
    chemin = ROOT / "MyIA.AI.Notebooks/IIT/ICT-Series/results/ict48/axe3_non_jouet.json"
    attendu = json.loads(chemin.read_text(encoding="utf-8"))
    obtenu = module.experience()
    assert obtenu.keys() == attendu.keys()
    assert all(len(s["fenetres"]) > 0 for s in attendu["sources"])
    for reel, reference in zip(obtenu["sources"], attendu["sources"], strict=True):
        assert reel.keys() == reference.keys()
        for cle in ("source", "sha256", "clotures", "rendements_residuels"):
            assert reel[cle] == reference[cle]
        for fenetre, temoin in zip(reel["fenetres"], reference["fenetres"], strict=True):
            assert (fenetre["debut"], fenetre["fin"]) == (temoin["debut"], temoin["fin"])
            assert fenetre["original"] == pytest.approx(temoin["original"], abs=1e-8)
            for mesure, cible in zip(fenetre["permutations"], temoin["permutations"], strict=True):
                assert mesure == pytest.approx(cible, abs=1e-8)
