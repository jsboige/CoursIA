"""Tests des dénominateurs et des bornes de données invalides."""

import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import sys

import pytest

CHEMIN = Path(__file__).resolve().parents[1] / "scripts" / "ict_wheeler_sampling.py"
SPEC = importlib.util.spec_from_file_location("ict_wheeler_sampling", CHEMIN)
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


def test_effectifs_synthetiques_sans_invalides() -> None:
    resultat = MODULE.calculer_bornes(0, 430, 364, 61, 239, 2906, 0)
    assert resultat.completes == 4000
    assert resultat.eligible == 3145
    assert not resultat.conditionnelle_peut_etre_indefinie
    assert resultat.proportion_totale_valide == pytest.approx(239 / 4000)
    assert resultat.proportion_conditionnelle_valide == pytest.approx(239 / 3145)
    assert resultat.bornes_totales == pytest.approx((239 / 4000,) * 2)
    assert resultat.bornes_conditionnelles == pytest.approx((239 / 3145,) * 2)


def test_bornes_atteintes_par_enumeration() -> None:
    resultat = MODULE.calculer_bornes(1, 0, 0, 0, 1, 2, 3)
    valeurs_totales = []
    valeurs_conditionnelles = []
    # Chaque invalide devient soit non éligible, inter-branche ou compatible.
    for affectations in itertools.product(("hors", "inter", "compatible"), repeat=3):
        inter = 1 + affectations.count("inter")
        eligible = 3 + affectations.count("inter") + affectations.count("compatible")
        valeurs_totales.append(inter / 7)
        valeurs_conditionnelles.append(inter / eligible)
    assert resultat.bornes_totales == pytest.approx(
        (min(valeurs_totales), max(valeurs_totales)))
    assert resultat.bornes_conditionnelles == pytest.approx(
        (min(valeurs_conditionnelles), max(valeurs_conditionnelles)))


def test_aucun_eligible_et_invalides() -> None:
    sans = MODULE.calculer_bornes(1, 0, 0, 0, 0, 0, 0)
    assert sans.proportion_conditionnelle_valide is None
    assert sans.bornes_conditionnelles is None
    assert sans.conditionnelle_peut_etre_indefinie
    avec = MODULE.calculer_bornes(1, 0, 0, 0, 0, 0, 2)
    assert avec.proportion_conditionnelle_valide is None
    assert avec.bornes_conditionnelles == (0.0, 1.0)
    assert avec.conditionnelle_peut_etre_indefinie


@pytest.mark.parametrize("valeur", [-1, 0.5, True])
def test_effectifs_invalides(valeur: object) -> None:
    with pytest.raises(ValueError):
        MODULE.calculer_bornes(valeur, 0, 0, 0, 0, 1, 0)


def test_aucun_complet() -> None:
    with pytest.raises(ValueError):
        MODULE.calculer_bornes(0, 0, 0, 0, 0, 0, 2)


def test_interface_commande() -> None:
    result = subprocess.run(
        [sys.executable, str(CHEMIN), "--prefixe", "0", "--branche-a", "1",
         "--branche-b", "0", "--deux-branches", "0", "--inter-branches", "1",
         "--compatible", "2", "--invalides", "1"],
        check=True, capture_output=True, text=True, encoding="utf-8",
    )
    mesures = json.loads(result.stdout)
    assert mesures["completes"] == 4
    assert mesures["bornes_totales"] == pytest.approx([0.2, 0.4])
    assert mesures["bornes_conditionnelles"] == pytest.approx([0.25, 0.5])
