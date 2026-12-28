# -*- coding: utf-8 -*-
"""Tests CPU de l'alignement de la vraisemblance GARCH de Vol-GARCH-Target (#34782).

Chaque rendement doit etre note avec la variance connue avant lui, comme
``_cond_var_series`` le fait (``var[i]`` depend de ``rets[i - 1]``). La
version anterieure mettait la variance a jour avec ``rets[i]`` avant de le
noter, ce qui faisait choisir le coin (alpha=0,20 ; beta=0,75) de la grille
468 fois sur 468 en pre-mesure (#34690).

Les methodes testees sont celles de ``main.py`` : l'algorithme n'est pas
recopie. Le module ``AlgorithmImports`` (runtime Lean) est remplace par un
bouchon le temps de l'import seulement (``unittest.mock.patch.dict``).

Pre-requis : numpy, pytest. Aucun acces reseau, aucune dependance QuantConnect.

Execution ::

    python -m pytest tests/test_garch_likelihood_alignment.py -v

(depuis ``MyIA.AI.Notebooks/QuantConnect/projects/Vol-GARCH-Target``)
"""
from __future__ import annotations

import importlib.util
import sys
import types
from pathlib import Path
from unittest.mock import patch

import numpy as np
import pytest

MAIN = Path(__file__).resolve().parents[1] / "main.py"


def _load_main():
    stub = types.ModuleType("AlgorithmImports")
    stub.QCAlgorithm = type("QCAlgorithm", (), {})
    stub.Slice = object
    with patch.dict(sys.modules, {"AlgorithmImports": stub}):
        spec = importlib.util.spec_from_file_location("vol_garch_target_main", MAIN)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return module


MODULE = _load_main()


def _ll_alignee(rets, omega, alpha, beta):
    """Reference independante : noter avec la variance d'avant, puis mettre a jour."""
    n = len(rets)
    v = float(np.var(rets[:min(50, n)]))
    ll = 0.0
    for i in range(n):
        if v <= 1e-15:
            return -1e30
        ll += -0.5 * (np.log(2 * np.pi) + np.log(v) + rets[i] ** 2 / v)
        v = omega + alpha * rets[i] ** 2 + beta * v
    return ll


def _ll_update_first(rets, omega, alpha, beta):
    """Controle negatif : l'ordre defectueux (variance mise a jour avant le note)."""
    n = len(rets)
    v = float(np.var(rets[:min(50, n)]))
    ll = 0.0
    for i in range(n):
        v = omega + alpha * rets[i] ** 2 + beta * v
        if v <= 1e-15:
            return -1e30
        ll += -0.5 * (np.log(2 * np.pi) + np.log(v) + rets[i] ** 2 / v)
    return ll


@pytest.fixture(scope="module")
def algo():
    return MODULE.GarchVolTargetAlgorithm()


def test_loglik_note_avec_la_variance_davant(algo):
    rets = np.array([0.01, -0.02, 0.005, 0.03, -0.01, 0.002, -0.015, 0.008])
    omega, alpha, beta = 1e-5, 0.10, 0.85
    obtenu = algo._garch_loglik(rets, omega, alpha, beta)
    assert abs(obtenu - _ll_alignee(rets, omega, alpha, beta)) < 1e-12
    # Controle negatif : l'ordre defectueux donne une valeur differente.
    assert abs(obtenu - _ll_update_first(rets, omega, alpha, beta)) > 1e-6


def test_loglik_coherent_avec_cond_var_series(algo):
    rets = np.array([0.01, -0.02, 0.005, 0.03, -0.01, 0.002, -0.015, 0.008])
    omega, alpha, beta = 1e-5, 0.10, 0.85
    var = algo._cond_var_series(rets, omega, alpha, beta)
    assert var is not None
    attendu = sum(
        -0.5 * (np.log(2 * np.pi) + np.log(var[i]) + rets[i] ** 2 / var[i])
        for i in range(len(rets))
    )
    assert abs(algo._garch_loglik(rets, omega, alpha, beta) - attendu) < 1e-12


def test_fit_choisit_l_argmax_de_la_vraisemblance_alignee(algo):
    rng = np.random.default_rng(42)
    rets = rng.normal(0.0, 0.012, size=300)
    obtenu = algo._fit_garch_vt(rets)
    assert obtenu is not None
    omega, alpha, beta = obtenu
    sigma2 = float(np.var(rets))
    meilleurs = []
    for a in np.arange(0.05, 0.25, 0.05):
        for b in np.arange(0.75, 0.95, 0.05):
            if a + b >= 0.999:
                continue
            om = sigma2 * (1.0 - a - b)
            if om <= 0:
                continue
            meilleurs.append((_ll_alignee(rets, om, a, b), om, a, b))
    _, om_attendu, a_attendu, b_attendu = max(meilleurs)
    assert alpha == pytest.approx(a_attendu)
    assert beta == pytest.approx(b_attendu)
    assert omega == pytest.approx(om_attendu)
