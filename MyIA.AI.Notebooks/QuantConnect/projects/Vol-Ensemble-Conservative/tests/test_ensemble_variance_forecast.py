# -*- coding: utf-8 -*-
"""Tests CPU de la prevision de variance de Vol-Ensemble-Conservative (#34669).

Les methodes testees sont celles de ``main.py`` : l'algorithme n'est pas recopie.
Le module ``AlgorithmImports`` (runtime Lean) est remplace par un bouchon le temps
de l'import seulement (``unittest.mock.patch.dict``).

Pre-requis : numpy, pytest. Aucun acces reseau, aucune dependance QuantConnect.

Execution ::

    python -m pytest tests/test_ensemble_variance_forecast.py -v

(depuis ``MyIA.AI.Notebooks/QuantConnect/projects/Vol-Ensemble-Conservative``)
"""
from __future__ import annotations

import importlib.util
import sys
import types
from collections import deque
from pathlib import Path
from unittest.mock import patch

import numpy as np
import pytest

MAIN = Path(__file__).resolve().parents[1] / "main.py"
TICKER = "SPY"
DAILY_VOL = 0.01


def _load_main():
    stub = types.ModuleType("AlgorithmImports")
    stub.QCAlgorithm = type("QCAlgorithm", (), {})
    stub.Slice = object
    with patch.dict(sys.modules, {"AlgorithmImports": stub}):
        spec = importlib.util.spec_from_file_location("vol_ensemble_main", MAIN)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return module


MODULE = _load_main()


def make_algo(variance: str, returns: dict[str, np.ndarray]):
    """Instance reduite a l'etat dont la prevision et le dimensionnement ont besoin."""
    algo = MODULE.VolEnsembleConservativeAlgorithm()
    algo.variance = variance
    algo.train_window = 500
    algo.refit_freq = 22
    algo.day_count = 0
    algo.garch_params = {t: (1e-5, 0.10, 0.85) for t in returns}
    algo.cond_var = {t: None for t in returns}
    algo.har_coefs = {t: None for t in returns}
    algo.har_smear = {t: 1.0 for t in returns}
    algo.last_har_fit_day = {t: -100 for t in returns}
    algo.last_fit_day = {t: -100 for t in returns}
    algo.returns = {t: deque(r, maxlen=550) for t, r in returns.items()}
    algo.daily_rv = {t: deque(np.asarray(r) ** 2, maxlen=550) for t, r in returns.items()}
    algo._n_weights = 0
    algo._n_capped = 0
    return algo


def gaussian_returns(seed: int, n: int = 500, vol: float = DAILY_VOL) -> np.ndarray:
    return np.random.default_rng(seed).normal(0.0, vol, n)


def median_har(variance: str) -> float:
    ratios = []
    for seed in range(20):
        algo = make_algo(variance, {TICKER: gaussian_returns(seed)})
        ratios.append(algo._har_forecast(TICKER) / DAILY_VOL ** 2)
    return float(np.median(ratios))


def test_corrected_har_finds_the_true_variance():
    assert 0.7 < median_har("corrected") < 1.4


def test_legacy_har_is_far_below_the_true_variance():
    """Temoin negatif : le maximum avec GARCH ne retient alors jamais HAR."""
    assert median_har("legacy") < 0.45


def advance(algo, new_returns, step: int = 5) -> list:
    """Avance de `step` jours par semaine, comme le reequilibrage du lundi."""
    fits = []
    for start in range(0, len(new_returns), step):
        for r in new_returns[start:start + step]:
            algo.returns[TICKER].append(r)
            algo.daily_rv[TICKER].append(r ** 2)
            algo.day_count += 1
        algo._garch_forecast(TICKER)
        algo._har_forecast(TICKER)
        fits.append(algo.har_coefs[TICKER])
    return fits


@pytest.mark.parametrize("variance, distinct", [("legacy", 1), ("corrected", 4)])
def test_har_regression_is_refitted_only_when_corrected(variance, distinct):
    """Vingt semaines : une seule regression en `legacy`, une toutes les cinq sinon."""
    series = gaussian_returns(1, 600)
    algo = make_algo(variance, {TICKER: series[:500]})
    fits = advance(algo, series[500:])
    assert len(set(fits)) == distinct


def direct_garch(rets: np.ndarray, params: tuple) -> float:
    omega, alpha, beta = params
    var = float(np.var(rets[:50]))
    for r in rets[:-1]:
        var = omega + alpha * r ** 2 + beta * var
    return omega + alpha * rets[-1] ** 2 + beta * var


def garch_gap(variance: str) -> float:
    """Ecart relatif maximal entre la prevision et un calcul jour par jour."""
    series = gaussian_returns(2, 560)
    series[505] = 0.08  # un choc entre deux estimations
    algo = make_algo(variance, {TICKER: series[:500]})
    gaps = []
    for start in range(500, 560, 5):
        algo.returns[TICKER].extend(series[start:start + 5])
        algo.day_count += 5
        got = algo._garch_forecast(TICKER)
        window = np.array(algo.returns[TICKER])[-500:]
        want = direct_garch(window, algo.garch_params[TICKER])
        gaps.append(abs(got / want - 1))
    return max(gaps)


def test_corrected_garch_walks_the_window_day_by_day():
    assert garch_gap("corrected") < 1e-12


def test_legacy_garch_drifts_between_two_estimations():
    """Temoin negatif : un pas par semaine s'ecarte du calcul jour par jour."""
    assert garch_gap("legacy") > 0.05


def portfolio_vol(algo, weights: dict, vols: dict) -> float:
    names = list(weights)
    corr = np.atleast_2d(np.corrcoef([list(algo.returns[t]) for t in names]))
    risk = np.array([weights[t] * vols[t] for t in names])
    return float(np.sqrt(risk @ corr @ risk))


def correlated(seed: int, rho: float) -> dict[str, np.ndarray]:
    rng = np.random.default_rng(seed)
    a = rng.normal(0, 1, 500)
    b = rho * a + np.sqrt(1 - rho ** 2) * rng.normal(0, 1, 500)
    return {"SPY": 0.01 * a, "TLT": 0.01 * b}


def test_portfolio_weights_reach_the_portfolio_target():
    vols = {"SPY": 0.20, "TLT": 0.10}
    algo = make_algo("corrected", correlated(4, 0.3))
    weights = algo._portfolio_weights(vols, 0.08)
    assert portfolio_vol(algo, weights, vols) == pytest.approx(0.08)
    assert weights["TLT"] == pytest.approx(2 * weights["SPY"])


def test_portfolio_weights_take_less_exposure_when_assets_move_together():
    vols = {"SPY": 0.20, "TLT": 0.20}
    apart = make_algo("corrected", correlated(4, -0.5))._portfolio_weights(vols, 0.08)
    together = make_algo("corrected", correlated(4, 0.9))._portfolio_weights(vols, 0.08)
    assert sum(together.values()) < sum(apart.values()) <= 1.0


def garch_ll_aligned(rets: np.ndarray, params: tuple) -> float:
    """Reference independante : noter chaque rendement avec la variance d'avant."""
    omega, alpha, beta = params
    v = float(np.var(rets[:min(50, len(rets))]))
    ll = 0.0
    for r in rets:
        if v <= 1e-15:
            return -1e30
        ll += -0.5 * (np.log(2 * np.pi) + np.log(v) + r ** 2 / v)
        v = omega + alpha * r ** 2 + beta * v
    return ll


def garch_ll_update_first(rets: np.ndarray, params: tuple) -> float:
    """Ancien ordre (#34782) : la variance contient deja le rendement note."""
    omega, alpha, beta = params
    v = float(np.var(rets[:min(50, len(rets))]))
    ll = 0.0
    for r in rets:
        v = omega + alpha * r ** 2 + beta * v
        if v <= 1e-15:
            return -1e30
        ll += -0.5 * (np.log(2 * np.pi) + np.log(v) + r ** 2 / v)
    return ll


def test_garch_ll_scores_with_the_variance_before_the_return():
    algo = make_algo("corrected", {TICKER: gaussian_returns(7)})
    rets = np.array(algo.returns[TICKER])
    params = (1e-5, 0.10, 0.85)
    assert algo._garch_ll(rets, *params) == pytest.approx(garch_ll_aligned(rets, params))
    # Temoignage negatif : sur une serie avec un choc, l'ancien ordre donne
    # une vraisemblance differente, donc le test echoue sur le code d'avant.
    rets[250] = 0.08
    assert garch_ll_aligned(rets, params) != pytest.approx(garch_ll_update_first(rets, params))


def test_portfolio_weights_never_borrow():
    vols = {"SPY": 0.05, "TLT": 0.05}
    weights = make_algo("corrected", correlated(4, 0.0))._portfolio_weights(vols, 0.08)
    assert sum(weights.values()) == pytest.approx(1.0)
    assert make_algo("corrected", correlated(4, 0.0))._portfolio_weights({}, 0.08) == {}
