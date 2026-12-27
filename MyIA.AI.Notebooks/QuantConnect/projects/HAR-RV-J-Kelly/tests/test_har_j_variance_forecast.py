# -*- coding: utf-8 -*-
"""Tests CPU de la prevision de variance de HAR-RV-J-Kelly (#34669).

Les methodes testees sont celles de ``main.py`` : l'algorithme n'est pas recopie.
Le module ``AlgorithmImports`` (runtime Lean) est remplace par un bouchon le temps
de l'import seulement (``unittest.mock.patch.dict``).

Pre-requis : numpy, pytest. Aucun acces reseau, aucune dependance QuantConnect.

Execution ::

    python -m pytest tests/test_har_j_variance_forecast.py -v

(depuis ``MyIA.AI.Notebooks/QuantConnect/projects/HAR-RV-J-Kelly``)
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
TICKER = "BTCUSDT"
DAILY_VOL = 0.04  # 4 % par jour, soit 76 % par an sur 365 jours


def _load_main():
    stub = types.ModuleType("AlgorithmImports")
    stub.QCAlgorithm = type("QCAlgorithm", (), {})
    stub.Slice = object
    with patch.dict(sys.modules, {"AlgorithmImports": stub}):
        spec = importlib.util.spec_from_file_location("har_rv_j_kelly_main", MAIN)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return module


MODULE = _load_main()


def make_algo(variance: str, returns: np.ndarray | None = None, use_jumps: bool = True):
    """Instance reduite a l'etat dont la prevision et le dimensionnement ont besoin."""
    algo = MODULE.HarrvjKellyAlgorithm()
    algo.variance = variance
    algo.days_per_year = 365 if variance == "corrected" else 252
    algo.use_jumps = use_jumps
    algo.train_window = 500
    algo.refit_freq = 22
    algo.forecast_horizon = 5
    algo.kelly_fraction = 0.25
    algo.vol_target = 0.40
    algo.day_count = 0
    algo.coefs = {TICKER: None}
    algo.last_fit_day = {TICKER: -100}
    rv, jumps = np.array([]), np.array([])
    if returns is not None:
        rv = returns ** 2
        bpv = rv.copy()
        bpv[1:] = (np.pi / 2) * np.abs(returns[1:]) * np.abs(returns[:-1])
        jumps = np.maximum(rv - bpv, 0)
    algo.daily_rv = {TICKER: deque(rv, maxlen=550)}
    algo.daily_jumps = {TICKER: deque(jumps, maxlen=550)}
    return algo


def gaussian_returns(seed: int, n: int = 500, vol: float = DAILY_VOL) -> np.ndarray:
    return np.random.default_rng(seed).normal(0.0, vol, n)


def median_forecast(variance: str, use_jumps: bool) -> float:
    """Prevision mediane sur vingt series, en fraction de la variance vraie."""
    ratios = []
    for seed in range(20):
        algo = make_algo(variance, gaussian_returns(seed), use_jumps)
        ratios.append(algo._daily_var(algo._forecast(TICKER)) / DAILY_VOL ** 2)
    return float(np.median(ratios))


@pytest.mark.parametrize("use_jumps", [False, True])
def test_corrected_forecast_finds_the_true_variance(use_jumps):
    assert 0.7 < median_forecast("corrected", use_jumps) < 1.4


@pytest.mark.parametrize("use_jumps", [False, True])
def test_legacy_forecast_is_far_below_the_true_variance(use_jumps):
    """Temoin negatif : sans les corrections, la meme serie est vue presque sans risque."""
    assert median_forecast("legacy", use_jumps) < 0.15


def test_annual_vol_of_a_daily_variance():
    var = DAILY_VOL ** 2
    assert make_algo("corrected")._annual_vol(var) == pytest.approx(DAILY_VOL * np.sqrt(365))
    # L'ancien calcul divisait une variance journaliere par l'horizon.
    assert make_algo("legacy")._annual_vol(var) == pytest.approx(DAILY_VOL * np.sqrt(252 / 5))


@pytest.mark.parametrize("variance", ["corrected", "legacy"])
def test_daily_var_is_the_square_of_the_volatility_used_for_sizing(variance):
    algo = make_algo(variance)
    var = DAILY_VOL ** 2
    assert algo._daily_var(var) * algo.days_per_year == pytest.approx(algo._annual_vol(var) ** 2)


def test_smearing_factor_is_the_mean_of_exponentiated_residuals():
    returns = gaussian_returns(3)
    algo = make_algo("corrected", returns, use_jumps=False)
    coefs, smear = algo._fit(returns ** 2, None)
    log_rv = np.log(returns ** 2)
    rows = [[1.0, log_rv[i], log_rv[i - 4:i + 1].mean(), log_rv[i - 21:i + 1].mean()]
            for i in range(22, len(log_rv) - 1)]
    residuals = log_rv[23:] - np.array(rows) @ np.array(coefs)
    assert smear == pytest.approx(np.exp(residuals).mean())
    assert smear > 1.0


def test_corrected_forecast_is_bounded_by_the_worst_day_of_the_window():
    """Un coefficient de saut extreme ne pousse plus la prevision hors d'echelle."""
    returns = gaussian_returns(5)
    algo = make_algo("corrected", returns)
    algo.coefs[TICKER] = ((0.0, 0.0, 0.0, 0.0, 1e6, 0.0, 0.0), 1.0)
    algo.last_fit_day[TICKER] = 0
    algo.daily_jumps[TICKER][-1] = 0.01
    assert algo._forecast(TICKER) == pytest.approx((returns ** 2).max())


def test_legacy_forecast_keeps_the_published_formula():
    """`legacy` rejoue les mesures publiees : moyenne geometrique de quatre pas."""
    returns = gaussian_returns(7)
    algo = make_algo("legacy", returns, use_jumps=False)
    algo.coefs[TICKER] = ((-1.0, 0.2, 0.3, 0.4), 3.0)
    algo.last_fit_day[TICKER] = 0
    path = list(np.log(returns ** 2))
    n = len(path)
    for _ in range(4):
        path.append(-1.0 + 0.2 * path[-1] + 0.3 * np.mean(path[-5:]) + 0.4 * np.mean(path[-22:]))
    assert algo._forecast(TICKER) == pytest.approx(np.exp(np.mean(path[n:])))


def test_vol_target_is_inactive_in_legacy_and_active_when_corrected():
    """A 76 % de volatilite annuelle, la cible de 40 % doit reduire le poids."""
    var = DAILY_VOL ** 2
    rets = [0.004] * 20
    legacy, corrected = make_algo("legacy"), make_algo("corrected")
    assert legacy._annual_vol(var) < legacy.vol_target < corrected._annual_vol(var)
    assert legacy._size_vol_targeted(rets, legacy._annual_vol(var)) == pytest.approx(0.20)
    vol = corrected._annual_vol(var)
    expected = 0.25 * (0.004 * 365) / vol ** 2 * (0.40 / vol)
    assert corrected._size_vol_targeted(rets, vol) == pytest.approx(min(expected, 0.20))


def test_settled_forecast_is_compared_with_the_next_five_days():
    algo = make_algo("corrected", gaussian_returns(11))
    algo._seen = {TICKER: 500}
    algo._pending = [(TICKER, 500, 0.002)]
    algo._calib = []
    following = [1e-4, 2e-4, 3e-4, 4e-4, 5e-4, 9.0]
    for value in following[:4]:
        algo.daily_rv[TICKER].append(value)
        algo._seen[TICKER] += 1
    algo._settle_forecasts()
    assert algo._calib == [] and len(algo._pending) == 1
    for value in following[4:]:
        algo.daily_rv[TICKER].append(value)
        algo._seen[TICKER] += 1
    algo._settle_forecasts()
    assert algo._pending == []
    predicted, observed = algo._calib[0]
    assert predicted == 0.002
    assert observed == pytest.approx(3e-4)  # la sixieme journee (9.0) n'entre pas
