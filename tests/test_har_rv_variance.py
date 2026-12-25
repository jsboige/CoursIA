"""Variance prévue du projet QuantConnect HAR-RV-Kelly (#34558).

Séries synthétiques de variance connue : la variance annuelle corrigée doit la
retrouver, l'ancien calcul doit la sous-estimer d'un facteur voisin de 18.
"""

import importlib.util
from pathlib import Path

import numpy as np
import pytest

MODULE = (Path(__file__).resolve().parents[1] / "MyIA.AI.Notebooks" / "QuantConnect"
          / "projects" / "HAR-RV-Kelly" / "har_variance.py")
_spec = importlib.util.spec_from_file_location("har_rv_variance_module", MODULE)
hv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(hv)

SIGMA = 0.01  # écart-type journalier des rendements
HORIZON = 5
WINDOW = 500


def annual_ratio(rv, mode, true_daily_variance):
    fit = hv.fit_har(rv)
    daily = hv.daily_variance(rv, fit, HORIZON, mode)
    return hv.annualized_variance(daily, HORIZON, mode) / (true_daily_variance * 252)


@pytest.fixture(scope="module")
def iid_ratios():
    ratios = {mode: [] for mode in hv.VARIANCE_MODES}
    for seed in range(30):
        rv = np.random.default_rng(seed).normal(0, SIGMA, WINDOW) ** 2
        for mode in ratios:
            ratios[mode].append(annual_ratio(rv, mode, SIGMA ** 2))
    return {mode: float(np.mean(values)) for mode, values in ratios.items()}


def test_corrected_recovers_known_variance(iid_ratios):
    assert 0.9 < iid_ratios["corrected"] < 1.15


def test_legacy_underestimates_by_horizon_and_log_bias(iid_ratios):
    # 1/5 (annualisation) x environ 0,28 (moyenne géométrique d'un khi-deux).
    assert iid_ratios["legacy"] < 0.08


def test_naive_reference_modes():
    rv = np.random.default_rng(0).normal(0, SIGMA, WINDOW) ** 2
    assert hv.naive_daily_variance(rv, "corrected") == pytest.approx(np.mean(rv[-22:]))
    geometric = np.exp(np.mean(np.log(rv[-22:])))
    assert hv.naive_daily_variance(rv, "legacy") == pytest.approx(geometric)


def garch(n, seed, alpha=0.08, beta=0.9, unconditional=SIGMA ** 2):
    rng = np.random.default_rng(seed)
    s2 = unconditional
    returns = []
    for _ in range(n):
        r = rng.normal(0, np.sqrt(s2))
        returns.append(r)
        s2 = unconditional * (1 - alpha - beta) + alpha * r * r + beta * s2
    return np.array(returns)


def test_corrected_tracks_time_varying_variance():
    predicted, realized = [], []
    for seed in range(5):
        r = garch(1500, seed)
        for t in range(WINDOW, len(r) - HORIZON, 44):
            rv = r[t - WINDOW:t] ** 2
            predicted.append(hv.daily_variance(rv, hv.fit_har(rv), HORIZON, "corrected"))
            realized.append(np.mean(r[t:t + HORIZON] ** 2))
    ratio = np.sum(predicted) / np.sum(realized)
    assert 0.75 < ratio < 1.2


def legacy_reference(rv, coefs, horizon=HORIZON):
    """Copie du calcul d'origine de main.py (avant #34558), comme oracle."""
    log_rv = np.log(np.maximum(rv, 1e-12))
    b0, bd, bw, bm = coefs
    hist = list(log_rv)
    for _ in range(horizon - 1):
        tail = hist[-22:]
        hist.append(b0 + bd * tail[-1] + bw * float(np.mean(tail[-5:]))
                    + bm * float(np.mean(tail)))
    return np.exp(float(np.mean(hist[len(log_rv):])))


def test_legacy_matches_original_computation():
    rv = garch(WINDOW, 7) ** 2
    fit = hv.fit_har(rv)
    assert hv.daily_variance(rv, fit, HORIZON, "legacy") == pytest.approx(
        legacy_reference(rv, fit[0]), rel=1e-12)


def test_short_window_and_unknown_mode():
    assert hv.fit_har(np.ones(52) * 1e-4) is None
    with pytest.raises(ValueError):
        hv.daily_variance(np.ones(WINDOW) * 1e-4, ((0, 0, 0, 1), 1.0), HORIZON, "raw")


def test_target_weight_scales_with_forecast():
    calm = hv.target_weight(0.10 ** 2, 0.10, 6)
    stressed = hv.target_weight(0.40 ** 2, 0.10, 6)
    assert calm == pytest.approx(1 / 6)
    assert stressed == pytest.approx(calm / 4)
