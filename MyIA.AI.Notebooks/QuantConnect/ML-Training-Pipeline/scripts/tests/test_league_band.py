"""Tests for league_band.py — exact rebalancing band against the per-order floor (#30699).

Synthetic panels only, no network. Each test maps to a witness of the pre-registration:
beta = 0 gives back the path and the orders of `simulate`, beta = inf trades only the
exchanges, weights stay a full non-negative allocation, a band skips exactly the held lines
within it, the fallback replays a full rebalance, the random witness skips the requested
count, and the readings follow the pre-registered grid.
"""

from __future__ import annotations

import datetime as dt
import math

import numpy as np
import pytest

import league_band as lb
import league_commission_floor as cf
import league_relegation as lr

START = "2010-01-01"  # un vendredi


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _returns(n_sleeves: int, n_weeks: int, mean: float = 0.002, sd: float = 0.02,
             seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    weeks = _weeks(n_weeks)
    return {f"s{i:02d}": {w: mean + sd * float(rng.standard_normal()) for w in weeks}
            for i in range(n_sleeves)}


def _ctx(returns: dict[str, dict[str, float]]) -> lr.Context:
    start, end, pool = lr.common_window(returns)
    return lr.make_context(lr.build_panel(returns, pool, start, end))


def _setup(n_sleeves: int = 12, size: int = 6, seed: int = 0):
    ctx = _ctx(_returns(n_sleeves, 360, seed=seed))
    base = lr.simulate(ctx, "releg", size=size, k=lr.swaps_for(size), tenure_min=1, fee=0.0)
    return ctx, base


def test_zero_band_gives_back_simulate_path_and_orders():
    ctx, base = _setup(seed=1)
    run = lb.run_band(ctx, base, 0.0)
    np.testing.assert_allclose(run.net, base.net, rtol=0, atol=1e-14)
    for orders, (w, t) in zip(run.orders, base.rebalances):
        np.testing.assert_allclose(np.sort(orders), np.sort(cf.order_sizes(w, t, "complet")),
                                   atol=1e-14)
    assert run.fallbacks == 0
    tau = 0.001
    np.testing.assert_allclose(lb.net(run, ctx, math.inf, tau),
                               cf.Basket(ctx, base).net(math.inf, tau, "complet"), atol=1e-14)


def test_infinite_band_trades_only_the_exchanges():
    ctx, base = _setup(seed=2)
    run = lb.run_band(ctx, base, math.inf)
    for q, orders in enumerate(run.orders):
        target = base.rebalances[q][1]
        assert run.skipped[q] == run.held[q]
        if q == 0:
            assert orders.size == np.count_nonzero(target)
    swaps = sum(base.swaps_by_decision)
    assert sum(o.size for o in run.orders[1:]) == 2 * swaps


def test_execute_keeps_a_full_non_negative_allocation():
    rng = np.random.default_rng(3)
    for _ in range(200):
        n = 10
        w = rng.dirichlet(np.ones(n))
        w[rng.choice(n, size=3, replace=False)] = 0.0
        w /= w.sum()
        t = np.zeros(n)
        t[rng.choice(n, size=5, replace=False)] = 0.2
        for beta in (0.0, 0.1, 0.5, math.inf):
            step = lb.execute(w, t, beta)
            assert step.weights.sum() == pytest.approx(1.0, abs=1e-12)
            assert (step.weights >= -1e-12).all()
            assert (step.weights[t == 0] == 0.0).all()


def test_band_skips_exactly_the_held_lines_within_it():
    w = np.array([0.26, 0.24, 0.30, 0.20, 0.0])
    t = np.array([0.25, 0.25, 0.25, 0.0, 0.25])
    step = lb.execute(w, t, 0.10)  # bande : |w - 1/4| <= 0.025
    assert step.held == 3 and step.skipped == 2
    np.testing.assert_allclose(step.weights[:2], [0.26, 0.24])
    # reliquat 1 - (0.26 + 0.24 + 0.25 + 0.25) = 0 : rien à répartir
    np.testing.assert_allclose(step.weights[2:], [0.25, 0.0, 0.25])
    np.testing.assert_allclose(np.sort(step.orders), np.sort([0.05, 0.20, 0.25]))


def test_residual_goes_to_lines_already_trading():
    w = np.array([0.27, 0.27, 0.26, 0.20, 0.0])
    t = np.array([0.25, 0.25, 0.25, 0.0, 0.25])
    step = lb.execute(w, t, 0.10)
    # écarts relatifs 0.08, 0.08, 0.04 : les trois lignes tenues restent dans la bande
    assert step.skipped == 3
    # reliquat 1 - (0.27 + 0.27 + 0.26) - 0.25 = -0.05, porté par la seule entrée
    assert step.weights[4] == pytest.approx(0.20)
    assert step.max_receiver_gap == pytest.approx(0.20)
    assert step.orders.size == 2


def test_fallback_replays_a_full_rebalance():
    w = np.array([0.30, 0.30, 0.40])
    t = np.array([0.5, 0.5, 0.0])  # une sortie sans entrée, tenues dans une bande infinie
    step = lb.execute(w, t, math.inf)
    assert step.fallback
    np.testing.assert_allclose(step.weights, t)
    assert step.skipped == 0


def test_random_witness_skips_the_requested_count():
    ctx, base = _setup(seed=4)
    band = lb.run_band(ctx, base, 0.3)
    rng = np.random.default_rng(0)
    witness = lb.run_band(ctx, base, None, rng=rng, skip_counts=band.skipped)
    assert witness.skipped == band.skipped
    with pytest.raises(ValueError):
        lb.run_band(ctx, base, None, rng=rng)


def test_threshold_brackets():
    assert lb.threshold(lambda r: 0.0) is None
    assert lb.threshold(lambda r: 1.0) == math.inf
    r = lb.threshold(lambda r: 0.0 if math.isinf(r) else 100.0 / r)
    assert r == pytest.approx(1000.0, rel=1e-9)


def test_readings_and_retained_beta_follow_the_preregistration():
    assert lb.reading(500, {0.0: 0.05, 0.5: 0.01}).startswith("PLANCHER NEGLIGEABLE")
    assert lb.reading(500, {0.0: 0.3, 0.2: 0.09, 0.5: 0.05}) == \
        "BANDE SUFFIT (β = 0.2) A R_c = 500"
    assert lb.reading(500, {0.0: 0.3, math.inf: 0.2}).startswith("LIGNES TROP PETITES")
    assert lb.retained_beta({0.0: 0.3, 0.2: 0.105, 0.5: 0.1, math.inf: 0.12}) == 0.2


def test_invalid_inputs_are_refused():
    with pytest.raises(ValueError):
        lb.execute(np.array([0.5, 0.5]), np.zeros(2), 0.1)
    with pytest.raises(ValueError):
        lb.execute(np.array([0.5, 0.5]), np.array([0.5, 0.5]), -0.1)


def test_measure_end_to_end():
    returns = _returns(14, 420, seed=5)
    res = lb.measure(returns, betas=(0.0, 0.2, math.inf), ratios=(500, 5000, math.inf),
                     sizes=(3, 10), draws=5, extra_betas=(0.2,))
    e = res["rules"]["releg_10"]
    assert e["bands"][0.0]["drift_cost"] == 0.0
    assert e["bands"][0.0]["loss"][math.inf] == pytest.approx(0.0, abs=1e-12)
    assert e["bands"][math.inf]["orders_per_year"] < e["bands"][0.0]["orders_per_year"]
    # M lignes de somme 1 : la plus lourde pèse au moins 1/M, et jamais plus que tout.
    for b in (0.0, 0.2, math.inf):
        assert 1 / 10 - 1e-12 <= e["bands"][b]["max_weight"] <= 1 + 1e-12
    assert set(res["readings"]) == {500, 5000}
    assert res["witness"]["draws"] == 5
    assert set(res["floor_thresholds"]) == {0.0, 0.2, math.inf}
    # À β = 0, plancher seul et perte totale coïncident (pas de dérive).
    assert res["floor_thresholds"][0.0] == res["thresholds"][0.0]
    if res["retained"]["beta"] != 0.2:
        assert set(res["witness_extra"]) == {0.2}
        assert res["witness_extra"][0.2]["draws"] == 5
    text = lb.report(res)
    assert "R_c^10(bande)" in text and "Témoin négatif" in text
    assert "plancher seul (hors pré-inscription)" in text
