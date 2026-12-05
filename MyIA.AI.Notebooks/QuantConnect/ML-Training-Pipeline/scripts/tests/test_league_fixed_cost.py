"""Tests for league_fixed_cost.py — fixed cost of one node per sleeve (#30494).

Synthetic panels only, no network. Each test maps to a witness of the pre-registration:
zero series pay exactly the fixed cost, R = inf gives back `league_relegation.simulate`,
the full-pool draw is `tout`, composite and one-node-per-sleeve agree at M = 1,
independent sleeves diversify as sqrt(M), the Sharpe loss is exactly M / (R sigma),
and draws are reproducible at equal seed.
"""

from __future__ import annotations

import datetime as dt
import math

import numpy as np
import pytest

import league_fixed_cost as fc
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


def test_zero_series_pay_exactly_the_fixed_cost():
    returns = _returns(6, 320, mean=0.0, sd=0.0)
    ctx = _ctx(returns)
    mask = np.zeros((1, 6), dtype=bool)
    mask[0, :4] = True
    rets = fc.hold_returns(ctx, mask, fee=0.0)
    assert np.all(rets == 0.0)
    for ratio in (10, 200):
        per = rets - fc.weekly_drag(4, ratio, "un-noeud-par-poche")
        comp = rets - fc.weekly_drag(4, ratio, "composite")
        assert np.allclose(per, -4 / (52 * ratio), rtol=0, atol=1e-15)
        assert np.allclose(comp, -1 / (52 * ratio), rtol=0, atol=1e-15)


def test_infinite_ratio_gives_back_simulate():
    returns = _returns(8, 360, seed=3)
    ctx = _ctx(returns)
    tout = lr.simulate(ctx, "tout")
    held_all = fc.hold_returns(ctx, np.ones((1, 8), dtype=bool))[0]
    assert np.allclose(held_all, tout.net, rtol=0, atol=1e-14)
    first = ctx.scores[ctx.decisions[0]]
    top3 = sorted(ctx.panel.ids, key=lambda m: (-first[m], m))[:3]
    mask = np.array([[m in top3 for m in ctx.panel.ids]])
    fixe = lr.simulate(ctx, "fixe", size=3)
    assert np.allclose(fc.hold_returns(ctx, mask)[0], fixe.net, rtol=0, atol=1e-14)
    rel = fc.relegation(ctx, (3,))
    releg = lr.simulate(ctx, "releg", size=3, k=lr.swaps_for(3), tenure_min=1)
    for mode in fc.MODES:
        assert rel[3]["net"][(mode, math.inf)] == lr.sharpe(releg.net)
    assert fc.weekly_drag(5, math.inf, "un-noeud-par-poche") == 0.0


def test_full_pool_draw_is_tout_and_m1_modes_agree():
    rng = np.random.default_rng(0)
    full = fc.random_masks(7, 7, 50, rng)
    assert full.shape == (1, 7) and full.all()
    part = fc.random_masks(7, 3, 50, rng)
    assert part.shape == (50, 7) and (part.sum(axis=1) == 3).all()
    for ratio in (10, 500, math.inf):
        assert fc.weekly_drag(1, ratio, "composite") == fc.weekly_drag(1, ratio, "un-noeud-par-poche")


def test_independent_sleeves_diversify_as_sqrt_m():
    returns = _returns(40, 3000, mean=0.002, sd=0.02, seed=11)
    ctx = _ctx(returns)
    div = fc.diversification(ctx, [1, 4, 9], draws=200, seed=0, fee=0.0, ratios=(math.inf,))
    s1 = div[1]["sharpe_median"]
    for m in (4, 9):
        assert div[m]["sharpe_median"] / s1 == pytest.approx(math.sqrt(m), rel=0.10)


def test_sharpe_loss_is_exactly_nodes_over_r_sigma():
    returns = _returns(12, 400, seed=5)
    ctx = _ctx(returns)
    rel = fc.relegation(ctx, (3, 6), ratios=(20, 100, math.inf))
    for m, v in rel.items():
        for mode in fc.MODES:
            for ratio in (20, 100):
                loss = v["sharpe"] - v["net"][(mode, ratio)]
                assert loss == pytest.approx(fc.sharpe_loss(m, ratio, mode, v["vol"]),
                                             rel=0, abs=1e-9)
    div = fc.diversification(ctx, [2, 5], draws=30, seed=1, ratios=(50,))
    for m in (2, 5):
        assert div[m]["net_median"][("un-noeud-par-poche", 50)] < div[m]["sharpe_median"]


def test_draws_are_reproducible_at_equal_seed():
    returns = _returns(10, 360, seed=7)
    ctx = _ctx(returns)
    a = fc.diversification(ctx, [2, 4], draws=40, seed=0, ratios=(100,))
    b = fc.diversification(ctx, [2, 4], draws=40, seed=0, ratios=(100,))
    c = fc.diversification(ctx, [2, 4], draws=40, seed=1, ratios=(100,))
    assert a == b
    assert a != c


def test_plateau_threshold_and_reading():
    curve = {1: 0.5, 2: 0.8, 3: 1.0, 5: 1.08, 10: 1.12, 20: 1.15}
    # gain du pool entier 0,65, seuil 90 % = 0,585 : M = 5 (gain 0,58) reste dessous, M = 10 (0,62) passe
    assert fc.plateau_size(curve) == 10
    assert fc.plateau_size({1: 0.5, 2: 0.4, 3: 0.45}) == 1
    assert fc.ratio_threshold(10, 0.25) == pytest.approx(400.0)
    assert fc.reading(500, 400.0).startswith("UN NOEUD PAR POCHE TENABLE")
    assert fc.reading(200, 400.0).startswith("COMPOSITE REQUIS")
    assert fc.reading(math.inf, 400.0).endswith("R = inf")
    with pytest.raises(ValueError):
        fc.weekly_drag(3, 0, "composite")
    with pytest.raises(ValueError):
        fc.weekly_drag(3, 10, "autre")


def test_measure_end_to_end_with_exclusion():
    returns = _returns(14, 400, seed=9)
    res = fc.measure(returns, draws=30, seed=0, sizes=(1, 2, 3, 6, 12),
                     releg_sizes=(3, 6, 10), ratios=(50, 500, math.inf))
    assert res["sizes"] == [1, 2, 3, 6, 12, 14]
    assert set(res["relegation"]) == {3, 6, 10}
    assert res["r10"] == pytest.approx(fc.ratio_threshold(10, res["relegation"][10]["vol"]))
    assert set(res["readings"]) == {50, 500, math.inf}
    excl = fc.measure(returns, draws=30, seed=0, exclude=frozenset({"s00", "s01"}),
                      sizes=(1, 2, 3, 6, 12), releg_sizes=(3, 6, 10), ratios=(50,))
    assert len(excl["pool"]) == 12 and "s00" not in excl["pool"]
    assert excl["sizes"] == [1, 2, 3, 6, 12]
    assert excl["window"] == res["window"]
    text = fc.report(res)
    assert "M_90" in text and "R_10" in text
    js = fc._jsonable(res)
    assert js["best"]["inf"]["composite"]["hasard"][0] in res["sizes"]
