"""Tests for league_commission_floor.py — per-order commission floor (#30641).

Synthetic panels only, no network. Each test maps to a witness of the pre-registration:
`simulate` records one (drifted, target) pair per decision, R_c = inf in `complet` gives
back `simulate(fee=tau)`, a hand-built pair gives the hand-computed commission in both
modes, the pure floor regime costs orders / R_c, the commission decreases with R_c and
`echanges` stays below `complet`, and the bisection lands on the tolerance.
"""

from __future__ import annotations

import datetime as dt
import json
import math

import numpy as np
import pytest

import league_commission_floor as cf
import league_correlation as lc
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


def _basket(n_sleeves: int = 12, size: int = 6, seed: int = 0) -> cf.Basket:
    ctx = _ctx(_returns(n_sleeves, 360, seed=seed))
    run = lr.simulate(ctx, "releg", size=size, k=lr.swaps_for(size), tenure_min=1, fee=0.0)
    return cf.Basket(ctx, run)


def test_simulate_records_one_rebalance_per_decision():
    ctx = _ctx(_returns(12, 360, seed=1))
    run = lr.simulate(ctx, "releg", size=6, k=2, fee=0.0)
    assert len(run.rebalances) == len(ctx.decisions)
    first_drift, _ = run.rebalances[0]
    assert np.all(first_drift == 0.0)
    for q, (drifted, target) in enumerate(run.rebalances):
        assert target.sum() == pytest.approx(1.0, abs=1e-12)
        assert np.count_nonzero(target) == 6
        if q:
            assert drifted.sum() == pytest.approx(1.0, abs=1e-9)
    # Le chemin des poids ne dépend pas du taux de frais.
    other = lr.simulate(ctx, "releg", size=6, k=2, fee=0.0025)
    for (w0, t0), (w1, t1) in zip(run.rebalances, other.rebalances):
        assert np.array_equal(w0, w1) and np.array_equal(t0, t1)
    # Les poids enregistrés redonnent exactement le coût de simulate.
    delta = sum(float(np.abs(t - w).sum()) for w, t in other.rebalances)
    assert other.cost == pytest.approx(0.0025 * delta, abs=1e-15)


@pytest.mark.parametrize("rule", ["releg", "tout"])
def test_infinite_ratio_complet_gives_back_simulate(rule):
    ctx = _ctx(_returns(12, 360, seed=2))
    kw = {"size": 6, "k": 2} if rule == "releg" else {}
    run = lr.simulate(ctx, rule, fee=0.0, **kw)
    basket = cf.Basket(ctx, run)
    for tau in cf.TAUS:
        ref = lr.simulate(ctx, rule, fee=tau, **kw).net
        assert np.max(np.abs(basket.net(math.inf, tau, "complet") - ref)) < 1e-12


def test_hand_built_pair_in_both_modes():
    drifted = np.array([0.30, 0.25, 0.20, 0.25, 0.0])
    target = np.array([0.25, 0.25, 0.25, 0.0, 0.25])
    complet = cf.order_sizes(drifted, target, "complet")
    echanges = cf.order_sizes(drifted, target, "echanges")
    assert sorted(np.round(complet, 12)) == [0.05, 0.05, 0.25, 0.25]  # ligne 1 inchangée
    assert sorted(np.round(echanges, 12)) == [0.25, 0.25]  # sortie de 3, entrée de 4
    assert sorted(np.round(cf.trim_sizes(drifted, target), 12)) == [0.05, 0.05]
    # Plancher 1/1000 ; taux 1 % : 0,05 % sur un ajustement (plancher), 0,25 % sur un échange.
    assert cf.commission(complet, 1000, 0.01) == pytest.approx(2 * 0.001 + 2 * 0.0025,
                                                               abs=1e-15)
    assert cf.commission(echanges, 1000, 0.01) == pytest.approx(2 * 0.0025, abs=1e-15)
    assert cf.commission(complet, math.inf, 0.01) == pytest.approx(0.01 * 0.6, abs=1e-15)
    # L'achat initial compte dans les deux modes.
    initial = np.zeros(5)
    assert cf.order_sizes(initial, target, "complet").size == 4
    assert cf.order_sizes(initial, target, "echanges").size == 4


def test_pure_floor_regime_costs_orders_over_ratio():
    basket = _basket(seed=3)
    tau, ratio = 0.001, 500  # 1/R_c = 0,2 % >= τ × max|Δw| (au plus 0,1 %)
    for mode in cf.MODES:
        got = cf.charges(basket.run, ratio, tau, mode)
        assert np.allclose(got, basket.orders(mode) / ratio, rtol=0.0, atol=1e-15)


def test_commission_decreases_with_ratio_and_echanges_stay_below():
    basket = _basket(seed=4)
    ratios = cf.RATIOS
    for tau in cf.TAUS:
        for mode in cf.MODES:
            annual = [basket.annual(r, tau, mode) for r in ratios]
            assert all(a >= b - 1e-15 for a, b in zip(annual, annual[1:]))
        for r in ratios:
            assert basket.annual(r, tau, "echanges") <= basket.annual(r, tau, "complet") + 1e-15
            assert basket.loss(r, tau, "complet") >= -1e-12 or math.isinf(r)
    trims = basket.trims()
    assert trims.size > 0 and np.all(trims > 0)


def test_bisection_lands_on_the_tolerance():
    basket = _basket(seed=5)
    for mode in cf.MODES:
        r = cf.threshold(basket, cf.PRIMARY_TAU, mode)
        assert r is not None and cf.BRACKET[0] < r < cf.BRACKET[1]
        assert basket.loss(r, cf.PRIMARY_TAU, mode) == pytest.approx(cf.TOLERANCE, abs=1e-6)
        assert basket.loss(r * 1.01, cf.PRIMARY_TAU, mode) <= cf.TOLERANCE
        assert basket.loss(r * 0.99, cf.PRIMARY_TAU, mode) > cf.TOLERANCE
    # Moins d'ordres comptés, seuil plus bas.
    assert (cf.threshold(basket, cf.PRIMARY_TAU, "echanges")
            <= cf.threshold(basket, cf.PRIMARY_TAU, "complet"))
    # Un taux plus élevé couvre davantage d'ordres : le plancher mord moins.
    assert cf.threshold(basket, 0.0020, "complet") <= cf.threshold(basket, 0.0005, "complet")


def test_readings_follow_the_preregistration():
    assert cf.reading(3000, 2000, 500) == "PLANCHER NEGLIGEABLE A R_c = 3000"
    assert cf.reading(2000, 2000, 500) == "PLANCHER NEGLIGEABLE A R_c = 2000"
    assert cf.reading(1000, 2000, 500) == "BANDE REQUISE A R_c = 1000"
    assert cf.reading(500, 2000, 500) == "BANDE REQUISE A R_c = 500"
    assert cf.reading(400, 2000, 500) == "LIGNES TROP PETITES A R_c = 400"
    assert cf.reading(100, None, None).startswith("PLANCHER NEGLIGEABLE")
    assert cf.reading(100, 2000, None).startswith("BANDE REQUISE")


def test_percent_format_keeps_small_values():
    assert cf._pct(0.0949) == "9.49%"
    assert cf._pct(0.000291, sign=True) == "+0.0291%"
    assert cf._pct(0.0, sign=True) == "+0%"
    assert cf._pct(1e-7, sign=True) == "+< 0.001%"
    assert cf._pct(-1e-7) == "> -0.001%"


def test_invalid_inputs_are_refused():
    with pytest.raises(ValueError):
        cf.order_sizes(np.zeros(2), np.ones(2) / 2, "bande")
    with pytest.raises(ValueError):
        cf.commission(np.ones(1), 0.0, 0.001)
    with pytest.raises(ValueError):
        cf.commission(np.ones(1), 100, -0.001)
    ctx = _ctx(_returns(8, 360, seed=6))
    run = lr.simulate(ctx, "tout", fee=0.0)
    with pytest.raises(ValueError):
        cf.net_returns(run, ctx, np.zeros(len(ctx.decisions) - 1))


def test_measure_end_to_end():
    returns = _returns(14, 400, seed=9)
    res = cf.measure(returns, sizes=(3, 6, 10), ratios=(500, 5000, math.inf))
    assert set(res["rules"]) == {"releg_3", "releg_6", "releg_10", "tout"}
    tout = res["rules"]["tout"]
    assert tout["orders_initial"] == 14 and tout["orders_mean"]["echanges"] == 0.0
    r10 = res["rules"]["releg_10"]
    assert r10["orders_initial"] == 10
    assert r10["orders_mean"]["complet"] >= r10["orders_mean"]["echanges"]
    assert set(res["thresholds"]) == {(t, m) for t in cf.TAUS for m in cf.MODES}
    assert set(res["readings"]) == {500, 5000}
    for mode in cf.MODES:
        assert r10["surcharge"][(mode, math.inf)] == 0.0
    text = cf.report(res)
    assert "R_c^10(`complet`)" in text and "Sensibilité au taux" in text
    js = json.loads(json.dumps(cf._jsonable(res)))
    assert js["rules"]["releg_10"]["annual"]["complet|inf"] >= 0.0


def test_main_keeps_qc_candidates_only(tmp_path, monkeypatch):
    synthetic = _returns(14, 400, seed=11)
    members = [{"id": k, "role": "candidate", "kind": "qc", "trace": k} for k in synthetic]
    members += [{"id": "core", "role": "core", "kind": "qc", "trace": "core"},
                {"id": "local", "role": "candidate", "kind": "local", "trace": "local"}]
    path = tmp_path / "members.json"
    path.write_text(json.dumps({"members": members}), encoding="utf-8")

    def fake_returns(root, member):
        if member["id"] not in synthetic:
            raise AssertionError(f"{member['id']} should not be read")
        return synthetic[member["id"]]

    monkeypatch.setattr(lc, "member_returns", fake_returns)
    out = tmp_path / "mesure.json"
    assert cf.main(["--traces-root", str(tmp_path), "--members", str(path),
                    "--json", str(out)]) == 0
    res = json.loads(out.read_text(encoding="utf-8"))
    assert res["pool"] == sorted(synthetic)
    assert set(res["rules"]) == {f"releg_{m}" for m in cf.SIZES if m < 14} | {"tout"}
