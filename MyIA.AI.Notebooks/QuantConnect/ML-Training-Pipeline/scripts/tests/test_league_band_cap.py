"""Tests for the position cap of league_band and league_band_cap.py (#31105).

Synthetic panels only, no network. Each test maps to a witness of the pre-registration:
kappa = inf gives back the band alone bit for bit, a held line within the band but above
kappa/M returns to 1/M, the cap is ignored under a random mask, an invalid cap is refused,
the H1 / H2 readings follow their thresholds, and the measure runs end to end.
"""

from __future__ import annotations

import datetime as dt
import math

import numpy as np
import pytest

import league_band as lb
import league_band_cap as lbc
import league_relegation as lr

START = "2010-01-01"  # un vendredi


def _returns(n_sleeves: int, n_weeks: int, mean: float = 0.002, sd: float = 0.02,
             seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    d = dt.date.fromisoformat(START)
    weeks = [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n_weeks)]
    return {f"s{i:02d}": {w: mean + sd * float(rng.standard_normal()) for w in weeks}
            for i in range(n_sleeves)}


def _setup(n_sleeves: int = 12, size: int = 6, seed: int = 0):
    returns = _returns(n_sleeves, 360, seed=seed)
    start, end, pool = lr.common_window(returns)
    ctx = lr.make_context(lr.build_panel(returns, pool, start, end))
    base = lr.simulate(ctx, "releg", size=size, k=lr.swaps_for(size), tenure_min=1, fee=0.0)
    return ctx, base


def test_infinite_cap_gives_back_the_band_alone():
    rng = np.random.default_rng(1)
    for _ in range(200):
        w = rng.dirichlet(np.ones(8))
        w[rng.choice(8, size=2, replace=False)] = 0.0
        w /= w.sum()
        t = np.zeros(8)
        t[rng.choice(8, size=5, replace=False)] = 0.2
        for beta in (0.0, 0.3, 1.0, math.inf):
            a, b = lb.execute(w, t, beta), lb.execute(w, t, beta, cap=math.inf)
            np.testing.assert_array_equal(a.weights, b.weights)
            assert b.capped == 0
    ctx, base = _setup(seed=2)
    for beta in (0.3, math.inf):
        a, b = lb.run_band(ctx, base, beta), lb.run_band(ctx, base, beta, cap=math.inf)
        np.testing.assert_array_equal(a.net, b.net)
        assert sum(b.capped) == 0


def test_cap_returns_a_heavy_held_line_to_one_over_m():
    # M = 4 : la ligne 0 pèse 2/M (> κ/M = 1,5/M), la ligne 3 entre et reçoit le reliquat.
    w = np.array([0.5, 0.3, 0.2, 0.0])
    t = np.full(4, 0.25)
    free = lb.execute(w, t, math.inf)
    np.testing.assert_allclose(free.weights, [0.5, 0.3, 0.2, 0.0])
    step = lb.execute(w, t, math.inf, cap=1.5)
    np.testing.assert_allclose(step.weights, [0.25, 0.3, 0.2, 0.25])
    assert step.capped == 1 and step.skipped == 2
    np.testing.assert_allclose(np.sort(step.orders), [0.25, 0.25])


def test_cap_is_inert_on_lines_already_out_of_the_band():
    # β = 0,1 : la ligne 0 sort déjà de la bande ; elle n'est pas comptée par le plafond.
    w = np.array([0.5, 0.25, 0.25])
    t = np.array([1 / 3, 1 / 3, 1 / 3])
    step = lb.execute(w, t, 0.1, cap=1.2)
    assert step.capped == 0
    np.testing.assert_allclose(step.weights, t)


def test_witness_ignores_the_cap_and_keeps_its_count():
    ctx, base = _setup(seed=3)
    capped = lb.run_band(ctx, base, math.inf, cap=1.2)
    rng = np.random.default_rng(0)
    witness = lb.run_band(ctx, base, None, rng=rng, skip_counts=capped.skipped, cap=1.2)
    assert witness.skipped == capped.skipped
    assert sum(witness.capped) == 0


def test_invalid_cap_is_refused():
    w, t = np.array([0.5, 0.5]), np.array([0.5, 0.5])
    for cap in (0.9, -1.0, float("nan")):
        with pytest.raises(ValueError):
            lb.execute(w, t, 0.1, cap=cap)


def test_readings_follow_the_preregistration():
    assert lbc.h1_reading([0.01, 0.2]) == "COURIR SOUS PLAFOND"
    assert lbc.h1_reading([-0.2, -0.01]) == "BANDE BORNEE"
    assert lbc.h1_reading([-0.1, 0.1]) == "INDISTINCT"
    assert lbc.h2_reading(0.35) == "PLAFOND TIENT"
    assert lbc.h2_reading(0.351) == "PLAFOND FUIT"


def test_measure_end_to_end():
    returns = _returns(14, 420, seed=5)
    res = lbc.measure(returns, betas=(0.5, math.inf), kappas=(2.0, math.inf),
                      ratios=(1000.0, math.inf), draws=5, boot_draws=200, control={})
    e = res["rules"]["releg_10"]
    assert e["identity"] and res["control"]["ok"]
    assert set(e["cells"]) == {(0.5, 2.0), (0.5, math.inf), (math.inf, 2.0),
                               (math.inf, math.inf)}
    # β = 0,5 borne déjà la ligne à 1,5/M à la décision : κ = 2 n'y change rien.
    assert e["cells"][(0.5, 2.0)] == e["cells"][(0.5, math.inf)]
    assert e["cells"][(math.inf, math.inf)]["capped_share"] == 0.0
    assert res["h1"]["reading"] in {"COURIR SOUS PLAFOND", "BANDE BORNEE", "INDISTINCT"}
    assert res["h2"]["reading"] in {"PLAFOND TIENT", "PLAFOND FUIT"}
    assert res["witness"]["draws"] == 5 and res["witness"]["kappa"] == 2.0
    text = lbc.report(res)
    assert "Contrôle positif" in text and "H1" in text and "Témoin négatif" in text
    assert lbc._jsonable({(math.inf, 2.0): math.inf}) == {"inf,2.0": "inf"}


def test_control_mismatch_stops_the_reading():
    returns = _returns(14, 420, seed=6)
    res = lbc.measure(returns, betas=(0.5, math.inf), kappas=(2.0, math.inf),
                      ratios=(1000.0, math.inf), draws=2, boot_draws=50,
                      control={math.inf: (999.0, 0.0, 0.0)})
    assert not res["control"]["ok"]
    assert "CONTROLE EN ECHEC" in lbc.report(res)
