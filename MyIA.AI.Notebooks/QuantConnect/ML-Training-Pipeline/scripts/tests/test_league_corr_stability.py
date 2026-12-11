"""Tests for league_corr_stability.py — persistence of low correlation and standalone quality
of low-correlation sleeves (#31325).

Synthetic panels only, no network. The witnesses of the pre-registration:
`test_stable_loadings_hold` (constant correlations: P says TIENT),
`test_redrawn_loadings_do_not_hold` (correlations redrawn every calendar quarter: P does not
say TIENT), `test_weak_low_corr_sleeves_are_found` (low-correlation sleeves earn less: Q is
positive) and `test_past_correlations_ignore_the_future` (no look-ahead).
"""

from __future__ import annotations

import datetime as dt

import numpy as np
import pytest

import league_corr_stability as cs
import league_relegation as lr

START = "2010-01-01"  # un vendredi


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _factor_returns(loadings_for, n_sleeves: int = 12, n_weeks: int = 600, mu: float = 0.0,
                    sd_factor: float = 0.02, sd_noise: float = 0.01,
                    seed: int = 0) -> dict[str, dict[str, float]]:
    """r_i = b_i(week) * f + e_i : un facteur commun, des expositions données par semaine."""
    rng = np.random.default_rng(seed)
    out: dict[str, dict[str, float]] = {f"s{i:02d}": {} for i in range(n_sleeves)}
    for week in _weeks(n_weeks):
        f = mu + sd_factor * rng.standard_normal()
        b = loadings_for(week)
        for i in range(n_sleeves):
            out[f"s{i:02d}"][week] = float(b[i] * f + sd_noise * rng.standard_normal())
    return out


def test_corr_block_reads_common_weeks_only():
    block = np.array([[0.01, 0.02, np.nan], [0.07, 0.01, 0.02], [0.02, 0.04, 0.01],
                      [0.05, 0.02, 0.06]])
    corr, count = cs.corr_block(block, 3)
    assert count[0, 2] == 3 and count[0, 1] == 4
    assert np.isfinite(corr[0, 2]) and corr[0, 2] == pytest.approx(
        np.corrcoef(block[1:, 0], block[1:, 2])[0, 1])
    corr4, _ = cs.corr_block(block, 4)
    assert np.isnan(corr4[0, 2]) and np.isfinite(corr4[0, 1])


def test_flat_series_has_no_correlation():
    block = np.array([[0.0, 0.01], [0.0, 0.02], [0.0, -0.01]])
    corr, _ = cs.corr_block(block, 2)
    assert np.isnan(corr[0, 1])


def test_spearman_and_ties():
    assert cs.spearman(np.array([1, 2, 3, 4]), np.array([10, 20, 30, 40])) == pytest.approx(1)
    assert cs.ranks(np.array([3.0, 1.0, 3.0])).tolist() == [2.5, 1.0, 2.5]
    assert np.isnan(cs.spearman(np.array([1, 1, 1]), np.array([1, 2, 3])))


def test_sign_flip_p_is_small_for_a_clear_shift_and_large_for_noise():
    assert cs.sign_flip_p(np.full(28, -0.1) + 0.001 * np.arange(28)) < 0.001
    rng = np.random.default_rng(1)
    assert cs.sign_flip_p(rng.standard_normal(28) - rng.standard_normal(28).mean()) > 0.2


def test_verdict_grids():
    assert cs.verdict_p(-0.05, 0.01, 0.6) == "TIENT"
    assert cs.verdict_p(-0.05, 0.01, 0.3) == "PARTIELLE"
    assert cs.verdict_p(-0.05, 0.2, 0.9) == "S'EFFACE"
    assert cs.verdict_p(0.05, 0.01, 0.9) == "S'EFFACE"
    assert cs.verdict_q(0.2, 0.01) == "PLUS FAIBLES"
    assert cs.verdict_q(-0.2, 0.01) == "PLUS FORTES"
    assert cs.verdict_q(0.2, 0.2) == "SANS LIEN"


def test_stable_loadings_hold():
    loadings = np.linspace(0.0, 1.0, 12)
    res = cs.measure(_factor_returns(lambda week: loadings), draws=2_000)
    p = res["persistence"]
    assert p["mean_gap_fwd"] < 0 and p["mean_gap_past"] < 0
    assert p["verdict"] == "TIENT"
    assert 0.5 <= p["retention"] <= 1.3


def test_redrawn_loadings_do_not_hold():
    rng = np.random.default_rng(7)
    by_quarter: dict[tuple[int, int], np.ndarray] = {}

    def loadings(week: str) -> np.ndarray:
        d = dt.date.fromisoformat(week)
        key = (d.year, (d.month - 1) // 3)
        if key not in by_quarter:
            by_quarter[key] = rng.uniform(0.0, 1.0, 12)
        return by_quarter[key]

    res = cs.measure(_factor_returns(loadings), draws=2_000)
    assert res["persistence"]["verdict"] != "TIENT"
    assert abs(res["persistence"]["retention"]) < 0.5


def test_weak_low_corr_sleeves_are_found():
    loadings = np.linspace(0.0, 1.0, 12)
    res = cs.measure(_factor_returns(lambda week: loadings, mu=0.01), draws=2_000)
    q = res["quality"]
    assert q["mean_spearman_fwd"] > 0 and q["mean_spearman_formation"] > 0
    assert q["verdict"] == "PLUS FAIBLES"


def test_past_correlations_ignore_the_future():
    loadings = np.linspace(0.0, 1.0, 12)
    returns = _factor_returns(lambda week: loadings)
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    decisions = lr.quarter_decisions(panel.weeks, panel.window_start)
    t = decisions[5]
    before, _ = cs.corr_block(cs.past_block(panel.returns, t), cs.CORR_MIN)
    altered = panel.returns.copy()
    altered[t + 1:] = np.random.default_rng(3).standard_normal(altered[t + 1:].shape)
    after, _ = cs.corr_block(cs.past_block(altered, t), cs.CORR_MIN)
    assert np.allclose(before, after, equal_nan=True)
    a = cs.persistence_at(panel.returns, t, decisions[6])
    b = cs.persistence_at(altered, t, decisions[6])
    assert a["gap_past"] == b["gap_past"] and a["reliability"] == b["reliability"]
    assert a["gap_fwd"] != b["gap_fwd"]


def test_forward_window_runs_to_the_next_decision():
    loadings = np.linspace(0.0, 1.0, 12)
    res = cs.measure(_factor_returns(lambda week: loadings), draws=200)
    rows = res["rows"]
    assert all(r["forward_weeks"] in (12, 13, 14) for r in rows[:-1])
    assert all(a["forward_end"] == b["week"] for a, b in zip(rows, rows[1:]))
    assert rows[-1]["forward_weeks"] >= 1


def test_a_flat_sleeve_drops_out_of_pairs_and_sleeves():
    loadings = np.linspace(0.0, 1.0, 12)
    returns = _factor_returns(lambda week: loadings)
    returns["flat"] = {w: 0.0 for w in returns["s00"]}
    res = cs.measure(returns, draws=200)
    assert all(r["pairs"] == 66 and r["sleeves"] == 12 for r in res["rows"])
    assert res["persistence"]["pairs_min"] == 66 and res["quality"]["sleeves_min"] == 12
