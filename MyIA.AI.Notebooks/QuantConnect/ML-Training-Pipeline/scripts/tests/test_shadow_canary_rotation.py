"""Tests for shadow_canary_rotation.py (#29376) on synthetic series, without network."""

from __future__ import annotations

import numpy as np
import pandas as pd
import pytest

import shadow_canary_rotation as scr
import shadow_etf_rotation as ser

# daily drift of each pocket: two up strongly, one up slightly, three down
DRIFTS = dict(zip(scr.POCKETS, [0.0010, 0.0008, 0.0002, -0.0003, -0.0005, -0.0007]))
CANARY_UP = dict.fromkeys(scr.CANARY, 0.0004)


def _closes(start: str = "2024-10-01", end: str = "2026-12-31", drifts: dict | None = None,
            canary: dict | None = None, noise: float = 0.0) -> dict[str, pd.Series]:
    idx = pd.bdate_range(start, end)
    rng = np.random.default_rng(0)
    out = {}
    for sym, mu in {**(drifts or DRIFTS), **(canary or CANARY_UP)}.items():
        steps = 1.0 + mu + rng.normal(0.0, noise, len(idx))
        out[sym] = pd.Series(100.0 * np.cumprod(steps), index=idx)
    out[scr.WAITING] = pd.Series(100.0 * np.cumprod(np.full(len(idx), 1.0001)), index=idx)
    return out


# ---------------------------------------------------------------- canary lag


def test_canary_is_read_strictly_before_the_session():
    idx = pd.bdate_range("2026-01-05", "2026-01-16")
    s = pd.Series(np.arange(len(idx), dtype=float), index=idx)
    got = scr.canary_at({"BND": s}, pd.DatetimeIndex(["2026-01-09", "2026-01-12", "2026-01-05"]))
    # Friday 9th reads Thursday 8th, Monday 12th reads Friday 9th, the first day has nothing before it
    assert got.loc["2026-01-09", "BND"] == s.loc["2026-01-08"]
    assert got.loc["2026-01-12", "BND"] == s.loc["2026-01-09"]
    assert np.isnan(got.loc["2026-01-05", "BND"])


def test_a_canary_close_on_the_signal_day_never_moves_the_signal():
    closes = _closes(noise=0.01)
    _, _, schedule, counts = scr.plan(closes, "2026-06-03", "2026-12-01")
    # crash both canary lines on every rotation session itself: the signal must not see it
    panel = ser.build_panel(closes)
    anchors = ser.complete_month_ends(panel.index, "2026-12-01")
    moved = {k: v.copy() for k, v in closes.items()}
    for sym in scr.CANARY:
        moved[sym].loc[moved[sym].index.isin(anchors)] *= 0.01
    _, _, schedule2, counts2 = scr.plan(moved, "2026-06-03", "2026-12-01")
    assert counts2 == counts
    assert schedule2 == schedule
    # the close just before the last rotation session does move it
    last = anchors[-1]
    before = {k: v.copy() for k, v in closes.items()}
    for sym in scr.CANARY:
        prev = before[sym].index[before[sym].index < last][-1]
        before[sym].loc[prev] *= 0.01
    _, _, _, counts3 = scr.plan(before, "2026-06-03", "2026-12-01")
    assert counts[last] < 2 and counts3[last] == 2
    assert {d: c for d, c in counts3.items() if d != last} == {d: c for d, c in counts.items() if d != last}


# ---------------------------------------------------------------- the rule


def test_13612w_is_the_weighted_sum_of_four_returns_without_skip():
    panel = ser.build_panel(_closes(noise=0.01))
    anchors = ser.complete_month_ends(panel.index, "2026-12-01")
    t = pd.Timestamp("2026-11-30")
    got = scr.momentum_13612w(panel[scr.POCKETS], anchors, t)
    k = list(anchors).index(t)
    p = panel[scr.POCKETS]
    want = sum(w * (p.loc[anchors[k]] / p.loc[anchors[k - h]] - 1.0)
               for h, w in zip(scr.HORIZONS, scr.WEIGHTS))
    assert anchors[k - 12] == pd.Timestamp("2025-11-28")
    assert np.allclose(got.to_numpy(), want.to_numpy())
    # no month skipped: the November closes move the signal
    moved = p.copy()
    moved.loc["2026-11-30"] *= 1.5
    assert not np.allclose(scr.momentum_13612w(moved, anchors, t).to_numpy(), got.to_numpy())


def test_mid_month_uses_the_last_complete_rotation_session():
    panel = ser.build_panel(_closes(noise=0.01))
    anchors = ser.complete_month_ends(panel.index, "2026-12-20")
    mid = scr.momentum_13612w(panel[scr.POCKETS], anchors, pd.Timestamp("2026-12-04"))
    end = scr.momentum_13612w(panel[scr.POCKETS], anchors, pd.Timestamp("2026-11-30"))
    assert np.allclose(mid.to_numpy(), end.to_numpy())


def test_without_twelve_rotation_sessions_it_raises():
    panel = ser.build_panel(_closes("2025-06-02", "2026-12-31"))
    anchors = ser.complete_month_ends(panel.index, "2026-12-01")
    with pytest.raises(ValueError):
        scr.momentum_13612w(panel[scr.POCKETS], anchors, pd.Timestamp("2026-05-29"))


def test_canary_count_sets_the_cash_share():
    pockets = pd.Series(dict(zip(scr.POCKETS, [0.05, 0.20, -0.10, 0.15, 0.01, -0.30])))
    calm = scr.target_weights(pockets, pd.Series({"BND": 0.1, "VWO": 0.2}))
    one = scr.target_weights(pockets, pd.Series({"BND": -0.1, "VWO": 0.2}))
    two = scr.target_weights(pockets, pd.Series({"BND": -0.1, "VWO": -0.2}))
    assert calm[scr.POCKETS[1]] == calm[scr.POCKETS[3]] == 0.5 and calm[scr.WAITING] == 0.0
    assert one[scr.POCKETS[1]] == one[scr.POCKETS[3]] == 0.25 and one[scr.WAITING] == 0.5
    assert two[scr.WAITING] == 1.0 and sum(two[p] for p in scr.POCKETS) == 0.0
    # zero is not strictly negative
    assert scr.target_weights(pockets, pd.Series({"BND": 0.0, "VWO": 0.0}))[scr.WAITING] == 0.0


def test_pockets_have_no_filter_of_their_own():
    all_down = pd.Series(dict(zip(scr.POCKETS, [-0.01, -0.02, -0.5, -0.4, -0.3, -0.2])))
    w = scr.target_weights(all_down, pd.Series({"BND": 0.1, "VWO": 0.1}))
    assert w[scr.POCKETS[0]] == w[scr.POCKETS[1]] == 0.5 and w[scr.WAITING] == 0.0


def test_ties_follow_the_order_of_the_pockets():
    w = scr.target_weights(pd.Series(dict.fromkeys(scr.POCKETS, 0.1)), pd.Series({"BND": 1.0, "VWO": 1.0}))
    assert [k for k, v in w.items() if v > 0] == scr.POCKETS[:2]


# ---------------------------------------------------------------- replay


def test_window_is_half_open_and_opens_with_the_allocation_fee():
    out = scr.replay(_closes(), "2026-06-03", "2026-09-01")
    assert out["dates"][0] == "2026-06-03" and out["dates"][-1] == "2026-08-31"
    assert len(out["dates"]) == len(out["net_returns"]) == len(out["turnover"])
    assert out["turnover"][0] == pytest.approx(1.0)
    assert out["net_returns"][0] == pytest.approx(-scr.FEE)
    traded = {d for d, t in zip(out["dates"], out["turnover"]) if t > 0}
    assert traded <= {"2026-06-03", "2026-06-30", "2026-07-31", "2026-08-31"}


def test_a_calm_canary_holds_the_two_best_pockets():
    closes = _closes()
    out = scr.replay(closes, "2026-06-03", "2026-09-01")
    panel = ser.build_panel(closes)
    held = panel.pct_change().loc["2026-06-04":"2026-06-29", scr.POCKETS[:2]].mean(axis=1)
    got = pd.Series(out["net_returns"], index=pd.DatetimeIndex(out["dates"])).loc["2026-06-04":"2026-06-29"]
    assert np.allclose(got.to_numpy(), held.loc[got.index].to_numpy(), atol=2e-5)


def test_a_falling_canary_waits_even_when_the_pockets_rise():
    closes = _closes(canary=dict.fromkeys(scr.CANARY, -0.0005))
    out = scr.replay(closes, "2026-06-03", "2026-07-01")
    assert np.allclose(np.asarray(out["net_returns"][1:]), 0.0001)


def test_half_the_canary_down_holds_half_cash():
    closes = _closes(canary={"BND": -0.0005, "VWO": 0.0004})
    _, _, schedule, counts = scr.plan(closes, "2026-06-03", "2026-09-01")
    assert set(counts.values()) == {1}
    assert all(w[scr.WAITING] == pytest.approx(0.5) for w in schedule.values())


def test_fees_are_measured_on_the_starting_equity():
    out = scr.replay(_closes(noise=0.01), "2026-02-02", "2026-12-01")
    equity = np.cumprod(1.0 + np.asarray(out["net_returns"]))
    rate = np.asarray(out["turnover"]) * scr.FEE
    assert out["fees"] == pytest.approx(float((equity / (1.0 - rate) * rate).sum()))


def test_short_canary_history_raises_even_with_long_pockets():
    closes = _closes()
    for sym in scr.CANARY:
        closes[sym] = closes[sym].loc["2025-10-01":]
    with pytest.raises(ValueError):
        scr.replay(closes, "2026-06-03", "2026-09-01")


def test_missing_canary_and_bad_parameters_raise():
    closes = _closes()
    del closes["VWO"]
    with pytest.raises(ValueError):
        scr.replay(closes, "2026-06-03", "2026-09-01")
    closes = _closes()
    with pytest.raises(ValueError):
        scr.replay(closes, "2026-06-03", "2026-09-01", top=0)
    with pytest.raises(ValueError):
        scr.replay(closes, "2026-06-03", "2026-09-01", horizons=(1, 3), weights=(1,))
    with pytest.raises(ValueError):
        scr.replay(closes, "2026-06-03", "2026-09-01", canary=[])


def test_a_pass_downloads_the_declared_lines():
    assert scr.symbols(top=2) == scr.POCKETS + [scr.WAITING] + list(scr.CANARY)
    assert scr.symbols(canary=["AGG"])[-1:] == ["AGG"]


def test_entry_point_meets_the_shadow_contract(monkeypatch, capsys):
    closes = _closes(noise=0.01)

    def fake_fetch(start, end, folder, canary):
        print("download noise")
        return closes

    monkeypatch.setattr(scr, "fetch_closes", fake_fetch)
    out = scr.canary_rotation(start="2026-06-03", end="2026-09-01")
    assert set(out) == {"dates", "net_returns", "turnover", "fees"}
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "download noise" in captured.err
