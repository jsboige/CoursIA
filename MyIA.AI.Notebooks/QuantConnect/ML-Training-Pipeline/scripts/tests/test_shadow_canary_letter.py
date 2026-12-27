"""Tests for shadow_canary_letter.py (#30335) on synthetic series, without network."""

from __future__ import annotations

import numpy as np
import pandas as pd
import pytest

import shadow_canary_letter as scl
import shadow_canary_rotation as scr
import shadow_etf_rotation as ser

# daily drift of each pocket: two up strongly, one up slightly, three down
DRIFTS = dict(zip(scl.POCKETS, [0.0010, 0.0008, 0.0002, -0.0003, -0.0005, -0.0007]))
CANARY_UP = dict.fromkeys(scl.CANARY, 0.0004)
# the 7-10 year line rises most, the corporate line falls
BOND_DRIFTS = dict(zip(scl.BONDS, [0.0001, 0.0002, -0.0001]))


def _closes(start: str = "2024-10-01", end: str = "2026-12-31", drifts: dict | None = None,
            canary: dict | None = None, bonds: dict | None = None, noise: float = 0.0,
            waiting: bool = False) -> dict[str, pd.Series]:
    idx = pd.bdate_range(start, end)
    rng = np.random.default_rng(0)
    out = {}
    lines = {**(drifts or DRIFTS), **(canary or CANARY_UP), **(bonds or BOND_DRIFTS)}
    for sym, mu in lines.items():
        steps = 1.0 + mu + rng.normal(0.0, noise, len(idx))
        out[sym] = pd.Series(100.0 * np.cumprod(steps), index=idx)
    if waiting:
        out[scr.WAITING] = pd.Series(100.0 * np.cumprod(np.full(len(idx), 1.0001)), index=idx)
    return out


def _mom(values) -> pd.Series:
    return pd.Series(dict(zip(scl.BONDS, values)))


POCKET_MOM = pd.Series(dict(zip(scl.POCKETS, [0.05, 0.20, -0.10, 0.15, 0.01, -0.30])))


# ---------------------------------------------------------------- Easy Trading


def test_a_calm_canary_holds_the_two_best_pockets_at_half_each():
    w = scl.target_weights(POCKET_MOM, pd.Series({"BND": 0.1, "VWO": 0.2}), _mom([0.01, 0.02, 0.04]))
    assert w[scl.POCKETS[1]] == w[scl.POCKETS[3]] == 0.5
    assert sum(w[b] for b in scl.BONDS) == 0.0
    assert sum(w.values()) == pytest.approx(1.0)


def test_one_bad_canary_keeps_the_best_pocket_alone_and_half_in_the_best_bond():
    w = scl.target_weights(POCKET_MOM, pd.Series({"BND": -0.1, "VWO": 0.2}), _mom([0.01, 0.04, 0.02]))
    # Easy Trading: the best T/2 pockets at 1/T, not the best T at (1 - b/B)/T
    assert w[scl.POCKETS[1]] == 0.5
    assert w[scl.POCKETS[3]] == 0.0
    assert w["IBGM.AS"] == 0.5
    assert sum(w.values()) == pytest.approx(1.0)


def test_two_bad_canary_lines_put_everything_in_the_best_bond():
    w = scl.target_weights(POCKET_MOM, pd.Series({"BND": -0.1, "VWO": -0.2}), _mom([0.04, 0.01, 0.02]))
    assert w["IBGS.AS"] == 1.0
    assert sum(w[p] for p in scl.POCKETS) == 0.0


def test_a_zero_canary_score_counts_as_bad():
    w = scl.target_weights(POCKET_MOM, pd.Series({"BND": 0.0, "VWO": 0.2}), _mom([0.01, 0.04, 0.02]))
    assert w[scl.POCKETS[1]] == 0.5 and w["IBGM.AS"] == 0.5
    # the frozen rule of #29376 does not count it
    assert scr.target_weights(POCKET_MOM, pd.Series({"BND": 0.0, "VWO": 0.2}))[scr.WAITING] == 0.0


def test_the_fallback_is_the_best_bond_even_when_every_bond_falls():
    w = scl.target_weights(POCKET_MOM, pd.Series({"BND": -0.1, "VWO": -0.2}), _mom([-0.30, -0.10, -0.20]))
    assert w["IBGM.AS"] == 1.0
    assert scl.best_bond(_mom([-0.30, -0.10, -0.20])) == "IBGM.AS"


def test_ties_follow_the_order_of_the_pockets_and_of_the_bonds():
    w = scl.target_weights(pd.Series(dict.fromkeys(scl.POCKETS, 0.1)), pd.Series({"BND": -1.0, "VWO": 1.0}),
                           _mom([0.02, 0.02, 0.02]))
    assert [k for k, v in w.items() if v > 0] == [scl.POCKETS[0], scl.BONDS[0]]


def test_pockets_have_no_filter_of_their_own():
    all_down = pd.Series(dict(zip(scl.POCKETS, [-0.01, -0.02, -0.5, -0.4, -0.3, -0.2])))
    w = scl.target_weights(all_down, pd.Series({"BND": 0.1, "VWO": 0.1}), _mom([0.01, 0.02, 0.04]))
    assert w[scl.POCKETS[0]] == w[scl.POCKETS[1]] == 0.5


# ---------------------------------------------------------------- reading the lines


def test_a_canary_close_on_the_signal_day_never_moves_the_signal():
    closes = _closes(noise=0.01)
    _, _, schedule, counts, fallback = scl.plan(closes, "2026-06-03", "2026-12-01")
    panel = scl.build_panel(closes)
    anchors = ser.complete_month_ends(panel.index, "2026-12-01")
    moved = {k: v.copy() for k, v in closes.items()}
    for sym in scl.CANARY:
        moved[sym].loc[moved[sym].index.isin(anchors)] *= 0.01
    _, _, schedule2, counts2, fallback2 = scl.plan(moved, "2026-06-03", "2026-12-01")
    assert (schedule2, counts2, fallback2) == (schedule, counts, fallback)
    # the close just before the last rotation session does move it
    last = anchors[-1]
    before = {k: v.copy() for k, v in closes.items()}
    for sym in scl.CANARY:
        prev = before[sym].index[before[sym].index < last][-1]
        before[sym].loc[prev] *= 0.01
    _, _, _, counts3, _ = scl.plan(before, "2026-06-03", "2026-12-01")
    assert counts[last] < 2 and counts3[last] == 2


def test_the_bonds_are_read_at_the_close_of_the_rotation_session():
    closes = _closes()
    _, _, _, _, fallback = scl.plan(closes, "2026-06-03", "2026-12-01")
    last = max(fallback)
    assert fallback[last] == "IBGM.AS"
    # a jump of the corporate line on the rotation session itself changes the choice of that session
    moved = {k: v.copy() for k, v in closes.items()}
    moved["IEAC.AS"].loc[last:] *= 1.5
    _, _, _, _, fallback2 = scl.plan(moved, "2026-06-03", "2026-12-01")
    assert fallback2[last] == "IEAC.AS"
    assert {d: b for d, b in fallback2.items() if d != last} == {d: b for d, b in fallback.items() if d != last}


def test_a_missing_bond_close_is_carried_forward():
    closes = _closes(noise=0.01)
    gap = pd.Timestamp("2026-05-01")
    closes["IBGS.AS"] = closes["IBGS.AS"].drop(gap)
    panel = scl.build_panel(closes)
    assert gap in panel.index
    assert panel.loc[gap, "IBGS.AS"] == closes["IBGS.AS"].loc["2026-04-30"]


def test_short_bond_history_raises_even_with_long_pockets():
    closes = _closes()
    closes["IEAC.AS"] = closes["IEAC.AS"].loc["2025-10-01":]
    with pytest.raises(ValueError):
        scl.replay(closes, "2026-06-03", "2026-09-01")


def test_short_canary_history_raises():
    closes = _closes()
    for sym in scl.CANARY:
        closes[sym] = closes[sym].loc["2025-10-01":]
    with pytest.raises(ValueError):
        scl.replay(closes, "2026-06-03", "2026-09-01")


# ---------------------------------------------------------------- replay


def test_window_is_half_open_and_opens_with_the_allocation_fee():
    out = scl.replay(_closes(), "2026-06-03", "2026-09-01")
    assert out["dates"][0] == "2026-06-03" and out["dates"][-1] == "2026-08-31"
    assert len(out["dates"]) == len(out["net_returns"]) == len(out["turnover"])
    assert out["turnover"][0] == pytest.approx(1.0)
    assert out["net_returns"][0] == pytest.approx(-scl.FEE)
    traded = {d for d, t in zip(out["dates"], out["turnover"]) if t > 0}
    assert traded <= {"2026-06-03", "2026-06-30", "2026-07-31", "2026-08-31"}


def test_under_a_calm_canary_the_witness_replays_the_frozen_rule():
    closes = _closes(noise=0.01, waiting=True)
    calm = _closes()
    for sym in scl.CANARY:   # a canary rising without noise: b = 0 at every rotation session
        closes[sym] = calm[sym]
    _, _, _, counts = scr.plan(closes, "2026-02-02", "2026-12-01")
    assert set(counts.values()) == {0}
    letter = scl.replay(closes, "2026-02-02", "2026-12-01")
    frozen = scr.replay(closes, "2026-02-02", "2026-12-01")
    assert letter["dates"] == frozen["dates"]
    assert np.allclose(letter["net_returns"], frozen["net_returns"])
    assert letter["fees"] == pytest.approx(frozen["fees"])


def test_a_falling_canary_holds_the_best_bond():
    closes = _closes(canary=dict.fromkeys(scl.CANARY, -0.0005))
    out = scl.replay(closes, "2026-06-03", "2026-07-01")
    assert np.allclose(np.asarray(out["net_returns"][1:]), 0.0002)


def test_half_the_canary_down_holds_one_pocket_and_one_bond():
    closes = _closes(canary={"BND": -0.0005, "VWO": 0.0004})
    _, _, schedule, counts, fallback = scl.plan(closes, "2026-06-03", "2026-09-01")
    assert set(counts.values()) == {1}
    assert set(fallback.values()) == {"IBGM.AS"}
    for w in schedule.values():
        assert w[scl.POCKETS[0]] == 0.5 and w["IBGM.AS"] == 0.5
        assert sum(1 for v in w.values() if v > 0) == 2


def test_fees_are_measured_on_the_starting_equity():
    out = scl.replay(_closes(noise=0.01), "2026-02-02", "2026-12-01")
    equity = np.cumprod(1.0 + np.asarray(out["net_returns"]))
    rate = np.asarray(out["turnover"]) * scl.FEE
    assert out["fees"] == pytest.approx(float((equity / (1.0 - rate) * rate).sum()))


def test_missing_lines_and_bad_parameters_raise():
    closes = _closes()
    del closes["VWO"]
    with pytest.raises(ValueError):
        scl.replay(closes, "2026-06-03", "2026-09-01")
    closes = _closes()
    del closes["IBGM.AS"]
    with pytest.raises(ValueError):
        scl.replay(closes, "2026-06-03", "2026-09-01")
    closes = _closes()
    for bad in ({"top": 0}, {"top": 3}, {"horizons": (1, 3), "weights": (1,)}, {"canary": []},
                {"bonds": []}, {"bonds": ["IBGS.AS", "IBGS.AS"]}, {"bonds": [scl.POCKETS[0]]}):
        with pytest.raises(ValueError):
            scl.replay(closes, "2026-06-03", "2026-09-01", **bad)


def test_a_pass_downloads_no_waiting_line():
    assert scr.WAITING not in scl.symbols()
    assert scl.symbols() == scl.POCKETS + scl.CANARY + scl.BONDS
    assert scl.symbols(bonds=["IBGM.AS"], top=1, fee=0.001) == scl.POCKETS + scl.CANARY + ["IBGM.AS"]


def test_entry_point_meets_the_shadow_contract(monkeypatch, capsys):
    closes = _closes(noise=0.01)

    def fake_fetch(start, end, folder, canary, bonds):
        print("download noise")
        return closes

    monkeypatch.setattr(scl, "fetch_closes", fake_fetch)
    out = scl.canary_letter(start="2026-06-03", end="2026-09-01")
    assert set(out) == {"dates", "net_returns", "turnover", "fees"}
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "download noise" in captured.err
