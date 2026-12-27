"""Tests for shadow_emu_small_momentum.py (#28996) on synthetic series, without network."""

from __future__ import annotations

import numpy as np
import pandas as pd
import pytest

import shadow_emu_small_momentum as esm
import shadow_replay

N_LINES = 30
SYMBOLS = [f"S{i:02d}.PA" for i in range(N_LINES)]
# daily drift of each line: S00 rises fastest, S29 falls fastest
DRIFTS = dict(zip(SYMBOLS, np.linspace(0.0012, -0.0006, N_LINES)))


def _closes(start: str = "2023-01-02", end: str = "2026-12-31", drifts: dict | None = None,
            noise: float = 0.0) -> dict[str, pd.Series]:
    idx = pd.bdate_range(start, end)
    rng = np.random.default_rng(0)
    out = {}
    for sym, mu in (drifts or DRIFTS).items():
        steps = 1.0 + mu + rng.normal(0.0, noise, len(idx))
        out[sym] = pd.Series(100.0 * np.cumprod(steps), index=idx)
    out[esm.WAITING] = pd.Series(100.0 * np.cumprod(np.full(len(idx), 1.0001)), index=idx)
    return out


def _basket_at(closes: dict, universe: list[str], date: str, end: str, top: int) -> list[str]:
    """Basket chosen on the signal of the last complete month-end on or before ``date``."""
    panel = esm.build_panel(closes, universe)
    panel = panel[panel.index < pd.Timestamp(end)]
    lines = [c for c in panel.columns if c != esm.WAITING]
    anchors = esm.ser.complete_month_ends(panel.index, end)
    k = int((anchors <= pd.Timestamp(date)).sum()) - 1
    return esm.select(esm.momentum_at(esm.anchor_closes(panel[lines], anchors), k), top)


# ---------------------------------------------------------------- universe


def test_read_universe_sorts_and_strips(tmp_path):
    path = tmp_path / "u.csv"
    path.write_text("symbol\nB.PA\n A.DE \n\n", encoding="utf-8")
    assert esm.read_universe(path) == ["A.DE", "B.PA"]


def test_read_universe_refuses_duplicates_and_the_waiting_line(tmp_path):
    dup = tmp_path / "dup.csv"
    dup.write_text("symbol\nA.PA\nA.PA\n", encoding="utf-8")
    with pytest.raises(ValueError):
        esm.read_universe(dup)
    waiting = tmp_path / "w.csv"
    waiting.write_text(f"symbol\nA.PA\n{esm.WAITING}\n", encoding="utf-8")
    with pytest.raises(ValueError):
        esm.read_universe(waiting)


# ---------------------------------------------------------------- calendar


def test_panel_is_the_union_of_sessions_and_carries_the_waiting_line():
    closes = _closes("2026-01-05", "2026-01-30")
    # a holiday on one exchange only: the session stays, that line has no close on it
    closes[SYMBOLS[0]] = closes[SYMBOLS[0]].drop(pd.Timestamp("2026-01-12"))
    closes[esm.WAITING] = closes[esm.WAITING].drop(pd.Timestamp("2026-01-20"))
    panel = esm.build_panel(closes, SYMBOLS)
    assert pd.Timestamp("2026-01-12") in panel.index
    assert np.isnan(panel.loc["2026-01-12", SYMBOLS[0]])
    assert panel.loc["2026-01-20", esm.WAITING] == closes[esm.WAITING].loc["2026-01-19"]


def test_a_holiday_gives_a_zero_return_that_day():
    closes = _closes("2026-01-05", "2026-01-30")
    closes[SYMBOLS[0]] = closes[SYMBOLS[0]].drop(pd.Timestamp("2026-01-12"))
    rets = esm.held_returns(esm.build_panel(closes, SYMBOLS))
    assert rets.loc["2026-01-12", SYMBOLS[0]] == 0.0
    # the next session carries the two days of move
    expected = closes[SYMBOLS[0]].loc["2026-01-13"] / closes[SYMBOLS[0]].loc["2026-01-09"] - 1.0
    assert rets.loc["2026-01-13", SYMBOLS[0]] == pytest.approx(expected)


def test_panel_without_the_waiting_line_raises():
    closes = _closes("2026-01-05", "2026-01-30")
    del closes[esm.WAITING]
    with pytest.raises(ValueError):
        esm.build_panel(closes, SYMBOLS)


def test_a_line_without_series_is_left_out():
    closes = _closes("2026-01-05", "2026-01-30")
    del closes[SYMBOLS[3]]
    panel = esm.build_panel(closes, SYMBOLS)
    assert SYMBOLS[3] not in panel.columns
    assert len(panel.columns) == N_LINES


# ---------------------------------------------------------------- signal


def test_momentum_runs_from_t_minus_12_to_t_minus_1():
    idx = pd.bdate_range("2025-01-01", "2026-03-31")
    prices = pd.DataFrame({"A": np.linspace(100.0, 200.0, len(idx))}, index=idx)
    anchors = esm.ser.complete_month_ends(idx, "2026-04-01")
    px = esm.anchor_closes(prices, anchors)
    k = len(anchors) - 1  # 2026-03-31
    expected = prices.loc[anchors[k - 1], "A"] / prices.loc[anchors[k - 12], "A"] - 1.0
    assert esm.momentum_at(px, k)["A"] == pytest.approx(expected)
    # the skipped month does not move the signal
    bumped = prices.copy()
    bumped.loc[bumped.index > anchors[k - 1], "A"] *= 3.0
    assert esm.momentum_at(esm.anchor_closes(bumped, anchors), k)["A"] == pytest.approx(expected)


def test_a_stale_anchor_close_is_not_ranked():
    idx = pd.bdate_range("2025-01-01", "2026-03-31")
    anchors = esm.ser.complete_month_ends(idx, "2026-04-01")
    prices = pd.DataFrame({"A": 100.0, "B": 100.0}, index=idx)
    k = len(anchors) - 1
    # B stops trading 10 sessions before the anchor t-1
    cut = idx.get_loc(anchors[k - 1]) - 10
    prices.iloc[cut:, 1] = np.nan
    mom = esm.momentum_at(esm.anchor_closes(prices, anchors), k)
    assert list(mom.index) == ["A"]


def test_momentum_without_thirteen_month_ends_raises():
    idx = pd.bdate_range("2025-06-02", "2026-03-31")
    anchors = esm.ser.complete_month_ends(idx, "2026-04-01")
    px = esm.anchor_closes(pd.DataFrame({"A": 100.0}, index=idx), anchors)
    with pytest.raises(ValueError):
        esm.momentum_at(px, len(anchors) - 1)


def test_select_takes_the_top_and_breaks_ties_by_symbol():
    mom = pd.Series({"C": 0.3, "B": 0.1, "A": 0.1, "D": -0.2})
    assert esm.select(mom, 3) == ["C", "A", "B"]
    with pytest.raises(ValueError):
        esm.select(mom, 5)


# ---------------------------------------------------------------- paper curve and filter


def test_paper_curve_chains_the_previous_basket():
    closes = _closes("2023-01-02", "2025-12-31")
    panel = esm.build_panel(closes, SYMBOLS)
    lines = SYMBOLS
    anchors = esm.ser.complete_month_ends(panel.index, "2026-01-01")
    px = esm.anchor_closes(panel[lines], anchors)
    val = panel[lines].ffill().loc[anchors]
    curve = esm.paper_curve(px, val, top=5)
    assert curve.iloc[:12].isna().all()
    assert curve.iloc[12] == 1.0
    basket = esm.select(esm.momentum_at(px, 12), 5)
    expected = (val.iloc[13][basket] / val.iloc[12][basket] - 1.0).mean()
    assert curve.iloc[13] == pytest.approx(1.0 + expected)


def test_paper_curve_restarts_when_a_month_end_has_no_basket():
    closes = _closes("2023-01-02", "2025-12-31")
    panel = esm.build_panel(closes, SYMBOLS)
    anchors = esm.ser.complete_month_ends(panel.index, "2026-01-01")
    px = esm.anchor_closes(panel[SYMBOLS], anchors)
    # at anchor 20 only 3 lines have a close: no basket of 5 at anchors 20, 21 (t-1) and 32 (t-12)
    px.iloc[20, 3:] = np.nan
    curve = esm.paper_curve(px, panel[SYMBOLS].ffill().loc[anchors], top=5)
    assert len(anchors) == 36
    assert curve.iloc[:33].isna().all()
    assert curve.iloc[33] == 1.0
    assert curve.iloc[34:].notna().all()


def test_trend_on_reads_the_curve_from_t_minus_12_to_t_minus_1():
    curve = pd.Series([np.nan] * 12 + [1.0 + 0.01 * i for i in range(14)])
    assert esm.trend_on(curve, 24)
    falling = pd.Series([np.nan] * 12 + [1.0 - 0.01 * i for i in range(14)])
    assert not esm.trend_on(falling, 24)
    with pytest.raises(ValueError):
        esm.trend_on(curve, 23)


# ---------------------------------------------------------------- replay


def test_rising_markets_hold_the_top_lines_at_equal_weight():
    closes = _closes()
    out = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5)
    basket = _basket_at(closes, SYMBOLS, "2026-03-02", "2026-06-01", 5)
    assert basket == SYMBOLS[:5]
    # opening session: the whole equity moves once
    assert out["dates"][0] == "2026-03-02"
    assert out["turnover"][0] == pytest.approx(1.0)
    # the next session earns the equal-weight mean of the basket
    day = pd.DataFrame({s: closes[s] for s in basket}).pct_change().loc["2026-03-03"].mean()
    assert out["net_returns"][1] == pytest.approx(day, abs=1e-5)


def test_window_is_half_open():
    closes = _closes()
    out = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5)
    assert out["dates"][-1] == "2026-05-29"
    assert all(d < "2026-06-01" for d in out["dates"])


def test_falling_markets_wait_on_the_waiting_line():
    drifts = dict(zip(SYMBOLS, np.linspace(-0.0002, -0.0012, N_LINES)))
    closes = _closes(drifts=drifts)
    filtered = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5)
    waiting = closes[esm.WAITING]
    w = waiting[(waiting.index >= "2026-03-02") & (waiting.index < "2026-06-01")].pct_change().fillna(0.0)
    # after the opening fee, the filtered selection earns the waiting line's return
    assert filtered["net_returns"][1:] == pytest.approx(list(w.iloc[1:]))
    unfiltered = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5, trend_filter=False)
    assert sum(unfiltered["net_returns"]) < sum(filtered["net_returns"])


def test_a_delisted_line_earns_the_waiting_line_then_exits():
    drifts = dict(DRIFTS)
    closes = _closes(drifts=drifts)
    # S00, the best line, stops trading on 2026-03-13
    closes[SYMBOLS[0]] = closes[SYMBOLS[0]][closes[SYMBOLS[0]].index <= "2026-03-13"]
    rets = esm.held_returns(esm.build_panel(closes, SYMBOLS))
    after = rets.loc["2026-03-16":, SYMBOLS[0]]
    assert after.equals(rets.loc["2026-03-16":, esm.WAITING])
    # bought at the opening on the February signal, it is no longer ranked at the end of March,
    # although its two anchor closes (February and March 2025) still exist
    assert SYMBOLS[0] in _basket_at(closes, SYMBOLS, "2026-03-02", "2026-06-01", 5)
    assert _basket_at(closes, SYMBOLS, "2026-03-31", "2026-06-01", 5) == SYMBOLS[1:6]
    out = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5)
    # its exit and S05's entry trade at the end of March: 2 x 1/5 of the equity
    assert out["turnover"][out["dates"].index("2026-03-31")] == pytest.approx(0.4, abs=0.02)


def test_fees_are_measured_on_the_starting_equity():
    closes = _closes(noise=0.01)
    out = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-09-01", top=5, fee=0.0025)
    rets = pd.Series(out["net_returns"])
    rate = pd.Series(out["turnover"]) * 0.0025
    equity = (1.0 + rets).cumprod()
    assert out["fees"] == pytest.approx(float((equity / (1.0 - rate) * rate).sum()))
    assert out["fees"] >= 0.0025 - 1e-12


def test_too_few_ranked_lines_raise():
    closes = _closes()
    with pytest.raises(ValueError):
        esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=N_LINES + 1)


def test_not_enough_history_for_the_filter_raises():
    closes = _closes(start="2024-10-01")
    with pytest.raises(ValueError):
        esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5)
    # without the filter, 13 month-ends are enough
    out = esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=5, trend_filter=False)
    assert out["dates"][0] == "2026-03-02"


def test_bad_parameters_raise():
    closes = _closes()
    with pytest.raises(ValueError):
        esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", top=0)
    with pytest.raises(ValueError):
        esm.replay(closes, SYMBOLS, "2026-03-02", "2026-06-01", look=12, skip=12)


# ---------------------------------------------------------------- entry point


def test_entry_point_meets_the_shadow_contract(monkeypatch, capsys, tmp_path):
    closes = _closes(noise=0.01)
    universe = tmp_path / "universe.csv"
    universe.write_text("symbol\n" + "\n".join(SYMBOLS) + "\n", encoding="utf-8")

    def fake_fetch(symbols, start, end, folder):
        print("download noise")
        return {s: closes[s] for s in symbols + [esm.WAITING]}

    monkeypatch.setattr(esm, "fetch_closes", fake_fetch)
    out = esm.emu_small_momentum(start="2026-06-03", end="2026-09-01", universe=str(universe), top=5)
    assert set(out) == {"dates", "net_returns", "turnover", "fees"}
    # the shadow driver parses stdout as JSON: the entry point must not write to it
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "download noise" in captured.err
    row = shadow_replay.metrics(out["dates"], out["net_returns"], out["turnover"], out["fees"])
    assert row["n_days"] == len(out["dates"])
    assert row["sharpe_net"] is not None
