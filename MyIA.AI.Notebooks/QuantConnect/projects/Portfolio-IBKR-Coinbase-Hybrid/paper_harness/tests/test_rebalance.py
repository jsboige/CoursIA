import math

import numpy as np
import pandas as pd
import pytest

from paper_harness.rebalance import fit_to_cash, inverse_vol_weights, plan_orders, realized_vol


def _series(daily_returns, start=100.0):
    closes = [start]
    for r in daily_returns:
        closes.append(closes[-1] * (1.0 + r))
    return closes


def test_realized_vol_needs_lookback_plus_one_closes():
    assert realized_vol([100.0] * 21, lookback=21) is None
    assert realized_vol([100.0] * 22, lookback=21) == 0.0


def test_realized_vol_rejects_non_positive_prices():
    closes = _series([0.01, -0.01] * 11)
    closes[5] = 0.0
    assert realized_vol(closes) is None


def test_realized_vol_uses_only_the_last_window():
    calm = _series([0.001] * 100)
    wild = _series([0.05, -0.05] * 50)
    assert realized_vol(wild[:50] + calm[-22:]) == pytest.approx(realized_vol(calm), abs=1e-12)


def test_weights_match_the_pandas_convention_of_the_selection_backtest():
    rng = np.random.default_rng(7)
    vols = {"SPY": 0.012, "QQQ": 0.016, "IEF": 0.004, "GLD": 0.009}
    closes = {s: list(100 * np.cumprod(1 + rng.normal(0, v, 300))) for s, v in vols.items()}
    expected = {}
    for s, c in closes.items():
        r = pd.Series(c).pct_change().iloc[-21:]
        expected[s] = min(0.025 / (r.std() * math.sqrt(252)), 0.5)
    total = sum(expected.values())
    if total > 1:
        expected = {s: w / total for s, w in expected.items()}
    got = inverse_vol_weights(closes, budget_per_line=0.025)
    assert got.keys() == expected.keys()
    for s in expected:
        assert got[s] == pytest.approx(expected[s], rel=1e-10)


def test_weights_are_capped_per_line_and_scaled_to_one():
    calm = _series([0.0005, -0.0005] * 15)  # very low vol: capped at max_weight
    w = inverse_vol_weights({"A": calm, "B": calm, "C": calm}, budget_per_line=0.025, max_weight=0.5)
    assert sum(w.values()) == pytest.approx(1.0)
    assert all(v == pytest.approx(1 / 3) for v in w.values())


def test_weights_leave_unmeasurable_lines_in_cash():
    w = inverse_vol_weights({"A": _series([0.01, -0.01] * 15), "B": [100.0] * 5}, budget_per_line=0.025)
    assert set(w) == {"A"}
    assert w["A"] < 1.0


def test_plan_rounds_targets_down_to_whole_shares():
    orders = plan_orders({"A": 0.5}, {}, {"A": 30.0}, equity=1000.0)
    assert [(o.symbol, o.quantity) for o in orders] == [("A", 16)]  # 500 / 30 = 16.7


def test_plan_lists_sells_before_buys_and_closes_dropped_lines():
    orders = plan_orders(
        {"A": 0.6}, {"A": 10, "B": 5}, {"A": 50.0, "B": 20.0}, equity=1100.0
    )
    assert [(o.symbol, o.side, o.quantity) for o in orders] == [("B", "SELL", -5), ("A", "BUY", 3)]


def test_plan_skips_trades_inside_the_band():
    # Target 13 shares of A, hold 12: one share = 1 % of equity, under a 3 % band.
    assert plan_orders({"A": 0.13}, {"A": 12}, {"A": 10.0}, equity=1000.0, band=0.03) == []
    # Holding 10 instead: three shares = 3 %, at the band, so the trade goes through.
    orders = plan_orders({"A": 0.13}, {"A": 10}, {"A": 10.0}, equity=1000.0, band=0.03)
    assert [o.quantity for o in orders] == [3]


def test_plan_skips_orders_below_the_minimum_notional():
    assert plan_orders({"A": 0.02}, {}, {"A": 5.0}, equity=1000.0, min_notional=25.0) == []


def test_a_zero_target_sells_the_whole_holding_whatever_its_size():
    # 1 share = 1 % of equity: a rebalance would skip it, an exit must not.
    orders = plan_orders({"A": 0.0}, {"A": 1}, {"A": 100.0}, 10_000.0, band=0.03, min_notional=500.0)
    assert [(o.symbol, o.quantity) for o in orders] == [("A", -1)]
    # A line held but absent from the targets is an exit too.
    orders = plan_orders({}, {"B": 2}, {"B": 10.0}, 10_000.0, band=0.03)
    assert [(o.symbol, o.quantity) for o in orders] == [("B", -2)]


def test_an_entry_under_the_band_is_bought():
    # A line not held whose whole target (2 % of equity) is under a 3 % band:
    # a rebalance would skip it, an entry must not (#30751).
    orders = plan_orders({"A": 0.02, "B": 0.98}, {}, {"A": 100.0, "B": 100.0}, 100_000.0, band=3e-2)
    assert [(o.symbol, o.quantity) for o in orders] == [("A", 20), ("B", 980)]
    # A position recorded at zero is an entry too.
    orders = plan_orders({"A": 0.02}, {"A": 0}, {"A": 100.0}, 100_000.0, band=3e-2)
    assert [(o.symbol, o.quantity) for o in orders] == [("A", 20)]


def test_an_entry_below_the_minimum_notional_is_still_skipped():
    # Two shares = 200, under the 500 a broker would accept: the band exemption
    # does not lift the minimum notional.
    assert plan_orders({"A": 0.02}, {}, {"A": 100.0}, 10_000.0, band=3e-2, min_notional=500.0) == []


def test_the_relative_band_scales_with_the_line():
    # A 5 % line: target 50 shares of 10.0 out of 10 000. A 30 % relative band
    # skips a trade under 150 and lets a larger one through, both ways.
    kw = dict(prices={"A": 10.0}, equity=10_000.0)
    assert plan_orders({"A": 0.05}, {"A": 45}, band_relative=0.3, **kw) == []
    assert [o.quantity for o in plan_orders({"A": 0.05}, {"A": 30}, band_relative=0.3, **kw)] == [20]
    assert plan_orders({"A": 0.05}, {"A": 60}, band_relative=0.3, **kw) == []
    assert [o.quantity for o in plan_orders({"A": 0.05}, {"A": 65}, band_relative=0.3, **kw)] == [-15]
    # The absolute 3 % band (300 here) is 60 % of this line: it skips the large gap too.
    assert plan_orders({"A": 0.05}, {"A": 30}, band=3e-2, **kw) == []
    # With both bands given, the larger threshold applies.
    assert plan_orders({"A": 0.05}, {"A": 30}, band=3e-2, band_relative=0.3, **kw) == []


def test_a_sell_inside_the_relative_band_can_still_fund_the_buys():
    # Equity 10 000 = 600 in A + 5 000 in B + 4 400 cash. A is held 10 shares
    # above its target (100 < 150 of a 30 % band on a 500 line): skipped by the
    # band. Buying the 450 missing shares of B costs 4 500, 100 more than the
    # cash, so the skipped sell of A is released to fund it.
    args = ({"A": 0.05, "B": 0.95}, {"A": 60, "B": 500}, {"A": 10.0, "B": 10.0}, 10_000.0)
    assert [(o.symbol, o.quantity) for o in plan_orders(*args, band_relative=0.3)] == [("B", 450)]
    orders = plan_orders(*args, band_relative=0.3, cash=4_400.0)
    assert [(o.symbol, o.quantity) for o in orders] == [("A", -10), ("B", 450)]


@pytest.mark.parametrize("bad", [-0.1, float("nan"), float("inf")])
def test_a_negative_or_non_finite_relative_band_is_refused(bad):
    with pytest.raises(ValueError, match="band_relative"):
        plan_orders({"A": 0.5}, {}, {"A": 10.0}, 1000.0, band_relative=bad)


# Four lines of 25 % at 10.0 out of 10 000, a 30 % relative band (750 per line).
# A is 300 above its target and B 200 below: both kept. C is 1 000 below:
# outside the band. D is not held: an entry. Cash = 10 000 - 6 600 = 3 400.
_FOUR = ({"A": 0.25, "B": 0.25, "C": 0.25, "D": 0.25}, {"A": 280, "B": 230, "C": 150},
         {s: 10.0 for s in "ABCD"}, 10_000.0)


def _plan(orders):
    return [(o.symbol, o.quantity) for o in orders]


def test_the_band_residual_goes_to_the_lines_that_trade():
    # Off, C and D go to their 25 % target and the -100 the kept lines leave
    # (300 above, 200 below) is not covered. On, the lines that trade share it:
    # (1 - 0.28 - 0.23) / 2 = 24.5 % each, the exact band rule of #30699.
    assert _plan(plan_orders(*_FOUR, band_relative=0.3)) == [("C", 100), ("D", 250)]
    orders = plan_orders(*_FOUR, band_relative=0.3, redistribute_residual=True)
    assert _plan(orders) == [("C", 95), ("D", 245)]
    assert [o.target_weight for o in orders] == pytest.approx([0.245, 0.245])
    held = {"A": 2_800.0, "B": 2_300.0, "C": 1_500.0, "D": 0.0}
    for o in orders:
        held[o.symbol] += o.notional if o.quantity > 0 else -o.notional
    assert sum(held.values()) == pytest.approx(10_000.0)


def test_the_band_residual_keeps_the_buys_within_the_cash():
    # Off, the two buys (3 500) exceed the 3 400 of cash: the kept sell of A is
    # released to fund them. On, the buys spend the 3 400 and A stays kept.
    assert _plan(plan_orders(*_FOUR, band_relative=0.3, cash=3_400.0)) == [
        ("A", -30), ("C", 100), ("D", 250)]
    orders = plan_orders(*_FOUR, band_relative=0.3, cash=3_400.0, redistribute_residual=True)
    assert _plan(orders) == [("C", 95), ("D", 245)]


@pytest.mark.parametrize("kw", [{}, {"band": 0.0, "band_relative": 0.0}, {"min_notional": 500.0}])
def test_without_a_band_the_residual_option_changes_nothing(kw):
    assert plan_orders(*_FOUR, redistribute_residual=True, **kw) == plan_orders(*_FOUR, **kw)


def test_the_band_residual_never_raises_the_total_exposure():
    # Targets summing to 60 % (a volatility target, a scaled exposure): A is
    # kept 500 below its 2 000, B and C are entries. They receive the 500 on
    # top of their 2 000 each, and the planned total stays at 6 000.
    args = ({"A": 0.2, "B": 0.2, "C": 0.2}, {"A": 150}, {s: 10.0 for s in "ABC"}, 10_000.0)
    assert _plan(plan_orders(*args, band_relative=0.3)) == [("B", 200), ("C", 200)]
    orders = plan_orders(*args, band_relative=0.3, redistribute_residual=True)
    assert _plan(orders) == [("B", 225), ("C", 225)]
    assert 1_500.0 + sum(o.notional for o in orders) == pytest.approx(6_000.0)


def test_an_exit_alone_leaves_the_band_residual_in_cash():
    # A is kept 200 below its target; B is an exit. No line with a positive
    # target trades, so the plan is the one without the option.
    args = ({"A": 0.5}, {"A": 480, "B": 100}, {"A": 10.0, "B": 10.0}, 10_000.0)
    assert _plan(plan_orders(*args, band_relative=0.3, redistribute_residual=True)) == [("B", -100)]
    assert plan_orders(*args, band_relative=0.3, redistribute_residual=True) == plan_orders(
        *args, band_relative=0.3)


def test_the_band_residual_scale_is_floored_at_zero():
    # No cash: A and B are kept 500 above their 4 500 each. The entry C would
    # need 1 000 the kept lines already hold, so it receives nothing rather
    # than a negative target: (1 - 0.5 - 0.5) / 1 = 0.
    args = ({"A": 0.45, "B": 0.45, "C": 0.1}, {"A": 500, "B": 500}, {s: 10.0 for s in "ABC"}, 10_000.0)
    assert _plan(plan_orders(*args, band_relative=0.3)) == [("C", 100)]
    assert plan_orders(*args, band_relative=0.3, redistribute_residual=True) == []


# Four lines of 25 % at 10.0 out of 10 000. A and B are 700 below their 2 500,
# C 600 below: all three kept by a 750 band. D is an entry and the only line
# that trades: it would receive the whole 2 000 residual, scale 1.8 (#31150).
_ONE_ENTRY = ({"A": 0.25, "B": 0.25, "C": 0.25, "D": 0.25}, {"A": 180, "B": 180, "C": 190},
              {s: 10.0 for s in "ABCD"}, 10_000.0)


@pytest.mark.parametrize("kw, capped", [
    ({"band_relative": 0.3}, 325),               # 2 500 + 0.3 x 2 500
    ({"band": 0.08}, 330),                       # 2 500 + 0.08 x 10 000
    ({"band": 0.08, "band_relative": 0.3}, 330),  # the larger tolerance
])
def test_the_bounded_residual_stops_at_the_edge_of_the_line_band(kw, capped):
    assert _plan(plan_orders(*_ONE_ENTRY, **kw)) == [("D", 250)]
    assert _plan(plan_orders(*_ONE_ENTRY, redistribute_residual=True, **kw)) == [("D", 450)]
    orders = plan_orders(*_ONE_ENTRY, redistribute_residual=True, bound_residual=True, **kw)
    assert _plan(orders) == [("D", capped)]
    assert orders[0].target_weight == pytest.approx(capped / 1_000)


def test_the_bound_leaves_a_residual_under_the_edge_unchanged():
    # In _FOUR the kept lines leave -100: scale 0.98, below the edge. The bound
    # caps a boost, it never touches a scale below 1.
    unbounded = plan_orders(*_FOUR, band_relative=0.3, redistribute_residual=True)
    assert plan_orders(*_FOUR, band_relative=0.3, redistribute_residual=True,
                       bound_residual=True) == unbounded


@pytest.mark.parametrize("kw", [{}, {"band": 0.0, "band_relative": 0.0}, {"min_notional": 500.0}])
def test_without_a_band_the_bounded_residual_changes_nothing(kw):
    assert plan_orders(*_ONE_ENTRY, redistribute_residual=True, bound_residual=True,
                       **kw) == plan_orders(*_ONE_ENTRY, **kw)


def test_the_bound_alone_is_refused():
    with pytest.raises(ValueError, match="bound_residual requires redistribute_residual"):
        plan_orders(*_FOUR, band_relative=0.3, bound_residual=True)


def test_plan_keeps_a_cash_reserve_for_fees():
    orders = plan_orders({"A": 1.0}, {}, {"A": 10.0}, equity=1000.0, cash_reserve=0.01)
    assert orders[0].quantity == 99
    assert orders[0].notional <= 1000.0 * 0.99


def test_plan_refuses_to_plan_without_a_price():
    with pytest.raises(ValueError, match="no usable price for B"):
        plan_orders({"A": 0.5}, {"B": 3}, {"A": 10.0}, equity=1000.0)


# -- cash feasibility (#19113) ------------------------------------------------

# A is held above its target by less than the 5 % band: its sell is skipped,
# while C, absent, is bought. Without the cash, the plan buys more than it has.
OVER = dict(target_weights={"A": 0.45, "B": 0.25, "C": 0.30}, positions={"A": 48, "B": 48},
            prices={"A": 100.0, "B": 100.0, "C": 100.0}, equity=10_000.0)
OVER_CASH = 10_000.0 - 96 * 100.0  # 400


def _spend(orders):
    buys = sum(o.notional for o in orders if o.quantity > 0)
    sells = sum(o.notional for o in orders if o.quantity < 0)
    return buys - sells


def test_the_band_alone_lets_the_buys_exceed_the_cash():
    orders = plan_orders(**OVER, band=0.05, cash_reserve=0.002)
    assert [(o.symbol, o.quantity) for o in orders] == [("B", -24), ("C", 29)]
    assert _spend(orders) == pytest.approx(500.0)  # 100 more than the 400 of cash


def test_cash_releases_the_skipped_sell_before_touching_the_buys():
    orders = plan_orders(**OVER, band=0.05, cash_reserve=0.002, cash=OVER_CASH)
    assert [(o.symbol, o.quantity) for o in orders] == [("A", -4), ("B", -24), ("C", 29)]
    assert _spend(orders) <= OVER_CASH - 0.002 * 10_000.0


def test_cash_scales_the_buys_when_no_sell_is_released():
    orders = plan_orders(**OVER, band=0.05, cash_reserve=0.002, cash=OVER_CASH,
                         release_skipped_sells=False)
    # 2 400 of sells + 400 of cash - 20 of reserve = 2 780: 27 shares of C
    assert [(o.symbol, o.quantity) for o in orders] == [("B", -24), ("C", 27)]
    assert _spend(orders) <= OVER_CASH - 20.0


def test_a_plan_that_fits_is_left_unchanged_by_the_cash():
    kw = dict(target_weights={"A": 0.5, "B": 0.3}, positions={"A": 10}, prices={"A": 50.0, "B": 20.0},
              equity=1_000.0, band=0.03, cash_reserve=0.01)
    assert plan_orders(**kw, cash=500.0) == plan_orders(**kw)


def test_a_sell_under_the_minimum_notional_is_not_released():
    # A's skipped sell is worth 400, under a 500 minimum: only the scaling is left.
    orders = plan_orders(**OVER, band=0.05, min_notional=500.0, cash_reserve=0.002, cash=OVER_CASH)
    assert [o.symbol for o in orders if o.quantity < 0] == ["B"]
    assert _spend(orders) <= OVER_CASH - 20.0


def test_scaled_buys_are_rounded_down_and_tiny_ones_dropped():
    from paper_harness.rebalance import OrderIntent
    buys = [OrderIntent("X", 10, 100.0, 0.0, 0.1), OrderIntent("Y", 3, 30.0, 0.0, 0.01)]
    # 1 090 of buys for 545 available: factor 0.5 -> X 5, Y 1 (45 < 50, dropped)
    kept = fit_to_cash(buys, available=545.0, min_notional=50.0)
    assert [(o.symbol, o.quantity) for o in kept] == [("X", 5)]


def test_no_cash_left_keeps_the_sells_and_drops_every_buy():
    orders = plan_orders(**OVER, band=0.0, cash_reserve=0.002, cash=-3_000.0)
    assert all(o.quantity < 0 for o in orders)


def _worst_case(symbol, quantity, price):
    # fill at 0.5 % against us, commission max(3, 0.05 %): what a collared limit costs
    value = abs(quantity) * price * (1.005 if quantity > 0 else 0.995)
    commission = max(3.0, 0.0005 * value)
    return value + commission if quantity > 0 else -(value - commission)


def test_scaled_buys_fit_the_worst_case_including_a_minimum_commission():
    from paper_harness.rebalance import OrderIntent
    buys = [OrderIntent("A", 1_000, 1.0, 0.0, 0.5), OrderIntent("B", 1_000, 1.0, 0.0, 0.5)]
    # Worst case 1 008 per buy, 2 016 in all, for 1 008 available: the factor 0.5
    # gives 500 + 500, whose worst case is 1 011 -- the two 3-unit minimums do not
    # scale. The largest buy then loses one share at a time (#29755).
    kept = fit_to_cash(buys, available=1_008.0, cash_need=_worst_case)
    assert [(o.symbol, o.quantity) for o in kept] == [("A", 499), ("B", 498)]
    assert sum(_worst_case(o.symbol, o.quantity, o.price) for o in kept) <= 1_008.0
    # without a cash need, the value at the reference: 504 + 504 = 1 008 fits
    assert [o.quantity for o in fit_to_cash(buys, available=1_008.0)] == [504, 504]


def test_plan_orders_sizes_on_the_cash_need_it_is_given():
    kw = dict(target_weights={"A": 0.5, "B": 0.5}, positions={}, prices={"A": 1.0, "B": 1.0},
              equity=2_000.0, cash_reserve=0.002, cash=2_000.0)
    at_reference = plan_orders(**kw)
    worst = plan_orders(**kw, cash_need=_worst_case)
    assert sum(o.notional for o in at_reference) == pytest.approx(1_996.0)
    assert sum(_worst_case(o.symbol, o.quantity, o.price) for o in worst) <= 2_000.0 - 4.0
    assert sum(_worst_case(o.symbol, o.quantity, o.price) for o in at_reference) > 2_000.0
