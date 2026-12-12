"""Tests for league_r2_variants.py — stock-only variants of the R2 sleeves (#31438).

Synthetic series only, no network, plus one test that checks the pre-registered constants
against the committed member list. The decisive tests are the fail-closed check of the
frozen basket, `test_scaled_variant_keeps_sharpe_and_correlation` (the deduction behind the
`deduced` block) and the receivability tests.
"""

from __future__ import annotations

import datetime as dt

import numpy as np
import pytest

import league_correlation as lc
import league_r2_variants as rv
import league_relegation as lr

START = "2010-01-01"  # un vendredi


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _league(n: int = 12, n_weeks: int = 320, seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    weeks = _weeks(n_weeks)
    return {f"s{i:02d}": {w: 0.0005 * i + 0.01 * float(rng.standard_normal())
                          for w in weeks} for i in range(n)}


def _frozen(returns: dict[str, dict[str, float]], size: int = 10) -> tuple[str, tuple[str, ...]]:
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    return panel.weeks[-1], tuple(sorted(lr.decide(panel, size=size)["holdings"]))


def _noise(weeks: list[str], seed: int, scale: float = 0.01) -> dict[str, float]:
    rng = np.random.default_rng(seed)
    return {w: 0.001 + scale * float(rng.standard_normal()) for w in weeks}


def _variant(ident: str, parent: str, weight: float = 0.8, **extra) -> dict:
    return {"id": ident, "parent": parent, "trace": f"t/{ident}", "stock_weight": weight,
            **extra}


@pytest.fixture
def league():
    returns = _league()
    frozen = _frozen(returns)
    return returns, frozen


def _parent_in_basket(frozen) -> str:
    return frozen[1][-1]


def test_annual_return_compounds_weekly_returns():
    assert rv.annual_return([0.01] * 52) == pytest.approx(1.01 ** 52 - 1)
    assert rv.annual_return([0.01] * 104) == pytest.approx(1.01 ** 52 - 1)
    assert rv.annual_return([]) == 0.0


def test_tbill_share_reads_log_lines(tmp_path):
    log = tmp_path / "logs.txt"
    log.write_text("stocks 2020-01-03 stress=0 n1=3 n2=2 n3=1 tbill=0.20\n"
                   "unrelated line\n"
                   "stocks775 2020-01-10 tbill=0.40\n", encoding="utf-8")
    assert rv.tbill_share(log) == {"mean": pytest.approx(0.30), "n": 2,
                                   "first": "2020-01-03", "last": "2020-01-10"}


def test_tbill_share_keeps_the_rebalances_in_force_in_the_window(tmp_path):
    log = tmp_path / "logs.txt"
    log.write_text("2018-01-02 09:10:00 stocks 2018-01-02 tbill=0.90\n"
                   "2018-02-01 09:10:00 stocks 2018-02-01 tbill=0.10\n"
                   "2018-03-01 09:10:00 stocks 2018-03-01 tbill=0.30\n"
                   "2018-04-02 09:10:00 stocks 2018-04-02 tbill=0.50\n"
                   "2018-05-01 09:10:00 stocks 2018-05-01 tbill=0.70\n", encoding="utf-8")
    share = rv.tbill_share(log, "2018-02-16", "2018-04-02")
    assert share == {"mean": pytest.approx(0.30), "n": 3,
                     "first": "2018-02-01", "last": "2018-04-02"}
    assert rv.tbill_share(log, "2019-01-04", "2019-06-28")["first"] == "2018-05-01"
    assert rv.tbill_share(log, "2017-01-06", "2017-06-30") is None


def test_tbill_share_absent_or_empty_log_is_not_measured(tmp_path):
    assert rv.tbill_share(tmp_path / "missing.txt") is None
    empty = tmp_path / "logs.txt"
    empty.write_text("no share here\n", encoding="utf-8")
    assert rv.tbill_share(empty) is None


@pytest.mark.parametrize("variants,match", [
    ([_variant("a", "p"), _variant("a", "q")], "duplicate"),
    ([_variant("a", "p", weight=0.0)], "stock_weight"),
    ([_variant("a", "p", weight=1.2)], "stock_weight"),
    ([{"id": "a", "parent": "p", "trace": "t"}], "missing stock_weight"),
])
def test_check_variants_rejects(variants, match):
    with pytest.raises(ValueError, match=match):
        rv.check_variants(variants)


def test_reference_basket_drift_is_refused(league):
    returns, (week, basket) = league
    outsider = next(m for m in sorted(returns) if m not in basket)
    drifted = (week, tuple(sorted(basket[1:] + (outsider,))))
    variants = [_variant("v", basket[0])]
    vr = {"v": dict(returns[basket[0]])}
    with pytest.raises(ValueError, match="drifted"):
        rv.measure(returns, vr, variants, frozen=drifted)
    with pytest.raises(ValueError, match="drifted"):
        rv.measure(returns, vr, variants, frozen=("2001-01-05", basket))


def test_variant_must_cover_the_common_window(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    short = dict(list(returns[parent].items())[10:])
    with pytest.raises(ValueError, match="does not cover"):
        rv.measure(returns, {"v": short}, [_variant("v", parent)], frozen=frozen)
    with pytest.raises(ValueError, match="does not cover"):
        rv.measure(returns, {}, [_variant("v", parent)], frozen=frozen)


def test_parent_outside_pool_and_id_clash_are_refused(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    with pytest.raises(ValueError, match="not in the pool"):
        rv.measure(returns, {"v": dict(returns[parent])}, [_variant("v", "ghost")],
                   frozen=frozen)
    with pytest.raises(ValueError, match="collide"):
        rv.measure(returns, {parent: dict(returns[parent])}, [_variant(parent, parent)],
                   frozen=frozen)


def test_scaled_variant_keeps_sharpe_and_correlation(league):
    """La série au poids w a le Sharpe et les corrélations de la série pleine."""
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    full = {w: r for w, r in returns[parent].items()}
    half = {w: 0.5 * r for w, r in full.items()}
    res = rv.measure(returns, {"full": full, "half": half},
                     [_variant("full", parent), _variant("half", parent)], frozen=frozen)
    a, b = res["rows"]
    assert a["corr_parent"] == pytest.approx(1.0)
    assert a["sharpe_gap"] == pytest.approx(0.0, abs=1e-12)
    assert b["sharpe_window"] == pytest.approx(a["sharpe_window"])
    assert b["corr_max"] == pytest.approx(a["corr_max"])
    assert b["corr_mean"] == pytest.approx(a["corr_mean"])
    assert b["max_drawdown"] < a["max_drawdown"]


def test_parent_is_excluded_from_the_basket_comparison(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    res = rv.measure(returns, {"v": dict(returns[parent])}, [_variant("v", parent)],
                     frozen=frozen)
    row = res["rows"][0]
    assert row["parent_in_basket"] is True
    assert row["corr_total"] == len(frozen[1]) - 1
    assert row["corr_argmax"] != parent
    assert row["corr_max"] < 0.99


def test_parent_outside_basket_compares_to_the_full_basket(league):
    returns, frozen = league
    outsider = next(m for m in sorted(returns) if m not in frozen[1])
    res = rv.measure(returns, {"v": dict(returns[outsider])}, [_variant("v", outsider)],
                     frozen=frozen)
    row = res["rows"][0]
    assert row["parent_in_basket"] is False
    assert row["corr_total"] == len(frozen[1])


def test_independent_variant_is_receivable(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    res = rv.measure(returns, {"v": _noise(_weeks(320), seed=99)}, [_variant("v", parent)],
                     frozen=frozen)
    row = res["rows"][0]
    assert row["corr_coverage"] == 1.0
    assert row["corr_max"] <= lc.ENTRY_MAX_CORR
    assert row["receivable"] is True
    assert row["position"] == f"sous {lc.ENTRY_MAX_CORR:g}"


def test_copy_of_a_basket_member_is_not_receivable(league):
    returns, frozen = league
    parent, twin = frozen[1][-1], frozen[1][0]
    res = rv.measure(returns, {"v": dict(returns[twin])}, [_variant("v", parent)],
                     frozen=frozen)
    row = res["rows"][0]
    assert row["corr_argmax"] == twin
    assert row["corr_max"] == pytest.approx(1.0)
    assert row["receivable"] is False


def test_end_doubt_after_window_keeps_the_verdict(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    end = frozen[0]
    later = (dt.date.fromisoformat(end) + dt.timedelta(days=90)).isoformat()
    res = rv.measure(returns, {"v": _noise(_weeks(320), seed=99)},
                     [_variant("v", parent, end_doubt=later)], frozen=frozen)
    row = res["rows"][0]
    assert row["withheld"] is False
    assert row["receivable"] is True
    assert f"publication de la séance du {later}" in rv.report(res)


def test_end_doubt_inside_window_withholds_the_verdict(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    res = rv.measure(returns, {"v": _noise(_weeks(320), seed=99)},
                     [_variant("v", parent, end_doubt=frozen[0])], frozen=frozen)
    row = res["rows"][0]
    assert row["withheld"] is True
    assert row["receivable"] is None
    assert f"retenue (doute du {frozen[0]})" in rv.report(res)


def test_deduced_block_uses_the_scaled_series(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    series = _noise(_weeks(320), seed=7, scale=0.02)
    res = rv.measure(returns, {"v": series}, [_variant("v", parent, weight=0.5)],
                     frozen=frozen, tbill={"v": {"mean": 0.25, "n": 4}})
    row = res["rows"][0]
    start, end = res["window"]["start"], res["window"]["end"]
    x = np.array([series[w] for w in sorted(series) if start <= w <= end])
    assert row["deduced"]["annual_return"] == pytest.approx(rv.annual_return(0.5 * x))
    assert row["deduced"]["max_drawdown"] < row["max_drawdown"]
    text = rv.report(res)
    assert "**déduites**" in text
    assert "25.0% (4 rééquilibrages" in text


def test_missing_week_inside_window_is_counted(league):
    returns, frozen = league
    parent = _parent_in_basket(frozen)
    series = _noise(_weeks(320), seed=3)
    series.pop(_weeks(320)[150])
    res = rv.measure(returns, {"v": series}, [_variant("v", parent)], frozen=frozen)
    assert res["rows"][0]["missing_weeks"] == 1


def test_pre_registered_constants_match_the_member_list():
    rv.check_variants(rv.VARIANTS)
    members = {m["id"]: m for m in lc.load_members(lc.MEMBERS)}
    assert len(rv.FROZEN_BASKET) == len(set(rv.FROZEN_BASKET)) == lr.PRIMARY_M
    assert set(rv.FROZEN_BASKET) <= set(members)
    for v in rv.VARIANTS:
        assert members[v["parent"]]["role"] == "candidate"
        assert v["id"] not in members
    assert [v["stock_weight"] for v in rv.VARIANTS] == [0.85, 0.75, 0.55]
    assert dt.date.fromisoformat(rv.FROZEN_WEEK).weekday() == 4
