"""Tests for league_routability.py — routability of league sleeves on a QC stock node (#31400).

Synthetic series only, no network, plus one test that reads the committed manifest
against the committed member list (coverage and evidence format). The decisive tests are
`test_route_class_rule` (the pre-registered class table), the fail-closed tests on the
manifest, and `test_rank_orders_by_class_then_window_sharpe`.
"""

from __future__ import annotations

import datetime as dt
import json

import numpy as np
import pytest

import league_correlation as lc
import league_relegation as lr
import league_routability as rt

START = "2010-01-01"  # un vendredi


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _entry(ident: str, instruments: str = "US_STOCKS", short: bool = False,
           borrowing: bool = False, **extra) -> dict:
    return {"id": ident, "source": f"{ident}/main.py", "instruments": instruments,
            "instruments_evidence": [f"{ident}/main.py:10 add_equity"],
            "short": short, "short_evidence": [f"{ident}/main.py:20 set_holdings >= 0"],
            "borrowing": borrowing, "borrowing_evidence": [f"{ident}/main.py:30 no leverage"],
            **extra}


def _returns(n: int, n_weeks: int = 320, seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    weeks = _weeks(n_weeks)
    return {f"s{i:02d}": {w: 0.0005 * i + 0.01 * float(rng.standard_normal())
                          for w in weeks} for i in range(n)}


@pytest.mark.parametrize("instruments,short,borrowing,expected", [
    ("US_STOCKS", False, False, "R1"),
    ("MIXED_STOCKS_ETF", False, False, "R2"),
    ("US_ETF", False, False, "R3"),
    ("CRYPTO", False, False, "R3"),
    ("FUTURES", False, False, "R3"),
    ("FOREX", False, False, "R3"),
    ("UCITS_OR_NON_US", False, False, "R3"),
    ("OTHER", False, False, "R3"),
    ("US_STOCKS", True, False, "R0"),
    ("US_STOCKS", False, True, "R0"),
    ("MIXED_STOCKS_ETF", True, False, "R0"),
    ("US_ETF", False, True, "R0"),
])
def test_route_class_rule(instruments, short, borrowing, expected):
    assert rt.route_class(_entry("x", instruments, short, borrowing)) == expected


def test_daily_leveraged_product_is_not_borrowing():
    e = _entry("x", "US_ETF", daily_leveraged_product=True)
    rt.validate_entry(e)
    assert rt.route_class(e) == "R3"


@pytest.mark.parametrize("mutate,match", [
    (lambda e: e.pop("id"), "without id"),
    (lambda e: e.update(source=""), "source"),
    (lambda e: e.update(instruments="ETF"), "instruments must be"),
    (lambda e: e.update(short="no"), "short must be a boolean"),
    (lambda e: e.update(borrowing=None), "borrowing must be a boolean"),
    (lambda e: e.update(short_evidence=[]), "short_evidence"),
    (lambda e: e.pop("borrowing_evidence"), "borrowing_evidence"),
    (lambda e: e.update(instruments_evidence=["main.py add_equity"]), "file:line"),
    (lambda e: e.update(instruments_evidence=[":12 x"]), "file:line"),
    (lambda e: e.update(short_evidence=[12]), "file:line"),
])
def test_validate_entry_fails_closed(mutate, match):
    e = _entry("x")
    mutate(e)
    with pytest.raises(ValueError, match=match):
        rt.validate_entry(e)


def test_evidence_accepts_line_ranges_and_paths():
    rt.validate_entry(_entry("x", instruments_evidence=["a/b c/main.py:12-18 universe"]))


def test_load_manifest_rejects_duplicates(tmp_path):
    p = tmp_path / "m.json"
    p.write_text(json.dumps({"pockets": [_entry("a"), _entry("a")]}), encoding="utf-8")
    with pytest.raises(ValueError, match="duplicate"):
        rt.load_manifest(p)


def test_check_coverage_both_directions():
    manifest = {"a": _entry("a"), "b": _entry("b")}
    rt.check_coverage(manifest, ["a", "b"])
    with pytest.raises(ValueError, match="without a manifest entry"):
        rt.check_coverage(manifest, ["a", "b", "c"])
    with pytest.raises(ValueError, match="without a candidate pocket"):
        rt.check_coverage(manifest, ["a"])


def test_max_drawdown_compounds():
    assert rt.max_drawdown([0.1, -0.5, 0.2]) == pytest.approx(0.5)
    assert rt.max_drawdown([-0.1, -0.1]) == pytest.approx(1 - 0.81)
    assert rt.max_drawdown([0.01, 0.02]) == 0.0
    assert rt.max_drawdown([]) == 0.0


def test_pearson_common_uses_only_shared_weeks_in_window():
    weeks = _weeks(10)
    a = {w: float(i) for i, w in enumerate(weeks)}
    b = {w: float(i) for i, w in enumerate(weeks) if i % 2 == 0}
    b[weeks[9]] = -100.0  # hors fenêtre : ignorée
    rho, n = rt.pearson_common(a, b, weeks[0], weeks[8])
    assert n == 5 and rho == pytest.approx(1.0)
    assert rt.pearson_common(a, {w: 1.0 for w in weeks}, weeks[0], weeks[8])[0] is None


def test_basket_correlation_excludes_self_and_reports_argmax():
    weeks = _weeks(30)
    rng = np.random.default_rng(1)
    base = {w: float(rng.standard_normal()) for w in weeks}
    twin = {w: v + 0.01 * float(rng.standard_normal()) for w, v in base.items()}
    other = {w: float(rng.standard_normal()) for w in weeks}
    returns = {"m": base, "twin": twin, "other": other}
    res = rt.basket_correlation(returns, "m", ["m", "twin", "other"], weeks[0], weeks[-1])
    assert res["n"] == 2 and res["argmax"] == "twin" and res["max"] > 0.99
    assert res["total"] == 2 and res["coverage"] == 1.0 and res["unmeasured"] == []
    assert res["mean"] == pytest.approx((res["max"] + rt.pearson_common(
        base, other, weeks[0], weeks[-1])[0]) / 2)


def test_basket_correlation_reports_unmeasured_pairs_and_coverage():
    weeks = _weeks(30)
    rng = np.random.default_rng(2)
    member = {w: float(rng.standard_normal()) for w in weeks}
    known = {w: float(rng.standard_normal()) for w in weeks}
    flat = {w: 0.0 for w in weeks}                  # écart-type nul : non mesurée
    short = {w: 1.0 for w in weeks[:2]}             # deux semaines communes : non mesurée
    returns = {"m": member, "known": known, "flat": flat, "short": short}
    res = rt.basket_correlation(returns, "m", ["m", "known", "flat", "short"],
                                weeks[0], weeks[-1])
    assert res["n"] == 1 and res["total"] == 3
    assert res["coverage"] == pytest.approx(1 / 3)
    assert res["unmeasured"] == ["flat", "short"]
    assert res["argmax"] == "known" and res["mean"] == res["max"]
    none = rt.basket_correlation({"m": member, "flat": flat}, "m", ["m", "flat"],
                                 weeks[0], weeks[-1])
    assert none["max"] is None and none["coverage"] == 0.0 and none["unmeasured"] == ["flat"]
    alone = rt.basket_correlation({"m": member}, "m", ["m"], weeks[0], weeks[-1])
    assert alone["total"] == 0 and alone["coverage"] is None


def test_threshold_position_inclusive():
    assert rt.threshold_position(0.7) == "sous 0.7"
    assert rt.threshold_position(0.71) == "au-dessus de 0.7"
    assert rt.threshold_position(None) == "non mesurée"


def test_threshold_position_partial_coverage():
    assert rt.threshold_position(0.2, n=9, total=9) == "sous 0.7"
    assert rt.threshold_position(0.2, n=1, total=9) == "non prouvée sous 0.7 (1/9 paires)"
    # au-dessus, une seule paire mesurée suffit à le prouver
    assert rt.threshold_position(0.9, n=1, total=9) == "au-dessus de 0.7 (1/9 paires)"


def _row(ident: str, cls: str = "R1", in_basket: bool = False,
         corr_max: float | None = 0.1, coverage: float | None = 1.0) -> dict:
    return {"id": ident, "class": cls, "in_basket": in_basket, "corr_max": corr_max,
            "corr_coverage": coverage}


def test_receivable_split_requires_full_coverage():
    rows = [_row("full"), _row("partial", coverage=0.5), _row("r2", "R2"),
            _row("above", corr_max=0.8), _row("above_partial", corr_max=0.8, coverage=0.1),
            _row("unmeasured", corr_max=None, coverage=0.0), _row("r3", "R3"),
            _row("r0", "R0"), _row("held", in_basket=True), _row("edge", corr_max=0.7),
            _row("no_pairs", coverage=None)]
    proven, unproven = rt.receivable_split(rows)
    assert proven == ["full", "r2", "edge"]
    assert unproven == ["partial", "no_pairs"]
    assert rt.MIN_CORR_COVERAGE == 1.0
    # un seuil de couverture abaissé admet la poche partielle, jamais une au-dessus du seuil
    assert rt.receivable_split(rows, min_coverage=0.5)[0] == ["full", "partial", "r2", "edge"]


def test_rank_refuses_receivable_on_partially_unmeasured_basket(monkeypatch):
    """Un challenger dont une seule paire au panier est mesurée n'est pas recevable."""
    returns = _returns(14, seed=5)
    manifest = {k: _entry(k) for k in returns}
    base = rt.rank(returns, manifest, size=10)
    assert base["receivable"] and base["unproven"] == []
    target = base["receivable"][0]
    keep = base["basket"][0]
    real = rt.pearson_common

    def masked(a, b, start, end):
        # paires de `target` mesurées seulement avec la première poche du panier
        if a is returns[target] and b is not returns[keep]:
            return None, 0
        return real(a, b, start, end)

    monkeypatch.setattr(rt, "pearson_common", masked)
    res = rt.rank(returns, manifest, size=10)
    row = next(r for r in res["rows"] if r["id"] == target)
    assert row["corr_n"] == 1 and row["corr_total"] == 10
    assert row["corr_coverage"] == pytest.approx(0.1)
    assert len(row["corr_unmeasured"]) == 9 and keep not in row["corr_unmeasured"]
    assert row["corr_max"] is not None and row["corr_max"] <= lc.ENTRY_MAX_CORR
    assert target not in res["receivable"] and res["unproven"] == [target]
    assert row["position"] == "non prouvée sous 0.7 (1/10 paires)"
    assert "non prouvés) : `" + target + "`" in rt.report(res)


def test_rank_orders_by_class_then_window_sharpe():
    returns = _returns(14)
    kinds = ["US_STOCKS"] * 6 + ["MIXED_STOCKS_ETF"] * 3 + ["US_ETF"] * 3 + ["US_STOCKS"] * 2
    manifest = {f"s{i:02d}": _entry(f"s{i:02d}", kinds[i], short=i >= 12)
                for i in range(14)}
    res = rt.rank(returns, manifest, size=10)
    classes = [r["class"] for r in res["rows"]]
    assert classes == sorted(classes, key=rt.CLASS_ORDER.index)
    assert res["counts"] == {"R1": 6, "R2": 3, "R3": 3, "R0": 2}
    for c in rt.CLASS_ORDER:
        sh = [r["sharpe_window"] for r in res["rows"] if r["class"] == c]
        assert sh == sorted(sh, reverse=True)
    assert len(res["basket"]) == 10
    assert sum(r["in_basket"] for r in res["rows"]) == 10
    assert res["basket_r1"] == sum(r["in_basket"] and r["class"] == "R1" for r in res["rows"])


def test_rank_basket_is_decide_initial_selection():
    returns = _returns(14, seed=3)
    manifest = {k: _entry(k) for k in returns}
    res = rt.rank(returns, manifest, size=10)
    start, end, pool = lr.common_window(returns)
    expected = sorted(lr.decide(lr.build_panel(returns, pool, start, end), size=10)["holdings"])
    assert res["basket"] == expected
    for r in res["rows"]:
        assert r["corr_n"] == r["corr_total"] == (9 if r["in_basket"] else 10)


def test_receivable_are_r1_r2_outside_basket_under_threshold():
    returns = _returns(14, seed=5)
    kinds = ["US_STOCKS"] * 7 + ["MIXED_STOCKS_ETF"] * 4 + ["CRYPTO"] * 3
    manifest = {f"s{i:02d}": _entry(f"s{i:02d}", kinds[i]) for i in range(14)}
    res = rt.rank(returns, manifest, size=10)
    rows = {r["id"]: r for r in res["rows"]}
    for m in res["receivable"]:
        r = rows[m]
        assert r["class"] in ("R1", "R2") and not r["in_basket"]
        assert r["corr_max"] <= lc.ENTRY_MAX_CORR
        assert r["corr_coverage"] >= rt.MIN_CORR_COVERAGE and r["corr_unmeasured"] == []
    for m, r in rows.items():
        if r["class"] == "R3":
            assert m not in res["receivable"]


def test_rank_refuses_incomplete_manifest():
    returns = _returns(12)
    manifest = {k: _entry(k) for k in list(returns)[:-1]}
    with pytest.raises(ValueError, match="without a manifest entry"):
        rt.rank(returns, manifest, size=10)


def test_rank_refuses_pocket_outside_pool():
    returns = _returns(12)
    returns["short_life"] = {w: 0.0 for w in _weeks(50)}
    manifest = {k: _entry(k) for k in returns}
    with pytest.raises(ValueError, match="outside the common window pool"):
        rt.rank(returns, manifest, size=10)


def test_report_lists_every_row_and_counts():
    returns = _returns(12)
    manifest = {k: _entry(k, short=(k == "s00")) for k in returns}
    out = rt.report(rt.rank(returns, manifest, size=10))
    for k in returns:
        assert f"`{k}`" in out
    assert "R0 1" in out and "court" in out


def test_committed_manifest_covers_league_candidates():
    """Le manifeste committé couvre exactement les poches candidates QC de la ligue."""
    manifest = rt.load_manifest()
    ids = [m["id"] for m in lc.load_members()
           if m["role"] == "candidate" and m.get("kind", "qc") == "qc"]
    rt.check_coverage(manifest, ids)
