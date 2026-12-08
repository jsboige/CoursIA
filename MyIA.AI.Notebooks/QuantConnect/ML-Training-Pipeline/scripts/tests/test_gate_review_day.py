"""Tests for gate_review_day.py — review-day luck of BitcoinRegimeGate-QC (#31049).

Synthetic shadow charts only, no network: the metrics are those of strategy_metrics, the
tranche is the equal-weight average of normalised curves (bounded by its members), the
family statistics and the pre-registered reading grid follow #31049, and an end-to-end run
on eleven synthetic arms produces every block of the report.
"""

from __future__ import annotations

import datetime as dt
import json
import statistics

import numpy as np
import pytest

import gate_review_day as g
from strategy_metrics import cagr_of_equity, max_drawdown_of_equity, sharpe


def _sessions(n: int, start: str = "2020-01-06") -> list[str]:
    d, out = dt.date.fromisoformat(start), []
    while len(out) < n:
        if d.weekday() < 5:
            out.append(d.isoformat())
        d += dt.timedelta(days=1)
    return out


def _chart(dates: list[str], values) -> dict:
    """Shadow chart e0..e4, one close per session at 16:00 New York (21:00 UTC)."""
    series = {f"e{k}": {"name": f"e{k}", "values": []} for k in range(5)}
    for i, (d, v) in enumerate(zip(dates, values)):
        ts = int(dt.datetime.fromisoformat(d + "T21:00:00+00:00").timestamp())
        series[f"e{i % 5}"]["values"].append([ts, float(v)])
    return {"name": "shadow", "series": series}


def test_curve_metrics_match_strategy_metrics():
    dates = _sessions(300)
    rng = np.random.default_rng(31049)
    e = 100000 * np.cumprod(1 + rng.normal(0.0005, 0.01, 300))
    m = g.curve_metrics(dates, e)
    r = e[1:] / e[:-1] - 1
    years = (dt.date.fromisoformat(dates[-1]) - dt.date.fromisoformat(dates[0])).days / 365.25
    assert m["sessions"] == 299
    assert m["sharpe"] == pytest.approx(float(sharpe(r)), abs=1e-12)
    assert m["cagr"] == pytest.approx(cagr_of_equity(e, years), abs=1e-12)
    assert m["max_drawdown"] == pytest.approx(max_drawdown_of_equity(e), abs=1e-12)


def test_tranche_of_identical_curves_is_the_curve():
    e = np.array([100.0, 110.0, 99.0, 120.0])
    assert np.allclose(g.tranche([e, e * 3, e * 0.5]), e / 100.0)


def test_tranche_final_value_between_members():
    rng = np.random.default_rng(7)
    curves = [np.cumprod(1 + rng.normal(0, 0.02, 200)) for _ in range(5)]
    t = g.tranche(curves)
    finals = [c[-1] / c[0] for c in curves]
    assert min(finals) <= t[-1] <= max(finals)
    assert t[-1] == pytest.approx(np.mean(finals), abs=1e-12)


def test_align_keeps_common_sessions_only():
    d = _sessions(6)
    curves = {"a": (d, [1, 2, 3, 4, 5, 6]), "b": (d[1:], [20, 30, 40, 50, 60])}
    common, eq = g.align(curves)
    assert common == d[1:]
    assert list(eq["a"]) == [2, 3, 4, 5, 6] and list(eq["b"]) == [20, 30, 40, 50, 60]


def test_family_stats_by_hand():
    per = {f"w{j}": {"cagr": c, "sharpe": s, "max_drawdown": dd}
           for j, (c, s, dd) in enumerate([(0.10, 1.0, -0.20), (0.14, 1.2, -0.15),
                                           (0.12, 1.1, -0.30), (0.11, 0.9, -0.18),
                                           (0.13, 1.3, -0.16)])}
    f = g.family_stats(per)
    assert f["cagr"]["range"] == pytest.approx(0.04)
    assert f["cagr"]["stdev"] == pytest.approx(statistics.stdev([0.10, 0.14, 0.12, 0.11, 0.13]))
    assert f["cagr"]["median"] == pytest.approx(0.12)
    assert f["worst_cagr_arm"] == "w0"
    assert f["worst_maxdd_arm"] == "w2"
    assert f["max_drawdown"]["min"] == pytest.approx(-0.30)


def _fam(cagr_min, cagr_max, dd_min, median=None):
    return {"cagr": {"range": cagr_max - cagr_min, "median": median or (cagr_min + cagr_max) / 2},
            "max_drawdown": {"min": dd_min}}


def test_verdicts_grid():
    weekly = _fam(0.10, 0.13, -0.30, median=0.115)
    exits = _fam(0.11, 0.12, -0.25)
    v = g.verdicts(weekly, exits, {"cagr": 0.118, "max_drawdown": -0.20})
    assert v["H1"] == "CHANCE DU JOUR SENSIBLE"
    assert v["H2"] == "SORTIE QUOTIDIENNE RESSERRE"
    assert v["H3"] == "TRANCHES A LA MEDIANE"
    # Ecart sous le seuil, sortie plus large mais meilleure baisse, tranche loin de la mediane.
    weekly = _fam(0.10, 0.115, -0.30, median=0.11)
    exits = _fam(0.09, 0.12, -0.28)
    v = g.verdicts(weekly, exits, {"cagr": 0.125, "max_drawdown": -0.20})
    assert v["H1"] == "CHANCE DU JOUR FAIBLE"
    assert v["H2"] == "PARTIEL" and v["H2_better_maxdd"] and not v["H2_narrower"]
    assert v["H3"] == "ECART DECRIT"
    v = g.verdicts(weekly, _fam(0.08, 0.12, -0.35), {"cagr": 0.11, "max_drawdown": -0.31})
    assert v["H2"] == "SORTIE SANS EFFET"
    assert v["H3"] == "ECART DECRIT"           # tranche pire que le pire jour


def test_min_pairwise_corr_identical_is_one():
    e = np.cumprod(1 + np.random.default_rng(1).normal(0, 0.01, 50))
    c, pair = g.min_pairwise_corr({"w0": e, "w1": e * 2, "w2": e})
    assert c == pytest.approx(1.0)
    assert len(pair) == 2


def test_read_runtime_parses_fees_and_counts(tmp_path):
    fees = "2,408.42"           # format QC : signe, symbole, separateur de milliers
    raw = {"backtest": {"runtimeStatistics": {"Target switches": "134", "Daily exits": "9",
                                              "Fees": f"-${fees}"}}}
    (tmp_path / "backtest_raw.json").write_text(json.dumps(raw), encoding="utf-8")
    rt = g.read_runtime(tmp_path)
    assert rt == {"switches": 134, "daily_exits": 9, "fees": pytest.approx(0.0240842)}
    assert g.read_runtime(tmp_path / "absent") == {}


def test_measure_end_to_end(tmp_path):
    dates = _sessions(400)
    rng = np.random.default_rng(31049)
    base = rng.normal(0.0004, 0.01, 400)
    for k, arm in enumerate(g.ARMS):
        noise = rng.normal(0, 0.002, 400)
        e = 100000 * np.cumprod(1 + base + noise + 0.0001 * k)
        d = tmp_path / arm
        d.mkdir()
        (d / "chart.json").write_text(json.dumps(_chart(dates, e)), encoding="utf-8")
    res = g.measure(tmp_path)
    assert res["window"] == {"start": dates[0], "end": dates[-1], "sessions": 399}
    assert set(res["arms"]) == set(g.ARMS)
    w = res["weekly"]["cagr"]
    assert w["min"] <= res["tranche_weekly"]["cagr"] <= w["max"]
    assert set(res["verdicts"]) >= {"H1", "H2", "H3"}
    assert g.table(res).count("\n") == 2 + len(g.ARMS) + 2 - 1
    assert g.main(["--traces-root", str(tmp_path), "--json", str(tmp_path / "m.json")]) == 0
    assert json.loads((tmp_path / "m.json").read_text(encoding="utf-8"))["window"]["sessions"] == 399
