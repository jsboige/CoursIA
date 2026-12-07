"""Tests for shadow_emu_universe.py (#28996) on a synthetic holdings file, without network."""

from __future__ import annotations

import json

import numpy as np
import pandas as pd
import pytest

import shadow_emu_universe as eu
from shadow_emu_small_momentum import read_universe

D = "2026-12-01"


def _payload(rows: list[tuple], as_of: int = 20261130,
             dates: tuple[int, ...] = (20261130, 20261030, 20260930)) -> dict:
    """Holdings file of the issuer API: one parallel list per field."""
    fields = ("ticker", "issueName", "isin", "assetClass", "exchange", "countryOfRisk")
    points = {f: {"value": [r[i] for r in rows]} for i, f in enumerate(fields)}
    points["asOfDate"] = {"value": as_of}
    points["dateList"] = {"value": list(dates)}
    return {"componentsByNameMap": {"holdings": {"containersByNameMap": {"all": {
        "dataPointsByNameMap": points}}}}}


def _stock(i: int, exchange: str = "Nyse Euronext - Euronext Paris") -> tuple:
    return (f"T{i:03d}", f"Stock {i}", f"FR{i:010d}", "Equity", exchange, "France")


def _bars(first: str = "2025-01-02", value: float = 1e6, end: str = "2026-12-31") -> pd.DataFrame:
    idx = pd.bdate_range(first, end)
    return pd.DataFrame({"Close": np.full(len(idx), 10.0), "Volume": np.full(len(idx), value / 10)},
                        index=idx)


def _universe(n: int, value=lambda i: 1e6 + i) -> tuple[pd.DataFrame, dict]:
    source_date, lines = eu.read_holdings(_payload([_stock(i) for i in range(n)]))
    bars = {f"T{i:03d}.PA": _bars(value=value(i)) for i in range(n)}
    return eu.constitute(source_date, lines, bars, D)


def test_yahoo_symbol_maps_the_main_venue():
    assert eu.yahoo_symbol("SPIE", "Nyse Euronext - Euronext Paris") == "SPIE.PA"
    assert eu.yahoo_symbol("NDX1", "Xetra") == "NDX1.DE"
    assert eu.yahoo_symbol("ndx1", "Deutsche Boerse Xetra") == "NDX1.DE"
    assert eu.yahoo_symbol("KCR", "Nasdaq Omx Helsinki Ltd.") == "KCR.HE"
    assert eu.yahoo_symbol("AB 1", "Bolsa De Madrid") == "AB-1.MC"
    # a stock listed outside the venues of the procedure has no suffix
    assert eu.yahoo_symbol("XYZ", "NASDAQ") is None
    assert eu.yahoo_symbol("XYZ", None) is None
    assert eu.yahoo_symbol(None, "Xetra") is None


def test_every_suffix_of_the_procedure_has_a_venue():
    # #28996 : .PA .DE .AS .MI .MC .BR .HE .LS .VI .IR .AT
    assert set(eu.EXCHANGE_SUFFIX.values()) == {".PA", ".DE", ".AS", ".MI", ".MC", ".BR", ".HE",
                                                ".LS", ".VI", ".IR", ".AT"}


def test_source_version_is_the_last_session_before_d():
    dates = ["2026-11-26", "2026-10-30", "2026-09-30"]
    assert eu.source_version(dates, "2026-12-01") == "2026-11-26"
    assert eu.source_version(dates, "2026-11-02") == "2026-10-30"
    # D itself is excluded: the file of D is not before D
    assert eu.source_version(dates + ["2026-12-01"], "2026-12-01") == "2026-11-26"
    with pytest.raises(ValueError, match="of 2026-10-30, 20 days before"):
        eu.source_version(["2026-10-30"], "2026-11-19")
    with pytest.raises(ValueError, match="no holdings file published before D"):
        eu.source_version(["2026-12-02"], "2026-12-01")


def test_fetch_holdings_asks_for_the_version_before_d():
    asked = []
    latest = _payload([_stock(0)], as_of=20261203, dates=(20261203, 20261130, 20261030))
    month_end = _payload([_stock(0)], as_of=20261130, dates=(20261203, 20261130, 20261030))

    def download(url: str) -> dict:
        asked.append(url)
        return month_end if "asOfDate=20261130" in url else latest

    assert eu.read_holdings(eu.fetch_holdings(D, download))[0] == "2026-11-30"
    assert asked == [eu.holdings_url(), eu.holdings_url("2026-11-30")]


def test_fetch_holdings_refuses_another_version_than_asked():
    latest = _payload([_stock(0)], as_of=20261203, dates=(20261203, 20261130))
    with pytest.raises(ValueError, match="asked for the holdings file of 2026-11-30, got 2026-12-03"):
        eu.fetch_holdings(D, lambda url: latest)


def test_month_ends_before_counts_only_months_ended_before_d():
    idx = pd.bdate_range("2025-11-17", "2026-12-15")
    # November 2025 (partial, but ended) to November 2026: 13 months; December 2026 not ended
    assert eu.month_ends_before(idx, D) == 13
    assert eu.month_ends_before(pd.bdate_range("2025-12-01", "2026-12-15"), D) == 12


def test_month_ends_before_ignores_the_month_of_d_when_d_is_mid_month():
    # D on the 15th: December 2026 has closes before D but has not ended, it does not count
    idx = pd.bdate_range("2025-12-01", "2026-12-31")
    assert eu.month_ends_before(idx, "2026-12-15") == 12
    # a series that stops on the 10th of the month of D: same count
    assert eu.month_ends_before(idx[idx <= pd.Timestamp("2026-12-10")], "2026-12-15") == 12


def _ramp_bars(first: str = "2026-06-01", end: str = "2026-12-31") -> pd.DataFrame:
    """Traded value strictly increasing and convex in time: mean above median, every session distinct."""
    idx = pd.bdate_range(first, end)
    step = np.arange(len(idx), dtype=float)
    return pd.DataFrame({"Close": 10.0 + step / 100, "Volume": 1e3 * (1.0 + step) ** 2}, index=idx)


def test_median_traded_value_is_the_median_of_the_63_sessions_strictly_before_d():
    bars = _ramp_bars()
    value = bars["Close"] * bars["Volume"]
    sessions = bars.index[bars.index < pd.Timestamp(D)][-eu.LIQUIDITY_SESSIONS:]
    window = value.loc[sessions]
    # the witnesses discriminate: mean differs from median, and adding D shifts the window
    assert window.mean() > window.median() * 1.001
    with_d = value.loc[bars.index[bars.index <= pd.Timestamp(D)][-eu.LIQUIDITY_SESSIONS:]]
    assert with_d.median() > window.median() * 1.001
    assert eu.median_traded_value(bars, D) == pytest.approx(window.median(), rel=1e-12)


@pytest.mark.parametrize("volume_on_d", [1.0, 1e15])
def test_median_traded_value_ignores_the_volume_of_session_d_alone(volume_on_d):
    # D is the largest value of the ramp: a slump on D would move it to the bottom of a window
    # that included D, a spike would leave it on top; both must leave the median unchanged
    bars = _ramp_bars()
    before = eu.median_traded_value(bars, D)
    bars.loc[pd.Timestamp(D), "Volume"] = volume_on_d               # session D only
    assert eu.median_traded_value(bars, D) == pytest.approx(before, rel=1e-12)


def test_median_traded_value_reads_the_sessions_before_d():
    bars = _bars(first="2026-06-01", value=1e6)
    bars.loc[bars.index >= pd.Timestamp(D), "Volume"] = 1e9     # after D: never read
    bars.iloc[:10, bars.columns.get_loc("Volume")] = 0.0          # long before D: out of the 63
    assert eu.median_traded_value(bars, D) == pytest.approx(1e6)
    assert eu.median_traded_value(bars.iloc[:0], D) == 0.0


def test_constitute_counts_each_step():
    rows = [_stock(i) for i in range(70)]
    rows += [("CASH", "EUR CASH", None, "Cash", None, "Eurozone"),
             ("FUT", "EURO STOXX FUT", None, "Futures", "Eurex Deutschland", "Eurozone"),
             ("USX", "US listed", "US0000000001", "Equity", "NASDAQ", "Netherlands"),
             ("T000", "Stock 0 bis", "FR0000000999", "Equity", "Nyse Euronext - Euronext Paris",
              "France"),
             ("GONE", "No series", "DE0000000001", "Equity", "Xetra", "Germany"),
             ("NEW", "Recent listing", "IT0000000001", "Equity", "Borsa Italiana", "Italy")]
    source_date, lines = eu.read_holdings(_payload(rows))
    bars = {f"T{i:03d}.PA": _bars(value=1e6 + i) for i in range(70)}
    bars["GONE.DE"] = None
    bars["NEW.MI"] = _bars(first="2026-03-02")

    universe, report = eu.constitute(source_date, lines, bars, D, keep=65)

    assert report["source_date"] == "2026-11-30" and report["lines"] == 76
    counts = {s["step"]: (s["kept"], s["dropped"], s["dropped_tickers"]) for s in report["steps"]}
    assert counts["equity"] == (74, 2, ["CASH", "FUT"])
    assert counts["venue"] == (72, 2, ["T000.PA (second line)", "USX (NASDAQ)"])
    assert counts["yahoo"] == (71, 1, ["GONE.DE"])
    assert counts["history"] == (70, 1, ["NEW.MI"])
    # the 65 of highest traded value stay: T005 to T069
    assert counts["liquidity"][:2] == (65, 5)
    assert counts["liquidity"][2] == [f"T{i:03d}.PA" for i in range(5)]
    assert list(universe["symbol"]) == [f"T{i:03d}.PA" for i in range(5, 70)]
    assert report["universe"] == 65


def test_constitute_keeps_150_at_most():
    universe, report = _universe(160)
    assert len(universe) == eu.KEEP == 150
    assert report["steps"][-1]["dropped_tickers"] == [f"T{i:03d}.PA" for i in range(10)]


def test_constitute_breaks_ties_by_symbol():
    universe, _ = _universe(152, value=lambda i: 1e6)
    assert list(universe["symbol"]) == [f"T{i:03d}.PA" for i in range(150)]


def test_constitute_fails_below_60_stocks():
    with pytest.raises(ValueError, match=r"59 stocks left at D = 2026-12-01, fewer than 60: "
                                         r"the freeze fails"):
        _universe(59)
    assert len(_universe(60)[0]) == 60


def test_constitute_refuses_a_source_file_of_d_or_after():
    _, lines = eu.read_holdings(_payload([_stock(0)]))
    with pytest.raises(ValueError, match="holdings file of 2026-12-01 is not before D"):
        eu.constitute("2026-12-01", lines, {}, D)


def test_read_holdings_refuses_fields_of_unequal_lengths():
    payload = _payload([_stock(0), _stock(1)])
    points = payload["componentsByNameMap"]["holdings"]["containersByNameMap"]["all"]
    points["dataPointsByNameMap"]["exchange"]["value"].pop()
    with pytest.raises(ValueError, match=r"unequal lengths: \[1, 2\]"):
        eu.read_holdings(payload)


def test_main_writes_the_universe_read_by_the_entry_point(tmp_path, monkeypatch, capsys):
    holdings = tmp_path / "holdings.json"
    holdings.write_text(json.dumps(_payload([_stock(i) for i in range(61)])), encoding="utf-8")
    monkeypatch.setattr(eu, "fetch_bars", lambda symbols, d, folder:
                        {s: _bars(value=1e6 + int(s[1:4])) for s in symbols})
    out = tmp_path / "universe.csv"

    assert eu.main(["--d", D, "--out", str(out), "--holdings", str(holdings)]) == 0
    assert read_universe(out) == [f"T{i:03d}.PA" for i in range(61)]
    report = json.loads((tmp_path / "universe.csv.report.json").read_text(encoding="utf-8"))
    assert report["source_date"] == "2026-11-30" and report["universe"] == 61
    assert [s["step"] for s in report["steps"]] == list(eu.STEPS)
    assert json.loads(capsys.readouterr().out)["universe"] == 61


def test_main_refuses_a_stale_holdings_file(tmp_path, capsys):
    holdings = tmp_path / "holdings.json"
    holdings.write_text(json.dumps(_payload([_stock(0)], as_of=20261030)), encoding="utf-8")
    with pytest.raises(ValueError, match="of 2026-10-30, 32 days before"):
        eu.main(["--d", D, "--out", str(tmp_path / "u.csv"), "--holdings", str(holdings)])


def test_main_reports_a_failed_freeze(tmp_path, monkeypatch, capsys):
    holdings = tmp_path / "holdings.json"
    holdings.write_text(json.dumps(_payload([_stock(i) for i in range(10)])), encoding="utf-8")
    monkeypatch.setattr(eu, "fetch_bars", lambda symbols, d, folder: {s: _bars() for s in symbols})
    out = tmp_path / "universe.csv"
    assert eu.main(["--d", D, "--out", str(out), "--holdings", str(holdings)]) == 1
    assert "FAILED: 10 stocks left" in capsys.readouterr().err
    assert not out.exists()
