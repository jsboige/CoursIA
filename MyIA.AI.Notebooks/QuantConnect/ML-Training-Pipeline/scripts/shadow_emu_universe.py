"""Universe of the euro-area small-cap momentum shadow (#28996), constituted at D.

The procedure is the one pre-registered in #28996, applied step by step, each step
counting what it drops:

1. **source**: the holdings file of the iShares MSCI EMU Small Cap UCITS ETF (ISIN
   ``IE00B3VWMM18``), published by the issuer, in its version of the last session
   before D. The issuer publishes the latest file and a few month-end versions; the
   tool takes the most recent one strictly before D and refuses a file more than
   ``MAX_SOURCE_GAP_DAYS`` calendar days older than D;
2. **equity**: equity lines only (no cash, no derivatives, no money-market fund);
3. **venue**: each stock goes to its main listing venue, read in the ``exchange``
   field of the file, through a Yahoo suffix among ``EXCHANGE_SUFFIX``. A stock listed
   elsewhere has no suffix in the procedure and is dropped;
4. **yahoo**: a stock for which Yahoo has no daily series under ``<ticker><suffix>``
   is dropped;
5. **history**: a stock stays if it has closes in at least ``MIN_MONTH_ENDS`` months
   that end before D;
6. **liquidity**: the ``KEEP`` stocks of highest median traded value (close times
   volume) over the ``LIQUIDITY_SESSIONS`` sessions before D. Fewer than ``MIN_LINES``
   left and the constitution fails.

The universe CSV (``symbol`` column, read by ``shadow_emu_small_momentum.read_universe``)
and a JSON report go side by side: the report carries the source file date and, for
each step, the kept and dropped counts with the dropped tickers. Both are written to
the shadow registry at the freeze (#18923).

Data: Yahoo daily bars through ``panier_loader.ensure_symbol`` (``auto_adjust=True``),
downloaded into a temporary folder, the window ending the day before D. The traded
value uses the adjusted close: over the 63 sessions before D it differs from the raw
close by the dividends paid after each session only.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import sys
import tempfile
import urllib.request
from pathlib import Path
from typing import Callable

import pandas as pd

PORTFOLIO_ID = 253496    # iShares MSCI EMU Small Cap UCITS ETF, IE00B3VWMM18, on ishares.com (UK site)
SOURCE = "iShares MSCI EMU Small Cap UCITS ETF (IE00B3VWMM18), holdings file"
HOLDINGS_URL = ("https://www.ishares.com/varnish-api/uk-retail01-product-data/product-data/api/v2/"
                "get-product-data?appType=PRODUCT_PAGE&appSubType=ISHARES&targetSite=ishares-uk"
                f"&locale=en_GB&portfolioId={PORTFOLIO_ID}&component=holdings&userType=individual")
USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko)"

EQUITY = "Equity"
# main listing venue, as written in the ``exchange`` field of the file -> Yahoo suffix
EXCHANGE_SUFFIX = {
    "Xetra": ".DE",
    "Deutsche Boerse Xetra": ".DE",
    "Nyse Euronext - Euronext Paris": ".PA",
    "Euronext Amsterdam": ".AS",
    "Borsa Italiana": ".MI",
    "Bolsa De Madrid": ".MC",
    "Nyse Euronext - Euronext Brussels": ".BR",
    "Nasdaq Omx Helsinki Ltd.": ".HE",
    "Nyse Euronext - Euronext Lisbon": ".LS",
    "Wiener Boerse Ag": ".VI",
    "Irish Stock Exchange - All Market": ".IR",
    "Athens Exchange S.A. Cash Market": ".AT",
}

KEEP = 150
MIN_LINES = 60
MIN_MONTH_ENDS = 13
LIQUIDITY_SESSIONS = 63
MAX_SOURCE_GAP_DAYS = 7
HISTORY_DAYS = 450       # calendar days of bars before D: the 13 month-ends, with room

STEPS = ("equity", "venue", "yahoo", "history", "liquidity")


def holdings_url(as_of: str | None = None) -> str:
    """URL of the holdings file, latest version or the one of ``as_of`` (YYYY-MM-DD)."""
    return HOLDINGS_URL if as_of is None else f"{HOLDINGS_URL}&asOfDate={as_of.replace('-', '')}"


def _datapoints(payload: dict) -> dict:
    holdings = payload["componentsByNameMap"]["holdings"]["containersByNameMap"]["all"]
    return {name: point.get("value") for name, point in holdings["dataPointsByNameMap"].items()}


def _iso(day: int | str) -> str:
    return dt.datetime.strptime(str(day), "%Y%m%d").date().isoformat()


def published_dates(payload: dict) -> list[str]:
    """Dates of the versions the issuer publishes, most recent first."""
    return sorted((_iso(d) for d in _datapoints(payload).get("dateList") or []), reverse=True)


def read_holdings(payload: dict) -> tuple[str, pd.DataFrame]:
    """Date of the file and its lines (ticker, name, isin, asset_class, exchange, country)."""
    points = _datapoints(payload)
    columns = {"ticker": "ticker", "issueName": "name", "isin": "isin",
               "assetClass": "asset_class", "exchange": "exchange", "countryOfRisk": "country"}
    lengths = {len(points[k]) for k in columns}
    if len(lengths) != 1:
        raise ValueError(f"holdings fields of unequal lengths: {sorted(lengths)}")
    frame = pd.DataFrame({out: points[key] for key, out in columns.items()})
    return _iso(points["asOfDate"]), frame


def source_version(dates: list[str], d: str) -> str:
    """The published version of the last session before D."""
    before = [day for day in dates if day < d]
    if not before:
        raise ValueError(f"no holdings file published before D = {d} (published: {dates})")
    version = max(before)
    gap = (dt.date.fromisoformat(d) - dt.date.fromisoformat(version)).days
    if gap > MAX_SOURCE_GAP_DAYS:
        raise ValueError(f"the most recent holdings file before D = {d} is of {version}, "
                         f"{gap} days before: not the version of the last session before D")
    return version


def download_json(url: str) -> dict:
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(request, timeout=60) as response:   # noqa: S310 -- fixed https URL
        return json.loads(response.read().decode("utf-8"))


def fetch_holdings(d: str, download: Callable[[str], dict] = download_json) -> dict:
    """The holdings file in its version of the last session before D."""
    latest = download(holdings_url())
    version = source_version(published_dates(latest), d)
    payload = latest if read_holdings(latest)[0] == version else download(holdings_url(version))
    if read_holdings(payload)[0] != version:
        raise ValueError(f"asked for the holdings file of {version}, got {read_holdings(payload)[0]}")
    return payload


def yahoo_symbol(ticker: str | None, exchange: str | None) -> str | None:
    """Yahoo symbol of a line on its main venue; None when the venue has no suffix."""
    suffix = EXCHANGE_SUFFIX.get(exchange or "")
    if suffix is None or not ticker or not ticker.strip():
        return None
    return ticker.strip().upper().replace(" ", "-") + suffix


def month_ends_before(index: pd.DatetimeIndex, d: str) -> int:
    """Number of months with a close that end before D."""
    day = pd.Timestamp(d)
    months = pd.DatetimeIndex(index[index < day]).to_period("M").unique()
    return int(sum(m.end_time < day for m in months))


def median_traded_value(bars: pd.DataFrame, d: str, sessions: int = LIQUIDITY_SESSIONS) -> float:
    """Median of close times volume over the ``sessions`` sessions before D."""
    before = bars[bars.index < pd.Timestamp(d)].dropna(subset=["Close", "Volume"]).tail(sessions)
    return float((before["Close"] * before["Volume"]).median()) if len(before) else 0.0


def _step(report: dict, name: str, kept: list[str], dropped: list[str]) -> None:
    report["steps"].append({"step": name, "kept": len(kept), "dropped": len(dropped),
                            "dropped_tickers": sorted(dropped)})


def constitute(source_date: str, lines: pd.DataFrame, bars: dict[str, pd.DataFrame | None],
               d: str, keep: int = KEEP, min_lines: int = MIN_LINES,
               min_month_ends: int = MIN_MONTH_ENDS,
               sessions: int = LIQUIDITY_SESSIONS) -> tuple[pd.DataFrame, dict]:
    """Universe at D from the holdings lines and the Yahoo bars of their symbols.

    ``bars`` maps a Yahoo symbol to its daily bars (``Close`` and ``Volume`` columns,
    dates in the index), or to None when Yahoo has no series for it.
    """
    if source_date >= d:
        raise ValueError(f"holdings file of {source_date} is not before D = {d}")
    report = {"source": SOURCE, "source_date": source_date, "d": d, "lines": len(lines),
              "steps": []}

    is_equity = lines["asset_class"] == EQUITY
    _step(report, "equity", list(lines.loc[is_equity, "ticker"]),
          [str(t) for t in lines.loc[~is_equity, "ticker"]])
    equity = lines[is_equity].copy()

    equity["symbol"] = [yahoo_symbol(t, e) for t, e in zip(equity["ticker"], equity["exchange"])]
    no_venue = equity["symbol"].isna()
    duplicate = equity["symbol"].duplicated() & ~no_venue
    _step(report, "venue", list(equity.loc[~no_venue & ~duplicate, "symbol"]),
          [f"{t} ({e})" for t, e in zip(equity.loc[no_venue, "ticker"], equity.loc[no_venue, "exchange"])]
          + [f"{s} (second line)" for s in equity.loc[duplicate, "symbol"]])
    listed = equity[~no_venue & ~duplicate]

    has_series = listed["symbol"].map(lambda s: bars.get(s) is not None and len(bars[s]) > 0)
    _step(report, "yahoo", list(listed.loc[has_series, "symbol"]),
          list(listed.loc[~has_series, "symbol"]))
    found = listed[has_series].copy()

    found["month_ends"] = [month_ends_before(bars[s].index, d) for s in found["symbol"]]
    long_enough = found["month_ends"] >= min_month_ends
    _step(report, "history", list(found.loc[long_enough, "symbol"]),
          list(found.loc[~long_enough, "symbol"]))
    history = found[long_enough].copy()

    history["traded_value"] = [median_traded_value(bars[s], d, sessions) for s in history["symbol"]]
    ranked = history.sort_values(["traded_value", "symbol"], ascending=[False, True])
    universe, rest = ranked.head(keep), ranked.iloc[keep:]
    _step(report, "liquidity", list(universe["symbol"]), list(rest["symbol"]))
    report["universe"] = len(universe)
    if len(universe) < min_lines:
        raise ValueError(f"{len(universe)} stocks left at D = {d}, fewer than {min_lines}: "
                         f"the freeze fails ({json.dumps(_counts(report))})")
    columns = ["symbol", "ticker", "name", "isin", "exchange", "month_ends", "traded_value"]
    return universe[columns].sort_values("symbol").reset_index(drop=True), report


def _counts(report: dict) -> dict:
    return {s["step"]: {"kept": s["kept"], "dropped": s["dropped"]} for s in report["steps"]}


def fetch_bars(symbols: list[str], d: str, folder: Path) -> dict[str, pd.DataFrame | None]:
    """Yahoo daily bars of each symbol over ``HISTORY_DAYS`` before D (D excluded)."""
    from panier_loader import ensure_symbol

    first = (pd.Timestamp(d) - pd.Timedelta(days=HISTORY_DAYS)).strftime("%Y-%m-%d")
    bars = {}
    for sym in symbols:
        path = ensure_symbol(sym, first, d, panier_dir=folder)
        if path is None:
            bars[sym] = None
            continue
        frame = pd.read_csv(path, parse_dates=["Date"], index_col="Date")
        frame.index = pd.DatetimeIndex(frame.index).tz_localize(None).normalize()
        bars[sym] = frame[["Close", "Volume"]].astype(float).groupby(level=0).last().sort_index()
    return bars


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--d", required=True, help="first session of the shadow (YYYY-MM-DD)")
    parser.add_argument("--out", required=True, type=Path,
                        help="universe CSV; the report goes to <out>.report.json")
    parser.add_argument("--holdings", type=Path,
                        help="holdings file already downloaded (JSON of the issuer API)")
    args = parser.parse_args(argv)

    payload = (json.loads(args.holdings.read_text(encoding="utf-8")) if args.holdings
               else fetch_holdings(args.d))
    source_date, lines = read_holdings(payload)
    if args.holdings:
        source_version([source_date], args.d)
    symbols = sorted({s for s in (yahoo_symbol(t, e) for t, e, a in
                                  zip(lines["ticker"], lines["exchange"], lines["asset_class"])
                                  if a == EQUITY) if s})
    with tempfile.TemporaryDirectory(prefix="shadow-emu-universe-") as tmp:
        bars = fetch_bars(symbols, args.d, Path(tmp))
    try:
        universe, report = constitute(source_date, lines, bars, args.d)
    except ValueError as exc:
        print(f"FAILED: {exc}", file=sys.stderr)
        return 1
    args.out.parent.mkdir(parents=True, exist_ok=True)
    universe.to_csv(args.out, index=False, lineterminator="\n")
    report_path = args.out.with_name(args.out.name + ".report.json")
    report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"source_date": source_date, "universe": report["universe"],
                      "steps": _counts(report)}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
