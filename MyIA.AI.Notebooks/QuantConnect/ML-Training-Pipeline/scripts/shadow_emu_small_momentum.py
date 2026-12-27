"""Shadow-tracking entry point for a 12-1 momentum selection of euro-area small caps (#28996).

``shadow_replay.py`` calls ``emu_small_momentum(start=D, end=pass_date, **params)`` in
a worktree at the frozen commit (contract: ``shadow/README.md``). The rule is the one
pre-registered in #28996:

- the universe is a frozen list of Yahoo symbols (``universe``: a CSV file with a
  ``symbol`` column, written at the freeze by the procedure of the issue);
- at the last session of each month, the 12-1 momentum of each line: the return
  from the month-end close of t-12 to the month-end close of t-1, the last month
  skipped. A line is ranked when it has both anchor closes; an anchor close older
  than ``STALE`` sessions does not count;
- the basket is the ``top`` lines of highest momentum, ``1/top`` each; ties are
  broken by the alphabetical order of the symbols;
- trend filter (``trend_filter``): the paper curve of the unfiltered basket chains,
  month after month, the equal-weight return of the basket chosen at the end of
  the month before, without fees. When the 12-1 momentum of that curve is
  strictly positive the basket is held, otherwise everything goes to the waiting
  line (``WAITING``, an overnight-rate line);
- the position is taken at the close of the signal session and held over the
  following month. A line trades only when its gap to the target reaches ``band``;
  an exit to zero always trades. The fee is ``fee`` times the traded weight,
  waiting line included.

Window and schedule, as for ``shadow_etf_rotation``: sessions in ``[start, end)``,
cash before the first session on or after ``start``, whose close opens the
portfolio on the signal of the last complete month-end, then the last session of
each month that ends before ``end``.

Calendar: the union of the sessions of the universe lines. On a session where its
exchange is closed, a line keeps its last close (a return of 0 that day); the
waiting line is carried forward the same way.

A line whose series stops more than ``STALE`` sessions before the last session of
the pass has left the market (takeover, delisting): after its last close its share
earns the return of the waiting line until the next rotation, where it is no longer
ranked and its exit is traded. A line for which Yahoo has no series at all is left
out of the whole replay, and the pass says so on stderr.

A rotation where fewer than ``top`` lines are ranked, or where the paper curve lacks
its ``look`` month-ends, raises: the rule never falls back to a smaller basket.

Data: Yahoo daily closes through ``panier_loader.ensure_symbol``, downloaded into a
temporary folder at each pass (``auto_adjust=True``).
"""

from __future__ import annotations

import contextlib
import sys
import tempfile
from pathlib import Path

import pandas as pd

import inverse_vol_currency as ivc
import shadow_etf_rotation as ser

WAITING = ser.WAITING
TOP, LOOK, SKIP = 20, 12, 1
TREND_FILTER = True
BAND = 0.01
FEE = 0.0025
STALE = 5            # sessions: an older close does not count as an anchor close
HISTORY_DAYS = 850   # calendar days of closes before ``start``: the 2 * LOOK + 1 month-ends of the filter, with room
PIPELINE_DIR = Path(__file__).resolve().parents[1]


def read_universe(path: str | Path) -> list[str]:
    """Symbols of a universe CSV (``symbol`` column); a relative path is read from the pipeline folder."""
    path = Path(path)
    if not path.is_absolute():
        path = PIPELINE_DIR / path
    symbols = pd.read_csv(path, dtype=str)["symbol"].str.strip()
    symbols = symbols[symbols != ""]
    if symbols.duplicated().any():
        raise ValueError(f"duplicated symbols in {path.name}: {sorted(symbols[symbols.duplicated()])}")
    if WAITING in set(symbols):
        raise ValueError(f"the waiting line {WAITING} cannot be in the universe")
    return sorted(symbols)


def build_panel(closes: dict[str, pd.Series], universe: list[str]) -> pd.DataFrame:
    """Real closes of the universe lines on the union of their sessions (NaN where a line has no close).

    The waiting line is carried forward onto that calendar.
    """
    if WAITING not in closes:
        raise ValueError(f"missing closes for {WAITING}")
    lines = [s for s in universe if s in closes]
    if not lines:
        raise ValueError("no universe line has closes")
    panel = pd.DataFrame({s: closes[s] for s in lines}).sort_index()
    panel = panel[panel.notna().any(axis=1)]
    waiting = closes[WAITING].reindex(panel.index.union(closes[WAITING].index)).ffill()
    # one concat rather than a column insert: a frame of a few hundred lines stays in one block
    return pd.concat([panel, waiting.reindex(panel.index).rename(WAITING)], axis=1)


def anchor_closes(prices: pd.DataFrame, anchors: pd.DatetimeIndex, stale: int = STALE) -> pd.DataFrame:
    """Close of each line at each anchor: its last close at most ``stale`` sessions old, else NaN."""
    return prices.ffill(limit=stale).loc[anchors]


def momentum_at(anchor_px: pd.DataFrame, k: int, look: int = LOOK, skip: int = SKIP) -> pd.Series:
    """``look``-``skip`` momentum at anchor ``k`` of the lines that have both anchor closes.

    A line must also still trade at anchor ``k``: one that left the market during the
    skipped month keeps its two anchor closes, and is no longer ranked all the same.
    """
    if k < look:
        raise ValueError(f"fewer than {look + 1} month-ends up to anchor {k}")
    mom = anchor_px.iloc[k - skip] / anchor_px.iloc[k - look] - 1.0
    return mom[anchor_px.iloc[k].notna()].dropna()


def select(mom: pd.Series, top: int = TOP) -> list[str]:
    """The ``top`` lines of highest momentum, ties broken by symbol."""
    if len(mom) < top:
        raise ValueError(f"only {len(mom)} ranked lines, the basket needs {top}")
    order = sorted(mom.index, key=lambda s: (-float(mom[s]), s))
    return order[:top]


def paper_curve(anchor_px: pd.DataFrame, valuation_px: pd.DataFrame, look: int = LOOK,
                skip: int = SKIP, top: int = TOP) -> pd.Series:
    """Paper value of the unfiltered basket at each anchor, without fees (NaN before it can start).

    The basket chosen at anchor ``k - 1`` earns, up to anchor ``k``, the equal-weight
    mean of its lines' returns; a line that stopped trading is valued at its last close.
    """
    curve = pd.Series(float("nan"), index=anchor_px.index)
    value = None
    for k in range(look, len(anchor_px.index)):
        if value is not None:
            ret = (valuation_px.iloc[k][basket] / valuation_px.iloc[k - 1][basket] - 1.0).mean()
            value *= 1.0 + float(ret)
            curve.iloc[k] = value
        try:
            basket = select(momentum_at(anchor_px, k, look, skip), top)
        except ValueError:
            # no basket at this month-end: the chain breaks and starts again later, from scratch
            curve.iloc[:k + 1] = float("nan")
            value = None
            continue
        if value is None:
            value = 1.0
            curve.iloc[k] = value
    return curve


def trend_on(curve: pd.Series, k: int, look: int = LOOK, skip: int = SKIP) -> bool:
    """Whether the 12-1 momentum of the paper curve is strictly positive at anchor ``k``."""
    if k < look or pd.isna(curve.iloc[k - look]) or pd.isna(curve.iloc[k - skip]):
        raise ValueError(f"the paper curve lacks its {look} month-ends at anchor {k}")
    return bool(curve.iloc[k - skip] / curve.iloc[k - look] - 1.0 > 0.0)


def held_returns(prices: pd.DataFrame, stale: int = STALE) -> pd.DataFrame:
    """Daily returns of the lines; after the last close of a line that left the market, the waiting line's."""
    rets = prices.ffill().pct_change().fillna(0.0)
    last_row = len(prices.index) - 1
    for col in prices.columns:
        if col == WAITING:
            continue
        valid = prices[col].notna().to_numpy().nonzero()[0]
        if len(valid) and valid[-1] < last_row - stale:
            gone = prices.index[valid[-1] + 1:]
            rets.loc[gone, col] = rets.loc[gone, WAITING]
    return rets


def replay(closes: dict[str, pd.Series], universe: list[str], start: str, end: str, top: int = TOP,
           look: int = LOOK, skip: int = SKIP, trend_filter: bool = TREND_FILTER,
           band: float = BAND, fee: float = FEE) -> dict:
    """Daily net returns of the selection opened on ``start``, over ``[start, end)``."""
    if top < 1:
        raise ValueError(f"top must be at least 1, got {top}")
    if not 0 <= skip < look:
        raise ValueError(f"need 0 <= skip < look, got skip={skip}, look={look}")
    panel = build_panel(closes, universe)
    panel = panel[panel.index < pd.Timestamp(end)]
    if panel[WAITING].isna().any():
        first = panel.index[panel[WAITING].isna()][-1]
        panel = panel[panel.index > first]
    lines = [c for c in panel.columns if c != WAITING]
    rebal = ser.schedule_dates(panel.index, start, end)
    anchors = ser.complete_month_ends(panel.index, end)
    anchor_px = anchor_closes(panel[lines], anchors)
    curve = paper_curve(anchor_px, panel[lines].ffill().loc[anchors], look, skip, top) if trend_filter else None

    schedule = {}
    for d in rebal:
        k = int((anchors <= d).sum()) - 1
        if k < 0:
            raise ValueError(f"no complete month-end before {d.date()}")
        basket = select(momentum_at(anchor_px, k, look, skip), top)
        weights = dict.fromkeys(lines, 0.0)
        if curve is None or trend_on(curve, k, look, skip):
            for s in basket:
                weights[s] = 1.0 / top
            weights[WAITING] = 0.0
        else:
            weights[WAITING] = 1.0
        schedule[d] = weights

    rets = held_returns(panel)
    sim = ivc.simulate(rets[rets.index >= rebal[0]], schedule, band=band, fee=fee)

    out, turnover = sim["returns"], sim["turnover"]
    # fee of each session in fraction of the starting equity: the equity before the fee times its rate
    rate = turnover * fee
    equity = (1.0 + out).cumprod()
    fees = float((equity / (1.0 - rate) * rate).sum())
    return {"dates": [d.strftime("%Y-%m-%d") for d in out.index],
            "net_returns": [float(v) for v in out],
            "turnover": [float(v) for v in turnover],
            "fees": fees}


def fetch_closes(universe: list[str], start: str, end: str, folder: Path) -> dict[str, pd.Series]:
    """Yahoo closes of the universe and of the waiting line, from ``HISTORY_DAYS`` before ``start``."""
    from panier_loader import ensure_symbol

    first = (pd.Timestamp(start) - pd.Timedelta(days=HISTORY_DAYS)).strftime("%Y-%m-%d")
    closes = {}
    for sym in universe + [WAITING]:
        path = ensure_symbol(sym, first, end, panier_dir=folder)
        if path is None:
            if sym == WAITING:
                raise RuntimeError(f"no data for {sym}")
            print(f"no Yahoo series for {sym}: left out of the replay", file=sys.stderr)
            continue
        closes[sym] = ivc.read_close(Path(path))
    return closes


def emu_small_momentum(start: str, end: str, universe: str, top: int = TOP, look: int = LOOK,
                       skip: int = SKIP, trend_filter: bool = TREND_FILTER, band: float = BAND,
                       fee: float = FEE) -> dict:
    """Entry point of a shadow candidate (contract of ``shadow/README.md``)."""
    # the shadow driver reads the result on stdout: anything printed on the way goes to stderr
    with tempfile.TemporaryDirectory(prefix="shadow-emusmall-") as tmp, \
            contextlib.redirect_stdout(sys.stderr):
        symbols = read_universe(universe)
        closes = fetch_closes(symbols, start, end, Path(tmp))
        return replay(closes, symbols, start, end, top, look, skip, trend_filter, band, fee)
