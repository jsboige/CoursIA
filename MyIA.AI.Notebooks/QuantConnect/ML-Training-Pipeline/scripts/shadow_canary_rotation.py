"""Shadow-tracking entry point for the six-pocket rotation under a canary (#29376).

``shadow_replay.py`` calls ``canary_rotation(start=D, end=pass_date, **params)`` in a
worktree at the frozen commit (contract: ``shadow/README.md``). The rule is the one
pre-registered in #29376. It keeps the six pockets, the waiting line, the calendar,
the execution, the band and the fee of the rotation of #28992
(``shadow_etf_rotation.py``) and changes only how the cash share is set:

- at each rotation session, the 13612W momentum of each line,
  ``12*r1 + 4*r3 + 2*r6 + r12``, where ``rk`` is the return from the close of the
  rotation session of month t-k to that of month t, no month skipped
  (``horizons``, ``weights``). The 1/4 of the average is left out: it changes
  neither the sign nor the ranking;
- the canary (``CANARY``): two lines quoted in dollars that are never held. The
  rotation session is a Paris session, which closes before New York: each canary
  line is read at its last close *strictly before* the date of the session, at
  both ends of each return;
- ``b`` is the number of canary lines whose momentum is strictly negative. The
  waiting line gets ``b / len(canary)`` (``b/2`` with two lines) and the pockets the
  rest. The ``top`` pockets of highest momentum share the rest equally; the
  pockets have no filter of their own; ties are broken by the order of
  ``POCKETS``.

Window, schedule and opening are those of ``shadow_etf_rotation``: sessions in
``[start, end)``, cash before the first session on or after ``start``, whose close
carries the opening allocation on the signal of the last complete month-end, then
the last session of each month that ends before ``end``. A rotation session where a
pocket or a canary line lacks its ``max(horizons)`` rotation sessions of history
raises: the rule never falls back.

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

POCKETS = ser.POCKETS
WAITING = ser.WAITING
CANARY = ["BND", "VWO"]
TOP = 2
HORIZONS = (1, 3, 6, 12)
WEIGHTS = (12, 4, 2, 1)
BAND = ser.BAND
FEE = ser.FEE
HISTORY_DAYS = 430   # calendar days of closes before ``start``: 12 rotation sessions, with room


def canary_at(canary: dict[str, pd.Series], sessions: pd.DatetimeIndex) -> pd.DataFrame:
    """Each canary line at its last close strictly before each session (NaN when it has none)."""
    out = {}
    for sym, closes in canary.items():
        closes = closes.dropna().sort_index()
        pos = closes.index.searchsorted(sessions, side="left") - 1
        values = [float(closes.iloc[p]) if p >= 0 else float("nan") for p in pos]
        out[sym] = pd.Series(values, index=sessions)
    return pd.DataFrame(out, index=sessions)


def momentum_13612w(prices: pd.DataFrame, anchors: pd.DatetimeIndex, date: pd.Timestamp,
                    horizons=HORIZONS, weights=WEIGHTS) -> pd.Series:
    """Weighted momentum of each column at ``date``, on the rotation sessions ``anchors``.

    ``t`` is the last anchor on or before ``date``; the score is the sum of
    ``weight * (close(t) / close(t - h) - 1)`` over the horizons ``h``, counted in
    anchors. ``prices`` must carry a row for each anchor.
    """
    known = anchors[anchors <= date]
    longest = max(horizons)
    if len(known) < longest + 1:
        raise ValueError(f"fewer than {longest + 1} rotation sessions up to {date.date()}")
    k = len(known) - 1
    last = prices.loc[known[k]]
    score = pd.Series(0.0, index=prices.columns)
    for h, w in zip(horizons, weights):
        first = prices.loc[known[k - h]]
        if first.isna().any() or last.isna().any():
            raise ValueError(f"missing close for the {h}-month return at {date.date()}")
        score = score + w * (last / first - 1.0)
    return score


def target_weights(pocket_mom: pd.Series, canary_mom: pd.Series, top: int = TOP) -> dict[str, float]:
    """The canary sets the cash share; the ``top`` best pockets share the rest equally."""
    bad = int((canary_mom < 0.0).sum())
    cash = bad / len(canary_mom)
    order = sorted(range(len(POCKETS)), key=lambda i: (-float(pocket_mom[POCKETS[i]]), i))
    weights = dict.fromkeys(POCKETS, 0.0)
    for i in order[:top]:
        weights[POCKETS[i]] = (1.0 - cash) / top
    weights[WAITING] = 1.0 - sum(weights.values())
    return weights


def _check(top: int, horizons, weights, canary) -> None:
    if not 1 <= top <= len(POCKETS):
        raise ValueError(f"top must be in [1, {len(POCKETS)}], got {top}")
    if not horizons or len(horizons) != len(weights):
        raise ValueError(f"need as many weights as horizons, got {horizons} and {weights}")
    if any(int(h) != h or h < 1 for h in horizons):
        raise ValueError(f"horizons must be positive integers, got {horizons}")
    if not canary:
        raise ValueError("the canary needs at least one line")


def plan(closes: dict[str, pd.Series], start: str, end: str, top: int = TOP,
         horizons=HORIZONS, weights=WEIGHTS, canary=CANARY):
    """Panel, rebalance schedule and canary count ``b`` of each rotation session."""
    _check(top, horizons, weights, canary)
    missing = [s for s in canary if s not in closes]
    if missing:
        raise ValueError(f"missing closes for {missing}")
    panel = ser.build_panel(closes)
    panel = panel[panel.index < pd.Timestamp(end)]
    if panel[WAITING].isna().any():
        first = panel.index[panel[WAITING].isna()][-1].date()
        panel = panel[panel.index > pd.Timestamp(first)]
    rebal = ser.schedule_dates(panel.index, start, end)
    anchors = ser.complete_month_ends(panel.index, end)
    lagged = canary_at({s: closes[s] for s in canary}, anchors)
    schedule, counts = {}, {}
    for d in rebal:
        pocket_mom = momentum_13612w(panel[POCKETS], anchors, d, horizons, weights)
        canary_mom = momentum_13612w(lagged, anchors, d, horizons, weights)
        schedule[d] = target_weights(pocket_mom, canary_mom, top)
        counts[d] = int((canary_mom < 0.0).sum())
    return panel, rebal, schedule, counts


def replay(closes: dict[str, pd.Series], start: str, end: str, top: int = TOP,
           horizons=HORIZONS, weights=WEIGHTS, canary=CANARY,
           band: float = BAND, fee: float = FEE) -> dict:
    """Daily net returns of the rotation under the canary opened on ``start``, over ``[start, end)``."""
    panel, rebal, schedule, _ = plan(closes, start, end, top, horizons, weights, canary)
    held_ret = panel.pct_change().fillna(0.0)
    sim = ivc.simulate(held_ret[held_ret.index >= rebal[0]], schedule, band=band, fee=fee)

    rets, turnover = sim["returns"], sim["turnover"]
    # fee of each session in fraction of the starting equity: the equity before the fee times its rate
    rate = turnover * fee
    equity = (1.0 + rets).cumprod()
    fees = float((equity / (1.0 - rate) * rate).sum())
    return {"dates": [d.strftime("%Y-%m-%d") for d in rets.index],
            "net_returns": [float(v) for v in rets],
            "turnover": [float(v) for v in turnover],
            "fees": fees}


def symbols(canary=CANARY, **_) -> list[str]:
    """The lines a pass downloads. ``freeze`` checks that each one still quotes (#34206)."""
    return POCKETS + [WAITING] + list(canary)


def fetch_closes(start: str, end: str, folder: Path, canary=CANARY) -> dict[str, pd.Series]:
    """Yahoo closes of the pockets, the waiting line and the canary, from ``HISTORY_DAYS`` before ``start``."""
    from panier_loader import ensure_symbol

    first = (pd.Timestamp(start) - pd.Timedelta(days=HISTORY_DAYS)).strftime("%Y-%m-%d")
    closes = {}
    for sym in symbols(canary):
        path = ensure_symbol(sym, first, end, panier_dir=folder)
        if path is None:
            raise RuntimeError(f"no data for {sym}")
        closes[sym] = ivc.read_close(Path(path))
    return closes


def canary_rotation(start: str, end: str, top: int = TOP, horizons=HORIZONS, weights=WEIGHTS,
                    canary=CANARY, band: float = BAND, fee: float = FEE) -> dict:
    """Entry point of a shadow candidate (contract of ``shadow/README.md``)."""
    # the shadow driver reads the result on stdout: anything printed on the way goes to stderr
    with tempfile.TemporaryDirectory(prefix="shadow-canary-") as tmp, \
            contextlib.redirect_stdout(sys.stderr):
        closes = fetch_closes(start, end, Path(tmp), canary)
        return replay(closes, start, end, top, tuple(horizons), tuple(weights), list(canary), band, fee)
