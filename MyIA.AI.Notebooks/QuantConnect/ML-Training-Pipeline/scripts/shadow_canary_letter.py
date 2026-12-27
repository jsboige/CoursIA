"""Shadow-tracking entry point for the letter witness of the canary rotation (#30335).

``shadow_replay.py`` calls ``canary_letter(start=D, end=pass_date, **params)`` in a
worktree at the frozen commit (contract: ``shadow/README.md``). The rule is the one
pre-registered in #30335. The rotation under the canary of #29376
(``shadow_canary_rotation.py``) departs from Keller and Keuning's articles on two
points that change what the portfolio holds. This witness applies both to the
letter and keeps everything else:

- ``b`` counts the canary lines whose 13612W momentum is *non-positive*
  (``<= 0``, where #29376 counts the strictly negative ones);
- Easy Trading: the fallback gets ``b / B``, ``B`` being the number of canary
  lines, and the ``top * (1 - b / B)`` best pockets get ``1 / top`` each. With
  ``top = 2`` and two canary lines, that is two pockets at 0.5, or the best pocket
  at 0.5 and the fallback at 0.5, or the fallback alone. ``top`` must be a
  multiple of ``B``;
- the fallback is the bond of highest 13612W momentum among ``bonds``, whatever
  its sign; ties are broken by the order of ``bonds``. There is no waiting line.

Pockets, canary (read at its last close strictly before the session), 13612W
momentum, calendar, execution, band, fee and opening are those of
``shadow_canary_rotation``. The bonds are quoted on Euronext Amsterdam, which
shares the Paris calendar and closing time: they are read at the close of the
rotation session itself. On a common session of the pockets where a bond has no
close, its last close is carried forward.

A rotation session where a pocket, a canary line or a bond lacks its
``max(horizons)`` rotation sessions of history raises: the rule never falls back.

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
import shadow_canary_rotation as scr
import shadow_etf_rotation as ser

POCKETS = scr.POCKETS
CANARY = scr.CANARY
BONDS = ["IBGS.AS", "IBGM.AS", "IEAC.AS"]   # euro government 1-3y, 7-10y, euro corporate
TOP = scr.TOP
HORIZONS = scr.HORIZONS
WEIGHTS = scr.WEIGHTS
BAND = scr.BAND
FEE = scr.FEE
HISTORY_DAYS = scr.HISTORY_DAYS


def build_panel(closes: dict[str, pd.Series], bonds=BONDS) -> pd.DataFrame:
    """Closes on the sessions common to the pockets; each bond carried forward onto them."""
    missing = [s for s in POCKETS + list(bonds) if s not in closes]
    if missing:
        raise ValueError(f"missing closes for {missing}")
    pockets = pd.concat({s: closes[s] for s in POCKETS}, axis=1).dropna()
    panel = pockets.copy()
    for sym in bonds:
        line = closes[sym].dropna()
        panel[sym] = line.reindex(pockets.index.union(line.index)).ffill().reindex(pockets.index)
    return panel


def best_bond(bond_mom: pd.Series) -> str:
    """The bond of highest momentum, whatever its sign; ties follow the order of the series."""
    names = list(bond_mom.index)
    return names[min(range(len(names)), key=lambda i: (-float(bond_mom.iloc[i]), i))]


def target_weights(pocket_mom: pd.Series, canary_mom: pd.Series, bond_mom: pd.Series,
                   top: int = TOP) -> dict[str, float]:
    """Easy Trading: ``top * (1 - b/B)`` best pockets at ``1/top`` each, the rest to the best bond."""
    lines = len(canary_mom)
    bad = int((canary_mom <= 0.0).sum())
    held = top * (lines - bad) // lines
    order = sorted(range(len(POCKETS)), key=lambda i: (-float(pocket_mom[POCKETS[i]]), i))
    weights = dict.fromkeys(POCKETS + list(bond_mom.index), 0.0)
    for i in order[:held]:
        weights[POCKETS[i]] = 1.0 / top
    weights[best_bond(bond_mom)] = 1.0 - held / top
    return weights


def _check(top: int, horizons, weights, canary, bonds) -> None:
    if not canary:
        raise ValueError("the canary needs at least one line")
    if not 1 <= top <= len(POCKETS):
        raise ValueError(f"top must be in [1, {len(POCKETS)}], got {top}")
    if top % len(canary):
        raise ValueError(f"top must be a multiple of the {len(canary)} canary lines, got {top}")
    if not horizons or len(horizons) != len(weights):
        raise ValueError(f"need as many weights as horizons, got {horizons} and {weights}")
    if any(int(h) != h or h < 1 for h in horizons):
        raise ValueError(f"horizons must be positive integers, got {horizons}")
    if not bonds or len(set(bonds)) != len(bonds):
        raise ValueError(f"need at least one bond, without duplicates, got {bonds}")
    if set(bonds) & set(POCKETS):
        raise ValueError(f"a bond cannot be a pocket, got {bonds}")


def plan(closes: dict[str, pd.Series], start: str, end: str, top: int = TOP,
         horizons=HORIZONS, weights=WEIGHTS, canary=CANARY, bonds=BONDS):
    """Panel, rebalance schedule, canary count ``b`` and chosen bond of each rotation session."""
    _check(top, horizons, weights, canary, bonds)
    bonds = list(bonds)
    missing = [s for s in canary if s not in closes]
    if missing:
        raise ValueError(f"missing closes for {missing}")
    panel = build_panel(closes, bonds)
    panel = panel[panel.index < pd.Timestamp(end)]
    gaps = panel[bonds].isna().any(axis=1)
    if gaps.any():
        panel = panel[panel.index > panel.index[gaps][-1]]
    rebal = ser.schedule_dates(panel.index, start, end)
    anchors = ser.complete_month_ends(panel.index, end)
    lagged = scr.canary_at({s: closes[s] for s in canary}, anchors)
    schedule, counts, fallback = {}, {}, {}
    for d in rebal:
        pocket_mom = scr.momentum_13612w(panel[POCKETS], anchors, d, horizons, weights)
        canary_mom = scr.momentum_13612w(lagged, anchors, d, horizons, weights)
        bond_mom = scr.momentum_13612w(panel[bonds], anchors, d, horizons, weights)
        schedule[d] = target_weights(pocket_mom, canary_mom, bond_mom, top)
        counts[d] = int((canary_mom <= 0.0).sum())
        fallback[d] = best_bond(bond_mom)
    return panel, rebal, schedule, counts, fallback


def replay(closes: dict[str, pd.Series], start: str, end: str, top: int = TOP,
           horizons=HORIZONS, weights=WEIGHTS, canary=CANARY, bonds=BONDS,
           band: float = BAND, fee: float = FEE) -> dict:
    """Daily net returns of the letter witness opened on ``start``, over ``[start, end)``."""
    panel, rebal, schedule, _, _ = plan(closes, start, end, top, horizons, weights, canary, bonds)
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


def symbols(canary=CANARY, bonds=BONDS, **_) -> list[str]:
    """The lines a pass downloads: pockets, canary and bonds, no waiting line.

    ``freeze`` checks that each one still quotes (#34206)."""
    return POCKETS + list(canary) + list(bonds)


def fetch_closes(start: str, end: str, folder: Path, canary=CANARY, bonds=BONDS) -> dict[str, pd.Series]:
    """Yahoo closes of the pockets, the canary and the bonds, from ``HISTORY_DAYS`` before ``start``."""
    from panier_loader import ensure_symbol

    first = (pd.Timestamp(start) - pd.Timedelta(days=HISTORY_DAYS)).strftime("%Y-%m-%d")
    closes = {}
    for sym in symbols(canary, bonds):
        path = ensure_symbol(sym, first, end, panier_dir=folder)
        if path is None:
            raise RuntimeError(f"no data for {sym}")
        closes[sym] = ivc.read_close(Path(path))
    return closes


def canary_letter(start: str, end: str, top: int = TOP, horizons=HORIZONS, weights=WEIGHTS,
                  canary=CANARY, bonds=BONDS, band: float = BAND, fee: float = FEE) -> dict:
    """Entry point of a shadow candidate (contract of ``shadow/README.md``)."""
    # the shadow driver reads the result on stdout: anything printed on the way goes to stderr
    with tempfile.TemporaryDirectory(prefix="shadow-letter-") as tmp, \
            contextlib.redirect_stdout(sys.stderr):
        closes = fetch_closes(start, end, Path(tmp), canary, bonds)
        return replay(closes, start, end, top, tuple(horizons), tuple(weights), list(canary),
                      list(bonds), band, fee)
