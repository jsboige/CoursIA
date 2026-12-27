"""Rebalancing planner for the paper harness: target weights -> whole-share orders.

Two pure steps, no venue call, so both can be unit-tested and dry-run before
the orchestrator sends anything:

1. :func:`inverse_vol_weights` computes the target weights of an
   inverse-volatility sleeve (the ``Cloud-VolTargeting`` v2 rule): each line
   receives ``budget / realized_vol``, capped per line, and the total is scaled
   down to 100 % when it exceeds it. The remainder stays in cash.
2. :func:`plan_orders` turns target weights into signed whole-share orders,
   given the current positions, prices and equity. A tolerance band skips
   trades too small to be worth their fee, a minimum notional skips orders a
   broker would reject or charge disproportionately, and sells are listed
   before buys so the buys are funded. Given the cash, :func:`fit_to_cash`
   keeps the buys within the cash plus the sells (#19113). Given a
   ``cash_need`` (the broker's worst case of each order: limit price and
   commission), it fits that worst case rather than the value at the reference
   price, so the broker's own cash check never refuses the last buy (#29755).

Volatility convention: simple daily returns, sample standard deviation
(``ddof=1``), annualised with sqrt(252) -- the convention of the research
backtest that selected the rule. ``Cloud-VolTargeting/main.py`` uses log
returns over 20 returns with ``ddof=0``; on daily data the two differ by a few
percent of the weight, well inside the tolerance band.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from statistics import stdev
from typing import Callable, Mapping, Sequence

TRADING_DAYS = 252

# Cash an order may consume in the worst case, from (symbol, signed quantity,
# reference price): positive for a buy, negative for a sell (the least it brings).
CashNeed = Callable[[str, int, float], float]


def reference_cash_need(symbol: str, quantity: int, price: float) -> float:
    """Value of the order at the reference price: no slippage, no commission."""
    return quantity * price


def realized_vol(closes: Sequence[float], lookback: int = 21) -> float | None:
    """Annualised volatility of the last ``lookback`` simple daily returns.

    Needs ``lookback + 1`` closes. Returns ``None`` when the history is too
    short or contains a non-positive price, so the caller can leave the line
    out instead of trading on a wrong number.
    """
    if lookback < 2 or len(closes) < lookback + 1:
        return None
    window = [float(c) for c in closes[-(lookback + 1):]]
    if any(not math.isfinite(c) or c <= 0 for c in window):
        return None
    returns = [b / a - 1.0 for a, b in zip(window[:-1], window[1:])]
    return stdev(returns) * math.sqrt(TRADING_DAYS)


def inverse_vol_weights(
    closes: Mapping[str, Sequence[float]],
    budget_per_line: float,
    max_weight: float = 0.5,
    lookback: int = 21,
) -> dict[str, float]:
    """Target weights ``min(budget_per_line / vol, max_weight)``, total capped at 1.

    ``budget_per_line`` is the volatility budget of one line (``0.025`` for the
    v2 rule: a 10 % portfolio target split over four lines). A line whose
    volatility cannot be measured is left out, which leaves its share in cash.
    """
    if budget_per_line <= 0 or max_weight <= 0:
        raise ValueError("budget_per_line and max_weight must be positive")
    weights: dict[str, float] = {}
    for symbol, series in closes.items():
        vol = realized_vol(series, lookback)
        if vol is None or vol <= 0:
            continue
        weights[symbol] = min(budget_per_line / vol, max_weight)
    total = sum(weights.values())
    if total > 1.0:
        weights = {s: w / total for s, w in weights.items()}
    return weights


@dataclass(frozen=True)
class OrderIntent:
    """One planned order. ``quantity`` is signed: positive buys, negative sells."""

    symbol: str
    quantity: int
    price: float
    current_weight: float
    target_weight: float

    @property
    def notional(self) -> float:
        return abs(self.quantity) * self.price

    @property
    def side(self) -> str:
        return "BUY" if self.quantity > 0 else "SELL"


def _residual_scale(
    book: Sequence[tuple[str, float, float, float]],
    investable: float,
    equity: float,
    band: float,
    band_relative: float,
    min_notional: float,
) -> tuple[float, frozenset[str]]:
    """Scale of the lines that trade when the band's residual goes to them.

    ``book`` lists ``(symbol, price, target weight, quantity held)``. Band
    membership is decided against the original targets, as
    :func:`plan_orders` does. A line the band keeps stays where it is; what it
    leaves of its target (positive below it, negative above) is the residual.
    The lines that trade -- entries and lines outside the band, with a positive
    target and an order above ``min_notional`` -- share it pro rata of their
    targets: each target is multiplied by ``1 + residual / their total``,
    floored at 0. With equal targets ``1/M`` this is the exact band rule of
    the league simulation (#30699): each line that trades receives
    ``(1 - sum of the kept weights) / n``.

    The total target value is kept, so weights summing below 1 (a volatility
    target, ``exposure_scale``, a breaker) are never raised past their sum.
    Exits, lines already at their target to the share and lines skipped by
    ``min_notional`` alone take no part. With no line to trade, the residual
    stays in cash: the scale is 1 and no line is boosted.
    """
    residual = 0.0
    traded = 0.0
    boosted: set[str] = set()
    for symbol, price, target_w, held in book:
        if target_w == 0.0:
            continue
        delta = int(round(math.floor(target_w * investable / price + 1e-9) - held))
        if delta == 0:
            continue
        value = abs(delta) * price
        if held != 0.0 and value < max(band * equity, band_relative * target_w * investable):
            residual += target_w * investable - held * price
        elif value >= min_notional:
            boosted.add(symbol)
            traded += target_w * investable
    if traded <= 0.0:
        return 1.0, frozenset()
    return max(0.0, 1.0 + residual / traded), frozenset(boosted)


def plan_orders(
    target_weights: Mapping[str, float],
    positions: Mapping[str, float],
    prices: Mapping[str, float],
    equity: float,
    *,
    band: float = 0.0,
    band_relative: float = 0.0,
    min_notional: float = 0.0,
    cash_reserve: float = 0.0,
    cash: float | None = None,
    release_skipped_sells: bool = True,
    cash_need: CashNeed | None = None,
    redistribute_residual: bool = False,
    bound_residual: bool = False,
) -> list[OrderIntent]:
    """Whole-share orders that move ``positions`` toward ``target_weights``.

    - ``equity``: net liquidation value of the sleeve, in the price currency.
    - ``band``: skip a line when the value to trade is below ``band * equity``
      (``0.03`` = 3 %). This is the rule the selection backtest simulated, so
      the harness reproduces it rather than inventing another one.
    - ``band_relative``: skip a held line when the value to trade is below
      ``band_relative`` times the line's target value (``0.3`` = 30 % of the
      line). With both bands given, the larger threshold applies. An absolute
      band is a relative band of ``band / w`` for a line of weight ``w``: with
      many small lines it widens until no line is ever adjusted (#30751).
    - ``min_notional``: skip an order whose value is below this amount.
    - ``cash_reserve``: fraction of equity kept out of the targets, and out of
      the cash the buys may spend. Without ``cash_need`` it is the only cover
      for commissions and limit-price slippage; with it, a margin on top.
    - ``cash``: the sleeve's cash before the cycle. When given, the plan is
      made affordable (see :func:`fit_to_cash`); when ``None`` it is returned
      unchecked, as before the constraint existed.
    - ``release_skipped_sells``: how :func:`fit_to_cash` funds a shortfall.
    - ``cash_need``: worst-case cash of each order, passed to
      :func:`fit_to_cash`; the value at the reference price when ``None``.
    - ``redistribute_residual``: hand the residual of the lines kept by the
      band to the lines that trade (see :func:`_residual_scale`). Off by
      default; without an active band it changes nothing.
    - ``bound_residual``: cap the target value of each line that receives the
      residual at the edge of its own band, ``v + max(band * equity,
      band_relative * v)`` for a target value ``v``: the tolerance under which
      a held line does not trade. What the cap does not place stays in cash.
      A scale below 1 is not affected. Requires ``redistribute_residual``;
      without an active band the cap is ``v`` and no line is boosted (#31150).

    Target quantities are rounded down, so the planned holdings never exceed
    the targets. Every symbol held but absent from ``target_weights`` has a
    target of zero. A symbol without a positive price raises ``ValueError``:
    planning blind would be worse than not planning.

    A zero target is an exit, not a rebalance: the whole holding is sold
    whatever its size, and neither ``band`` nor ``min_notional`` applies.
    Otherwise a return to cash (``exposure_scale=0``, a liquidating breaker)
    would leave every holding smaller than the band in place.

    An entry (a line not held, with a positive target) is not a rebalance
    either: neither band applies, only ``min_notional``. Otherwise a line whose
    target is smaller than the band would never be bought (#30751).

    The band alone does not keep the buys within the cash: a line held above
    its target by less than the band is not sold, while another line under its
    target is bought, so the buys can exceed the cash plus the sells (#19113).
    """
    if equity <= 0:
        raise ValueError("equity must be positive")
    if not 0.0 <= cash_reserve < 1.0:
        raise ValueError("cash_reserve must be in [0, 1)")
    if not (math.isfinite(band_relative) and band_relative >= 0.0):
        raise ValueError("band_relative must be a finite non-negative number")
    if bound_residual and not redistribute_residual:
        raise ValueError("bound_residual requires redistribute_residual")
    investable = equity * (1.0 - cash_reserve)
    book: list[tuple[str, float, float, float]] = []
    for symbol in sorted(set(target_weights) | {s for s, q in positions.items() if q}):
        price = prices.get(symbol)
        if price is None or not math.isfinite(price) or price <= 0:
            raise ValueError(f"no usable price for {symbol}")
        target_w = max(0.0, float(target_weights.get(symbol, 0.0)))
        book.append((symbol, price, target_w, float(positions.get(symbol, 0.0))))
    scale, boosted = 1.0, frozenset()
    if redistribute_residual:
        scale, boosted = _residual_scale(book, investable, equity, band, band_relative, min_notional)
    orders: list[OrderIntent] = []
    skipped_sells: list[OrderIntent] = []
    for symbol, price, target_w, held in book:
        if symbol in boosted:
            boosted_w = target_w * scale
            if bound_residual:
                edge = max(band * equity, band_relative * target_w * investable) / investable
                boosted_w = min(boosted_w, target_w + edge)
            target_w = boosted_w
        wanted = math.floor(target_w * investable / price + 1e-9)
        delta = int(round(wanted - held))
        if delta == 0:
            continue
        value = abs(delta) * price
        intent = OrderIntent(
            symbol=symbol,
            quantity=delta,
            price=price,
            current_weight=held * price / equity,
            target_weight=target_w,
        )
        exit_line = target_w == 0.0
        entry_line = held == 0.0
        # a boosted line was found outside the band at its own target: the
        # residual it receives does not send it back inside
        if exit_line or entry_line or symbol in boosted:
            inside_band = False
        else:
            inside_band = value < max(band * equity, band_relative * target_w * investable)
        if not exit_line and (inside_band or value < min_notional):
            # a sell skipped by the band alone can still fund the buys
            if delta < 0 and value >= min_notional:
                skipped_sells.append(intent)
            continue
        orders.append(intent)
    if cash is not None:
        orders = fit_to_cash(
            orders,
            available=cash - cash_reserve * equity,
            skipped_sells=skipped_sells if release_skipped_sells else (),
            min_notional=min_notional,
            cash_need=cash_need,
        )
    orders.sort(key=lambda o: (o.quantity > 0, o.symbol))
    return orders


def fit_to_cash(
    orders: Sequence[OrderIntent],
    available: float,
    skipped_sells: Sequence[OrderIntent] = (),
    min_notional: float = 0.0,
    cash_need: CashNeed | None = None,
) -> list[OrderIntent]:
    """Make the buys of a plan payable by ``available`` plus its sells.

    ``available`` is the cash the buys may spend before any sell (the cash less
    the reserve); the sells are executed first, so their proceeds count.
    ``cash_need`` gives what each order may consume in the worst case (positive
    for a buy, negative for a sell); by default its value at the reference
    price. The plan fits when the sum over its orders stays within
    ``available``. When it does not, two steps, in order:

    1. sells that the band skipped are released, the largest first, until the
       buys fit: they move an overweight line back to its target, so the money
       comes from where the plan wanted less, not from the line it wanted more;
    2. if that is not enough, every buy is scaled by the same factor and
       rounded down to whole shares, and a buy left under ``min_notional`` (or
       at zero) is dropped. A cost that does not scale with the quantity (a
       minimum commission) can leave the scaled buys above the budget: the
       largest buy then loses one share at a time until they fit.

    The result never needs more than ``available`` plus the sells. With the
    default ``cash_need``, rounding down already keeps the scaled total within
    the factor and the trimming never runs. A plan that already fits is
    returned unchanged.
    """
    need = cash_need or reference_cash_need
    orders = list(orders)

    def spend(items: Sequence[OrderIntent]) -> float:
        return sum(need(o.symbol, o.quantity, o.price) for o in items)

    if spend(orders) - available <= 1e-9:
        return orders
    for sell in sorted(skipped_sells, key=lambda o: (-o.notional, o.symbol)):
        orders.append(sell)
        if spend(orders) - available <= 1e-9:
            return orders
    sells = [o for o in orders if o.quantity < 0]
    buys = [o for o in orders if o.quantity > 0]
    if not buys:
        return sells
    budget = available - spend(sells)
    factor = max(0.0, budget) / spend(buys)
    kept: list[OrderIntent] = []
    for o in buys:
        quantity = math.floor(o.quantity * factor)
        if quantity <= 0 or quantity * o.price < min_notional:
            continue
        kept.append(
            OrderIntent(o.symbol, quantity, o.price, o.current_weight, o.target_weight)
        )
    while kept and spend(kept) - budget > 1e-9:
        i = max(range(len(kept)), key=lambda k: (kept[k].notional, kept[k].symbol))
        o = kept[i]
        quantity = o.quantity - 1
        if quantity <= 0 or quantity * o.price < min_notional:
            del kept[i]
        else:
            kept[i] = OrderIntent(o.symbol, quantity, o.price, o.current_weight, o.target_weight)
    return sells + kept
