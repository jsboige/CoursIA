# PairsTrading Strategy

**Status**: BROKEN - Counter-Example for Educational Purposes

## Measured performance (delivered version)

| Metric | Value |
|--------|-------:|
| Sharpe Ratio | **-0.323** |
| CAGR | 1.234% |
| Max Drawdown | 11.300% |
| Net gain | +13.058% (+$15,019.88) |
| PSR | 0.000% |
| Orders | 496 |
| Tradable dates | 2,516 |
| Period | 2015-01-01 to 2024-12-31 |

Provenance: QC Cloud backtest, project `41588496`, run
`774046a861d016e219fff9211c4e5b7c`, executed on an exact copy of this
repository's `main.py`. The window is part of the measurement: a figure
without its code and its window is worth nothing.

## The delivered code, without embellishment

`main.py` estimates **no hedge ratio**: the spread is the log price
ratio (coefficient fixed at 1). 60-day rolling window, entry at
|z| > 2, exit when z crosses back through 0, stop-loss at |z| > 4,
dollar-neutral positions at 15% per leg. Any mention of an OLS hedge
ratio in earlier versions of this documentation described a v2 that was
never delivered in the repository.

## Superseded measurements (do not cite as this code's result)

| Figure | Window | Code | Status |
|--------|--------|------|--------|
| -0.361 | 2010 to 2026-03-05 | undelivered v2 | abandoned |
| -0.280 | 2015 to 2024 | undelivered v2 | abandoned |

The v2 (OLS hedge ratio + Engle-Granger cointegration filter,
GLD/SLV and TLT/IEF pairs, lookbacks 120/252) does not exist in the
repository: its figures are not reproducible from what is versioned.
Only the delivered version's measurement, above, counts.

## Why This Strategy Failed

### Root Cause: Non-Stationary Spread

The fundamental assumption of pairs trading is that the spread between
the two securities is **stationary and mean-reverting**. This strategy
assumes:

1. The spread reverts to its mean
2. Statistical arbitrage opportunities exist durably

**Measured on 2015-2024**:

- US ETF pairs showed **no stable cointegration relationship** on the
  window
- The spread diverged durably instead of reverting to its mean
- Result: a negative Sharpe over ten years, with no edge

### Lessons Learned

1. **Cointegration is rare in US equities**: most assets that appear
   correlated are NOT cointegrated
2. **Regime changes**: the 2015-2024 window includes bull, bear, COVID
   and the inflation shock - breaks that destroy spread stationarity
3. **Transaction costs**: spread trading requires frequent rebalancing,
   which erodes any theoretical edge
4. **A measurement without provenance is not a measurement**: two
   figures published here for months came from code absent from the
   repository. The correction is measuring the delivered version, not
   publishing a replacement figure

## When Pairs Trading CAN Work

This strategy class may work in:

- **Different asset classes**: commodities, futures, FX where
  cointegration is more common
- **Specific market regimes**: certain volatility environments
- **Shorter time windows**: in-sample cointegration may exist for
  limited periods

**For US equities (2015-2024)**: this approach failed consistently on
the delivered version.

## Pedagogical Value

This strategy is kept as a **counter-example** to demonstrate:

- The danger of assuming correlation = cointegration
- Why backtesting must cover the full period (2015-2024, not just
  2015-2020)
- The importance of regime-awareness in strategy design
- When to abandon a strategy idea (after 2-3 failed iterations)
- Provenance discipline: run id + code + window, always

## References

- **QuantBook**: `quantbook.ipynb` - Research notebook with
  cointegration tests
- **Research**: `research.ipynb` - Exploratory analysis

---

**Note**: This strategy is NOT recommended for live trading. It serves
as a warning about the importance of validating fundamental assumptions
(cointegration) before deploying capital.
