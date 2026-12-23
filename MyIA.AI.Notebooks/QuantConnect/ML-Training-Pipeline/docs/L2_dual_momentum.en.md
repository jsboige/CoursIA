# L2 — Cross-Sectional + Dual Momentum (Panier Anti-Biais 25 Symboles)

[Français](L2_dual_momentum.md)

## Verdict: NO BEATS

Both cross-sectional and dual momentum strategies fail to beat equal-weight buy-and-hold
on the 25-symbol anti-bias panier. Their net Sharpe is higher than L1 TSMOM's, but the two
runs are not measured under the same conditions (see below).

## Method

- **Cross-sectional momentum**: rank assets by past return, long top-5, monthly rebalancing
- **Dual momentum (Antonacci)**: same as cross-sectional + absolute momentum filter (cash if negative)
- Cash proxy: SHY (short-term Treasury)
- Vol-unscaled (equal weight within selected assets)
- US trading days only (`calendar="trading"`)
- VIX, an index that cannot be bought, is left out
- Nothing is trained: every date after the 252-day signal warm-up is judged, in 5 contiguous
  windows (January 2016 to 30 April 2026, 2595 days). 4 seeds (0/1/7/42)
- Transaction costs: at each rebalance that modifies at least one line, one unit cost is taken
  once on the whole portfolio. It is the mean cost of the modified lines: 5bps of fees for
  equities and ETFs, 10bps for crypto, plus market impact

## Results

Rerun of 2026-12-22, `python scripts/L2_dual_momentum.py` (lookbacks 63/126/252, top-5,
seeds 0/1/7/42). Data: anti-bias panier without VIX (25 symbols), built from 2015-01-01 to
2026-05-04, aligned on US trading days (2015-01-02 to 2026-05-01).

| Strategy | Lookback | Gross Sharpe | Net Sharpe | B&H Sharpe | Delta | Trades | Verdict |
|----------|----------|-------------|-----------|-----------|-------|--------|---------|
| Cross-sectional | 63d | 0.807 | 0.779 | 1.142 | -0.363 | 543 | NO BEATS |
| Cross-sectional | 126d | 0.769 | 0.746 | 1.142 | -0.396 | 405 | NO BEATS |
| Cross-sectional | 252d | 0.848 | 0.828 | 1.142 | -0.314 | 275 | NO BEATS |
| Dual momentum | 63d | 0.784 | 0.756 | 1.142 | -0.386 | 542 | NO BEATS |
| Dual momentum | 126d | 0.765 | 0.742 | 1.142 | -0.400 | 400 | NO BEATS |
| Dual momentum | 252d | 0.835 | 0.814 | 1.142 | -0.328 | 285 | NO BEATS |

## Comparison vs L1 TSMOM

| Metric | L1 TSMOM (best, 252d) | L2 CS (best, 252d) |
|--------|-----------------------|--------------------|
| Net Sharpe | 0.38 | 0.83 |
| B&H Sharpe of the same run | 1.13 | 1.14 |
| Positions | long/short, volatility-scaled | long only, top-5 equal weight |
| Rebalancing | daily | monthly |
| Cost convention | notional actually moved | one unit cost on the whole portfolio per rebalance |
| Seeds | random sub-basket and origin offset | 4 identical runs (nothing is drawn) |

The gap between the two net Sharpes cannot be attributed to the rebalancing frequency,
since almost everything differs. The "Trades" column counts modified lines, not traded
notional.

## Key Findings

1. **The absolute filter changes almost nothing** here: at each lookback, dual momentum stays
   0.004 to 0.023 Sharpe below cross-sectional.

2. **The lookbacks cannot be told apart**: 0.78 at 63d, 0.75 at 126d, 0.83 at 252d. The 4 seeds
   give the same run, so no dispersion says whether these few hundredths mean anything.

3. **Buy-and-hold is not beaten** (1.14): the six variants of the table stay at least 0.31 below.

4. **The effect of the rebalancing frequency is not measured here**. It would require
   changing the frequency alone, all else being equal.

## Script

`scripts/L2_dual_momentum.py` — outputs to `checkpoints/l2_dual_momentum/L2_dual_momentum_results.json`
