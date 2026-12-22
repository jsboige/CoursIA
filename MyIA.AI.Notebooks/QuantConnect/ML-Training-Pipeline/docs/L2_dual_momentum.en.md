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
- Walk-forward expanding 5-fold, gap=21d, 4 seeds (0/1/7/42)
- Transaction costs: 5bps equity, 10bps crypto

## Results

Rerun of 2026-12-22, `python scripts/L2_dual_momentum.py` (lookbacks 63/126/252, top-5,
seeds 0/1/7/42). Data: anti-bias panier without VIX (25 symbols), built from 2015-01-01 to
2026-05-04, aligned on US trading days (2015-01-02 to 2026-05-01).

| Strategy | Lookback | Gross Sharpe | Net Sharpe | B&H Sharpe | Delta | Trades | Verdict |
|----------|----------|-------------|-----------|-----------|-------|--------|---------|
| Cross-sectional | 63d | 0.887 | 0.855 | 1.163 | -0.308 | 239 | NO BEATS |
| Cross-sectional | 126d | 0.892 | 0.862 | 1.163 | -0.302 | 193 | NO BEATS |
| Cross-sectional | 252d | 1.134 | 1.109 | 1.163 | -0.055 | 131 | NO BEATS |
| Dual momentum | 63d | 0.878 | 0.844 | 1.163 | -0.319 | 243 | NO BEATS |
| Dual momentum | 126d | 0.874 | 0.843 | 1.163 | -0.321 | 195 | NO BEATS |
| Dual momentum | 252d | 1.130 | 1.104 | 1.163 | -0.060 | 133 | NO BEATS |

## Comparison vs L1 TSMOM

| Metric | L1 TSMOM (best, 252d) | L2 CS (best, 252d) |
|--------|-----------------------|--------------------|
| Net Sharpe | 0.80 | 1.11 |
| B&H Sharpe of the same run | 1.09 | 1.16 |
| Positions | long/short, volatility-scaled | long only, top-5 equal weight |
| Rebalancing | daily | monthly |
| Cost convention | notional actually moved | one unit cost on the whole portfolio per rebalance |
| Seeds | random sub-basket and origin offset | 4 identical runs (nothing is drawn) |

The gap between the two net Sharpes cannot be attributed to the rebalancing frequency,
since almost everything differs. The "Trades" column counts modified lines, not traded
notional.

## Key Findings

1. **The absolute filter changes almost nothing** here: dual momentum is within 0.02 Sharpe
   of cross-sectional at each lookback.

2. **The 252d lookback does best** (1.11 vs 0.86 at 63d and 126d).

3. **Buy-and-hold is not beaten** (1.16), although the 252d variants come within 0.06.

4. **The effect of the rebalancing frequency is not measured here**. It would require
   changing the frequency alone, all else being equal.

## Script

`scripts/L2_dual_momentum.py` — outputs to `checkpoints/l2_dual_momentum/L2_dual_momentum_results.json`
