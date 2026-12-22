# L1 — TSMOM Baseline Multi-Assets (Panier Anti-Biais 25 Symboles)

[Français](L1_tsmom.md)

## Verdict: NO BEATS

Time-Series Momentum (Moskowitz-Ooi-Pedersen 2012) on 25-symbol anti-bias panier
(7 asset classes, NO FAANG/Mag7). **All lookbacks fail to beat equal-weight buy-and-hold.**

## Method

- **Signal**: sign(past return) at lookbacks 21/63/126/252 days
- **Position sizing**: volatility-scaled to 15% annualized target
- **Portfolio**: equal-weight across assets; VIX, an index that cannot be bought, is left out
- **Evaluation**: nothing is trained, so every date after the 252-day signal warm-up is judged,
  in 5 contiguous windows (early 2016 to 30 April 2026). The remainder of the division, 4 days
  at most, is dropped right after the warm-up
- **Calendar**: US trading days only (rows where SPY has a close); the last known close is
  carried forward, never before an asset's first quote (`calendar="trading"`)
- **Seeds** (live): each seed draws a 20-symbol sub-basket (80% of 25, without
  replacement) + an origin offset of 0-40 business days; the SAME view feeds TSMOM and its
  B&H baseline (paired comparison)
- **Transaction costs**: proportional to the notional actually moved (daily turnover,
  `sum |Δposition|`); 5bps equity / 10bps crypto explicit costs (stress: 50bps), plus a
  market impact term. The former convention (one full round-trip per moving line per day)
  is kept as the diagnostic column `Net Sharpe (L1 conv.)`
- **Benchmark**: equal-weight buy-and-hold (Sharpe 1.13, per-seed views)

## Results

Rerun of 2026-12-22, `python scripts/L1_tsmom.py --stress` (lookbacks 21/63/126/252, seeds
0/1/7/42). Means over the 4 seeds. Turnover is `sum |Δposition|` over the 20 assets per day.

| Lookback | Gross Sharpe | Net Sharpe | Net Sharpe (L1 conv.) | B&H Sharpe | Delta | Avg daily turnover | Verdict |
|----------|-------------|-----------|----------------------|-----------|-------|--------------------|---------|
| 21d      | 0.44        | -0.15     | -5.09                | 1.13      | -1.28 | 3.87               | NO BEATS |
| 63d      | 0.31        | -0.03     | -5.30                | 1.13      | -1.16 | 2.18               | NO BEATS |
| 126d     | 0.49        | 0.25      | -5.07                | 1.13      | -0.89 | 1.58               | NO BEATS |
| 252d     | 0.55        | 0.38      | -5.12                | 1.13      | -0.75 | 1.10               | NO BEATS |
| 252d stress | 0.55     | -0.67     | -38.57               | 1.13      | -1.80 | 1.10               | NO BEATS |

## Key Findings

1. **No lookback beats buy-and-hold**. The net Sharpe gap ranges from -0.75 to -1.28
   (t-stats -8.2 to -22.0). No seed exceeds buy-and-hold.

2. **Costs weigh a lot with daily rebalancing**. From gross to net, 21d loses 0.59 Sharpe,
   63d 0.34, 126d 0.24 and 252d 0.17. Daily turnover is 1.1 to 3.9 positions, i.e. 5% to 19%
   of capital per day.

3. **The cost unit changes the story**. Billing one round-trip per moving line gives -5.1
   to -5.3 on the same positions; that convention overstates rebalancing cost.

4. **The longest lookback does best on this history** (252d: 0.38 net). Seed by seed, the paired
   gap is +0.14 between 252d and 126d (standard deviation 0.08), +0.27 between 126d and 63d
   (0.04) and +0.12 between 63d and 21d (0.06), positive for all 4 seeds each time. Seeds are
   views of the same history, not independent periods: this ranking is not evidence.

5. **The stress regime turns the best lookback negative** (252d: -0.67 net).

## Data

- 25 symbols: the anti-bias panier without VIX (`NON_TRADABLE_SYMBOLS` in `panier_loader.py`)
- Built with `python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01
  --end 2026-05-04`; after alignment, 2849 trading days from 2015-01-02 to 2026-05-01
- Test period: 2555 to 2585 days depending on the seed
- The panier mixes equities and cryptos: on the union of their calendars, week-end gaps leave
  every equity volatility undefined (pandas 3). `run_*` functions refuse such a panel

## Script

`scripts/L1_tsmom.py` — outputs to `checkpoints/l1_tsmom/L1_tsmom_results.json`

## Implication for Ladder

TSMOM = baseline floor. Any ML model (L2 cross-sectional, L3 directional) must beat
both this TSMOM AND the B&H benchmark to be considered useful. The high B&H Sharpe
(1.13) sets a demanding bar for L2/L3.
