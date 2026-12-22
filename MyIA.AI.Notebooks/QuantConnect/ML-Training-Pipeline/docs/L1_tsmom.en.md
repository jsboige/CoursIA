# L1 — TSMOM Baseline Multi-Assets (Panier Anti-Biais 25 Symboles)

[Français](L1_tsmom.md)

## Verdict: NO BEATS

Time-Series Momentum (Moskowitz-Ooi-Pedersen 2012) on 25-symbol anti-bias panier
(7 asset classes, NO FAANG/Mag7). **All lookbacks fail to beat equal-weight buy-and-hold.**

## Method

- **Signal**: sign(past return) at lookbacks 21/63/126/252 days
- **Position sizing**: volatility-scaled to 15% annualized target
- **Portfolio**: equal-weight across assets
- **Validation**: walk-forward expanding, 5 folds, gap=21d
- **Calendar**: US trading days only (rows where SPY has a close); the last known close is
  carried forward, never before an asset's first quote (`calendar="trading"`)
- **Seeds** (live): each seed draws a 20-symbol sub-basket (80% of 25, without
  replacement) + an origin offset of 0-40 business days; the SAME view feeds TSMOM and its
  B&H baseline (paired comparison)
- **Transaction costs**: proportional to the notional actually moved (daily turnover,
  `sum |Δposition|`); 5bps equity / 10bps crypto explicit costs (stress: 50bps), plus a
  market impact term. The former convention (one full round-trip per moving line per day)
  is kept as the diagnostic column `Net Sharpe (L1 conv.)`
- **Benchmark**: equal-weight buy-and-hold (Sharpe 1.09, per-seed views)

## Results

Rerun of 2026-12-22, `python scripts/L1_tsmom.py --stress` (lookbacks 21/63/126/252, seeds
0/1/7/42). Means over the 4 seeds. Turnover is `sum |Δposition|` over the 20 lines per day.

| Lookback | Gross Sharpe | Net Sharpe | Net Sharpe (L1 conv.) | B&H Sharpe | Delta | Avg daily turnover | Verdict |
|----------|-------------|-----------|----------------------|-----------|-------|--------------------|---------|
| 21d      | 0.63        | 0.09      | -4.27                | 1.09      | -1.00 | 4.00               | NO BEATS |
| 63d      | 0.35        | 0.03      | -4.84                | 1.09      | -1.06 | 2.24               | NO BEATS |
| 126d     | 0.65        | 0.41      | -4.53                | 1.09      | -0.68 | 1.69               | NO BEATS |
| 252d     | 0.99        | 0.80      | -4.35                | 1.09      | -0.28 | 1.23               | NO BEATS |
| 252d stress | 0.99     | -0.31     | -35.73               | 1.09      | -1.39 | 1.23               | NO BEATS |

## Key Findings

1. **No lookback beats buy-and-hold**. The net Sharpe gap ranges from -0.28 to -1.06
   (t-stats -1.7 to -8.2), and the multi-seed gate (delta > 0.10, t >= 2, 3 of 4 seeds) is
   never met.

2. **Costs weigh a lot with daily rebalancing**. From gross to net, 21d loses 0.54 Sharpe
   (almost all of it), 63d 0.32, 126d 0.25 and 252d 0.18. Daily turnover is 1.2 to 4.0 line
   units, i.e. 6% to 20% of capital per day.

3. **The cost unit changes the story**. Billing one round-trip per moving line gives -4.3
   to -4.8 on the same positions; that convention overstates rebalancing cost.

4. **The longest lookback does best** (252d net 0.80, gross 0.99), with the lowest turnover.

5. **Calendar alignment matters**. Earlier published numbers were computed on the union of
   equity and crypto calendars. Since pandas 3, `pct_change` no longer forward-fills, so
   week-end gaps left every equity volatility window undefined: only the 4 crypto lines were
   traded. `run_*` functions now refuse such a panel.

6. **The stress regime turns the best lookback negative** (252d net -0.31).

## Data

- 25 symbols: the anti-bias panier without VIX (not in `panier_close_all.csv`)
- Built with `python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01
  --end 2026-05-04`; after alignment, 2849 trading days from 2015-01-02 to 2026-05-01
- OOS observations: about 1128 per seed

## Script

`scripts/L1_tsmom.py` — outputs to `checkpoints/l1_tsmom/L1_tsmom_results.json`

## Implication for Ladder

TSMOM = baseline floor. Any ML model (L2 cross-sectional, L3 directional) must beat
both this TSMOM AND the B&H benchmark to be considered useful. The high B&H Sharpe
(1.09) sets a demanding bar for L2/L3.
