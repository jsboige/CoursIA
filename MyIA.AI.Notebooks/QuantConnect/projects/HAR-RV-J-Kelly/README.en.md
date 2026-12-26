# HAR-RV-J-Kelly

**Asset class:** Crypto (BTCUSDT, ETHUSDT, LTCUSDT, BCHUSDT on Binance)

**Cloud project ID:** 31650567

## Description

HAR-RV-J (Heterogeneous Autoregressive Realized Variance with Jumps, Corsi 2009 + Andersen, Bollerslev & Diebold 2007) for forecasting 5-day realized variance on crypto assets. Extends HAR Classic with jump component from Huang-Tauchen bipower variation. Kelly 1/4 fraction for position sizing.

Set parameter `use_jumps=1` for HAR-RV-J (6 features) or `use_jumps=0` for HAR Classic (3 features).

Until 2026-12-25, a scaling error kept this forecast from deciding any position size: 435 of 436 weights came out at the cap. The [Variance forecast](#variance-forecast-34669) section gives the fix, now the default, and what it changes. Older measurements on this page replay with `variance=legacy`.

## How to Run

### QC Cloud
Open cloud project 31650567, compile and run a backtest.

## Backtest Metrics

Verified on QC Cloud (project 31650567, Binance USDT DAILY):

| Variant | Period | Sharpe | CAGR | Max DD | PSR |
|---------|--------|--------|------|--------|-----|
| HAR-RV-J Kelly (use_jumps=1, aligned) | 2018-01-01 → 2025-06-01 | **0.524** | 14.08% | 37.10% | 10.7% |
| HAR-RV-J Kelly v2 (use_jumps=1) | 2020-01-01 → 2025-06-01 | 0.746 | 23.03% | 48.30% | 24.0% |
| HAR Classic Baseline (use_jumps=0) | 2020-01-01 → 2025-06-01 | 0.642 | 27.0% | 41.1% | 15.8% |

The aligned 2018-2025 row (backtest `df687834`, 2026-06-22) extends the window backward: with `train_window=500` the model accumulates through ~2018-2019 before it can forecast, so the longer period adds early-regime out-of-sample data and lowers Sharpe (0.746 → 0.524) and CAGR (23.0% → 14.1%) versus the 2020-2025 window, while *improving* MaxDD (48.3% → 37.1%) — the different coefficient path through the 2022 crypto bear produces a less-leveraged exposure. PSR 10.7% (probability that the true Sharpe exceeds 1, [how to read it, in French](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Promoted Tier 4 (Untested) → Tier 2 (Historique) on the aligned window; the strongest backbone baseline since GlobalMacro-Regime (0.454). See #1630.

The HAR-RV-J v2 row is verified under the current Binance USDT DAILY configuration (2026-06-12, backtest `verify-har-rv-j-real-metrics`). The HAR Classic baseline retains its 2026-05-14 measurement (pre-Binance configuration); a fresh `use_jumps=0` run under the current configuration is pending for an apples-to-apples delta.

These three rows use the original variance computation, and code older than the cash-account fix of #20388. The French README holds the measurements made after that fix, for each sizing mode.

> **Note:** The trade-count column was removed because the `read_backtest` MCP method does not parse the `totalOrders` field (always reports 0). The strategy trades actively — a 23% CAGR and 48% drawdown cannot arise from an all-cash book. The real order count is read from the QC Cloud web UI (*Backtests Results* treegrid, "Orders" column). See the Multi-Layer-EMA README for the full diagnostic of this MCP phantom (resolved as part of #2801 Lot 2).

## Variance forecast (#34669)

**What was wrong.** Quarter Kelly divides the mean return by the forecast variance: a variance that is too low gives a size that is too large, which the cap brings back to 0.30. The forecast variance was too low for three reasons:

1. the model forecasts an average *daily* variance over five days; it was divided by 5 again when annualised;
2. the model forecasts the *logarithm* of the variance; the exponential of that forecast is a geometric mean, always below the average variance when the latter varies;
3. only four of the five days of the horizon were kept.

**The corrected computation** (`variance=corrected`, the default) keeps the five days, takes their arithmetic mean, multiplies by a smearing factor (the mean of the exponentiated regression residuals) and annualises over 365 days, because crypto trades every day. Each forecast day is bounded by the largest daily variance of the training window: jumps enter the regression in levels, and right after a crash they push the forecast out of any scale.

**Sizing modes.** `sizing_mode=0` is quarter Kelly `(mu/sigma^2)/4`, capped at 0.30. Mode 1 is a rolling Kelly computed on the last 40 trades, capped at 0.30. Mode 2 multiplies quarter Kelly by `min(sigma_target/sigma, 1)` with a 40% target, capped at 0.20. Mode 3 is a control: a fixed 0.30 weight when the mean of the last 20 returns is positive, with no variance forecast. In all four modes, an asset is bought only when the sum of its last 5 returns is positive.

**Measurement.** Six backtests run on QC nodes on 2026-12-25 (project 41623412), 2018-01-01 → 2025-06-01, Binance fees, no refused buy order:

| Mode | `variance` | Sharpe | CAGR | Max DD | PSR | Orders | Weights at the cap | Backtest |
|---|---|---|---|---|---|---|---|---|
| 0 (quarter Kelly) | `legacy` | 0.527 | 14.36% | 43.3% | 7.07% | 649 | 435 of 436 | `532efa44` |
| 0 (quarter Kelly) | `corrected` | 0.479 | 12.60% | 44.0% | 5.81% | 647 | 364 of 436 | `a36d45e5` |
| 3 (control, fixed 0.30) | no effect | 0.522 | 14.19% | 43.3% | 6.94% | 649 | 436 of 436 | `0f64f106` |
| 2 (vol-targeted) | `legacy` | 0.445 | 10.97% | 32.4% | 5.19% | 620 | 435 of 436 | `d1643abf` |
| 2 (vol-targeted) | `corrected` | 0.323 | 7.49% | 32.3% | 2.80% | 623 | 325 of 436 | `1c97feca` |
| 1 (trade-based) | `corrected` | 0.470 | 11.85% | 48.0% | 5.91% | 390 | 171 of 266 | `37d225e3` |

Each forecast is also compared with the average variance of the five returns that follow it (1191 comparisons). The ratio of the forecast average to the observed average is **0.383** with the original computation and **1.206** with the corrected one.

**Reading.**

- **`legacy` replays the numbers published in the French README**: 649 orders and Sharpe 0.527 in mode 0, 620 orders and Sharpe 0.445 in mode 2.
- **The published "quarter Kelly" was a fixed weight.** The control without a forecast sends the same number of orders, has the same maximum drawdown, and its Sharpe is 0.522 against 0.527.
- **The corrected forecast decides, but does not protect.** In mode 0, 72 of 436 weights fall below the cap. Sharpe and CAGR are lower, and the maximum drawdown is not reduced (44.0% against 43.3%).
- **Mode 2 did not target volatility.** Its factor `min(sigma_target/sigma, 1)` reduced 3 of 436 weights with the original computation; it reduces 430 with the corrected one. The maximum drawdown stays the same (32.3% against 32.4%) and CAGR goes from 10.97% to 7.49%. The drawdown gap between modes 0 and 2 therefore comes from the 0.20 cap, not from the forecast volatility.
- **Limit.** Each row is a single backtest over a single period; no significance test was run on these gaps.

Two of the predictions written before these backtests are refuted. The forecast/observed ratio of the original computation was expected below 0.2, from a local measurement on other prices: it is 0.383. The maximum drawdown of corrected mode 0 was expected slightly smaller: it is slightly larger.

Cloud project 31650567 still holds the code from before #34669: copy `main.py` there before running these variants.

## Files

| File | Description |
|------|-------------|
| `main.py` | HAR-RV-J volatility forecasting with three Kelly sizing policies and a fixed-weight control (`sizing_mode`) on 4 crypto assets |
| `tests/test_har_j_variance_forecast.py` | Offline tests of the forecast: scale on a known variance, bound after a crash, and controls showing that the original computation fails |

## References

- Corsi, F. (2009). *A Simple Approximate Long-Memory Model of Realized Volatility*. Journal of Financial Econometrics.
- Andersen, T.G., Bollerslev, T., & Diebold, F.X. (2007). *Roughing It Up: Including Jump Components in the Measurement, Modeling, and Forecasting of Return Volatility*. Review of Economics and Statistics.
