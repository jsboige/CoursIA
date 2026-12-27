# HAR-RV-Kelly

**Asset class:** Multi-asset (Equities, Bonds, Commodities)

**Cloud project ID:** See `config.json` (local-id: 230839018)

## Description

HAR-RV (Heterogeneous Autoregressive Realized Variance, Corsi 2009) model for forecasting 5-day realized variance on six assets (SPY, EFA, EEM, TLT, GLD, DBC). Uses the Kelly Criterion at 1/4 fraction for position sizing based on the HAR forecast. Includes 5-day momentum direction. Model refit via OLS every 22 days on a 500-day rolling window. Weekly rebalance.

The variance given to Kelly was about 25 times too small until #34558 corrected it (see [Variance defect fixed](#variance-defect-fixed-34558)). The corrected computation is the default (`variance=corrected`); `variance=legacy` replays the previous one.

## How to Run

### Lean CLI
```bash
lean backtest --algorithm HAR-RV-Kelly/main.py
```

### QC Cloud
Open the cloud project (local-id: 230839018), compile and run a backtest.

## Backtest Metrics

| Method | Rebalance | Key Parameters |
|--------|-----------|----------------|
| HAR-RV + Kelly Criterion | Weekly | Kelly fraction 1/4, 5-day forecast, OLS refit every 22 days, 500-day window |

## Deterministic risk kernel (#24698)

The `kernel` parameter adds Steward's deterministic risk kernel (arXiv 2610.30557) to the strategy. The reference port of this kernel in the repository is the `DeterministicRiskKernel-QC` project. With the default value, `kernel=off`, the strategy code is unchanged. The kernel lives in `risk_kernel.py`, a copy of the shared [`RiskKernel`](../RiskKernel/README.md) module.

| `kernel` | 90 % exposure cap | 2 ATR(14) stop | −3 % circuit breaker |
|---|---|---|---|
| `off` (default) | no | no | no |
| `cap90` | yes | no | no |
| `kernel_nocb` | yes | yes | no |
| `kernel` | yes | yes | yes |

On six lines rebalanced every Monday, the kernel works as follows:

- **the cap** brings the sum of the weights down to 0.90 when it is higher. The original normalisation, which brings this sum down to 1, runs before it. The cap applies to the order: between two Mondays, rising prices can lift the measured exposure up to 0.917;
- **the stop** is a `StopMarket` order placed 2 ATR(14) below the price at order time, on each line bought. It is placed again at every rebalance. A stopped line stays flat until the next Monday; the other lines stay in place;
- **the circuit breaker** reads the close. If the portfolio value loses 3 % or more over the session, every line is sold at the next open (`MarketOnOpen`). The following session is spent flat, then the weights of the current Monday are taken back;
- **Steward's sizing rule** (0.5 % of capital at the stop) is not implemented. A line keeps its Kelly size, capped at 0.30.

The scale defect reported in #26329 was not fixed when the runs below were made: the kernel is measured on the code of that date, whose variance computation is the one now selected by `variance=legacy`. Since #34558 the default is `variance=corrected`, so a run launched today does not reproduce these figures without `variance=legacy`.

### Measurements

Five backtests run on 2026-11-13 in the course backtest space, all over the coded window: 2015-01-01 → 2025-01-01, i.e. 2516 tradeable dates. The `bare` run executes the `main.py` of `0ddc1e46fd`, before the kernel was added (QC project 39328653, compile `93edc4052254b0197f7483fb5a12f230-6725a12c2c2991872db58f69a7accbee`). The other four runs execute the code of this PR (QC project 39328660, compile `08a275404053555c3da676b2590e98d2-9889056cf07ad03339281937e1ce3e09`). Both compiles are `BuildSuccess`. Both codes were uploaded then read back, with a fingerprint check (sha256 `c80afa6189cd…` and `706eef6cefa3…`).

| `kernel` | Backtest | Orders | Sharpe (QC) | CAGR | Max drawdown | Net profit | PSR | Stops | Cuts | Max exposure | Flat sessions |
|---|---|---|---|---|---|---|---|---|---|---|---|
| bare code | `995560424f5e0f6e18ff84a126d03bb3` | 1358 | 0.065 | 3.470 % | 15.7 % | 40.681 % | 0.018 % | — | — | — | — |
| `off` | `c700ad0175a8c8012d5865c2cb7f7379` | 1358 | 0.065 | 3.470 % | 15.7 % | 40.681 % | 0.018 % | 0 | 0 | 1.0191 | 523 / 2516 (21 %) |
| `cap90` | `be3cbb6e8e7d06918de3264259b2f049` | 1355 | 0.060 | 3.430 % | 15.5 % | 40.147 % | 0.016 % | 0 | 0 | 0.9173 | 523 / 2516 (21 %) |
| `kernel_nocb` | `021617f247331e060dcf06731c3892c2` | 2163 | −0.025 | 2.781 % | 12.6 % | 31.584 % | 0.004 % | 222 | 0 | 0.9174 | 629 / 2516 (25 %) |
| `kernel` | `5713297bb5e872b36e7b7b80d4a9090c` | 2164 | −0.022 | 2.809 % | 12.4 % | 31.945 % | 0.005 % | 222 | 2 | 0.9174 | 631 / 2516 (25 %) |

The order count includes cancelled stops: every rebalance cancels a line's stop before placing it again. On `kernel_nocb` there are 1158 filled rebalancing orders, 222 filled stops, 782 cancelled stops, and one stop still live at the end of the window. The two cuts of `kernel` start from the closes of 2020-06-11 and 2022-03-09. The 222 stops spread between 16 and 36 per year. The first order is dated 2016-01-11. Before that date, a line is not traded until it has 500 realised variances; this flat year counts in the flat sessions of every mode.

**Controls.** The `off` run returns the same 1358 orders as the bare code (same date, ticker, quantity and type, one by one) and the same statistics: the kernel code changes nothing when it is disabled. These two runs do not reproduce the line published in `docs/qc/qc-strategies-status.md`, which gives a Sharpe of 0.146, a CAGR of 4.23 % and a drawdown of 12.8 % over the same window. The code has not changed; the cause of the gap is not established.

**Paired test.** `Paradox46Benchmarks/significance.py` runs on the daily returns of the `shadow` traces (2516 sessions, zero risk-free rate). It computes the Ledoit-Wolf Sharpe difference, the Newey-West mean difference and a stationary bootstrap (2000 draws, blocks of 10, seed 0), then corrects the p-values with Holm. The QC Sharpe deducts a risk-free rate; the trace Sharpe, computed at a zero rate, is of another order.

| Mode against `off` | Mode Sharpe | `off` Sharpe | Difference | Correlation | Ledoit-Wolf p | 95 % bootstrap CI | Newey-West p | Holm p |
|---|---|---|---|---|---|---|---|---|
| `cap90` | 0.506 | 0.491 | +0.014 | 0.999 | 0.353 | [−0.016; 0.043] | 0.650 | 1.0 |
| `kernel_nocb` | 0.471 | 0.491 | −0.020 | 0.906 | 0.880 | [−0.280; 0.239] | 0.432 | 1.0 |
| `kernel` | 0.476 | 0.491 | −0.016 | 0.906 | 0.906 | [−0.279; 0.244] | 0.450 | 1.0 |

### Reading

- **The cap bites often, but weighs little.** Under `off`, gross exposure is above 0.95 after 29 % of the 395 rebalances that send orders, and between 0.85 and 0.95 after 16 % of them. This exposure is taken at the fill price and divided by the value at that day's close. Bringing those weeks down to 0.90 costs only 0.04 point of CAGR and gains only 0.2 point of drawdown. The Sharpe difference is not significant.
- **The stop trades return for drawdown.** The drawdown goes from 15.7 % to 12.6 % and the CAGR from 3.47 % to 2.78 %, a fifth of the annual return. The point Sharpe falls. The 222 stops add 106 fully flat sessions to those of `off`, and take many more sessions away from single lines.
- **The circuit breaker is almost inert**: two cuts in ten years, for +0.028 point of CAGR and −0.2 point of drawdown against `kernel_nocb`.
- **No difference is significant.** The stop decorrelates the trace (0.906), which widens the bootstrap interval to about ±0.26 around the difference.

**Verdict: NO BEATS** for `kernel` and `kernel_nocb`, whose point Sharpe is below that of `off`. Verdict **INCONCLUSIVE** for `cap90`, whose positive difference is not significant (Holm p 1.0).

**Predictions written before the runs** (`[CLAIMED]` comment of #24698):

1. Harmlessness holds: **held**.
2. The cap bites often and lowers CAGR and drawdown, with no significant Sharpe difference: **held**, with a smaller effect than expected.
3. The stop lowers the drawdown at a close CAGR: **partly wrong**. The drawdown does fall, but the CAGR loses a fifth of its value.
4. The circuit breaker is almost inert: **held**.
5. `kernel` against `off` gives INCONCLUSIVE: **wrong**. The point Sharpe of `kernel` is lower, hence NO BEATS, with no significance either way.

**Contrast.** Three portfolios now carry the kernel:

| Project | Portfolio | Stop cost on CAGR | Drawdown gain |
|---|---|---|---|
| `Cloud-VolTargeting` | one line, monthly rebalance | heavy: CAGR halved over 2007-2026 | 6.1 to 6.4 points |
| `HAR-RV-Kelly` | six lines, Monday rebalance | intermediate: 0.7 point, a fifth of the CAGR | 3.1 points |
| `DeterministicRiskKernel-QC` (#25221) | ten ETFs, weekly rebalance | almost none | clear |

Here, a stop empties a single line, and at most until the next Monday. One hypothesis, not measured, would explain the intermediate cost: the strategy's return is low (3.5 % a year), so each week a stopped line loses takes a larger share of it.

### League measurement (#26329)

The strategy is measured under the league protocol (#21594, template #22828): five modes in one code (`mode` parameter), one continuous pass 2015-01-01 → 2026-07-01 per mode. Window F1 = 2015-01-01 → 2024-12-31 (the coded period), window F2 = 2025-01-01 → 2026-06-30, outside the coded period. The `shadow` chart (e0..e4) plots the sessions before 2025, the `shadow2` chart the following ones, each counter restarting at e0. The strategy is causal: its F1 trace in the continuous pass is that of a pass stopped at the end of 2024, and the initial year in cash (warmup of 500 realized variances) is part of the measurement, as the code lives it.

Backtests of 2026-11-14, QC project 31456164, compile `9ddf80f4c8379d0f5e78e21114f45ca0-2829b9bff149def10e9b688c3ce39622` (`BuildSuccess`, fingerprint of the measured `main.py`: sha256 `59654a6121d06c4d…`).

| `mode` | Backtest | Orders | Sharpe (QC) | CAGR | Max drawdown | Net profit | PSR |
|---|---|---|---|---|---|---|---|
| `strategy` | `4ba35090f1e841fe6ccb820520b55c6a` | 1642 | 0.153 | 4.706 % | 15.700 % | 69.736 % | 0.025 % |
| `spy` | `35760d7e05958612ddb3022f1d4861be` | 2 | 0.557 | 13.891 % | 33.700 % | 346.619 % | 2.620 % |
| `6040` | `426393e633ce4a28eadd0f7e34e0bcb6` | 698 | 0.468 | 9.183 % | 21.700 % | 174.790 % | 1.233 % |
| `ew6` | `2ce5cab10334be61d06565a18ffb4aaf` | 1512 | 0.379 | 7.984 % | 21.500 % | 142.007 % | 0.481 % |
| `naivevol` | `4f0cfe9d245c282e5a0318bd02937f24` | 1642 | 0.153 | 4.706 % | 15.700 % | 69.736 % | 0.025 % |

**Innocuity witness.** The bare `main.py` of `0ddc1e46fd` (compile `a8567b86…5a12c2c2991872db58f69a7accbee`, fingerprint sha256 `c80afa6189cd5638…`, run `e5937392d62a1fb2c6a4277b81ac37df`) and the instrumented code in `strategy` mode, launched the same day, return the same 1358 orders (date, ticker, quantity) over the coded window: the measurement code does not change the strategy. The bare run also reproduces the #24698 measurement (QC Sharpe 0.065, CAGR 3.470 %, drawdown 15.700 %).

Per window, from the `shadow` traces (zero risk-free rate, 252 days a year):

| Mode | F1 CAGR | F1 drawdown | F1 Sharpe | F2 CAGR | F2 drawdown | F2 Sharpe |
|---|---|---|---|---|---|---|
| `strategy` | 3.479 % | 15.731 % | 0.491 | 13.487 % | 6.823 % | 1.224 |
| `spy` | 13.216 % | 33.668 % | 0.794 | 19.385 % | 18.741 % | 1.080 |
| `6040` | 8.593 % | 21.694 % | 0.810 | 13.800 % | 11.247 % | 1.217 |
| `ew6` | 5.835 % | 21.480 % | 0.580 | 24.416 % | 9.176 % | 1.849 |
| `naivevol` | 3.479 % | 15.731 % | 0.491 | 13.487 % | 6.823 % | 1.224 |

**Paired test.** `Paradox46Benchmarks/significance.py` (Ledoit-Wolf Sharpe diff, Newey-West, stationary bootstrap, Holm) on the daily returns of the traces, window by window, candidate against `spy` and `6040` for the verdict, against `ew6` and `naivevol` for the diagnosis:

| F1 (2516 sessions) | Diff | Correlation | p Ledoit-Wolf | 95 % bootstrap CI | p Holm |
|---|---|---|---|---|---|
| vs `spy` | −0.303 | 0.294 | 0.365 | [−0.952, +0.335] | 1.0 |
| vs `6040` | −0.318 | 0.330 | 0.345 | [−0.975, +0.313] | 1.0 |
| vs `ew6` | −0.089 | 0.501 | 0.764 | [−0.637, +0.469] | 1.0 |

| F2 (373 sessions) | Diff | Correlation | p Ledoit-Wolf | 95 % bootstrap CI | p Holm |
|---|---|---|---|---|---|
| vs `spy` | +0.144 | 0.374 | 0.868 | [−1.671, +1.725] | 1.0 |
| vs `6040` | +0.007 | 0.384 | 0.994 | [−1.745, +1.520] | 1.0 |
| vs `ew6` | −0.625 | 0.679 | 0.298 | [−1.777, +0.381] | 1.0 |

**Verdict: NO BEATS on F1** (Sharpe 0.491 below the 0.794 of held SPY); **INCONCLUSIVE on F2** (+0.144 against `spy`, not significant, Holm p 1.0). Over the continuous pass, the QC Sharpe (0.153 against 0.557) confirms the NO BEATS.

**Published properties (protocol #26329).** Weights capped at 0.30 before renormalisation: 1213 of 1215 positive weights (99.8 %). Renormalised rebalances (weight sum > 1): 145 of 492 (29 %). First effective rebalance: 2016-01-04. Orders sent on Monday 30 minutes after the open, average fill 21,534 s (about 6 hours) later, i.e. the close of the same session (#20264). Flat sessions: 532 of 2890 (18 %).

**Reading.**

- **The HAR model never enters the sizing.** The `naivevol` mode — same code, HAR forecast replaced by the geometric mean of the last 22 realized variances — reproduces the strategy **identically**: 0 differing sessions out of 2889, QC statistics equal to the byte (same orders, same fees, same volume). Inflated by the scale defect (annual variance divided by 5, cf #26329), the Kelly exceeds the 0.30 cap on almost every weight; after renormalisation, the portfolio is the equal-weight of the lines with positive 5-day momentum. The correlation with `ew6`, the highest of the benches (0.50 on F1, 0.68 on F2), confirms it. #34558 below corrects the scale and measures whether the forecast then matters.
- **F2 does not save the strategy.** The 2025-2026 window gives it 13.5 % a year for a 6.8 % drawdown, but the equal-weight held universe makes 24.4 %: the window favours the universe, not the model.
- **Held SPY dominates F1 in point Sharpe** (0.794 against 0.491) with a drawdown twice as deep (33.7 % against 15.7 %): the strategy pays for its low return, not for its protection.

**Predictions written before the runs** (#26329 body):

1. Innocuity held: **held**.
2. F1: NO BEATS or INCONCLUSIVE, no BEATS: **held** (NO BEATS).
3. More than half of the non-zero weights capped at 0.30: **held** (99.8 %).
4. `naivevol`: non-significant diff against `strategy`, the cap dominating: **held beyond** — the diff is zero, perfect identity.
5. `ew6`: non-significant diff: **held**.
6. F2: no prediction (INCONCLUSIVE).

**Traces and basket (item 4).** Deposit: `G:\Mon Drive\MyIA\IA\QC-traces\26329-har-rv-kelly-held-references\` — one folder per run (`backtest.json` verbatim re-read, `backtest_id.txt`, `chart.json` F1 trace, `chart-f2.json` F2 trace, `plan.json` with fingerprint of the measured `main.py`), the bare witness in `control/`, `significance-f1/f2.json` (organ outputs), `innocuite.txt` and the order journals (`orders-nu.json`, `orders-strategy.json`). The F1 trace of `strategy` joins the basket (`ML-Training-Pipeline/shadow/league_members.json`, entry `har-rv-kelly`).

Possible follow-ups, not measured: rerun the kernel ablation with the corrected variance, try a wider stop or a re-entry within the week.

### Variance defect fixed (#34558)

The variance computation lives in `har_variance.py`, shared by `main.py` and `research.ipynb`. The previous computation (`variance=legacy`) had three defects:

1. a **daily** variance was annualised with `252 / horizon` instead of 252, a factor of 5;
2. the forecast was the exponential of the mean of the predicted logarithms, a geometric mean with no retransformation correction. The missing smearing factor (mean of the exponentials of the regression residuals) ranges from 3.4 to 4.8 by asset on the last 500 sessions of `research.ipynb`;
3. the regression forecasts one day ahead and was iterated over `horizon − 1 = 4` days instead of 5.

`variance=corrected` takes the arithmetic mean of `exp(forecast) × smearing` over 5 days and annualises it by 252. Two modes were added, where the forecast sizes the lines: `voltarget` gives each line `(target_vol / forecast volatility) / 6`, capped at 0.30, with no mean-return estimate and no momentum filter (`target_vol`, 0.10 by default); `voltargetnaive` does the same with the arithmetic mean of the last 22 squared returns.

Backtests of 2026-12-25, QC project 31456164, compile `66e3f3713a05b1691019f9864ef05e82-faf1cd1046a05dc22750c91ac174f981`, continuous pass 2015-01-01 → 2026-07-01 as in the league measurement above. *Predicted / realised* is the ratio measured inside the algorithm between the forecast variance and the mean squared return of the following 5 sessions (2946 forecasts).

| `mode` / `variance` | Backtest | Orders | Sharpe (QC) | CAGR | Max drawdown | Net profit | Annual std | Predicted / realised | Weights capped at 0.30 | Average exposure |
|---|---|---|---|---|---|---|---|---|---|---|
| `strategy` / `legacy` | `3da519bff362fd90c87fdb70dc4c1967` | 1639 | 0.152 | 4.698 % | 15.700 % | 69.599 % | 0.067 | 0.040 | 1214/1216 | 0.634 |
| `strategy` / `corrected` | `d01f3b640b6255e8cdeed4e96ac0781e` | 1645 | 0.162 | 4.794 % | 14.500 % | 71.383 % | 0.066 | 0.906 | 1182/1216 | 0.630 |
| `naivevol` / `corrected` | `286f54988168c89764ef2b06c9fb83a1` | 1645 | 0.167 | 4.837 % | 14.700 % | 72.208 % | 0.066 | 1.005 | 1184/1216 | 0.631 |
| `voltarget` / `corrected` | `56422fcf5f70c39602be0d8c9d72cd5f` | 2463 | 0.197 | 4.833 % | 12.100 % | 72.122 % | 0.051 | 0.906 | 2/2952 | 0.672 |
| `voltargetnaive` / `corrected` | `80bfa04ec96ccbf831c8983daa59714e` | 2502 | 0.223 | 5.083 % | 11.300 % | 76.903 % | 0.054 | 1.005 | 19/2952 | 0.740 |

**Reading.**

- **The level of the variance is now right** (0.906 times the realised variance, against 0.040), **but the strategy barely moves.** The Kelly ratio `μ / σ²` still exceeds 0.30 on most lines with positive momentum (1182/1216), so the cap decides; only 96 of 2952 weights change after renormalisation (3.3 %), and the Sharpe goes from 0.152 to 0.162. Against held SPY (0.557): **NO BEATS**.
- **Volatility targeting lets the forecast size the lines** (cap reached on 2/2952 weights). The drawdown is 12.1 %, against 14.5 % for `strategy` with the same variance and 21.5 % for the held equal weight `ew6`. The Sharpe (0.197) stays below `spy`, `6040` and `ew6`.
- **The HAR model does not beat a 22-day mean here.** With the naive variance, `voltargetnaive` reaches 0.223 and `naivevol` 0.167. No paired test was run on these five backtests: the gaps are point Sharpe ratios only.

**Predictions written before the runs** ([comment on #34558](https://github.com/jsboige/CoursIA/issues/34558#issuecomment-8052267726)):

1. `variance=legacy` reproduces the `strategy` run of #26329 (1642 orders, Sharpe 0.153, CAGR 4.706 %, drawdown 15.700 %): **refuted** by its own criterion, which allowed no gap. It gives 1639 orders, a Sharpe of 0.152 and a CAGR of 4.698 % (same 15.700 % drawdown), and 1214 of 1216 positive weights at the cap against 1213 of 1215. The gaps are small; their cause is not established.
2. Predicted / realised between 0.03 and 0.05 in `legacy`, between 0.7 and 1.1 in `corrected`: **held** (0.040 and 0.906).
3. Less than 10 % of the weights change after renormalisation and the strategy stays NO BEATS against SPY: **held** (3.3 %).
4. `voltarget` at 10 %: Sharpe below SPY, drawdown below `ew6`, Sharpe within 0.1 of the naive version, average exposure between 0.6 and 0.8: **held** (0.197; 12.1 %; 0.026; 0.672).
5. `naivevol` within 0.01 Sharpe of `strategy`, both corrected: **held** (0.167 against 0.162).

**Research notebook.** `research.ipynb` repeats the measurement walk-forward on 2015–2024 (refit every 22 sessions, 500-day window, 403 forecast dates per asset). Pooled over the six assets, predicted / realised is 0.041 in `legacy`, 0.924 in `corrected` and 0.995 for the 22-day mean; the mean QLIKE losses are 22.377, 0.492 and 0.454. A Diebold-Mariano test does not separate the corrected HAR from the 22-day mean (statistic +0.68, two-sided p = 0.50). On the last 500 sessions, the HAR regression explains less than 4 % of the variance of the daily log squared return.

## Files

| File | Description |
|------|-------------|
| `main.py` | HAR-RV volatility forecasting with Kelly Criterion sizing on 6 multi-asset ETFs; volatility targeting and benchmark modes |
| `har_variance.py` | Variance forecast (`legacy` and `corrected`), naive reference and volatility-target weight |
| `risk_kernel.py` | Deterministic risk kernel, identical copy of [`RiskKernel/risk_kernel.py`](../RiskKernel/README.md) |
| `config.json` | Project configuration (local-id) |
| `research.ipynb` | Research notebook: data coverage, HAR fit, walk-forward forecast levels and losses, Kelly sizing under both variances |

## References

- Corsi, F. (2009). *A Simple Approximate Long-Memory Model of Realized Volatility*. Journal of Financial Econometrics.
- Kelly, J.L. (1956). *A New Interpretation of Information Rate*. Bell System Technical Journal.
- [QuantConnect Documentation](https://www.quantconnect.com/docs/)
