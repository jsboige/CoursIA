# PCA-StatArbitrage

**Asset class:** US Equities (top 100 by dollar volume)
**Cloud project ID:** `33281920` (`1630-baseline-PCAStatArbitrage`, IBKR + aligned 2018-2025; main.py = canonical + date parameterization only)

## Description

QC Cloud-compatible PCA statistical arbitrage using sklearn PCA instead of numpy/scipy. Fits principal components to the log-price panel of a top-100 US-equity universe, regresses each name on the PCA factors, and trades the residual z-scores as a contrarian mean-reversion signal (long the z<-1.5 tail, weights proportional to z-deviation, full monthly rotation via `set_holdings(liquidate=True)`).

**Consolidated from PCA-StatArb** (statsmodels version, not QC Cloud compatible) and **ML-PCA-StatArb** (identical code with extra comments).

## How to Run

**Lean CLI:** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage"`
**QC Cloud:** Deployed (see Cloud project ID above). The `main.py` committed here is the canonical copy with `set_brokerage_model(IBKR, MARGIN)` (real fees); the 2015-2024 hardcoded dates are the author default.

## Backtest Metrics

| Metric | Value | Window / fees |
|--------|-------|---------------|
| Method | sklearn PCA + OLS residual mean-reversion | — |
| Rebalance | Monthly (full rotation, `set_holdings liquidate=True`) | — |
| Universe | Top 100 US equities by dollar volume | — |
| Sharpe | **0.205** | 2018-2025, IBKR real fees (#1630-aligned) |
| CAGR | 6.76% | 2018-2025, IBKR |
| MaxDD | 31.8% | 2018-2025, IBKR |
| PSR | 1.4% (probability that the true Sharpe exceeds 1, [how to read it, in French](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)) | 2018-2025, IBKR |
| Sharpe (prior) | 0.399 | 2015-2024, IBKR (author window) |
| Sharpe (no-fee control) | 0.205 (byte-identical) | 2018-2025, no brokerage |

**#1630 caveat (verified 2026-06-23).** The catalog 0.40 does not survive #1630 alignment: 0.399 -> **0.205** (-49%, PSR 1.4%). Two findings: **(a) the drop is a WINDOW-effect, not fee** -- the README 0.399 was already an IBKR number, so the degradation is the aligned window's 2024-25 Mag7-momentum melt-up, structurally hostile to contrarian PCA mean-reversion (oversold residual names keep falling, winners keep winning); **(b) the strategy is fee-IMMUNE** -- a hardcoded no-brokerage clone of the identical logic (backtest `63fce57d`) returns byte-identical 0.205, so removing the brokerage changes nothing at 3-decimal precision. This refutes the pre-run "monthly full-rotation => fee-vulnerable" prediction and extends the #1630 discriminator regime-3 near-immune class (fee-homogeneity of the US-equity basket dominates over per-event turnover; cf EMA-Cross-Stocks IBKR 0.991 = no-brokerage 0.991). Full analysis: `docs/qc/qc-comparative-backtests.md` finding #40 (See #1630).

## Research variants (issue #31791)

The residual computation, the extractors and the allocation live in `residuals.py`, imported by `main.py`. These variants reproduce, in reduced form, the building blocks of Guijarro-Ordonez, Pelger and Zanotti, *Deep Learning Statistical Arbitrage* (arXiv:2106.04028). With the default values the algorithm places the same orders as the original version: the tests check it, and the default backtest gives back 2,973 orders and a Sharpe of 0.201 at every tranche.

| QC parameter | Values | Role |
|---|---|---|
| `extractor` | `zscore` (default), `fourier`, `conv_transformer` | original z-score, the paper's Fourier filter, or its convolutional transformer (tranche 3a, below) |
| `fourier_window`, `fourier_keep` | 30, 3 | filter window and number of low frequencies kept |
| `signal_input` | `residuals` (default), `raw` | PCA residuals, or centred raw log prices (the paper's contrast) |
| `permute_seed` | -1 (default, off), integer >= 0 | negative control: time order of the window shuffled |
| `allocation` | `long` (default), `long_short`, `beta_neutral` | long only; dollar-neutral (0.5 legs); beta to the equal-weighted universe basket cancelled |
| `start_date`, `end_date` | `2015-01-01`, `2024-01-01` (default) | backtest window, `YYYY-MM-DD`; a malformed date or an empty window stops the algorithm |

Backtests 2015-2024 (QC project 40940629, IB margin account, notional backtest capital, broker fees counted):

| Variant | Sharpe | CAGR | MaxDD |
|---|---|---|---|
| Long only, z-score on residuals (default) | 0.201 | 5.4% | 31.9% |
| Permuted control of the default (5 seeds) | mean 0.129, std 0.146 | — | — |
| `long_short` | 0.190 | 5.1% | 34.6% |
| `beta_neutral` | 0.006 | 1.9% | 29.3% |
| `beta_neutral` + Fourier | -0.074 | 1.2% | 30.5% |
| `beta_neutral` + raw log prices | -0.017 | 1.4% | 49.5% |
| `beta_neutral` + Fourier on raw log prices | 0.684 | 15.5% | 23.3% |
| Permuted control of `beta_neutral` (5 seeds) | mean -0.266, std 0.217 | — | — |
| Permuted control of Fourier on raw (5 seeds) | mean -0.405, std 0.176 | — | — |

**Reading.** Once beta is neutralised, the z-score on residuals falls to a Sharpe of 0.006: the 0.201 of the long-only version therefore came mostly from market exposure. Dollar neutrality alone leaves the Sharpe almost unchanged (0.190). A single variant stands out: the Fourier filter on raw log prices, at 0.684, which was already the best one long-only (0.377). This is not a result yet: it was picked after the fact among four configurations, on a single window, without out-of-sample validation. The permuted controls of the neutral modes are negative (9 runs out of 10) instead of staying near zero; until the cause is established, a variant is judged against zero, not against its control.

### Out of sample, 2024-01-01 → 2026-12-01 (tranche 2c)

The candidate was then confronted with 35 months that no run had seen. The grid and the decision rule were published on the issue before the first backtest. The candidate survived if three conditions held together: a positive Sharpe, above the best of its five permuted controls, and above Fourier on residuals.

| Variant | Sharpe | CAGR | MaxDD | Orders |
|---|---|---|---|---|
| Long only, z-score on residuals (default) | 0.070 | 4.8% | 36.8% | 858 |
| `beta_neutral` | 0.030 | 5.7% | 28.7% | 1,773 |
| `beta_neutral` + Fourier | -0.394 | -1.5% | 20.0% | 1,842 |
| `beta_neutral` + Fourier on raw log prices (the candidate) | **-0.475** | -15.2% | 59.1% | 1,281 |
| Permuted control of the candidate (5 seeds) | mean -0.303, std 0.617 (from -1.069 to 0.564) | — | — | 291 to 463 |

**Reading.** The candidate is **not confirmed**: all three conditions fail. Its Sharpe goes from 0.684 in sample to -0.475. It stays below the best control (0.564) and below Fourier on residuals (-0.394). Of its five controls, three do better and two do worse: it cannot be told apart from them.

A single window does not separate the two explanations of the 2015-2024 0.684:

- it came from the choice made after the fact on that window, the selection overfitting the pre-registration was meant to catch;
- the 2024-2026 regime is hostile to the strategy.

None of the four variants exceeds a Sharpe of 0.1 out of sample.

Three limits:

- over 35 months, the standard error of a Sharpe is about 0.6, and the controls spread accordingly;
- the controls place three to four times fewer orders than the candidate, so they do not control for turnover;
- the candidate's worst drawdown (59%) is consistent with finding #1630 above, a momentum-driven 2024-2025 window hostile to mean reversion, but the mechanism is not measured here.

### Convolutional transformer (tranche 3a)

`extractor=conv_transformer` replaces the z-score with the paper's extractor: a two-layer causal convolution on the cumulative residuals of the last 30 sessions, a one-layer transformer with 4 heads, then an allocation layer trained to maximise a Sharpe ratio. The network learns on the last 500 sessions, with a 21-session holding objective, and is retrained every 6 months. It reads nothing after the current session. Weights are dollar-neutral with gross exposure 1; `allocation` and `z_score_threshold` are not read in this mode. The grid and the decision rule were published on the issue before the first backtest: the signal is **present at one seed** if the Sharpe of R1 is positive, above that of the same network on raw log prices (R2) and above that of the same network on permuted residuals (R3).

| Run | Variant | Sharpe | CAGR | MaxDD | Orders |
|---|---|---|---|---|---|
| R0 | Long only, z-score on residuals (default, non-regression) | 0.201 | 5.4% | 31.9% | 2,973 |
| R1 | Convolutional transformer on residuals | -0.184 | 1.2% | 15.8% | 13,119 |
| R2 | Same, raw log prices (`signal_input=raw`) | -0.327 * | -1.1% * | 21.1% * | 12,356 * |
| R3 | Same, permuted residuals (`permute_seed=0`) | -1.006 | -4.1% | 39.0% | 13,111 |

**Reading.** The signal is **not established** at this seed: the first condition fails, R1 ends with a Sharpe of -0.184 (1.2% a year). It does better than R2 (-0.327) and R3 (-1.006), but these two contrasts are worthless without the first condition. The permuted control is negative again, like those of the neutral modes above: beating it does not show a signal. On the same window, the dollar-neutral z-score (`long_short`, 0.190) does better than the network; this comparison was not pre-registered. The network places more than four times as many orders as the default, broker fees included.

\* R2 stopped on 3 July 2023, during a retraining, on the QC limit of 10 minutes per time step: its figures cover January 2015 to July 2023. The stop does not change the verdict, which the first condition decides on its own.

Five limits:

- a single seed (`ct_seed=0`): a gap between R1, R2 and R3 can come from the network's initialisation; tranche 3b moves to 5 seeds and the Diebold-Mariano test;
- a panel of 100 stocks instead of 550, and one session in 5 in the training sample (`ct_stride=5`), to bound training time on QC;
- a single window, 2015-2024, with no out-of-sample period;
- R1 is dollar-neutral: R0, long only, is not its comparator; it only checks that the default path has not moved;
- the QC limit of 10 minutes per time step bounds each training, and R2 exceeded it; lead for tranche 3b: move it into `self.train(...)`, the LEAN scheduled training that `ML-Temporal-CNN` already uses.

### Scheduled training and five seeds (tranche 3b)

The network's training moves into `self.train(...)`, LEAN's scheduled training. It runs at 8 a.m. (New York time) on each rebalancing date, before the 9:31 order; it was thus meant to escape the limit of 10 minutes per time step, which the results partly contradict (below). The order's time step now only reads the last trained network. Three effects should be known, and they rule out comparing the figures of tranche 3a with those of this tranche:

- before the open, no quote of the day is known: the training reads the whole selection of the month, not only the stocks quoted at the time of the order;
- if a training is skipped (fewer than 10 stocks, history too short), the previous network keeps serving; as long as no network exists, no order is placed;
- in permuted mode, the training and the order each draw their permutation from the same generator.

**Pre-registration**, published on the issue before any backtest of the tranche. The grid crosses R1, R2 and R3 with the seeds `ct_seed` 0 to 4; the R3 control takes `permute_seed` equal to `ct_seed`. The window is 2015-2024, and the other parameters keep their default value. R0 runs once, for the non-regression of the default path. The signal is **established** if both conditions hold:

1. the Sharpe of R1 is positive at 4 seeds out of 5 at least;
2. the mean daily return of the 5 seeds of R1 beats that of R2, and that of R3, in a one-sided Diebold-Mariano test at the 5% level.

Otherwise, it is **not established**. For the test, the loss of a day is the daily return with its sign flipped: the test therefore compares mean returns. Returns come from the equity curve of each backtest. The computation reuses the `dm_test` module of `ML-Training-Pipeline`, with the Harvey, Leybourne and Newbold correction and a lag of n^(1/3).

**Results (2026-12-21): not established.** 11 of the 16 backtests ran; the grid stopped on a rule published on the issue before the results that triggered it.

| Run | Seed | End | Sharpe (QC) | Sharpe without risk-free rate | CAGR | MaxDD |
|---|---|---|---|---|---|---|
| R0 | — | 2023-12-29 | 0.201 | 0.331 | 5.3% | 31.8% |
| R1 | 0 | 2023-12-29 | −0.178 | 0.236 | 1.2% | 16.3% |
| R1 | 1 | 2022-07-01 * | −0.513 | −0.305 | −2.0% | 18.5% |
| R1 | 2 | 2023-12-29 | −0.325 | 0.019 | −0.1% | 23.8% |
| R1 | 3 | 2022-07-01 * | −0.334 | −0.115 | −1.0% | 23.8% |
| R1 | 4 | 2023-12-29 | −0.163 | 0.220 | 1.2% | 18.5% |
| R2 | 0 | 2023-01-03 * | −0.158 | 0.062 | 0.2% | 21.2% |
| R2 | 1 | 2023-07-03 * | −0.283 | −0.026 | −0.5% | 20.3% |
| R2 | 2 | 2022-07-01 * | −0.231 | −0.090 | −1.4% | 26.5% |
| R3 | 0 | 2023-01-03 * | −0.656 | −0.415 | −2.4% | 21.4% |
| R3 | 1 | 2023-01-03 * | −0.661 | −0.387 | −2.0% | 17.8% |

\* Run stopped on an error at this date (see below). QC's Sharpe deducts a risk-free rate; the next three columns are computed on the daily equity curve, up to the end of the run, hence a slight gap with the CAGR and drawdown QC displays.

- **Condition 1, not met.** The pre-registration did not say which Sharpe counts. Both readings were posted on the issue before seeds 2 to 4 of R1, and they agree: QC's Sharpe of R1 is positive at no seed, the Sharpe without risk-free rate at 3 seeds out of 5 (0, 2 and 4). It needed 4.
- **Condition 2, not met.** On the window common to all runs, from 2015-01-01 to 2022-07-01, tested on the daily points of the equity curve, one per weekday, holidays included at zero return (n = 1957), the mean of the 5 seeds of R1 beats neither that of the 3 seeds of R2 (p = 0.517) nor that of the 2 seeds of R3 (p = 0.289). On trading sessions only (n = 1888), the p-values are 0.517 and 0.290. In Sharpe without risk-free rate on this window, R1's mean is −0.113 and R2's −0.083.
- **Reading.** The spread between seeds of R1 (Sharpe without risk-free rate from −0.305 to 0.236 across seeds, on unequal windows that run to each run's own end; from −0.305 to 0.048 on the common window) far exceeds the gap between R1 and R2: the network's initialisation weighs more than the input it is given, residuals or raw log-prices. The three positive seeds of condition 1 (0, 2 and 4) are the three complete runs. The permuted control R3 has lower point Sharpe values, as in 3a, but with no significant difference in the Diebold-Mariano test (p = 0.289, 2 seeds); beating it does not show a signal. R0, long only, keeps the best Sharpe, but it is not a comparator of R1, which is dollar-neutral.
- **Stopping the grid.** After seeds 0 and 1, condition 1 was already in doubt. The rule then published on the issue: finish R1, let seed 2 of R2, already launched, complete, and launch seeds 2 to 4 of R2 and R3 only if condition 1 still held in the reading without risk-free rate. It fell with seed 3 of R1. Seeds 3 and 4 of R2 and 2 to 4 of R3 therefore did not run: they could no longer change the verdict, which condition 1 settles alone. This is a deviation from the protocol, and it is why condition 2 compares 5 seeds of R1 with 3 of R2 and 2 of R3.
- **The error stops.** Seven network runs out of ten stopped on QC's limit of 10 minutes per time step, all at 8 a.m. on a training day (2022-07-01, 2023-01-03 or 2023-07-03), while the error message gives one minute for the time step itself. `self.train(...)` therefore did not lift the limit as intended. QC's documentation bounds scheduled training time by a leaky bucket of 120 minutes; it does not say whether it is counted per backtest or across all backtests, nor whether it refills in simulated or wall-clock time. These late stops are consistent with an exhausted bucket, but the cause is not established. The runs concerned only cover the period before their stop, hence the test on the common window.

## Files

- `main.py` — Strategy (sklearn PCA + OLS mean-reversion, consolidated from PCA-StatArb + ML-PCA-StatArb, IBKR brokerage).
- `residuals.py` — PCA residuals, extractors (z-score, Fourier), controls (raw log prices, permutation) and allocation (long, dollar-neutral, beta-neutral), backtest window; numpy, pandas and scikit-learn, importable outside LEAN (issue #31791).
- `conv_transformer.py` — the paper's convolutional transformer extractor (2-layer causal CNN, one-layer transformer, Sharpe objective); numpy, pandas and PyTorch, imported by `main.py` in that mode only (issue #31791, tranche 3a).
- `placebo.py` — constant-turnover control (weight labels permuted).
- `tests/` — pytest tests of `residuals.py`, `placebo.py` and `conv_transformer.py` (95 tests; the transformer ones are skipped without PyTorch): `python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests` from the repository root.

## References

- Avellaneda, M. & Lee, J.-H. (2010), *Statistical Arbitrage in the US Equities Market*. (PCA residual mean-reversion framework.)
