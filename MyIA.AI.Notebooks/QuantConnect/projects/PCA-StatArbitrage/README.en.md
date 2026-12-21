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
| PSR | 1.4% (noise-level) | 2018-2025, IBKR |
| Sharpe (prior) | 0.399 | 2015-2024, IBKR (author window) |
| Sharpe (no-fee control) | 0.205 (byte-identical) | 2018-2025, no brokerage |

**#1630 caveat (verified 2026-06-23).** The catalog 0.40 does not survive #1630 alignment: 0.399 -> **0.205** (-49%, PSR 1.4% = noise). Two findings: **(a) the drop is a WINDOW-effect, not fee** -- the README 0.399 was already an IBKR number, so the degradation is the aligned window's 2024-25 Mag7-momentum melt-up, structurally hostile to contrarian PCA mean-reversion (oversold residual names keep falling, winners keep winning); **(b) the strategy is fee-IMMUNE** -- a hardcoded no-brokerage clone of the identical logic (backtest `63fce57d`) returns byte-identical 0.205, so removing the brokerage changes nothing at 3-decimal precision. This refutes the pre-run "monthly full-rotation => fee-vulnerable" prediction and extends the #1630 discriminator regime-3 near-immune class (fee-homogeneity of the US-equity basket dominates over per-event turnover; cf EMA-Cross-Stocks IBKR 0.991 = no-brokerage 0.991). Full analysis: `docs/qc/qc-comparative-backtests.md` finding #40 (See #1630).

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

## Files

- `main.py` — Strategy (sklearn PCA + OLS mean-reversion, consolidated from PCA-StatArb + ML-PCA-StatArb, IBKR brokerage).
- `residuals.py` — PCA residuals, extractors (z-score, Fourier), controls (raw log prices, permutation) and allocation (long, dollar-neutral, beta-neutral), backtest window; numpy, pandas and scikit-learn, importable outside LEAN (issue #31791).
- `conv_transformer.py` — the paper's convolutional transformer extractor (2-layer causal CNN, one-layer transformer, Sharpe objective); numpy, pandas and PyTorch, imported by `main.py` in that mode only (issue #31791, tranche 3a).
- `placebo.py` — constant-turnover control (weight labels permuted).
- `tests/` — pytest tests of `residuals.py`, `placebo.py` and `conv_transformer.py` (94 tests; the transformer ones are skipped without PyTorch): `python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests` from the repository root.

## References

- Avellaneda, M. & Lee, J.-H. (2010), *Statistical Arbitrage in the US Equities Market*. (PCA residual mean-reversion framework.)
