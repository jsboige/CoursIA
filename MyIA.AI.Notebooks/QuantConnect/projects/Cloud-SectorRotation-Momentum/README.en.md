# Cloud-SectorRotation-Momentum

**Asset class:** Equities, Bonds, Commodities (ETF rotation)

**Cloud project ID:** 30821748

## Description

Momentum-weighted trend following on a 5-ETF universe (QQQ, SPY, EFA, GLD, IWM) with SHY as the defensive cash equivalent. Uses a dual filter (price above SMA200 **and** positive 6-month / 126-trading-day momentum) to select trending assets, then allocates proportionally to their rate-of-change (ROC) momentum scores. Rebalances every 21 trading days. Interactive Brokers brokerage (real costs), SPY benchmark.

## How to Run

### Lean CLI

```bash
lean backtest --algorithm Cloud-SectorRotation-Momentum/main.py
```

### QC Cloud

Project 30821748. Upload `main.py`, compile and run a backtest. Hard-coded period: **2018-01-01 → 2025-01-01** (aligned with the cross-strategy baseline #1630; the code sets no moving end date, so the window is fixed by the source dates).

Three optional parameters serve the measurement against held references (#21371). When absent, they change nothing:

- `mode`: `strategy` (default, the strategy), `spy` (SPY held) or `6040` (SPY 60%, BND 40%, rebalanced at the start of each month, one minute after the open);
- `start_date` and `end_date` (`%Y%m%d`), which replace the coded dates.

In all three modes, the `shadow` chart plots the portfolio value at each SPY open.

## Backtest Metrics

Measured on 2026-10-10 on QC nodes over the coded window 2018-01-01 → 2025-01-01, **before and after** the midnight-slice fix (#20264). The protocol was pre-registered on the issue before both runs (comment `c.6099402027`). The "before" column is the code on `main` at commit `a492cda2b3`, run unchanged. The third column, measured on 2026-10-11, is the current code: it also fixes half-day sessions (#20286, protocol pre-registered on the issue, comments `c.6105254259` and `c.6105308987`).

| Indicator | Before the fix | After #20264 | Current code (#20286) |
|---|---|---|---|
| Sharpe ratio | −0.026 | 0.224 | **0.196** |
| CAGR | 2.141% | 6.837% | **6.291%** |
| Max drawdown | 42.600% | 27.600% | **27.600%** |
| Total net profit | 15.998% | 58.917% | **53.316%** |
| PSR (Probabilistic Sharpe Ratio) | 0.052% | 0.637% | **0.496%** |
| Orders | 343 | 309 | 307 |
| Fees | 447.94 USD | 377.80 USD | 360.43 USD |
| Orders dated midnight, New York time | **27**, on 5 days | **0** | **0** |
| QC backtest | `a772737bfde57dad91cb64801eb0939c` (project 37630569) | `a8e7809afb021ce8b42e8b59d61e9e1b` (project 37630571) | `5661dc625175652677c63daa90074862` (project 37654337) |

The "before" column reproduces the run published earlier (2026-08-07, `SectorRotation-honest-read-2026-08`: Sharpe −0.029, CAGR 2.118%, drawdown 42.700%, 345 orders). The two-order gap comes from data revisions between the two dates.

### The fixed defect (#20264)

At daily resolution, Lean delivers dividend and split notices in a slice dated midnight, with no price bar. The `days_since_rebalance` counter counted those slices as sessions, with two effects.

1. **Forced liquidation.** When the 21st count landed on a midnight slice, none of the five tickers had data there. The qualified list was empty and `_go_defensive()` sold everything and went 100% SHY until the next rebalance, about a month later. This happened five times: 2018-03-01, 2018-11-01, 2023-06-01, 2024-04-01 and 2024-06-24.
2. **Drifting calendar.** SHY pays a dividend every month, and QQQ, SPY, IWM and EFA several times a year, so the counter ran faster than the sessions. Four of the five forced liquidations indeed fall on the first business day of a month, in step with SHY's dividends. The 2018 rebalances fell on 03/26, 04/24, 05/22 and 06/18 before the fix, and fall on 04/03, 05/02, 06/01 and 07/02 after it.

The fix adds a guard at the top of `on_data`, before the counter increment, that skips any slice where none of the five tickers has a bar. The counter now counts sessions, as the description states. The parameters are unchanged.

### What the gap measures, and what it does not

The gap between the first two columns **is not the cost of the five liquidations alone**. The corrected calendar also moves every rebalance, and for a monthly rotation the date alone weighs heavily. The gap is concentrated in 2018-2020, while later years stay close (yearly returns read from the QC equity curve):

| Year | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 |
|---|---|---|---|---|---|---|---|
| Before the fix | −16.8% | −1.8% | +1.1% | +20.7% | −19.6% | +22.2% | +18.2% |
| After #20264 | −2.5% | +7.1% | +22.1% | +20.5% | −25.6% | +20.3% | +15.5% |
| Current code (#20286) | −2.5% | +3.4% | +22.0% | +20.4% | −25.6% | +20.3% | +15.5% |

In March 2020, for example, the code before the fix rebalanced on 03/20 (into SHY near the low) and then on 04/16; the fixed code does so on 03/04 and then on 04/02. This is a difference of dates, not of rules: **no strategy verdict is drawn from this gap**, as pre-registered.

### Half-day sessions (#20286)

A US half-day session closes at 13:00, New York time: on July 3, the day after Thanksgiving and December 24. On those days, `history()` returns 104 to 106 daily bars for 126 requested, and the history starts about one month too late. Over 2018-2024, this holds for all 15 half-day sessions and for no full session. The `len(closes) < momentum_lookback` guard then dropped all five tickers. `_go_defensive()` moved everything to SHY while the market was rising: on 2019-11-29 before #20264, on 2019-07-03 after it. Why Lean shortens the request is not established here. Only the effect is measured.

The fix requests twice the window and keeps the last 126 closes. On a full session, these are the same bars as before.

A first version, which requested 5 more bars, changed nothing: it still received fewer than 126 bars, and its run was identical to the one before. The retained version was pre-registered before its run, with four predictions, all of which held:

- orders before 2019-07-03 are identical;
- on 2019-07-03, the portfolio invests in the five tickers instead of SHY;
- no SHY purchase falls on a half-day session;
- the 83 rebalances fall on the same dates.

Only 2019 really changes (+7.1% → +3.4%): the mistaken move to SHY in July 2019 had done better than the invested position. The Sharpe gap (−0.028) stays below the 0.05 threshold set in advance. This is a path effect, not a verdict.

The 2026-08-07 NO-BEATS verdict was rendered on the code before the fix, and the October 10 and 11 measurements did not render a new one. The verdict on the current code is rendered in the next section.

### Verdict against held references (#21371)

**Verdict: NO BEATS**, on the coded window as well as out of sample.

Measured on 2026-10-19 on QC nodes. The protocol was pre-registered on #21371 before the first backtest, following #21329. The strategy (current code, decision unchanged) is compared with two references held in the same algorithm, under the same brokerage model and the same 200-session warm-up: SPY held, and a 60/40 SPY/BND portfolio rebalanced at the start of each month.

**Harmlessness check: held.** In `strategy` mode, over the coded window, the instrumented code reproduces `5661dc62` order by order (307 orders, same date, same symbol, same quantity) and on its 27 QC statistics.

**Tests.** The series are the portfolio value at each SPY open. The `Paradox46Benchmarks/significance.py` script compares them with a zero risk-free rate: Ledoit-Wolf Sharpe difference, stationary bootstrap, Newey-West mean difference, then a Holm correction over the six p-values of each window.

**Verdict rule, written before the measurement:**

- `BEATS`: the Sharpe difference is positive and significant (Holm < 0.05) against both references;
- `NO BEATS`: the strategy's Sharpe is below that of SPY held;
- `INCONCLUSIVE`: all other cases.

| Window | Sessions | Strategy Sharpe | SPY held | 60/40 | Holm p (Ledoit-Wolf, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| Coded, 2018-01-02 → 2024-12-31 | 1761 | 0.464 | 0.758 | 0.751 | 1.0 / 1.0 | **NO BEATS** |
| Out of sample, 2025-01-02 → 2026-07-21 | 387 | 0.908 | 1.034 | 1.158 | 1.0 / 1.0 | **NO BEATS** |

QC statistics of the same runs (project 38081193, QC risk-free rate):

| Window | Mode | QC Sharpe | CAGR | Worst drawdown | Orders | Backtest |
|---|---|---|---|---|---|---|
| Coded | strategy | 0.196 | 6.29% | 27.6% | 307 | `40af1c25d64c80a77a574de56ce000ba` |
| Coded | SPY held | 0.496 | 13.58% | 33.7% | 3 | `ae15f6714a2c156dfc5b822bcf03a954` |
| Coded | 60/40 | 0.378 | 8.66% | 21.7% | 147 | `09e7ae2e198134dcd163da2d2e889e27` |
| Out of sample | strategy | 0.551 | 16.19% | 14.5% | 79 | `afa13c14daf65aa0447bc8419724a104` |
| Out of sample | SPY held | 0.651 | 18.49% | 18.7% | 2 | `19ae7d2186db8a01379dc0a65806050a` |
| Out of sample | 60/40 | 0.554 | 12.80% | 11.2% | 30 | `4faedf9e53a2666e623cf7e7fc657fff` |

**What the verdicts show.** On the coded window, the verdict confirms the 2026-08-07 NO-BEATS, this time on the fixed code and with a test. Out of sample, the effective end is 2026-07-21: the QC nodes cut backtests about 90 days before the requested date (`end_date=20261019`). On this short window, no difference is significant. The rule still classifies the case as NO BEATS, since the point Sharpe stays below SPY's.

**Descriptively**, with no effect on the verdicts:

- on both windows, the strategy's worst drawdown is below that of SPY held, but above that of the 60/40;
- the rebalance counter starts at zero: the strategy stays in cash for its first 21 sessions, in each window. This property of the code is kept as is. It weighs mostly on the short window.

## Honest read

On the current code, the dual filter (SMA200 + positive 126-day momentum) and the momentum-proportional weighting still do not protect against the adverse regimes of 2018-2025. The worst drawdown runs from 2021-12-28 to 2022-12-29:

- **Concentration.** When a single ticker passes the dual filter, it receives 100% of the portfolio. In 2022 the position is entirely in SPY in February, entirely in GLD in March, then in May and June. From February to December 2022, the portfolio never holds more than two lines.
- **Late defense.** The retreat to SHY happens only when **no** asset passes the dual filter. In 2022 it arrives only on 07/05, after SPY's first-half decline. The exit, on 12/01 into SPY and IWM, comes just before the December decline.
- **PSR ≈ 0.** With a PSR of 0.496%, a true Sharpe above 1 is very unlikely ([how to read it, in French](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). This figure tests neither a zero Sharpe nor the gap to SPY. Nothing here establishes an edge: any edge claim would be misleading (rule C, PR-review-discipline §C).

**No re-tuning.** Re-optimizing the parameters (momentum lookback, rebalance period, universe) to recover a Sharpe on this single window would be overfitting until proven otherwise — exactly the bias flagged in EPIC #9768 (D2 "unfixed window"). The #20264 and #20286 fixes are not tuning: they make the code do what its description states (rebalance every 21 sessions, on 126 days of momentum), without touching the parameters.

## Files

| File | Description |
|------|-------------|
| `main.py` | Sector rotation with momentum-weighted allocation and dual trend filter (v4); `spy` and `6040` measurement modes, `shadow` trace (#21371) |

## References

- [QuantConnect Documentation](https://www.quantconnect.com/docs/)
- QC / Trading consolidation EPIC: #1621
- Governed by EPIC #9768 (backtest-metric drift across revisions)
- Measurement against held references: #21371, following the #21329 protocol

See #1621 (partial contribution: honest-read of a previously-unaudited strategy).
