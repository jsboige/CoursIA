# BitcoinRegimeGate-QC — BTC regime gate for QQQ/SHY

Distillation of QC Research **"Bitcoin Regime Signal for Growth Equities"** (Derek Melchin, published Aug 2026) — [source](https://www.quantconnect.com/research/21195/bitcoin-regime-signal-for-growth-equities/). Ported into the repository for issue #18576 (re-evaluation of reading #12748: the August IGNORE verdict's "not published" and "no primary sources" reasons fell on the published version).

## Idea

Read the risk regime from **BTC, a 24/7 market** ("no halts, circuit breakers, or closing bell" — the author), to allocate between **QQQ** (risk on) and **SHY** (risk off) — the **crypto → equity** face of the spillover documented by Iyer 2022 (IMF GFSN 2022/001): BTC explains 14-18% of equity volatility variation, ~17% for the S&P 500.

**Rule** (faithful to the article):

> Hold QQQ when (BTC > SMA50 BTC) AND (ROC20 BTC > 0), else hold SHY.
> Weekly re-evaluation: first trading day at 8:00 ET, before the US open.

Same gesture as `DynamicVIXSpyRegime-QC` (regime gate → equity/bonds), with a **different source** (24/7 Bitfinex BTC instead of VIX) and a growth underlying (QQQ). The repository's BTC cohort tranche 11 measured **no crypto → crypto edge**; this distillate tests the crypto → equity face, which is uncovered.

## Primary sources (published article)

- Faber 2007 (SSRN 962461) — tactical timing via moving average.
- Liu & Tsyvinski 2021 (RFS 34(6)) — systematic crypto risks.
- Iyer 2022 (IMF GFSN 2022/001) — BTC → equity vol spillovers.

## Review-day luck #31049 — measured 2026-12-07

The gate reads its regime once a week, on the first trading day. Nothing in the rule
singles out that day. Three parameters, all neutral by default (the published code and its
orders are unchanged when they are absent):

- `review_day` (0 to 4) moves the weekly review to the j-th trading day of the week;
- `exit_daily=1` adds, every day at 08:01 ET, an **exit only** to SHY when the regime turns
  risk-off mid-week. It never buys QQQ, never doubles the same day's review and waits for
  open orders to clear;
- `frequency=daily` reads the regime every trading day.

Eleven QC Cloud backtests pre-registered in #31049 before any run, one compile (project
40610653), `base` execution, model fees, 2016-01-04 → 2026-06-30: 2,636 common returns, no
truncation. Tranches are the average of the five normalised curves, i.e. five equal parts at
the start, each reviewed on a different day, never rebalanced between parts. Zero-rate
Sharpe, CAGR and max drawdown come from `strategy_metrics`; analysis:
`ML-Training-Pipeline/scripts/gate_review_day.py`.

| Arm | Zero-rate Sharpe | CAGR | Max drawdown | Switches / yr | Cumulative fees / starting capital |
|---|---|---|---|---|---|
| `w0` Monday (published) | 1.314 | 16.53% | −15.21% | 12.8 | 2.42% |
| `w1` Tuesday | 1.121 | 14.84% | −19.59% | 12.5 | 1.86% |
| `w2` Wednesday | 1.118 | 14.10% | −31.90% | 13.1 | 2.06% |
| `w3` Thursday | 1.323 | 17.12% | −14.82% | 11.6 | 2.10% |
| `w4` Friday | 1.427 | 18.10% | −16.15% | 11.5 | 2.25% |
| `x0` Monday + daily exit | 1.206 | 13.49% | −16.10% | 16.0 | 2.55% |
| `x1` Tuesday + exit | 1.183 | 14.08% | −20.15% | 17.0 | 2.70% |
| `x2` Wednesday + exit | 1.133 | 13.14% | −20.68% | 17.0 | 2.59% |
| `x3` Thursday + exit | 1.215 | 13.87% | −15.04% | 17.0 | 2.68% |
| `x4` Friday + exit | 1.238 | 13.98% | −13.70% | 15.8 | 2.66% |
| `d` daily review | 1.330 | 17.08% | −15.24% | 23.2 | 4.38% |
| Tranches `w0`-`w4` | 1.358 | 16.23% | −13.90% | — | — |
| Tranches `x0`-`x4` | 1.237 | 13.72% | −16.48% | — | — |

**Reproduction witness.** `w0` gives Sharpe 1.3138, CAGR 16.535%, max drawdown −15.21% and
134 switches, against 1.3139 / 16.54% / −15.21% / 134 in #19929. Cumulative fees differ
slightly (2.420% of starting capital vs 2.408%): replay drift, reported without correction.

**Reading on the pre-registered grid** (descriptive, no p-value):

- **H1 — REVIEW-DAY LUCK MATTERS.** CAGR across the five days spans 14.10% (Wednesday) to
  18.10% (Friday), 3.99 points (stdev 1.64), above the 2-point threshold. Sharpe spans
  0.310, max drawdown 17.08 points. One year carries most of the drawdown gap: in 2022
  Wednesday loses 27.6% while Monday loses 1.1% and Friday gains 5.9%. The gap is not only
  2022: in 2019 the days range from +9.6% to +22.4%, in 2025 from +16.9% to +35.0%. Minimum
  correlation of daily returns between days: 0.771 (Tuesday, Thursday).
- **H2 — THE DAILY EXIT NARROWS**, at the cost of level. The CAGR gap falls to 0.94 point
  (stdev 0.39) and the deepest drawdown goes from −31.90% to −20.68%. But median CAGR drops
  from 16.53% to 13.87%, median Sharpe from 1.314 to 1.206: the exit cuts relapses, then
  waits for the next review to come back, and misses mid-week rebounds (53 to 72 daily exits
  per arm).
- **H3 — TRANCHES AT THE MEDIAN.** Weekly tranches return 16.23% (0.31 point below the
  median) with a −13.90% max drawdown, better than each of the five days. Their Sharpe
  (1.358) beats the days' median (1.314).

The daily review `d` lands where the tranches do (Sharpe 1.330, drawdown −15.24%) with
twice the switches and 4.38% cumulative fees, against about 2.1% for a single day.

**Biases and limits.** One window, already seen by #19929 and #20006: these figures describe
that past and validate nothing prospective. The five days share the signal; they are not
five independent samples. Tranches are synthesised from the full-size curves: five parts five
times smaller would pay more fees per dollar under a per-order minimum commission, which is
not measured here. H2's "worst drawdown of the worst day" is read as the deepest of each
family's five drawdowns. The `base` mode keeps its refused buys (see the French README's
execution caveats); all eleven arms share them. The published Monday stays the default; no
day is picked from this table.

Traces: `G:\\Mon Drive\\MyIA\\IA\\QC-traces\\31049-gate-review-day` (plans, ids, series,
raw statistics, `measure.json`).

## Author claims confronted — repository measurements (QC Cloud, 2026-09-30)

| Author claim (2014-2026) | Value |
|---|---|
| Strategy Sharpe | 0.838 (vs QQQ 0.682, SPY 0.564) |
| 30-70 d × 10-30 d grid | 25/25 > SPY, 23/25 > QQQ, median 0.812 |

**Measured (QC project 37168922, one compile for all 4 runs, paired QQQ buy-and-hold benchmark):**

| Run | Period | Sharpe | CAGR | MaxDD | PSR |
|---|---|---|---|---|---|
| **Gate IS** | 2016-01 → 2021-12 | **1.133** | 18.51% | **14.40%** | 56.4% |
| QQQ-hold IS (benchmark) | 2016-01 → 2021-12 | 0.961 | 24.74% | 28.20% | 36.0% |
| **Gate OOS** | 2022-01 → 2026-06 | **0.640** | 14.87% | **15.20%** | 14.3% |
| QQQ-hold OOS (benchmark) | 2022-01 → 2026-06 | 0.426 | 15.25% | 34.70% | 5.9% |

**Reading**: the gate beats the QQQ buy-and-hold on a risk-adjusted basis in **both** windows (OOS Sharpe +50%, OOS MaxDD cut by 2.3x — 15.2% vs 34.7%, while covering the 2022 bear) at equal CAGR. This reading is descriptive: the paired difference test of #19929, over the common 2016-2026 period, concludes **NO BEATS** (Sharpe gap of +0.353 vs QQQ, Holm p = 0.2952; tables in the [French README](README.md)). Honest caveats: OOS PSR 14.3% (the probability that the true Sharpe exceeds 1, not a test of the edge, [how to read it, in French](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)), and the repository's BTC tranche-11 cohort measured no **crypto → crypto** edge — the edge here lives on the **crypto → equity** face. The `Alive — risk-adjusted` status (`docs/qc/qc-strategies-status.md`) reflects the descriptive reading, not the difference test.

## Structure

- `main.py` — LEAN algorithm with no ML: the article's gate is a pure regime filter.
- No research notebook: unlike `DynamicVIXSpyRegime-QC` (RandomForest overlay), there is nothing to train — the distillate is the filter itself.
