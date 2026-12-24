# ETF-Pairs — cointegrated pairs trading

**Status**: **DEFECT FIXED** (24/12/2026) — the announced rule is finally executed. The strategy remains weak (PSR 0.084 %): it is kept as a pedagogical counter-example.

## What the strategy really does

| Element | Value |
|---------|-------|
| Universe | the **10 largest constituents of the IYM ETF** (iShares U.S. Basic Materials ETF) — so **materials-sector stocks**, not ETFs |
| Window | 2015-01-01 → 2024-12-31, **hourly** data |
| Capital | 1 000 000 $, SPY benchmark, 14-bar warm-up |
| Pair selection | every Monday: Engle-Granger cointegration (p < 0.05), volatility > 0.01, half-life < 30 days; the 3 lowest-p-value pairs are kept |
| Signal | spread z-score (rolling beta 0.9/0.1), threshold 1.5 in absolute value, duration = 2 × half-life (30-day cap), 2-day cooldown |
| Construction | cointegrated portfolio model (lookback 120, weekly rebalance, 20 % cap), 8 % trailing stop |

> Read the name carefully: "ETF-Pairs" describes how the **universe is obtained** (constituents of an ETF), not ETFs being traded.

## Measurements (QC Cloud, same project, same window)

| Metric | Before (`main` code) | After (the fix) |
|--------|----------------------|----------------|
| Sharpe | -0.295 | **+0.186** |
| CAGR | -1.059 % | **+4.891 %** |
| Max drawdown | 26.6 % | **13.7 %** |
| Net profit | -101 052.78 $ (-10.105 %) | **+612 704.86 $ (+61.27 %)** |
| Orders | 7 686 | 4 453 |
| Fees | -128 793.01 $ | -99 881.33 $ |
| PSR | — | 0.084 % |
| Benchmark correlation | — | 0.029 |

QC Cloud backtests: `c8f6616d13606199cd380272cdbb0115` (before) and `dd561c8449db28d5d29ca6b11ca18a03` (after). Same project code (`main.py`, `universe.py`, `portfolio.py`, `risk.py`), only `alpha.py` differs.

Reproducibility control run: `1563fe2cb689f6074a3f2540a35e3f66` replays the "before" column with `main`'s `alpha.py` restored byte for byte — **identical figures** (Sharpe -0.295, CAGR -1.059 %, MaxDD 26.6 %, -101 052.78 $, 7 686 orders, -128 793.01 $ in fees).

## The defect: the announced rule was never executed

LEAN calls `update(self, algorithm, data)` on the alpha model. The Python class `FilteredPairsAlphaModel` (subclass of `PearsonCorrelationPairsTradingAlphaModel`) **did not override** `update`: the **parent** method — written in C# — ran instead. It traded the **most correlated** pair of the universe, with no cointegration test and no half-life test, and `generate_insights` — the entire announced logic — was **never called**.

Measured consequence: 7 686 orders and 128 793 $ of fees over ten years (12.9 % of the capital), while the cointegration rule never played.

Fix (commit `08e426cad88ee`): `update` delegates to `generate_insights`, and `on_securities_changed` is neutralised — the pairs come from the algorithm (Monday selection), not from the parent class computation.

Second trap fixed along the way: on a dividend day, `symbol in data` is true while `data[symbol].Close` is `None`; the read crashed the algorithm. The code now requires the bar (`data.bars.contains_key`) and reads prices as `float`.

## What the numbers say — and what they do not

- The announced rule, once really executed, gives a **positive** result over 2015-2024 (Sharpe +0.186) and brings the drawdown from 26.6 % down to 13.7 %.
- It is nonetheless a **weak strategy**: PSR 0.084 %, benchmark correlation 0.029. Hourly cointegration on these ten materials stocks does not produce an exploitable signal.
- Fees absorb 16 % of the net profit: a z threshold of 1.5 is too low for an hourly cadence.

## The previously published numbers were wrong

The previous version of this README claimed Sharpe -0.706, CAGR -4.7 %, max drawdown 35.0 %, period 2020-2026. **No code produced those values.** The 2020-2026 period and the instrument set came from `quantbook.ipynb`, which analyses a completely different universe (SPY, QQQ, IWM, EFA, AGG, AAPL, MSFT, GOOGL, AMZN, NVDA); none of the three figures matched the `main` code or any measurement actually performed. The comparison table with `PairsTrading` rested on the same unmeasured basis and has been removed.

## Lessons

1. **A counter-example may come from a dispatch defect, not from the hypothesis.** Before concluding that a strategy "does not work", check *who calls what*: here the inherited method was running a different rule than the one documented.
2. **Fixing is not validating.** The obtained result is positive but statistically weak (PSR 0.084 %): say so rather than selling the strategy.
3. **A README that publishes unmeasured figures is a wrong README.** Period, universe and figures must come from the same code and be citable by a run identifier.
4. **An inherited method that runs another rule is an invisible trap**: the symptom is a behavioural gap (7 686 orders), not an error.

## References

- `quantbook.ipynb` — cointegration research (distinct universe: broad ETFs and mega-caps, 2020-2026)
- `PairsTrading/README.md` — the stock-based version, for comparison
- Commit `08e426cad88ee` — the alpha-model dispatch fix

---

**Note**: this strategy is not recommended for live trading. It serves as a pedagogical counter-example — but a counter-example in the *right* place: the defect was in the code, and the strategy, once executed as written, is not a bargain either.
