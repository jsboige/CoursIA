# ETF-Pairs — cointegrated pairs trading

**Status**: **DEFECTS FIXED, NEGATIVE RESULT** (24/12/2026) — the announced rule is finally executed, and once executed it **loses money** over 2015-2024 (Sharpe -0.568). The strategy is kept as a pedagogical counter-example: this time, the reason is the hypothesis itself.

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

| Metric | Before (`main` code) | Dispatch fixed only | **Delivered state (both fixes)** |
|--------|----------------------|--------------------|----------------------------------|
| Sharpe | -0.295 | +0.186 | **-0.568** |
| CAGR | -1.059 % | +4.891 % | **-0.900 %** |
| Max drawdown | 26.6 % | 13.7 % | **14.3 %** |
| Net profit | -101 052.78 $ (-10.105 %) | +612 704.86 $ (+61.27 %) | **-86 516.75 $ (-8.652 %)** |
| Orders | 7 686 | 4 453 | 1 038 |
| Fees | -128 793.01 $ | -99 881.33 $ | -10 300.62 $ |
| Volume | 1 150 693 556.19 $ | 432 423 663.46 $ | 28 274 858.48 $ |
| PSR | — | 0.084 % | 0.000 % |
| Benchmark correlation | — | 0.029 | -0.086 |

QC Cloud backtests: `c8f6616d13606199cd380272cdbb0115` (before), `dd561c8449db28d5d29ca6b11ca18a03` (dispatch fixed only), `a8a6c9656af8fcde2c52026261f89562` (delivered state).

Reproducibility control run: `1563fe2cb689f6074a3f2540a35e3f66` replays the "before" column with `main`'s `alpha.py` restored byte for byte — **identical figures** (Sharpe -0.295, CAGR -1.059 %, MaxDD 26.6 %, -101 052.78 $, 7 686 orders, -128 793.01 $ in fees).

## The first defect: the announced rule was never executed

LEAN calls `update(self, algorithm, data)` on the alpha model. The Python class `FilteredPairsAlphaModel` (subclass of `PearsonCorrelationPairsTradingAlphaModel`) **did not override** `update`: the **parent** method — written in C# — ran instead. It traded the **most correlated** pair of the universe, with no cointegration test and no half-life test, and `generate_insights` — the entire announced logic — was **never called**.

Measured consequence: 7 686 orders and 128 793 $ of fees over ten years (12.9 % of the capital), while the cointegration rule never played.

Fix (commit `08e426cad88ee`): `update` delegates to `generate_insights`, and `on_securities_changed` is neutralised — the pairs come from the algorithm (Monday selection), not from the parent class computation.

Second trap fixed along the way: on a dividend day, `symbol in data` is true while `data[symbol].Close` is `None`; the read crashed the algorithm. The code now requires the bar (`data.bars.contains_key`) and reads prices as `float`.

## The second defect: the alpha kept stale pairs

When the weekly selection retained **no** cointegrated pair, `RebalancePairs` returned without doing anything: the alpha kept the previous week's pairs, and the engine kept trading a signal that no longer had any ground.

Fix (commit `7c72f8602234a`): the three exits of the method now empty the alpha (`update_pairs([], {})`) — fewer than two active symbols, empty history, no qualified pair.

**This fix changes the result, and it is the one that does.** After the dispatch fix alone, the table measured a Sharpe of **+0.186** (4 453 orders). After the second fix, the same code reports **-0.568** (1 038 orders): the orders that carried the gain were precisely the ones trading pairs that no longer cointegrated. A positive result obtained right after a fix must be re-audited before it is published.

## What the numbers say — and what they do not

- The announced rule, once really executed **and** its environment cleaned up, gives a **negative** result over 2015-2024: Sharpe -0.568, CAGR -0.900 %, net profit -86 516.75 $ (-8.65 % of the capital).
- What the correction does improve is the **risk**: drawdown goes from 26.6 % to 14.3 %, fees from 128 793 $ to 10 301 $, traded volume from 1.15 billion to 28.3 million. The strategy trades less, and less badly — but it earns nothing.
- Fees are no longer the issue (1.03 % of the capital): it is the **signal** that produces no gain. Hourly cointegration on these ten materials stocks does not give an exploitable signal on this universe.
- The PSR is 0.000 % (the PSR is floored at 0 as soon as the Sharpe is negative) and the benchmark correlation is -0.086: no relation to the market, hence no diversification argument either.

## The previously published numbers were wrong

The previous version of this README claimed Sharpe -0.706, CAGR -4.7 %, max drawdown 35.0 %, period 2020-2026. **No code produced those values.** The 2020-2026 period and the instrument set came from `quantbook.ipynb`, which analyses a completely different universe (SPY, QQQ, IWM, EFA, AGG, AAPL, MSFT, GOOGL, AMZN, NVDA); none of the three figures matched the `main` code or any measurement actually performed. The comparison table with `PairsTrading` rested on the same unmeasured basis and has been removed.

## Lessons

1. **A counter-example may come from a dispatch defect, not from the hypothesis.** Before concluding that a strategy "does not work", check *who calls what*: here the inherited method was running a different rule than the one documented.
2. **Fixing is not validating.** The result obtained after the first fix was positive (Sharpe +0.186) but statistically weak (PSR 0.084 %) — and it was in fact an artefact of the second defect. A positive figure is not a verdict: it asks for a counter-measurement.
3. **A README that publishes unmeasured figures is a wrong README.** Period, universe and figures must come from the same code and be citable by a run identifier.
4. **An inherited method that runs another rule is an invisible trap**: the symptom is a behavioural gap (7 686 orders), not an error.
5. **Re-measure the "after" column after every further fix.** The +0.186 did not survive the next correction: without that re-run, this README would have published a wrong result — the very one it claims to correct.

## References

- `quantbook.ipynb` — cointegration research (distinct universe: broad ETFs and mega-caps, 2020-2026)
- `PairsTrading/README.md` — the stock-based version, for comparison
- Commit `08e426cad88ee` — the alpha-model dispatch fix
- Commit `7c72f8602234a` — a rebalance with no qualified pair empties the alpha

---

**Note**: this strategy is not recommended for live trading. It serves as a pedagogical counter-example — and a counter-example in the *right* place: the defects were in the code, the written rule is now genuinely executed, and it produces no gain. This README says so.
