# Vol-GARCH-Target

**Asset class:** Multi-asset (Equities, Bonds, Commodities)

**Cloud project ID:** See `config.json` (local-id: 209093652)

## Description

GARCH(1,1) volatility targeting strategy on six assets (SPY, EFA, EEM, TLT, GLD, DBC). Each Monday, an asset above its 200-day simple moving average (SMA200) gets the weight `min(10% / forecast annualized volatility, 30%)`; below it, the asset is not held. Weights are divided by their sum when it exceeds 1. Model is refit every 22 trading days on a 500-day training window.

What the rule does in practice (#34690): the 30% cap binds whenever the forecast volatility is below 33.3%, which is almost always the case for these six ETFs. On QC nodes the cap sets 99.4% of the non-zero weights in the 2018-01 to 2025-01 backtest and 97.5% in the 2023-11 to 2026-07-28 backtest (after the likelihood alignment, #34782; 98.5% and 97.0% before). The trend filter and the cap decide the weights, not the variance forecast. The measure is reported in the French README (`README.md`, sections « Ce que décide la prévision » and « Vraisemblance GARCH alignée »).

## How to Run

### Lean CLI
```bash
lean backtest --algorithm Vol-GARCH-Target/main.py
```

### QC Cloud
Open the cloud project (local-id: 209093652), compile and run a backtest.

## Backtest Metrics

| Method | Rebalance | Key Parameters |
|--------|-----------|----------------|
| GARCH(1,1) vol targeting | Weekly (Monday) | Vol target 10%, 30% per-asset cap, SMA200 trend, 500-day window, refit every 22 days |

### Aligned baseline (2018-2025)

Verified on QC Cloud (project 33245149, backtest `a0f7a5b59e878becd574612b85791d51`).

| Period | Sharpe | CAGR | MaxDD | PSR |
|--------|--------|------|-------|-----|
| 2018-2025 (aligned) | 0.325 | 6.97% | 10.80% | 14.9% |

The strategy's strength is risk control, not return. MaxDD 10.80% is the tightest of
the backbone baselines to date (cf GlobalMacro-Regime 22.8%, HAR-RV-J-Kelly 37.1%,
Cloud-VolTargeting single-asset 38.2%) -- the SMA200 trend filter and the 30%
per-asset cap hold drawdowns in check: a control with no variance forecast (mode
`flat`, #34690) has a 10.9% maximum drawdown, against 10.9% for the strategy after
the likelihood alignment (#34782; 10.6% before). Sharpe 0.325 is positive but modest, and PSR 14.9% makes
a true Sharpe above 1 unlikely ([how to read it, in French](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Notably it beats Cloud-VolTargeting (single-asset SPY, realized-vol,
150% clamp) on both Sharpe (0.325 vs 0.207) and MaxDD (10.8% vs 38.2%). This gap
cannot be credited to the GARCH forecast: the `flat` control does without it, with no
established Sharpe gap to the strategy (#34690). What remains is six-asset
diversification, the trend filter and the absence of leverage, which this comparison
does not separate. Promoted Tier 4 (Untested) to Tier 2 (Historique). See
the comparative-backtests doc for the cross-strategy table.

## Files

| File | Description |
|------|-------------|
| `main.py` | GARCH(1,1) volatility targeting with SMA200 trend filter on 6 multi-asset ETFs |
| `config.json` | Project configuration (local-id) |
| `research.ipynb` | Research notebook with GARCH model analysis and parameter exploration |

## References

- Bollerslev, T. (1986). *Generalized Autoregressive Conditional Heteroskedasticity*. Journal of Econometrics.
- [QuantConnect Documentation](https://www.quantconnect.com/docs/)
