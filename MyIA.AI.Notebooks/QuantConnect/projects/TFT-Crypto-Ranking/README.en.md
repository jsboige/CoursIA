# TFT-Crypto-Ranking

**Type:** Research (no deployable algorithm, research-only notebook)

**Asset class:** Crypto (BTC-USD, ETH-USD)

**Cloud project ID:** N/A (research-only, no deployable algorithm)

## Description

Research notebook applying the Temporal Fusion Transformer (TFT, Lim et al. 2021) for crypto cross-sectional ranking (BTC vs ETH direction prediction). Uses 26 features (11 BTC-specific + 11 ETH-specific + 4 cross-asset). Architecture includes Variable Selection Network (VSN), Gated Residual Network (GRN), LSTM encoder, and multi-head attention. Walk-forward 5-fold validation across 4 seeds with 10bps transaction costs. The BTC buy-and-hold witness, computed on the same test windows as the models, reaches Sharpe 0.708. Best model: TFT (Sharpe 0.781, edge +0.073, z=1.20); DLinear baseline reaches Sharpe 0.676. Verdict: INCONCLUSIVE (z=1.20, insufficient for BEATS threshold).

## Results

| Model | Parameters | Accuracy | Mean Sharpe ± std | Edge vs witness | z |
|---|---:|---:|---:|---:|---:|
| TFT | 30,857 | 52.9% | 0.781 ± 0.969 | +0.073 | 1.20 |
| BTC held (witness) | — | — | 0.708 | — | — |
| DLinear | 122 | 52.8% | 0.676 ± 1.231 | -0.033 | -0.61 |
| LSTM | 56,897 | 51.6% | 0.542 ± 1.118 | -0.166 | -6.02 |

The `INCONCLUSIVE` verdict is about the TFT, the best of the three. The notebook requires `z` above 2 to conclude `BEATS`.

In the first version, the target and the simulated return covered two different days, and DLinear came first (0.742 against 0.656 for the TFT). See [#36438](https://github.com/jsboige/CoursIA/issues/36438). The French page works through an example.

## How to Run

### Lean CLI
Not applicable (research-only notebook, no `main.py`).

### QC Cloud
Not applicable. Run the research notebook locally with Python 3.10+ and PyTorch.

### Local
```bash
papermill research.ipynb output.ipynb
```

## Backtest Metrics

| Method | Rebalance | Key Parameters |
|--------|-----------|----------------|
| TFT cross-sectional ranking | N/A (research) | 26 features, VSN+GRN+LSTM+attention, walk-forward 5-fold x 4 seeds, 10bps T-cost |

## Files

| File | Description |
|------|-------------|
| `research.ipynb` | Research notebook with TFT model for crypto ranking, feature engineering, and walk-forward validation |
| `_generate_research.py` | Script that generates the research notebook |

## References

- Lim, B. et al. (2021). *Temporal Fusion Transformers for Interpretable Multi-horizon Time Series Forecasting*. International Journal of Forecasting.
- [QuantConnect Documentation](https://www.quantconnect.com/docs/)
