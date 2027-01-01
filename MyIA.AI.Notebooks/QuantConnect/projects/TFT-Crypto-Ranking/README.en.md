# TFT-Crypto-Ranking

**Type:** Research (no deployable algorithm, research-only notebook)

**Asset class:** Crypto (BTC-USD, ETH-USD)

**Cloud project ID:** N/A (research-only, no deployable algorithm)

## Description

Research notebook applying the Temporal Fusion Transformer (TFT, Lim et al. 2021) for crypto cross-sectional ranking (BTC vs ETH direction prediction). Uses 26 features (11 BTC-specific + 11 ETH-specific + 4 cross-asset). Architecture includes Variable Selection Network (VSN), Gated Residual Network (GRN), LSTM encoder, and multi-head attention. Walk-forward 5-fold validation across 4 seeds with 10bps transaction costs. DLinear baseline achieved Sharpe 0.742. Verdict: INCONCLUSIVE (z=1.33, insufficient for BEATS threshold).

## Results

| Model | Parameters | Accuracy | Mean Sharpe ± std | z |
|---|---:|---:|---:|---:|
| DLinear | 122 | 53.6% | 0.742 ± 1.201 | 1.33 |
| LSTM | 56,897 | 51.8% | 0.607 ± 1.080 | -0.03 |
| TFT | 30,857 | 52.3% | 0.656 ± 1.037 | 0.85 |

The `INCONCLUSIVE` verdict is about DLinear, the best of the three. The notebook requires `z` above 2 to conclude `BEATS`.

**Accuracy and return refer to two different days.** For a sequence of index `i`, the model is trained on the move from close `i+1` to close `i+2`, while the simulation collects the move from `i` to `i+1`. The simulation does not look ahead, but the model is judged on a day it was not trained to predict. The fix is tracked in [#36438](https://github.com/jsboige/CoursIA/issues/36438); the figures above predate it. The French page works through an example.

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
