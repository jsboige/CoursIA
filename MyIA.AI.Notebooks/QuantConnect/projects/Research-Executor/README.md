# Research-Executor

**Type:** Utility (research execution harness, not a trading strategy)

**Asset class:** Multi-asset (research execution harness)

**Cloud project ID:** N/A

## Description

Framework that executes embedded research notebooks as a QC algorithm within a 2-day backtest window (2024-01-02 to 2024-01-03). Uses a MockQB class to simulate QuantBook environment for notebooks. The embedded research topics include: asset class momentum, commodity term structure, defensive ETF rotation, short harvest, macro factor rotation, Piotroski F-score, puppies of the Dow, and volatility regime ML. Saves executed notebooks to the QC object store.

## How to Run

### Lean CLI
```bash
lean backtest --algorithm Research-Executor/main.py
```

### QC Cloud
Create a new project, upload `main.py` and all research notebooks, compile and run a backtest.

### Research Notebook
```bash
papermill runner.ipynb output.ipynb
```

## Backtest Metrics

| Method | Rebalance | Key Parameters |
|--------|-----------|----------------|
| Research harness | N/A (execution framework) | 2-day window, MockQB simulation, Object Store output |

## Files

| File | Description |
|------|-------------|
| `main.py` | Research executor algorithm that runs embedded notebooks via MockQB |
| `runner.ipynb` | Jupyter notebook runner for the research executor |
| `research.ipynb` | Index des notebooks de recherche |
| `QCExecutor-01-Asset-Class-Momentum-Python.ipynb` | Asset class momentum research notebook |
| `QCExecutor-02-Commodity-Term-Structure-Python.ipynb` | Commodity term structure research notebook |
| `QCExecutor-03-Defensive-ETF-Rotation-Python.ipynb` | Defensive ETF rotation research notebook |
| `QCExecutor-04-Long-Short-Harvest-Python.ipynb` | Notebook de recherche long-short harvest |
| `QCExecutor-05-Macro-Factor-Rotation-Python.ipynb` | Macro factor rotation research notebook |
| `QCExecutor-06-Piotroski-FScore-Python.ipynb` | Piotroski F-score research notebook |
| `QCExecutor-07-Puppies-of-Dow-Python.ipynb` | Puppies of the Dow research notebook |
| `QCExecutor-08-Volatility-Regime-ML-Python.ipynb` | Volatility regime ML research notebook |

## References

- [QuantConnect Documentation](https://www.quantconnect.com/docs/)
