# ML-Classification

ML Classification strategy using a pre-trained model loaded from QuantConnect ObjectStore.

## Prerequisites

This strategy **requires a pre-trained model** stored in QC ObjectStore. It cannot run as a standalone backtest without the model artifact.

### Setup Steps

1. Open the QC Research environment
2. Run `QC-Py-Research-01-Classification-Python.ipynb` to train the model
3. Save the model to ObjectStore using `qb.object_store.save_bytes()`
4. Then run this algorithm as a backtest

### ObjectStore Keys

- `classification_model` — Random forest written as **JSON** (list of trees: children, threshold, class distribution at the leaves), read back by `JsonForest` in `main.py`; no pickle is written nor read
- `classification_config` — Model configuration JSON (feature columns, thresholds)

## Strategy Logic

- Predicts market direction (up/down) at T+1 using a RandomForest classifier
- Goes long when predicted probability > 0.55
- Liquidates when predicted probability < 0.45
- Trades SPY daily from 2026-06-10 to 2027-01-01 (after both training histories), with 260 warm-up closes
- Computes the fifteen features with the notebook formulas (simple-average RSI, ewm with adjust=False, pct_change returns, rolling std with ddof=1) on the last 260 closes
- Stops with an explicit error when `classification_model` is missing or unreadable

## Controls and backtest

`python projects/ML-Classification/check_feature_parity.py` compares the fifteen features computed by `main.py` with the notebook formulas at the same date and checks that a missing or unreadable model raises. On the same window (260 closes), the max relative gap is 4.068e-16 and it falls only on the two volatilities (`volatility_10d` 4.068e-16, `volatility_20d` 1.863e-16) — pandas rolling standard deviation against the NumPy one, not a formula gap; the thirteen other features are exactly 0.000e+00. Against a 520-close history, the EMA 50 warm-up gap is 2.513e-07 (threshold 5e-05).

Cloud backtest `CoursIA-ML-Classification-36433` (project 42041267), 2026-06-10 to 2027-01-01: 142 tradeable dates, 13 orders, Sharpe -0.446, CAGR -4.154%, max drawdown 12.800%, net profit -2.352%.

`python projects/ML-Classification/check_model_json_parity.py` trains a forest with the notebook settings, exports it to the JSON format and compares the probabilities of `JsonForest` with `RandomForestClassifier.predict_proba` (max gap 2.220e-16 over 50 rows). It also checks that the export in both notebooks writing the key is identical, line for line, to the one the control uses; the negative controls are explicit (a tampered threshold changes the probabilities, an unknown forest format is refused). The `classification_model` key must be **regenerated** by the notebook: the artifact currently stored still uses the old pickle format.

## PEP8 Compliance

All custom methods use `snake_case` naming per PEP8 conventions. QC Framework methods (`Initialize`, `OnData`, etc.) retain their PascalCase naming as required by the API.
