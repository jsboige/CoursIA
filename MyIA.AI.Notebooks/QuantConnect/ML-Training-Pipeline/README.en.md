# ML Training Pipeline for Financial Prediction

Complete training pipeline for ML models on financial OHLCV data. Designed for GPU training with CPU dry-run validation. All GPU scripts use thermal-safe training via `shared/gpu_training.py` (MAX_TEMP=80C, AMP, batch_thermal_check).

## 4-Type Classification

All notebooks in this directory are **(c) standalone research** — independent analysis using local data (yfinance, sklearn, PyTorch), no QuantConnect Cloud dependency.

| Notebook | Topic | Type |
|----------|-------|------|
| `QCPipeline-01-ML-Research-Template-Python.ipynb` | Template for ML research | (c) |
| `QCPipeline-02-M16-HAR-Asymmetric-Semivariance-Python.ipynb` | M16 — Asymmetric HAR, debiased: does the signal survive outside the bias? | (c) |
| `QCPipeline-03-What-DL-Can-Predict-Python.ipynb` | What DL can predict in finance | (c) |
| `QCPipeline-04-L1-TSMOM-Python.ipynb` | L1 TSMOM — time-series momentum baseline (NO BEATS) | (c) |
| `QCPipeline-05-L2-Dual-Momentum-Python.ipynb` | L2 Cross-sectional + dual momentum (NO BEATS) | (c) |
| `QCPipeline-06-L3-Trend-Python.ipynb` | L3 Trend long-horizon — directional LSTM (NO BEATS) | (c) |
| `QCPipeline-07-L4-Decision-Transformer-Python.ipynb` | L4 Decision Transformer (NO BEATS under the causal protocol, #21187) | (c) |
| `QCPipeline-08-XRP-DT-Foldwise-Research-Python.ipynb` | XRP Decision Transformer: fold-wise §C validation (per-bucket verdicts) | (c) |
| `QCPipeline-09-HMM-Alpha-Research-Python.ipynb` | Gaussian HMM for alpha trading (Broad Ch6 Ex4) | (c) |
| `QCPipeline-10-HMM-Alpha-DM-Research-Python.ipynb` | HMM-alpha: strict Diebold-Mariano test validation (50 bps stress, INCONCLUSIVE) | (c) |
| `QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb` | DLinear-vol: linear DL vs HAR (pure forecasts) | (c) |
| `QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb` | HMM regime-switching HAR: when structural sophistication hurts | (c) |
| `QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb` | TFT (Temporal Fusion Transformer): the failure of over-parameterization | (c) |
| `QCPipeline-14-M11e-Ensemble-Research-Python.ipynb` | HAR-Kelly ensemble: dilution confirmed (3rd failure axis) | (c) |
| `QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb` | HAR-RV-J: jump decomposition (Andersen-Bollerslev-Diebold 2007) | (c) |
| `QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb` | Log-LSTM RV: sequential memory for realized variance | (c) |
| `QCPipeline-17-M4-DLinear-Vol-SC-Validation-Python.ipynb` | M4 — DLinear-vol: §C registry entry (multi-seed conjunction + DM `loss_fn="linear"`) | (c) |
| `QCPipeline-18-M15-LSTM-RV-SC-Validation-Python.ipynb` | M15 — LSTM RV: §C registry entry (2nd §C entry, same protocol) | (c) |

Full classification: [docs/qc/qc-strategies-status.md](../../../docs/qc/qc-strategies-status.md)

## Curriculum V2 — Keepers from the 2026-05-16 gate (all removed since)

After 8 stages tested (S1–S8) on anti-FAANG/Mag7 universe (SPY, TLT, XLF, XLK, XLE, XLV, XLY, XLI, XLB, XLU, XLP), the 2026-05-16 gate retained **4 KEEPERS** under walk-forward 5-fold expanding, 4-seed block bootstrap (22-day blocks), tx costs 10bps rebalance + 50bps stress. The "strict OOS 2027 holdout" label matched no measurement: at that date the data stopped at 2026-05-01, the 2027 holdout was empty, and the results were in-sample walk-forwards (#21055). None of the four holds today: M15 was removed on 2026-08-17, M12 on 2026-09-13, S3 and S4 on 2026-10-20 (notes below the table):

| Stage | Strategy | Δ-Sharpe | Stat. Significance | MaxDD | Script |
|-------|----------|----------|--------------------|-------|--------|
| S1 vol | **M12 HAR-RV-J** (jump-augmented HAR) — **retiré des keepers le 2026-09-13** | n/a | Cycle 31 : p=0.0015 (56/84 sign-test) — **non confirmé** (note ci-dessous) | n/a | `m12_har_rv_j.py` |
| S1 vol | **M15 LSTM h=32** (log-RV LSTM) — **removed from keepers 2026-08-17** | n/a | Gate: p=0.0107 (53/84 sign-test, no DM test) — §C re-run: **NO BEATS** (44/84, p=0.372) | n/a | `m15_lstm_rv.py` |
| S3 regime | **HMM Regime** (2-state, daily) — **removed from keepers 2026-10-20** | n/a (in-sample +0.669, superseded) | **NO BEATS** causal: Δ-0.49 vs 50/50, Δ-0.65 vs SPY (Holm p=0.032) | -44.9% | `s3_hmm_regime.py` |
| S4 v2 | **Inverse-vol Ridge + HMM** — **removed from keepers 2026-10-20** | n/a (in-sample +0.325, superseded) | **INCONCLUSIVE** causal: Δ+0.24, Holm p=0.38, CI95 covers 0 | -17.6% | `s4_inverse_vol_ridge_v2.py` |

> **Amendement 2026-10-20 — S3/S4 re-measured causally, keepers removed** (#21633) : the figures above (+0.669 / +0.325) came from an HMM **fitted on the same block it labels**, read in smoothed probabilities (conditioned on the block's own future), named by the block mean, with no decision lag — a future read, not an OOS. Pre-registered re-measurement (causal fit on the strict past, 22-day refit, 1-day decision lag, Ledoit-Wolf HAC + Holm vs 50/50 SPY-TLT and SPY held, leak witness) : **S3 = NO BEATS** (causal Sharpe 0.37 vs B&H 0.72 ; the in-sample smoothed version carried +1.13 of it) and **S4 = INCONCLUSIVE** (Δ+0.24 not significant ; its witness is negative — the in-sample refit *hurt*). The S3+S4 portfolio recommendation below is **withdrawn**. Details : [`docs/Curriculum_V2_Meta_Analysis.md`](docs/Curriculum_V2_Meta_Analysis.md) and `scripts/results/s3_hmm_regime/verdict.md`.

> **Amendement 2026-09-13 — M12 revalidé NO BEATS** (#16004, Epic #1454) : sous protocole cluster symétrique (sept actifs, calibration train-only des deux côtés, DM sur perte MSE, sign-test binomial exact au niveau actif), M12 obtient **0/7 BEATS, p = 1,0** — ADA NO BEATS (3/3 horizons), ETH NO BEATS (h=5/h=10), cinq actifs INCONCLUSIVE. Le BEATS Cycle 31 (p=7,9e-7) n'est pas confirmé : il comptait quatre labels de seed bit-identiques d'un OLS déterministe comme répétitions et calibrait la baseline seule. Non réfuté définitivement — protocoles et fenêtres diffèrent. Détail : [`REGISTRY.md`](REGISTRY.md) §M12 et [`docs/M12_HAR_RV_J.md`](docs/M12_HAR_RV_J.md).

> **Amendement 2026-08-17 — M15 h=32 retiré** (#11395, #11468) : le BEATS de la gate reposait sur un sign-test du Sharpe Kelly, sans test Diebold-Mariano. Le re-run §C (DM sur la perte MSE, seeds 0/1/7/42, 84 combinaisons) le dément : erreur MSE plus élevée que HAR à tous les horizons (-9.1 % / -9.0 % / -10.9 % d'edge), gain de Sharpe non significatif (44/84, p=0.372). La revalidation cluster du 2026-10-01 (sept actifs, appariement par date d'origine, configuration h=64) conclut aussi **NO BEATS**. Détail : [`docs/M15_LSTM_RV.md`](docs/M15_LSTM_RV.md) et [`REGISTRY.md`](REGISTRY.md) §M15.

S1 long-horizon sweep also produced **8 BEATS multi-coin sur 16** (XRP h=66 13.5σ, ETH h=132 5.0σ, BTC h=22/66 BEATS). ~~Reco portfolio : S3 + S4 v2 monthly rebalance, Sharpe ~1.12~~ — **withdrawn 2026-10-20** (S3/S4 not confirmed causally, amendment above).

**Rejected stages** (NO BEATS) : S2 vol-ensembles (DM, MLP, GSP), S3 HMM Regime (removed 2026-10-20, causal re-measurement NO BEATS), S4 v2 Ridge+HMM (removed 2026-10-20, causal re-measurement INCONCLUSIVE), S5 stop-loss overlays, S6 LO-only sectors, S7 composites, S8 long-horizon classifiers (dir_acc ≠ edge).

> Detail complet : [`docs/Curriculum_V2_Meta_Analysis.md`](docs/Curriculum_V2_Meta_Analysis.md) — méthodologie, ablations, leçons. Pivot V2 documenté dans [`CURRICULUM.md`](CURRICULUM.md). 3 projets QC Cloud ont été construits sur les modèles de volatilité de la gate (M12, M15, baseline GARCH) avant leur retrait — cf [`../partner-course-quant-trading/README.md`](../partner-course-quant-trading/README.md).

## Architecture

```
scripts/
  # --- Data & Features ---
  features.py                      # Reusable feature engineering (indicators + caching)
  build_dataset_v2.py              # V2 dataset builder: panier + cross-asset features + regime labels
  data_utils.py                    # Data loading, synthetic generation, hashing
  garch_baseline.py                # GARCH(1,1) rolling refit (no data leak) + leaky comparison
  regime_detector.py               # Price-based regime detection (uptrend/downtrend/vol/black_swan)
  baselines.py                     # Majority-class, buy-hold, momentum baselines + Sharpe computation

  # --- Training: Core models ---
  train_classification.py          # RandomForest + XGBoost (CPU/GPU)
  train_lstm.py                    # PyTorch LSTM/GRU (GPU recommended)
  train_transformer.py             # Financial Transformer (GPU required for full scale)
  train_dqn_rl.py                  # DQN Reinforcement Learning (GPU recommended)

  # --- Training: Advanced architectures ---
  train_moe_regimes.py             # MoE with regime-aware routing (Issue #754 Phase B)
  train_moe.py                     # MoE with gating network
  train_patchtst.py                # PatchTST (Nie et al., ICLR 2023)
  train_itransformer.py            # iTransformer (Li et al., ICLR 2024)
  train_mamba.py                   # Mamba SSM baseline
  train_rl_dt.py                   # Decision Transformer for RL

  # --- Training: Volatility & regime ---
  train_volatility_garch_dl.py     # GARCH+DL hybrid volatility forecasting
  train_volatility_regime.py       # Volatility regime classifier
  train_regime_classifier.py       # HMM regime detection
  train_har_baseline.py            # HAR(1,5,22d) vs GARCH-rolling vs naive on crypto RV (#834 M2)
  train_realized_garch.py          # Realized GARCH (M10, Hansen et al. 2012)

  # --- Volatility sweep series (M10-M15) ---
  realized_variance.py             # Daily RV from intraday OHLCV + log transform
  intraday_loader.py               # yfinance hourly data loader with Parquet cache
  har_model.py                     # HAR(1,5,22) model + walk-forward for baseline
  simulate_har_kelly.py            # HAR Kelly sweep (M2 baseline)
  m11g_fee_aware_kelly.py          # Fee-aware Kelly framework (shared by all M-series)
  m11c_sharpe_test.py              # Ledoit-Wolf Sharpe diff SE + sign-test
  m12_har_rv_j.py                  # HAR-RV-J jump-augmented (M12)
  m13_ms_har.py                    # Markov-Switching HAR (M13, Hamilton 1989)
  m14_heavy.py                     # HEAVY bivariate (M14, Shephard & Sheppard 2010)
  m15_lstm_rv.py                   # Log-LSTM RV (M15, neural on log-realized variance)

  # --- Training: Graph Neural Networks ---
  train_gnn.py                     # GNN (GCN/GAT/RGCN) on crypto panier
  train_mtgnn.py                   # Multivariate Time-series GNN
  train_stgat.py                   # Spatial-Temporal GAT

  # --- Training: Baselines ---
  train_baselines_crypto_panier.py # Stage 0 baselines (10 coins, WF 5-fold x 4 seeds)

  # --- Evaluation ---
  eval_rl_dt.py                    # Decision Transformer checkpoint evaluation harness
  eval_chronos_bolt.py             # Chronos-Bolt zero-shot evaluation (Amazon, ~200M params)
  eval_kronos_zeroshot.py          # Kronos zero-shot evaluation (AAAI 2026, 4 sizes)
  eval_finstsb.py                  # FinTSB-style per-regime evaluation (4 regimes)
  eval_existing_checkpoints.py     # Full pipeline: WF + baselines + regimes + transaction costs

  # --- Infrastructure ---
  checkpoint_utils.py              # Shared PyTorch checkpoint saving (model.pt + metadata.json)
  launch_po2025_track_a1.py        # Sequential launcher: Transformer -> DQN -> LSTM
  launch_ai01_track_b.py           # Track B launcher (ai-01 RTX 4090 baselines)
  validate_training_package.py     # Validate all scripts with --dry-run
  registry_update.py               # Build REGISTRY.md from checkpoints
  walk_forward.py                  # Walk-forward splitter (expanding window, 5-fold)

checkpoints/                       # Saved models + metadata (auto-created)
  classification/<timestamp>/
  lstm/<timestamp>/
  transformer/<timestamp>/
  dqn/<timestamp>/
  moe_regimes/<timestamp>/
outputs/                           # Training logs and run artifacts
REGISTRY.md                        # Auto-generated checkpoint catalog
```

## Quick Start

### Validate the pipeline (CPU, no data needed)

```bash
python scripts/validate_training_package.py --verbose
```

### Train on real data

```bash
# Classification (RF/XGBoost)
python scripts/train_classification.py --data-dir ../datasets/yfinance --symbol SPY --start 2010-01-01

# LSTM
python scripts/train_lstm.py --data-dir ../datasets/yfinance --symbol SPY --hidden-size 256 --epochs 100

# Transformer (full scale for 24GB GPU)
python scripts/train_transformer.py --data-dir ../datasets/yfinance --symbol SPY \
    --d-model 256 --nhead 8 --num-layers 6 --dim-ff 1024 --epochs 100 --batch-size 64

# DQN RL agent
python scripts/train_dqn_rl.py --data-dir ../datasets/yfinance --symbol SPY \
    --hidden-size 512 --num-episodes 500
```

### Dry-run any script

```bash
python scripts/train_<model>.py --dry-run
```

Uses synthetic data, minimal epochs. Validates the full pipeline without GPU or real data.

## Models

### Core (direction prediction)

| Script | Model | Task | GPU | Target 24GB |
|--------|-------|------|-----|-------------|
| train_classification.py | RandomForest / XGBoost | Direction classification (up/down) | Optional | 200+ trees, depth 12 |
| train_lstm.py | LSTM / GRU | Return regression | Recommended | hidden=512, layers=4 |
| train_transformer.py | Transformer encoder | Return regression | Required | d_model=256, heads=8, layers=6 |
| train_dqn_rl.py | DQN | Trading actions (buy/sell/hold) | Recommended | hidden=512, 500 episodes |

### Advanced architectures (Issue #754)

| Script | Model | Task | GPU | Notes |
|--------|-------|------|-----|-------|
| train_moe_regimes.py | MoE + regime router | Direction via regime-aware experts | Recommended | LSTM/GRU/Transformer experts per regime (bull/bear/neutral/vol) |
| train_moe.py | MoE + gating network | Direction via mixture of experts | Recommended | Soft routing via gating |
| train_patchtst.py | PatchTST | Multi-variate forecasting | Required | Patch tokenization (ICLR 2023) |
| train_itransformer.py | iTransformer | Multi-variate forecasting | Required | Inverted attention on variates (ICLR 2024) |
| train_mamba.py | Mamba SSM | Sequence modeling | Recommended | State-space model baseline |
| train_rl_dt.py | Decision Transformer | RL via sequence modeling | Recommended | Offline RL, return-conditioned |

### Volatility & regime

| Script | Model | Task | GPU | Notes |
|--------|-------|------|-----|-------|
| train_volatility_garch_dl.py | GARCH(1,1) + DL hybrid | Volatility forecasting | Recommended | LSTM/Transformer/TFT correction on GARCH residuals |
| train_volatility_regime.py | Regime LSTM | Volatility regime detection | Optional | HMM + LSTM classifier |
| train_regime_classifier.py | HMM | Regime detection (bull/bear/neutral/vol) | CPU | Hidden Markov Model |

### Graph Neural Networks (crypto panier)

| Script | Model | Task | GPU | Notes |
|--------|-------|------|-----|-------|
| train_gnn.py | GCN / GAT / RGCN | Cross-asset spillover | Required | 10-coin crypto panier, rolling corr adjacency |
| train_mtgnn.py | MTGNN | Multivariate graph learning | Required | Learns graph structure |
| train_stgat.py | ST-GAT | Spatial-temporal attention | Required | Attention over spatial + temporal dims |

### Volatility baselines

| Script | Model | Task | GPU | Notes |
|--------|-------|------|-----|-------|
| train_har_baseline.py | HAR(1,5,22d) | Realized Variance forecast | CPU | Walk-forward 5-fold vs GARCH-rolling, crypto hourly OHLCV (#834 M2) |

### Volatility sweep series (M10--M15)

Systematic comparison of volatility models against HAR Classic Kelly on 7 crypto coins (BTC-USD, ETH-USD, SOL-USD, LTC-USD, XRP-USD, ADA-USD, DOT-USD), 3 horizons (h=1,5,10), 4 seeds (0,1,7,42), walk-forward 5-fold expanding. Kelly cap=1.0, fee=50bps. Verdict: sign-test paired Sharpe-diff vs HAR Classic, BEATS requires p<0.05 AND win>=60%.

| Script | Doc | Model | Params | Verdict |
| ------ | --- | ----- | ------ | ------- |
| train_realized_garch.py | M10_REALIZED_GARCH_VOL.md | Realized GARCH (Hansen et al. 2012) | ~8 | NO BEATS (MSE +62%) |
| simulate_har_kelly.py | M2_HAR_BASELINE.md | HAR Classic Kelly (Corsi 2009) | 4 | **Baseline** (Sharpe +0.313 vs BH) |
| m12_har_rv_j.py | M12_HAR_RV_J.md | HAR-RV-J (jump-augmented) | 7 | Cycle 31 : **BEATS** (p=7.9e-7) — **non confirmé** : revalidation cluster 2026-09-13 **NO BEATS** (0/7, p=1,0, #16004) |
| m13_ms_har.py | M13_MS_HAR.md | Markov-Switching HAR (Hamilton 1989) | 11 | NO BEATS (39/84, p=0.7774) |
| m14_heavy.py | M14_HEAVY.md | HEAVY (Shephard & Sheppard 2010) | 6 | NO BEATS (48/84, p=0.1149) |
| m15_lstm_rv.py | M15_LSTM_RV.md | Log-LSTM RV (Hochreiter 1997) | ~4.8K (h=32) / ~17.7K (h=64) / ~68.2K (h=128) | NO BEATS h=32 (44/84, p=0.372, §C #11395) / NO BEATS h=64/128 (runs not tracked) |

Supporting modules: `har_model.py`, `realized_variance.py`, `intraday_loader.py`, `m11g_fee_aware_kelly.py`, `m11c_sharpe_test.py`. Full roadmap: `docs/M_NEXT_VOL_PROPOSAL.md`.

### Evaluation harnesses

| Script | Purpose | Notes |
|--------|---------|-------|
| eval_rl_dt.py | DT checkpoint evaluation | Walk-forward OOS, majority-class comparison, transaction cost analysis |
| eval_chronos_bolt.py | Chronos-Bolt zero-shot | Amazon T5-based, ~200M params, 250x faster than original Chronos |
| eval_kronos_zeroshot.py | Kronos zero-shot | AAAI 2026, pre-trained on 12B K-lines, 4 model sizes (4M-499M) |
| eval_finstsb.py | Per-regime evaluation | 4 regimes (uptrend/downtrend/volatility/black_swan) |
| eval_existing_checkpoints.py | Full pipeline evaluation | WF + baselines + per-regime + transaction costs for any checkpoint |

### Dataset building

| Script | Purpose | Notes |
|--------|---------|-------|
| build_dataset_v2.py | V2 panier dataset builder | 26 symbols, 7 asset classes, cross-asset features, HMM+price regime labels (#754 Phase C) |

### Shared utilities

| Script | Purpose | Notes |
|--------|---------|-------|
| features.py | Feature engineering engine | Composable indicators with Parquet caching |
| data_utils.py | Data I/O utilities | Load yfinance/Binance, synthetic generation, SHA256 hashing |
| baselines.py | Baseline models | Majority-class, buy-hold, momentum. Sharpe computation |
| garch_baseline.py | GARCH utilities | Rolling refit (no data leak) vs leaky comparison. Realized vol computation |
| regime_detector.py | Regime detection | Price-based: uptrend/downtrend/volatility/black_swan |
| checkpoint_utils.py | Checkpoint I/O | `save_pytorch_checkpoint()`: model.pt + metadata.json with architecture/metrics/history |
| walk_forward.py | Walk-forward splitter | Expanding window, configurable n_splits |

### Baselines

| Script | Purpose | Notes |
|--------|---------|-------|
| train_baselines_crypto_panier.py | Stage 0 baselines (10 coins) | Majority, buy-hold, momentum, RF. WF 5-fold x 4 seeds, 10bps costs |

## Features Engineered

All indicators are available via `scripts/features.py` — composable functions with Parquet caching:

```python
from features import FeatureEngineer

engineer = FeatureEngineer(lookback=20)
features = engineer.transform(df, cache_path="cache/spy.parquet")
```

| Feature | Description |
|---------|-------------|
| ret_1d, ret_5d, ret_10d, ret_20d | Returns at multiple horizons |
| vol_5d, vol_20d | Realized volatility |
| vol_ratio | Volume vs 20-day average |
| ma_ratio_5/10/20/60 | Price vs moving average ratio |
| rsi_14 | Relative Strength Index (14-period) |
| macd, macd_signal | MACD indicator |
| bb_width | Bollinger Band width |
| true_range, atr_14 | True Range and ATR (requires OHLC) |
| obv | On-Balance Volume (rolling-std normalized) |

## Checkpoints

Each training run saves to `checkpoints/<model>/<timestamp>/`:

```
checkpoints/lstm/20260430_143022/
  model.pt (or model.joblib for sklearn)
  metadata.json
```

### metadata.json structure

```json
{
  "timestamp": "20260430_143022",
  "model_type": "lstm",
  "hyperparams": { ... },
  "metrics": { "mse": 0.000123, "direction_accuracy": 0.5432, ... },
  "history": { "train_loss": [...], "val_loss": [...] },
  "data_hash": "a1b2c3d4e5f6g7h8",
  "architecture": { "input_size": 14, "hidden_size": 128, "num_layers": 2 },
  "files": ["model.pt", "metadata.json"]
}
```

### Loading a checkpoint

```python
import torch, json
from pathlib import Path

ckpt = Path("checkpoints/lstm/20260430_143022")
metadata = json.loads((ckpt / "metadata.json").read_text())

# For PyTorch models (LSTM, Transformer, DQN)
from train_lstm import build_model
model = build_model(
    input_size=metadata["architecture"]["input_size"],
    hidden_size=metadata["architecture"]["hidden_size"],
    num_layers=metadata["architecture"]["num_layers"],
)
model.load_state_dict(torch.load(ckpt / "model.pt", weights_only=True))

# For sklearn models (classification)
import joblib
model = joblib.load(ckpt / "model.joblib")
```

## Data Sources

Designed to work with datasets from `scripts/datasets/` (Track A):

| Source | Script | Default path |
|--------|--------|--------------|
| yfinance | `download_yfinance.py` | `../datasets/yfinance/` |
| Binance | `download_binance_klines.py` | `../datasets/binance/` |
| Crypto archive | `manage_crypto_archive.py` | `../datasets/crypto_archive/` |
| QC lean-cli | `download_qc_data.py` | `../datasets/qc/` |

## Thermal Safety (GPU Training)

All GPU training scripts import from `shared/gpu_training.py` for thermal protection:

```python
from shared.gpu_training import batch_thermal_check, setup_amp, get_gpu_temp
```

| Function | Usage | Default |
|----------|-------|---------|
| `batch_thermal_check(temp, max_temp)` | Pause 30s if GPU exceeds threshold | max_temp=80C |
| `thermal_check(max_temp)` | Check between episodes (DQN) | max_temp=80C |
| `setup_amp(model, optimizer)` | Enable Automatic Mixed Precision | Enabled by default |
| `get_gpu_temp()` | Read GPU temperature via nvidia-smi | n/a |

**Thermal behavior**: When GPU exceeds MAX_TEMP, training pauses 30s. On laptops (MSI GE76 RTX 3080 Ti), expect ~80C baseline, meaning frequent thermal pauses. Training efficiency is ~2-5% wall time on thermally constrained hardware.

## Sequential Launchers

Track A1 (`launch_po2025_track_a1.py`) runs models sequentially with full thermal safety:

```bash
# Full Track A1: Transformer -> DQN -> LSTM
python scripts/launch_po2025_track_a1.py --symbol SPY --data-dir ../datasets/yfinance
```

Track B (`launch_ai01_track_b.py`) runs baselines on ai-01 (RTX 4090, no thermal issues).

## Dependencies

### Core (all scripts)

```
numpy
pandas
scikit-learn
joblib
```

### PyTorch (LSTM, Transformer, DQN)

```
torch>=2.0
```

### Optional

```
xgboost      # Enhanced classification (falls back to RF)
arch         # GARCH volatility models (garch_baseline.py, train_har_baseline.py)
hmmlearn     # HMM regime detection (train_regime_classifier.py)
fastparquet  # Parquet I/O for dataset V2 (build_dataset_v2.py)
pyarrow      # Parquet backend (build_dataset_v2.py)
```

## Recommended GPU Training Commands (RTX 4090 24GB)

```bash
# LSTM - full scale
python scripts/train_lstm.py --data-dir ../datasets/yfinance --symbol SPY \
    --hidden-size 512 --num-layers 4 --dropout 0.3 \
    --seq-len 60 --epochs 200 --batch-size 128 --lr 5e-4

# Transformer - max utilization
python scripts/train_transformer.py --data-dir ../datasets/yfinance --symbol SPY \
    --d-model 256 --nhead 8 --num-layers 6 --dim-ff 1024 --dropout 0.15 \
    --seq-len 60 --epochs 150 --batch-size 64 --lr 3e-4

# DQN - extended training
python scripts/train_dqn_rl.py --data-dir ../datasets/yfinance --symbol SPY \
    --hidden-size 512 --num-episodes 1000 --replay-size 200000 \
    --batch-size 128 --lr 5e-4 --eps-decay 0.997
```

## Validation (dry-run)

All scripts support `--dry-run` (synthetic data, 2 epochs) except `train_moe.py`, `train_volatility_garch_dl.py`, and `train_regime_classifier.py` (no dry-run flag).

```bash
# Validate all scripts
python scripts/validate_training_package.py --verbose
```

Dry-run results (CPU, Python 3.13, torch 2.11.0+cpu):

| Script | Status | DirAcc / Metric | Time |
|--------|--------|-----------------|------|
| train_classification.py | PASS | Acc=0.427 | ~2s |
| train_lstm.py | PASS | DirAcc=0.476, MSE=0.001 | ~7s |
| train_transformer.py | PASS | DirAcc=0.512, MSE=0.002 | ~7s |
| train_dqn_rl.py | PASS | OOS Sharpe OK | ~120s |
| train_moe_regimes.py | PASS | DirAcc=0.462, 2 folds | ~15s |
| train_gnn.py | PASS | Edge=-0.035 (FAILS baseline) | ~5s |
| train_patchtst.py | PASS | Edge=-0.169 (FAILS baseline) | ~5s |
| train_itransformer.py | PASS | Edge=-0.120 (FAILS baseline) | ~5s |
| train_mamba.py | PASS | Edge=-0.177 (FAILS baseline) | ~5s |
| train_mtgnn.py | PASS | Edge=-0.004 (FAILS baseline) | ~5s |
| train_stgat.py | PASS | Edge=-0.034 (FAILS baseline) | ~5s |
| train_rl_dt.py | PASS | Edge=+0.223 (BEATS baseline) | ~5s |
| train_volatility_regime.py | PASS | Acc=0.663, Edge=-0.266 | ~5s |

Note: dry-run uses synthetic random data. FAILS baseline is expected with random walks. Real-data results are in `results/` and on the cluster dashboard.

## Ladder #1409 — Final Verdicts (2026-06-12, COMPLETE)

Systematic evaluation of trading signal generation approaches, 7 hard disciplines (walk-forward 5-fold expanding, multi-seed >= 4, anti-FAANG universe, explicit tx costs + 50bps stress, deflated Sharpe, honest verdict).

| Rung | Model | Approach | Verdict | Key metric | Doc |
|------|-------|----------|---------|------------|-----|
| L1 | TSMOM | Time-series momentum | NO BEATS | net Sharpe -0.15 to 0.38 vs 1.13 for buy-and-hold; costs weigh (252d: 0.55 gross, 0.38 net) | `docs/L1_tsmom.en.md` |
| L2 | CS+DM | Cross-sectional + dual momentum | NO BEATS | best CS 252d delta -0.31 | `docs/L2_dual_momentum.en.md` |
| L3 | Trend | Regime + trend long-horizon | INCONCLUSIVE | 1/75 signal, median AUC 0.509, 300 combos | `docs/L3_trend_long_horizon.md` |
| L4 | Decision Transformer | Action-based (buy/hold/sell) | NO BEATS | 0/25 signal, median AUC 0.496, 100 combos measured out of 104 launched (VIX has no volume), causal protocol (#21187, #21584); the former 24/26 (AUC 0.558) came from a test return-to-go drawn from realized future returns | `docs/L4_decision_transformer.md` |
| L5 | Vol-targeted composite | Trend filter + 10% vol-targeting on S7 composite | NO BEATS | delta -0.236 vs S4 v2 (t=-2.49), DSR 0.074 | `docs/L5_vol_targeted_composite.md` |
| (side) | PatchTST | Forecast-based (return prediction) — mislabeled "L5" before 2026-06-12 | NO BEATS | 0/26, median AUC 0.501 | results not committed |

**Key findings**:

1. **Neither action-based nor forecast-based**: the DT's lead (classifies buy/hold/sell) over PatchTST (predicts return magnitude) came from a test return-to-go drawn from realized future returns. Re-measured under a causal protocol, both are NO BEATS (#21187).
2. **Trend overlays are systematically destructive** on this universe/period: L1, L2, L3 all NO BEATS, and the L5 ablation isolates the 12-1 TSMOM filter as the cause of its deficit (-0.260 alone vs -0.025 for vol-targeting alone).
3. **Vol-targeting is a risk tool, not alpha**: L5's 10% vol-target hits its risk objective (realised vol 10.3% vs 16.6%, reduced MaxDD) at ~zero Sharpe cost. Keep it as a risk overlay on a candidate strategy, not as a signal (the S3 and S4 v2 candidates meant here were removed on 2026-10-20, #21633).

Results committed to the repository: `scripts/results/{l3_trend_long_horizon,l4_decision_transformer,l5_vol_targeted}/results.json`. Those of L1, L2 and PatchTST are not. The extended DT multi-seed and its QC Cloud migration, planned after its BEATS, are moot since the causal re-measurement.

## Reproducibility

- **Data hash**: SHA256 of input dataset stored in metadata
- **Hyperparams**: All args saved verbatim
- **Training history**: Loss curves per epoch
- **Seeds**: Synthetic data uses seed=42; for production, set `PYTHONHASHSEED` and `torch.manual_seed()`

---

## Conclusion / Prochaines étapes

### Ce que ce pipeline démontre

Ce pipeline matérialise **l'empirisme honnête appliqué au ML financier** : plutôt que de revendiquer un edge sur un backtest unique, il teste systématiquement des familles de modèles (HAR-RV, LSTM, Transformer, DQN, Decision Transformer, GNN, HMM regime) sous une méthodologie stricte et publie les verdicts — y compris les échecs. L'arc pédagogique :

- **La rigueur méthodologique d'abord** : walk-forward 5-fold expanding, 4-seed block bootstrap, holdout 2027 réservé et jamais tuné (engagement prospectif : vide à la date de la gate du 2026-05-16, dont les résultats sont des walk-forward intra-échantillon, #21055), coûts de transaction réalistes (10bps rebalance + 50bps stress), univers anti-FAANG/Mag7 pour éviter le beta-loading déguisé. Ces choix sont **la condition de validité** de tout verdict — sans eux, un Sharpe spectaculaire n'est qu'un artefact.
- **Les leçons transversales** : (1) **le paradigme ne crée pas le signal** — l'avance du Decision Transformer (classifie buy/hold/sell) sur PatchTST (prédit la magnitude) venait d'un return-to-go de test tiré des rendements futurs réalisés ; re-mesurés sous protocole causal, les deux sont NO BEATS (#21187) ; (2) **trend overlays systématiquement destructeurs** sur cet univers/période (L1/L2/L3 tous NO BEATS, le filtre TSMOM 12-1 isolé comme cause du déficit L5) ; (3) **vol-targeting = outil de risque, pas d'alpha** (atteint sa cible de vol 10.3% vs 16.6%, réduit le MaxDD, à coût Sharpe ~nul).
- **Les keepers de la gate du 2026-05-16** (Curriculum V2) : ~~S3 HMM Regime (+0.669), S4 Inverse-vol Ridge+HMM (+0.325), M15 LSTM-RV~~ — aucun ne tient. **Amendement 2026-10-20** (#21633) : S3 et S4 sont **retirés** — re-mesure causale pré-enregistrée (fit sur le passé strict, décalage 1 jour, Ledoit-Wolf + Holm, témoin de fuite) : **S3 NO BEATS** (le +0.669 était porté par un HMM lissé conditionné au futur de son propre bloc : +1.13 de Sharpe in-sample), **S4 INCONCLUSIVE** (Δ+0.24, Holm p=0.38) ; la reco portfolio S3+S4 (Sharpe ~1.12) est retirée. **Amendement 2026-09-13** : M12 HAR-RV-J, quatrième keeper historique, est **retiré** — revalidation cluster symétrique **NO BEATS** (0/7, p=1,0, #16004) ; son BEATS Cycle 31 (pseudo-réplication de seeds d'un OLS déterministe + calibration asymétrique de la baseline) n'est pas confirmé, sans réfutation définitive (protocoles et fenêtres diffèrent). **Amendement 2026-08-17** (#11395) : M15 LSTM-RV h=32 est **retiré** — le re-run §C (DM sur la perte MSE) rend **NO BEATS** (44/84, p=0.372, erreur MSE plus élevée que HAR à tous les horizons), et la revalidation cluster du 2026-10-01 aussi.
- **La transparence sur les échecs** : le Ladder #1409 documente publiquement que tous ses échelons sont NO BEATS, L4 compris depuis sa re-mesure causale (#21187). C'est aussi important pédagogiquement que les keepers — **la plupart des idées ML ne battent pas le buy-and-hold**, et le savoir vaut mieux que l'illusion.

### Prochaines étapes

1. **Reproduire les verdicts** : cloner le repo, installer les dépendances (`Dependencies` ci-dessus), lancer `python scripts/validate_training_package.py` pour vérifier les quatre scripts d'entraînement de base en `--dry-run`, puis relancer M15 sur les données du pipeline (`python scripts/m15_lstm_rv.py`) et retrouver son NO BEATS §C. Les scripts S3/S4 restent disponibles (`python scripts/s3_hmm_regime.py`, `--witness` pour le témoin de fuite) comme études de cas de lecture du futur.
2. **Bilan L4 Decision Transformer** : NO BEATS sous protocole causal (0/25 avec signal, AUC médiane 0.496, #21187). Le BEATS panel @10bps (24/26) venait d'un return-to-go de test tiré des rendements futurs réalisés ; le carnet `QCPipeline-07-L4-Decision-Transformer-Python.ipynb` refait la mesure en fermant cette porte (#21584).
3. **Migration QC Cloud** : les modèles du pipeline sont des modèles research standalone (type (c), données yfinance) ; aucun n'a aujourd'hui de BEATS confirmé. Un modèle qui en obtiendrait un passerait ensuite dans un `QCAlgorithm` (cf. `../projects/` et la série QC-Py).
4. **Surveiller la thermal safety** : tout training GPU doit passer par `shared/gpu_training.py` (MAX_TEMP=80C, AMP) — le repo RTX 3090/4090 a déjà subi des throttling thermiques.
5. **Consulter le REGISTRY** : [`REGISTRY.md`](REGISTRY.md) catalogue les 70+ checkpoints par stage (-1/0/1/2) avec verdict BEATS/FAIL/MIXED et l'audit Anti-Bias.
6. **Lire la méta-analyse** : [`docs/Curriculum_V2_Meta_Analysis.md`](docs/Curriculum_V2_Meta_Analysis.md) pour la synthèse cross-iteration (parcimonie vs expressivité, vol vs direction).

> **Rappel honnête** : ce pipeline est un **standalone research** (type (c), données yfinance locales). Les verdicts (BEATS, NO BEATS) sont valables sur l'univers et la période testés. Un edge en research standalone n'est pas un edge en production — la migration QC Cloud avec les données du fournisseur, les frais effectifs et le slippage est l'étape de validation obligatoire avant tout déploiement.
