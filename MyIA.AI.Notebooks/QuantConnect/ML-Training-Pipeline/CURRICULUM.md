# ML/Trading Curriculum SOTA 2026

Anti-bias multi-asset training pipeline for quantitative trading research.

> **>> Curriculum V2 (2026-05-16) FINAL SUMMARY:** voir [`docs/Curriculum_V2_Meta_Analysis.md`](docs/Curriculum_V2_Meta_Analysis.md)
>
> **4 KEEPERS confirmes apres 8 stages testes (S1-S8)**:
> - **S3 HMM Regime** (+0.669 delta-Sharpe, 4/4 seeds, MaxDD -39.1%)
> - **S4 v2 Regime+Ridge** (+0.325 delta-Sharpe, 4/4 seeds, MaxDD -17.7%)
> - **M12 HAR-RV-J** (vol-forecasting, p=0.0015 sign-test)
> - **M15 LSTM h=32** (vol-forecasting, p=0.0107 sign-test)
>
> Univers anti-FAANG/Mag7 : SPY, TLT, XLF, XLK, XLE, XLV, XLY, XLI, XLB, XLU, XLP.
> Recommended portfolio: S3+S4 v2 monthly rebalance, Sharpe ~1.12.
> Gate FERMEE 2026-05-16.

> **>> FINAL VERDICT (2026-06-23, consolidated in [`docs/archive/ml-trading-state.md`](../../../docs/archive/ml-trading-state.md) + [`REGISTRY.md`](REGISTRY.md) ladder #1409):**
> - **Direction / return forecasting is EXHAUSTED.** POST-FIX verdict = **0 BEATS / 14 FAILS** across MTGNN/LSTM/Transformer/PatchTST/iTransformer/Mamba/STGAT on SPY/BTC/multi. Do NOT re-attempt sequence-to-one direction models (DLinear/NLinear/PatchTST variants) — saturated, cf `ml-trading-state.md` §"A abandonner".
> - **The only surviving edges are vol-forecasting + a learned action policy**: the 4 V2 KEEPERS above (M12 HAR-RV-J → QC production `HAR-RV-J-Kelly` #83; M15 LSTM h=32 4-seed hardened; S3 HMM; S4 v2 Ridge) + **L4 Decision Transformer** (24/26, the sole direction BEAT via learned buy/hold/sell — multi-seed extension BG ai-01 ran 06/08: panel @10bps edge 3.84σ DM p 0.024, but @50bps INCONCLUSIVE and the 06/08 temporal holdout did NOT reproduce the edge — internal split -6.63σ DM p 0.085, fresh split +19.97σ but DM p 0.236; the L4 BEAT is panel/cross-section only — the 04/09 real OOT run (train frozen at 2025-06-30, holdout unseen) confirmed NO-BEATS, 0/5 seeds, edge -5.38σ).
> - **Production candidate = S3+S4 v2 monthly rebalance + vol-targeting 10 % risk overlay** (Sharpe ~1.12), NOT direction-ML.
>
> **Note (2026-07-25, PR #8546) — HMM-alpha (S3 family) qualification:** the `hmm_alpha` research verdict had been rendered on a heuristic `edge >= 2σ` criterion, unlike its siblings (M3/M4/M11e/M12/M15) which use the canonical Diebold-Mariano test.

> A rigorous DM re-validation (9 configs × 5 seeds [0,1,7,42,99] × 5 walk-forward folds × 2 cost scenarios, re-using `m11c_sharpe_test.ledoit_wolf_sharpe_diff_se` for comparability) found **2 BEATS / 7 INCONCLUSIVE** — and the 2 BEATS are narrow: SOL 4-state t=8.17 robust but against a low bar (SOL B&H Sharpe=-0.08, flat → edge is regime-specific); ETH 3-state t=2.60 fragile (collapses to p=0.35 at 50bps transaction-cost stress, per-fold Sharpe -0.30, fold-0 outlier). **The FINAL VERDICT above holds** — this hardens its base (the heuristic had overstated confidence) but does not resurrect direction-ML. Read this before touching the HMM track.
>
> The "IN PROGRESS" statuses on Stages 1/3/3a below are retained as historical record but are **DONE — NEGATIVE**; their "Next" bullets describe documented dead ends, not open work.

**Principle**: No single-asset, single-regime training. All stages use diversified data
from 7 asset classes (see anti-bias policy below).

**Etat anterieur (V1, conserve historique)**: Stage 1 cross-asset baselines complete (PR #724). Stage 0 SPY-only
checkpoints confirmed pathological — **asset selection > model selection** (SPY edge -6.08pp,
BTC +1.71pp, TLT +1.16pp, GLD +2.67pp).

---

## Anti-Bias Policy

**FORBIDDEN symbols** (individual FAANG+ tech): AAPL, MSFT, GOOG, AMZN, NVDA, TSLA, META

**Required**: broad indices, sector ETFs, bonds, commodities, international equities, crypto.

**Why**: Single-asset training on SPY (2015-2024 bull market) produces models that
memorize US equity momentum, not learn generalizable market signals.
SPY majority class (up days) = 54.59%. Best Transformer = 57.95% (+3.36pp only).

---

## Pipeline Stages

### Stage -1: Data Engineering (DONE)

Scripts for building multi-asset datasets.

| Script | Input | Output | Status |
|--------|-------|--------|--------|
| `stitch_crypto.py` | Bitstamp + Binance + yfinance | BTC/USD 1h continuous (2013-2024) | Done (~101K rows) |
| `build_panier_anti_bias.py` | yfinance (26 symbols) | Multi-asset panier CSVs | Done (26/26 OK) |
| `dezip_forex.py` | FXCM/Oanda zip archives | Forex bid/ask OHLCV | Done (all archives) |

Data locations:
- `datasets/yfinance/SPY_2015-01-01_2026-05-01.csv` — SPY daily baseline
- `datasets/crypto/BTC_USD_1h_stitched.csv` — BTC/USD hourly 2013-2024
- `datasets/panier/` — 26 symbols across 7 asset classes
- `datasets/forex/` — 10+ currency pairs, daily + hourly

### Stage 0: Baselines (DONE)

Establish majority-class and simple-model baselines on the anti-bias panier.

| Model | Target | Metric | Baseline (SPY) | Cross-Asset Best | Target (Panier) |
|-------|--------|--------|----------------|------------------|-----------------|
| Majority class | DirAcc | 54.59% (SPY) | 0.5873 (SPY pathological) | Compute per-symbol | Beat on >50% symbols |
| Random Forest | DirAcc | 50.86% (SPY) | 0.5200 (EEM) | Beat majority class on avg | |
| LSTM (h=64) | DirAcc | 54.25% (SPY) | 0.5467 (GLD, +2.67pp edge) | Beat majority + RF | |
| Transformer (d=256) | DirAcc | 57.95% (SPY) | 0.5533 (TLT, +1.16pp edge) | Beat majority + LSTM | |
| MTGNN | DirAcc | N/A | 0.5235 (SPY, +0.05pp only model beating) | Cross-asset graph | |
| DQN | Sharpe | 0.89 (in-sample, INVALID) | Walk-forward OOS pending (#703) | Out-of-sample Sharpe > 0 | |

Key requirement: **walk-forward validation** (5-fold, train=500, test=100, gap=10).
No in-sample Sharpe reporting. All DQN Sharpe values marked INVALID until #703 resolved.

**SPY pathology confirmed**: 58.73% majority class makes SPY the worst asset for ML.
BTC (+1.71pp), TLT (+1.16pp), GLD (+2.67pp) show genuine edges over their baselines.

### Stage 1: Multi-Asset Training (DONE — DIRECTION-ML EXHAUSTED)

Cross-asset walk-forward baselines on 7 assets (SPY, BTC-USD, GLD, TLT, EFA, EEM, DBC).

**Completed (PR #724)**: Walk-forward OOS evaluation across all architectures.
- Transformer best on BTC (+1.71pp) and TLT (+1.16pp)
- LSTM best on GLD (+2.67pp, best single-asset edge)
- SPY confirmed pathological (-6.08pp vs majority)
- MTGNN only model beating SPY baseline (+0.05pp)

**Status (2026-06-23)**: CLOSED NEGATIVE — no direction model to keep (0 BEATS POST-FIX). **Précision du 2026-12-22** : le panier RF / XGBoost, rejoué sur cinq fenêtres, donne lui aussi 0 BEATS sur les 52 couples actif × modèle. Seule exception, au niveau du groupe : sur les quatre cryptos réunies, RF gagne 2,7 points d'exactitude sur la classe majoritaire, mais aucun écart n'est démontré entre RF et une règle de retournement d'un jour, sans apprentissage ([REGISTRY.md](REGISTRY.md), section « Stage -1 »). The crypto panier (Stage 3a) + GNN confirmed the signal limitation; the surviving edge is vol-forecasting (M12/M15). The former "Next" (cross-asset direction features) is a documented dead end — do NOT re-attempt.

### Stage 3a: Crypto Panier Anti-Bias (DONE — NEGATIVE)

10-coin daily OHLCV dataset (2018-2026) for multi-asset training.

| Symbol | Range | Rows | Note |
|--------|-------|------|------|
| BTC-USD | 2018-2026 | 3042 | Full range |
| ETH-USD | 2018-2026 | 3042 | Full range |
| LTC-USD | 2018-2026 | 3042 | Full range |
| XRP-USD | 2018-2026 | 3042 | Full range |
| ADA-USD | 2018-2026 | 3042 | Full range |
| LINK-USD | 2018-2026 | 3042 | Full range |
| SOL-USD | 2020-2026 | 2212 | Listings 2020 |
| DOT-USD | 2020-2026 | 2080 | Listings 2020 |
| AVAX-USD | 2020-2026 | 2049 | Listings 2020 |
| MATIC-USD | 2019-2025 | 2158 | Delisted/rebranded to POL |

**Design rationale**: 6 coins with full 2018+ coverage prevent single-asset overfitting.
4 shorter-history coins test generalization. MATIC tests robustness to delisting events.

**Dataset**: `datasets/yfinance/crypto_panier/` (PR #776, 2.5 MB)

**GNN Benchmarks (multi-seed x4, CPU, 100 epochs)**:

Majority class baseline: 51.68% (down days).

| Model | Params | DirAcc          | Edge   | BEATS | Mean MSE |
|-------|--------|-----------------|--------|-------|----------|
| GCN   | 9,345  | 47.6% +/-1.3%  | -4.1pp | NO    | 0.001641 |
| GAT   | 17,793 | 47.7% +/-1.3%  | -4.0pp | NO    | 0.001644 |
| RGCN  | 33,921 | 50.0% +/-3.0%  | -1.7pp | NO    | 0.001639 |

**Key findings**:
- All 3 GNN architectures fail to beat majority class (BEATS criterion: mean_edge >= 2*std_edge)
- RGCN best performer (edge -1.7pp) — relation-aware convolutions capture inter-coin dynamics
- GCN and GAT nearly identical performance, GAT attention provides no benefit
- RGCN seed 123 shows positive edge (+3.4pp) but inconsistent across seeds
- Graph structure does not overcome the fundamental signal limitation (cf Stage 3 conclusion)
- Training: CPU-only, thermal-safe (GPU forbidden on ai-01, idle 77C)

**Status (2026-06-23)**: CLOSED NEGATIVE — 0/3 GNN architectures beat majority (RGCN best -1.7 pp). Graph structure does not overcome the fundamental signal limitation (cf Stage 3). The former "Next" (walk-forward revealing regime edges) was superseded by the consolidated POST-FIX verdict (0 BEATS).

### Stage 2: Feature Engineering (DONE)

Advanced features beyond basic OHLCV.

- 13 technical indicators (RSI, MACD, Bollinger, ATR, OBV, etc.) — Done
- Cross-asset features (bond-equity ratio, commodity momentum, equity strength) — Done
- Volatility regime features (VIX level, term structure, z-score, rank) — Done
- Macro features (rate changes, yield curve slope, inversion flag) — Done
- Dataset V2 builder: panier + Stage 2 features + regime labels → per-symbol Parquet — Done
- QC ObjectStore integration for cloud persistence — Done

**Implementation**: `features.py` — 17 composable indicator functions + `FeatureEngineer` class.
**Dataset V2**: `build_dataset_v2.py` — 46 features/symbol, 19/19 panier validated (0 NaN).
**ObjectStore**: `qc_objectstore.py` — upload/validate/loader-code CLI.
**Tests**: 43 tests (features 45 + dataset_v2 15 + objectstore 9 = 69/69 pass).

**Validated**: Full panier (19 symbols, 7 asset classes) built end-to-end in ~13s.

### Stage 3: Ensemble Methods (DONE — NEGATIVE)

Combine multiple model types.

- MoE with regime-aware routing (MLP experts per regime) — Done, baseline established
- MoE with LSTM/Transformer experts — Done, early stopping + regularization
- LSTM + Transformer stacking
- RL policy gradient with supervised pre-training
- Regime-conditional ensemble (different models per regime)
- Uncertainty-weighted prediction averaging

**MoE v1 results (Dataset V2, 5-fold walk-forward, MLP h=64,32)**:

| Symbol | Majority | MoE (price) | MoE (hmm) | Beats?     |
|--------|----------|-------------|-----------|------------|
| XLE    | 0.478    | 0.478       | **0.503** | YES (+2.5) |
| IEF    | 0.502    | --          | 0.502     | TIE        |
| QQQ    | 0.565    | 0.535       | 0.559     | NO         |
| BTC-USD| 0.509    | 0.497       | 0.507     | NO         |
| TLT    | 0.511    | 0.498       | 0.505     | NO         |
| GLD    | 0.536    | 0.497       | 0.496     | NO         |

**MoE v2 results (3-fold walk-forward, early stopping, val_split=0.15, patience=10)**:

| Symbol  | Majority | MoE MLP | MoE LSTM | MoE Transformer | Best Expert    | Beats? |
|---------|----------|---------|----------|-----------------|----------------|--------|
| XLE     | 0.478    | 0.503   | 0.472    | 0.490           | MLP (+2.5pp)   | YES    |
| EEM     | 0.529    | 0.530   | --       | 0.526           | MLP (+0.1pp)   | YES    |
| BND     | 0.516    | 0.476   | --       | 0.519           | Trans (+0.3pp) | YES    |
| IEF     | 0.502    | 0.493   | --       | 0.501           | Trans (-0.1pp) | NO     |
| TLT     | 0.511    | 0.509   | --       | 0.507           | MLP (-0.2pp)   | NO     |
| GLD     | 0.536    | 0.517   | 0.525    | 0.534           | Trans (-0.2pp) | NO     |
| BTC-USD | 0.532    | 0.503   | 0.518    | 0.508           | LSTM (-1.4pp)  | NO     |
| SPY     | 0.550    | 0.503   | --       | 0.507           | Trans (-4.3pp) | NO     |
| QQQ     | 0.564    | 0.529   | --       | 0.539           | Trans (-2.5pp) | NO     |
| DBC     | 0.532    | 0.490   | --       | 0.506           | Trans (-2.6pp) | NO     |

**3/10 symbols beat majority** (30% hit rate). Winners: energy (XLE), EM equities (EEM), bonds (BND).

**Key findings**:

- MLP experts best for XLE (+2.5pp) and EEM — simple regime splits work for cyclical assets
- Transformer best for BND — attention mechanism captures bond yield dynamics
- SPY/QQQ pathological (majority >55%) — bull market bias makes ML nearly impossible
- Global (non-regime) LSTM/Transformer also fails to beat majority — the issue is feature/signal limitation, not regime fragmentation
- 79-feature enhanced dataset (lags + interactions) performs WORSE than 38-feature baseline (overfitting with small test sets)
- Mutual information of top features = 0.015 (near random) — daily direction from OHLCV features is noise-predominant
- 5-day forward horizon does not improve signal
- **Conclusion**: Daily direction prediction from OHLCV-derived features is insufficient for consistent ML edge. 3/10 wins likely statistical noise.
- **Status (2026-06-23)**: CLOSED NEGATIVE — MoE 3/10 wins = statistical noise (mutual information of top features = 0.015, near random). The former "Next" (return-magnitude regression) is subsumed by the vol-forecast track (M12/M15): predicting *variance* works, predicting *return sign/magnitude* does not, cf FINAL VERDICT above + `ml-trading-state.md`

### Stage 4: Walk-Forward Optimization

Proper out-of-sample validation.

- Rolling window backtests (2-year train, 6-month test)
- Parameter stability analysis across windows
- Regime transition robustness
- Slippage and transaction cost modeling

### Stage 5: Risk Management

Position sizing and portfolio construction.

- Kelly criterion position sizing
- Maximum drawdown constraints
- Correlation-based allocation
- Tail risk hedging signals

### Stage 6: Live Paper Trading

Deploy to QuantConnect paper trading.

- Real-time signal generation
- Order execution quality analysis
- Latency and fill tracking
- Compare paper vs backtest performance

### Stage 7: Production Hardening

- Monitoring and alerting
- Model drift detection
- Automatic retraining pipeline
- Failover and circuit breakers

### Stage 8: Curriculum Review

- Aggregate results across all stages
- Pedagogical notebook production
- Student exercises and assignments
- SOTA benchmark comparison

---

## Checkpoint Registry

See [REGISTRY.md](REGISTRY.md) for complete checkpoint catalog.

Current: 70 checkpoints (20 legacy SPY-only ARCHIVED 2026-06-12 + 50 panier baselines). The POST-FIX verdict (0 BEATS/14 FAILS) + anti-bias audit make the 20 legacy obsolete as baselines.
Target MET + CLOSED: the panier verdict (0 BEATS, 1 PERD, 51 INDÉCIS sur les 52 couples actif × modèle, rejoué le 2026-12-22) is consolidated in REGISTRY.md; production candidates are the 4 KEEPERS (M12/M15/S3/S4) + L4 DT, NOT new direction checkpoints.

---

## Quality Gates

Each stage must pass before proceeding:

| Gate | Criteria |
|------|----------|
| Data quality | No NaN in close prices, <1% gaps, overlap validation <0.5% diff |
| Baseline | Model must beat majority class on >50% of panier symbols out-of-sample |
| Multi-asset | Sharpe > 0 on walk-forward, not just in-sample |
| Ensemble | Must improve over best single model by >5% Sharpe |
| Walk-forward | No parameter regime-fitting (stable across 3+ windows) |
| Risk | Max DD < 20% in worst walk-forward window |
| Paper trading | Track record > 30 days, <5% deviation from backtest |
