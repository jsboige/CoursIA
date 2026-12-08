# QuantConnect Trading — Overview

Vue d'ensemble architecturale et résultats du projet QuantConnect (95+ strategies).

## Architecture Algorithm Framework

Le projet utilise le **LEAN Algorithm Framework** de QuantConnect, une architecture modulaire séparant les préoccupations :

```mermaid
graph TD
    subgraph "Algorithm Framework"
        UNIVERSE[Universe Selection] --> ALPHA[Alpha Model]
        ALPHA --> RISK[Risk Management]
        RISK --> PORTFOLIO[Portfolio Construction]
        PORTFOLIO --> EXEC[Execution]
    end

    subgraph "Building Blocks"
        EMA_A[EMA-Cross-Alpha] --> COMPOSITE1[TrendWeather Composite]
        TS_A[TrendStocks-Alpha] --> COMPOSITE1
        AW[AllWeather Alpha] --> COMPOSITE1
        COMPOSITE1 --> PORTFOLIO
    end

    subgraph "ML Pipeline"
        DATA[Market Data] --> FEAT[Feature Engineering]
        FEAT --> MODEL[ML Models]
        MODEL --> ALPHA
    end

    subgraph "Data Sources"
        QB[QuantBook Cloud] --> DATA
        YF[yfinance Local] --> RESEARCH[Research Notebooks]
    end
```

### Composants clés

| Composant | Rôle | Exemples |
|-----------|------|----------|
| **Universe** | Sélectionne les actifs | SPY/IWM/XLF rotation, top-600 equity |
| **Alpha Model** | Génère les insights (direction, magnitude, confiance) | EMA crossover, MACD+ADX, ML classifiers |
| **Risk Management** | Filtre/ajuste les insights | Stop-loss -8/-12%, ATR trailing, ACI overlay |
| **Portfolio Construction** | Alloue le capital | Equal-weight, inverse-vol, Black-Litterman |
| **Execution** | Place les ordres | Market, limit, trailing stop |

## Sharpe Ratios par catégorie

```
Catégorie              Médiane  Max     # Stratégies
─────────────────────────────────────────────────────
QC Library Clones      1.90    3.39    8    ████████████████████
Composites Framework   1.16    1.16    1    ████████████
Trend Following        1.65    1.65    2    █████████████████
EMA Crossover          0.87    1.09    6    █████████
ML/DL/RL               0.47    1.74   35+   █████
Portfolio Construction 0.60    0.60    6    ██████
Momentum/Rotation      0.47    0.62    5    █████
Mean Reversion         0.29    0.29    4    ███
Options/Volatilité     0.12    0.52    6    ██
Calendar Anomalies     0.13    0.13    1    ██
Forex                  -0.32   -0.32   1    ▏
```

### Top 5 résultats

| # | Stratégie | Sharpe | CAGR | MaxDD | Insight |
|---|-----------|--------|------|-------|---------|
| 1 | LongShortHarvest-QC | **3.39** | 57.9% | — | Long-short equity ML overlay, Hurst regime (OOS QC Library) |
| 2 | HighBookToMarketFScore-QC | **2.09** | 18.4% | — | Piotroski F-Score >= 8 + book-to-market (OOS QC Library) |
| 3 | BTC-MACD-ADX | **1.65** | 38.1% | 48.8% | MACD + ADX filter sur BTC daily (C#) |
| 4 | Positive-Negative-Splits-ML | **1.74** | — | — | LinearRegression split-event prediction (Hands-On AI Trading) |
| 5 | Framework Composite TrendWeather | **1.16** | 27.4% | 27.7% | TrendStocks 75% + AllWeather 25%, ROC63 momentum weighting |

### Top 5 leçons apprises (30+ itérations)

| # | Leçon | Impact | Source |
|---|-------|--------|--------|
| 1 | **Skip-month momentum** : exiger 1 mois entre signal et execution évite le overfitting récent | +0.3 Sharpe | SectorMomentum itérations |
| 2 | **Monthly rebalancing** bat weekly et daily sur la plupart des strategies | Stabilite | Multiple strategies |
| 3 | **Stop-loss asymétrique -8%/-12%** (trailing) optimal vs -5% ou -15% | Réduit MaxDD | Portfolio construction |
| 4 | **Modèles action (DT)** surpassent modèles prediction rendement (PatchTST) | AUC 0.56 vs 0.50 | L4 vs L5 Ladder ML |
| 5 | **yfinance != QC Cloud** : les résultats locaux ne reproduisent pas QC (dividends, splits, fills) | 20+ patterns | docs/qc/quantconnect.md |

## Timeline des itérations majeures

```
2025-02  ████ Début QuantConnect — 1er backtest (EMA-Cross-Crypto)
2025-03  ██████ ECE 2025 cours QC — 15 strategies, socle notebooks Python
2025-05  ████████████ EPITA-IS + ESGF — expansion à 95+ projets
2025-06  ████████ Hands-On AI Trading — 22 strategies ML (Ch06)
2025-08  ██████████ Algorithm Framework — composites TrendWeather
2025-10  ██████████████ ML Training Pipeline — L1-L5 ladder (RF/GB/DT/LSTM/PatchTST)
2025-11  ████ QC Strategy Library — 8 clones de référence
2026-01  ████████████████ L4 Decision Transformer — seul BEATS du ladder (panel @10bps)
2026-02  ████ QC Cloud MCP — automatisation backtests via API
2026-03  ████████████████████████ Catalogue 116 projets — README + docs
2026-04  ████████████████████████████████ SymbolicAI PROD — parc notebooks (cf. catalogue généré)
2026-05  ████ L6 Dual-Head DT — sweep 104 combos en cours
```

## Structure du répertoire

```
QuantConnect/
├── README.md                    # Vue d'ensemble
├── QUICK_TOUR.md                # Visite guidée (2 min)
├── BOOK_MAPPING.md              # Inventaire des exemples du livre de Jared Broad
├── projects/                    # 116 strategies de trading
│   ├── catalog.json             # Catalogue machine-readable
│   ├── README.md                # Tableau performance
│   ├── STRATEGIES_DETAIL.md     # Descriptions par catégorie
│   └── <StrategyName>/          # 1 dir par strategy
│       ├── main.py / Main.cs    # Algorithme QC Cloud
│       ├── research.ipynb       # Recherche locale
│       └── quantbook.ipynb      # QuantBook QC Cloud
├── Python/                      # notebooks pédagogiques (8 phases, cf. catalogue généré)
├── datasets/                    # Panier anti-bias (gitignored)
├── ML-Training-Pipeline/        # Scripts training GPU
├── shared/                      # Utilitaires partagés
└── docs/                        # Documentation technique
    ├── qc_strategies_catalog.md # Catalogue avec Cloud IDs
    └── OVERVIEW.md              # Ce fichier
```

## Notebooks ↔ Projets (liens croisés)

Les notebooks pédagogiques `Python/QC-Py-*` couvrent les concepts ; les projets `projects/<Name>/` implémentent les strategies.

| Notebook pédagogique | Projets connexes |
| ---------------------- | ------------------ |
| QC-Py-11 (Technical Indicators) | EMA-Cross-*, BTC-MACD-ADX, Multi-Layer-EMA |
| QC-Py-13 (Alpha Models) | EMA-Cross-Alpha, TrendStocks-Alpha, Framework Composites |
| QC-Py-14 (Portfolio Construction) | Framework_Composite_TrendWeather, AllWeather, RiskParity, BlackLitterman-Momentum |
| QC-Py-15 (Parameter Optimization) | MomentumStrategy, SectorMomentum |
| QC-Py-18 (ML Features) | ML-FeatureEngineering, ML-RandomForest, ML-XGBoost |
| QC-Py-19 (Deep Learning) | ML-Temporal-CNN, LSTM-Forecasting, DL-LSTM |
| QC-Py-20 (Reinforcement Learning) | RL-DQN-Trading, RL-Portfolio |
| QC-Py-Cloud-12 (Sector Rotation & Multi-Asset Momentum) | SectorMomentum, DualMomentum |
| QC-Py-Cloud-03 (Risk Parity) | RiskParity, RegimeSwitching |
| QC-Py-Cloud-05 (MLP Forecasting) | Portfolio-Optimization-ML, ML-Regression |
| QC-Py-Cloud-06 (PCA StatArb) | PCA-StatArbitrage, ETF-Pairs |

## Pour aller plus loin

- [Quick Tour](../QUICK_TOUR.md) — Vue d'ensemble en 2 minutes
- [Patterns confirmés](../../../docs/qc/quantconnect.md) — 20 patterns + 10 anti-patterns
- [Catalogue détaillé](../projects/STRATEGIES_DETAIL.md) — Toutes les strategies par catégorie
- [Livre Jared Broad](../BOOK_MAPPING.md) — inventaire des exemples du livre *Hands-On AI Trading*
- [Catalogue QC Cloud](qc_strategies_catalog.md) — Métriques par strategy avec Cloud IDs
