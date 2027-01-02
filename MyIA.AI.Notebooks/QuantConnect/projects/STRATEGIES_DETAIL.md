# Stratégies QuantConnect — Descriptions Détaillées

Descriptions par catégorie des projets de trading algorithmique. Pour choisir un projet selon la question qu’il pose, voir [README.md](README.md). Les chiffres bruts de chaque simulation sont dans [catalog.json](catalog.json) ; en cas d’écart, le README du projet fait foi.

> **Dossiers sans fiche ici.** Certains dossiers n’ont pas de simulation qui permette de les classer : évaluations en cours de stratégies publiques ou d’articles, portefeuilles témoins, calculs de corrélation, documentation interne. Le [README](README.md#approfondissements--licence-et-master) les présente tous, rangés par question (#17526).

> **Lecture vérifiée sous frais réels (#1630, 2018-2025).** Les Sharpes ci-dessous sont des valeurs **catalogue (pré-frais, fenêtres variables)**. La campagne #1630 a re-vérifié 36+ stratégies sous frais IBKR réels sur une fenêtre alignée 2018-2025 — plusieurs s'effondrent, d'autres tiennent :

| Stratégie | Sharpe catalogue | Sharpe aligné | Verdict |
|-----------|------------------|---------------|---------|
| HighBookToMarketFScore | 2.09 | **0.41** | autre fenêtre : 2.09 = Sharpe OOS 1 an de la fiche (#25264) ; MaxDD -60% sur 2018-2025 |
| PuppiesOfTheDow | 1.99 | **0.30** | autre fenêtre : 1.99 = Sharpe hors échantillon d’un an de la fiche ; 0,74 sur seize ans et demi ([guide](PuppiesOfTheDow-QC/README.md)) |
| ML-Trend-Scanning | 0.66 | **0.33** | effondrement -50% |
| AllWeather | 0.67 | **0.47** | dégradation -30% |
| LongShortHarvest | 3.39 | **1.64** | tient (PSR 98.7% : un vrai Sharpe supérieur à 1 est très probable, [lire le PSR](../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)) |
| TrendWeather | 1.16 | **0.948** | tient (PSR 56.6%, meilleur composite) |

Leaders vérifiés alignés (backbone no-ML) : **EMATrend 0.611** / **composite-c2 0.574**. Discriminateur : la résistance aux frais dépend du *realized-turnover* (fréquence × taille par trade × homogénéité des frais du panier), pas de l'asset-class. Catalogue complet + comparatifs best-vs-aligned + diagnostics par stratégie : [docs/qc/qc-comparative-backtests.md](../../../docs/qc/qc-comparative-backtests.md) (See #1630).

Quatre réserves accompagnent ces chiffres.

- **Framework_Composite_EMATrend (0.611, PSR 19,8 %, puis 8,95 % à la simulation de contrôle)** ne détient que cinq grandes valeurs technologiques américaines dans sa poche de croisement de moyennes : AAPL, MSFT, GOOGL, AMZN et NVDA. Ce choix fait avec le recul gonfle le résultat (biais de survie).
- **composite-c2-equityfactor (0.574, PSR 25,8 %)** répartit son risque sur vingt-cinq actions et plusieurs facteurs. Son ratio est un peu plus bas, sa composition plus solide.
- **TrendFollowing (1.072 au catalogue)** ne se reproduit pas à partir du `main.py` du dépôt. Une copie du programme, simulée de 2015 à 2024 avec les frais d’IBKR, rend environ 0,36 à 0,41, avec un PSR inférieur à 9 %. Le 1.072 vient d’un état antérieur du code.
- **Framework_Composite_TrendWeather (1.155 au catalogue)** se reproduit sur sa fenêtre : 1,15 du 1er janvier 2015 au 31 décembre 2025 (#19393). Mais sa liste de quinze titres a été écrite en 2026. Avec les quinze plus grandes capitalisations connues à chaque date, le verdict fixé d’avance est `NO BEATS` contre SPY et contre 60/40 : voir [TrendWeatherPointInTime](TrendWeatherPointInTime/README.md).

## EMA Crossover (Débutant)

- **EMA-Cross-Crypto** : Long BTCUSDT quand EMA20 > EMA50 ET BTC > SMA200 (filtre bull). Trailing stop 10%, position 80%. Binance Cash, daily.
- **EMA-Cross-Index** : Long SPY quand EMA20 > EMA60, flat sinon. Cooldown 3 jours après sortie. Daily.
- **EMA-Cross-Stocks** : Equal-weight portfolio de 5 tech stocks (AAPL, MSFT, GOOGL, AMZN, NVDA). Chaque stock est long individuellement quand son EMA20 > EMA50.
- **TrendStocksLite** : EMA20/50 + SMA200 filter sur 15 large-caps diversifiés (5 secteurs). Equal-weight hebdomadaire.
- **Multi-Layer-EMA** : EMA multi-couches sur BTCUSDT avec filtre de volatilité (seuil 60%). Allocation 100%. **NON ROBUSTE** : Sharpe chute à 0.38 hors bulle 2017.
- **CSharp-BTC-EMA-Cross** : EMA crossover BTC en C# avec paramètres (45, 120). Daily.

## Trend Following & Indicateurs Techniques (Intermédiaire/Avancé)

- **Trend-Following** : Multi-oracle scoring (MACD, RSI, Bollinger) + détection HH/HL/LL/LH + ATR trailing stop. Universe equity top 600. Multi-fichiers. Hourly resolution. ❌ Timeout (200 stocks × 11 ans hourly trop large).
- **BTC-MACD-ADX** : MACD + ADX filter sur BTC daily en C#. Sharpe 1.647, CAGR 38.1%.
- **CSharp-CTG-Momentum** : Momentum strategy avec indicateurs custom en C#.

## Momentum & Rotation (Intermédiaire)

- **SectorMomentum** : Dual Momentum d'Antonacci entre SPY/TLT/GLD. Lookback 12 mois.
- **MomentumStrategy** : Rotation mensuelle parmi 11 ETFs sectoriels, top-3 par momentum + stop-loss -10%.
- **FamaFrench** : Rotation trimestrielle entre 5 facteurs Fama-French (VLUE/MTUM/SIZE/QUAL/USMV).
- **DualMomentum** : Momentum absolu + relatif entre equities et bonds.
- **DualMomentumNoTLT** : Momentum rotation mensuelle sur SPY/QQQ/IEF/GLD/XLP (sans TLT). Top-2 par momentum 12M.
- **FuturesTrend** : Donchian breakout sur ETFs (trend following classique). Sharpe 0.136.

## Portfolio Construction (Intermédiaire/Avancé)

- **BlackLitterman-Momentum** : Framework Black-Litterman avec vues momentum multi-fenêtres sur 15 large-caps. Calibration Omega He & Litterman 1999, covariance Ledoit-Wolf shrinkage, contraintes sectorielles, vol targeting. Sharpe 0.604.
- **Framework_Composite_TrendWeather** : Composite TrendStocksLite + AllWeather via QC Algorithm Framework. T75/AW25 allocation, ROC63 momentum weighting, monthly rebalance. Itéré de v1.0 (Sharpe 0.622) à v1.5 (Sharpe 1.155).
- **Framework_Composite_FamaFrenchAllWeather** : Composite FamaFrench + AllWeather. Baseline FF50/AW50. **PENDING QC deployment**.
- **Framework_Composite_EMATrend** : Composite EMA-Cross + TrendStocks. EMA40/Trend60. Non backtestée.
- **Framework_Composite_MomentumRegime** : Composite SectorMomentum + RegimeSwitching. T60/RS40. Non backtestée.
- **AllWeather** : Portfolio "All Weather" simplifié (SPY 30%/IEF 30%/GLD 30%/XLP 10%, TLT éliminé). Drift rebalancing 3%.
- **RiskParity** : Allocation inversement proportionnelle à la volatilité. Plafond confirmé (3 hypothèses rejetées).
- **AdaptiveAssetAllocation** : Momentum + minimum-variance sur univers multi-asset.
- **RegimeSwitching** : Détection de régimes de marché (bull/bear/crisis) et rotation d'actifs.
- **EMA-Cross-Alpha** : Building block Framework Alpha : EMA 20/50 crossover (5 tech stocks).
- **TrendStocks-Alpha** : Building block Framework Alpha : EMA 20/50 + SMA200 trend filter (15 large-caps).

## Research & Tools (pas de backtest)

- **Alpha-Correlation-Analysis** : QuantBook notebook pour analyse de corrélation entre alphas complémentaires (issue #140).
- **ML-FeatureEngineering** : RF+GB ensemble feature engineering pipeline sur 15 large-caps. Sharpe 0.571, MaxDD 19.6%.

## Mean Reversion & Pairs (Intermédiaire)

- **MeanReversion** : Signaux RSI multi-asset, achat en survente, vente en surachat.
- **TrendFilteredMeanReversion** : RSI(2) pullback sur SPY conditionné par régime bull (SMA200). Time stop 5 jours. Signal valide (70 % de trades gagnants) mais trop rare (8,4 trades/an sur 2015-2024).
- **PairsTrading** : Arbitrage statistique sur paires d'actions cointégrées. Paires non cointégrées 2010-2026.
- **ETF-Pairs** : Pairs trading cointégré sur les 10 plus gros constituants de l'ETF IYM (actions de matières, 2015-2024). Règle annoncée enfin exécutée — et **négative** : Sharpe -0,568, gain net -8,65 %, PSR 0,000 % (avant correctifs : -0,295). Le drawdown, lui, passe de 26,6 % à 14,3 %.

## Options & Volatilité (Avancé)

- **OptionsIncome** : Covered calls sur SPY avec filtre VIX (bande 15-35). Resolution MINUTE.
- **Option-Wheel** : Wheel strategy sur SPY (sell puts, si assigné sell calls). DTE 30, OTM 5%.
- **Options-VGT** : Covered calls sur VGT ETF (NVDA/ORCL/CSCO/AMD/QCOM). Resolution MINUTE.
- **VIX-TermStructure** : Trading de la structure à terme du VIX (contango/backwardation). Post-VIXplosion, SVXY affaibli.
- **Dynamic-Options-Wheel** : Extension du Option-Wheel avec sélection dynamique de strike basée sur IV percentile (2.5-7.5% OTM) et ajustement skew 25-delta.
- **Adaptive-Conformal-Risk** : Overlay de risque par inference conforme adaptive (ACI, Gibbs & Candes 2021) sur stratégie momentum multi-facteurs. 15 large-caps US.

## Crypto avancée (Avancé)

- **Crypto-MultiCanal** : 3 canaux ZigZag imbriqués (macro/meso/micro) sur BTCUSDT. ❌ Runtime Error : cannot import 'find_envelope_line'.
- **BTC-ML** : Prediction BTC par machine learning (features techniques + filtre volatilité 60%). Période courte 2023-2026.
- **Crypto-LSTM-Prediction** : Deep Learning DLinear (AAAI 2023) pour prédiction BTCUSDT. PyTorch. **Research Phase**.

## Machine Learning / Deep Learning / RL (Intermédiaire/Avancé)

Stratégies ML/AI implémentées avec `sklearn` (compatible QC Cloud). Basées sur le livre *Hands-On AI Trading* de Jared Broad et implémentations internes.

| Projet | Description | Sharpe | Book Ref |
|--------|-------------|--------|----------|
| [Positive-Negative-Splits-ML](Positive-Negative-Splits-ML/) | LinearRegression split-event return prediction | **1.736** | Ch06-Ex07 |
| [ML-Temporal-CNN](ML-Temporal-CNN/) | Conv1D Keras CNN direction prediction (QQQ top-3) | **0.734** | Ch06-Ex14 |
| [ML-LLM-Summarization](ML-LLM-Summarization/) | Tiingo news sentiment + optional OpenAI LLM | **0.686** | Ch06-Ex16 |
| [ML-RandomForest](ML-RandomForest/) | RF classification multi-asset (8 ETFs) | **0.682** | — |
| [ML-Trend-Scanning](ML-Trend-Scanning/) | t-statistic regression slope multi-windows | **0.656** | Ch06-Ex01 |
| [Portfolio-Optimization-ML](Portfolio-Optimization-ML/) | Markowitz + ML returns prediction | **0.896** | — |
| [CausalEventAlpha](CausalEventAlpha/) | CATE sector rotation via DML proxy + GB | **0.779** | — |
| [Gaussian-Direction-Classifier](Gaussian-Direction-Classifier/) | Gaussian classifier direction, prob-weighted | **0.761** | Ch06-Ex15 |
| [ML-FeatureEngineering](ML-FeatureEngineering/) | RF+GB ensemble feature engineering pipeline | **0.571** | — |
| [ML-XGBoost](ML-XGBoost/) | XGBoost gradient boosting (9 positions, biweekly) | **0.566** | — |
| [Markov-Regime-Detection](Markov-Regime-Detection/) | Markov-switching dynamic regression 2-regime | **0.571** | Ch06-Ex04 |
| [Temporal-CNN-Prediction](Temporal-CNN-Prediction/) | MLP multi-scale temporal features (8 ETFs) | **0.536** | Ch06-Ex14 |
| [RL-DQN-Trading](RL-DQN-Trading/) | DQN portfolio-level actions (MLPRegressor) | **0.533** | Ch07-Ex01 |
| [LSTM-Forecasting](LSTM-Forecasting/) | MLP temporal features multi-ETF (7 assets) | **0.525** | Ch06-Ex07 |
| [Sector-ML-Classification](Sector-ML-Classification/) | RF rank classifier rotation sectorielle | **0.473** | — |
| [Dividend-Harvesting-ML](Dividend-Harvesting-ML/) | DecisionTree dividend yield prediction | **0.469** | Ch06-Ex06 |
| [ML-Reversion-Trending](ML-Reversion-Trending/) | GB regime classifier (mean-revert vs trend) | **0.292** | Ch06-Ex03 |
| [Chronos-Foundation-Forecasting](Chronos-Foundation-Forecasting/) | GBM+Ridge ensemble forecasting | **0.253** | Ch06-Ex18 |
| [ML-Chronos-Foundation](ML-Chronos-Foundation/) | Chronos-t5-tiny foundation model allocation | **0.277** | Ch06-Ex18 |
| [ML-Gaussian-Classifier](ML-Gaussian-Classifier/) | GaussianNB direction prediction tech stocks | **0.361** | Ch06-Ex15 |
| [ML-FX-SVM-Wavelet](ML-FX-SVM-Wavelet/) | SVR + wavelet 4 Forex pairs (leverage 20x) | **0.167** | Ch06-Ex05 |
| [ML-SVM](ML-SVM/) | SVM linear kernel equity-only ETFs | **0.147** | — |
| [InverseVolatility-Rank](InverseVolatility-Rank/) | Ridge regression inverse-vol futures | **0.212** | Ch06-Ex11 |
| [PCA-StatArbitrage](PCA-StatArbitrage/) | PCA + LinearRegression stat-arb mean reversion | **0.399** | Ch06-Ex13 |
| [Adaptive-Conformal-Risk](Adaptive-Conformal-Risk/) | ACI risk overlay multi-factor momentum | **0.423** | — |
| [Dynamic-Options-Wheel](Dynamic-Options-Wheel/) | Dynamic delta/skew options wheel (SPY) | **0.119** | — |

### Non backtestées / Research

- [ML-Classification](ML-Classification/) : RF direction J+1 (ObjectStore model)
- [ML-Regression](ML-Regression/) : Ridge prediction returns J+1 (20 stocks)
- [ML-Ensemble](ML-Ensemble/) : Ensemble Ridge/RF/LightGBM, 30 large-caps
- [ML-EnhancedPairs](ML-EnhancedPairs/) : ML-enhanced pairs trading
- [ML-DeepLearning](ML-DeepLearning/) : LSTM/GRU prediction (PyTorch)
- [DL-LSTM](DL-LSTM/) : LSTM pré-entraîné (PyTorch), unidirectionnel dans `main.py` et bidirectionnel dans le carnet du projet
- [ML-TextClassification](ML-TextClassification/) : NLP Naive Bayes sentiment simulé
- [RL-Portfolio](RL-Portfolio/) : Q-Learning allocation multi-asset
- [Reinforcement-Learning-Trading](Reinforcement-Learning-Trading/) : DQN experience replay (book implementation)
- [SVM-Wavelet-Forecasting](SVM-Wavelet-Forecasting/) : SVM + wavelet FX (local only)
- ~~ML-Pairs-PCA-Selection~~ → archivé 2026-05-29 (pas de main.py, concept couvert par [PCA-StatArbitrage](PCA-StatArbitrage/) ; docs/archive/qc-strategies-status.md)
- [Clustering-Fundamentals-ML](Clustering-Fundamentals-ML/) : PCA + GBR fundamental ranking. Runtime Error.
- [Stoploss-Volatility-ML](Stoploss-Volatility-ML/) : Lasso stop-loss optimization. BROKEN (CBOE data unavailable).
- [TradingCosts-Optimization](TradingCosts-Optimization/) : DecisionTree crypto cost optimization. Quasi flat.
- [ML-HeadShoulders-CNN](ML-HeadShoulders-CNN/) : CNN Head & Shoulders detection USDCAD. Échec de généralisation synthétique → réel.
- [ML-FinBERT-Sentiment](ML-FinBERT-Sentiment/) : FinBERT sentiment (portage Ex19 du livre). Inférence in-algo sur QC Cloud (PyTorch) ; l'historique « 0 trade » venait de `add_data(TiingoNews, ticker en chaîne)` — un Symbol mappé est requis.

### Consolidated (code merged)

- ~~PCA-StatArb~~ → [PCA-StatArbitrage](PCA-StatArbitrage/) (statsmodels version non compatible QC)
- ~~ML-HMM-Regime~~ → [Markov-Regime-Detection](Markov-Regime-Detection/) (code identique)
- ~~ML-PCA-StatArb~~ → [PCA-StatArbitrage](PCA-StatArbitrage/) (code identique)

## QC Strategy Library Clones (Avancé)

Références avancées clonées depuis la QC Cloud Library (avril 2026). Métriques OOS de la QC Strategy Library (non re-backtestées localement).

| Projet | Description | OOS Sharpe | 5Y CAGR | Source |
|--------|-------------|------------|---------|--------|
| [LongShortHarvest-QC](LongShortHarvest-QC/) | Long-short equity ML overlay, Hurst regime | **3.39** | 57.94% | QC Library #238 |
| [HighBookToMarketFScore-QC](HighBookToMarketFScore-QC/) | Piotroski F-Score >= 8 + book-to-market | **2.09** | 18.44% | QC Library #343 |
| [PuppiesOfTheDow-QC](PuppiesOfTheDow-QC/) | Dogs of the Dow value-income tilt | **1.99** | 10.16% | QC Library #211 |
| [LeveragedETFMomentum-QC](LeveragedETFMomentum-QC/) | RSI + SMA leveraged ETF rotation | **1.80** | 101.03% | QC Library #60 |
| [DynamicVIXSpyRegime-QC](DynamicVIXSpyRegime-QC/) | RF + VIX regime switching | **1.72** | 29.76% | QC Library #50 |
| [MacroFactorRotation-QC](MacroFactorRotation-QC/) | DecisionTree cross-asset rotation | **1.23** | 33.45% | QC Library #72 |
| [AssetClassMomentum-QC](AssetClassMomentum-QC/) | Top-3 momentum 5 ETFs | — | — | Quantpedia #2 |
| [TermStructureCommodities-QC](TermStructureCommodities-QC/) | Commodity futures roll returns | -0.041 | -15.71% | Quantpedia #22 |

## Anomalies calendaires (Débutant)

- **TurnOfMonth** : Anomalie "Turn of Month" (derniers/premiers jours du mois). Effet faible en bull 2015-2026.

## Forex (Intermédiaire)

- **ForexCarry** : Momentum FX G10 risk-adjusted (IR + skip-month). Étendue 2013-2026. CAGR < T-bills, carry prime évaporée.

## Research (hors backtest)

- **HMM-KMeans-Voting** : K-Means clustering custom (numpy pur) + HMM voting ensemble pour regime detection. Implémentation pédagogique sans sklearn. Research notebook uniquement.

## Catalogue complémentaire (audit #17526, 2026-09-24)

Projets présents sur le disque sans entrée dans les sections thématiques ci-dessus. Descriptions et statuts repris de l'inventaire best-guess [docs/qc/qc-strategies-status.md](../../../docs/qc/qc-strategies-status.md) ; les fiches squelettes (README titre seul, pas de docstring) sont marquées telles quelles.

- [CSharp-BTC-MACD-ADX](CSharp-BTC-MACD-ADX/) : BTC MACD + ADX adaptatif (C#, ID 30751067) — MaxDD catastrophique 72.7 %
- [Cloud-MeanReversion-Sectors](Cloud-MeanReversion-Sectors/) : mean reversion secteurs — Needs-improvement / near-cash
- [Cloud-RiskParity-Composite](Cloud-RiskParity-Composite/) : risk-parity inverse-vol multi-actifs (voisin de RiskParity) — Needs-improvement
- [Cloud-SectorRotation-Momentum](Cloud-SectorRotation-Momentum/) : rotation sectorielle — BROKEN
- [Cloud-VolTargeting](Cloud-VolTargeting/) : vol targeting — Needs-improvement / near-cash
- [Congress-Trades-Copy](Congress-Trades-Copy/) : copie des transactions du Congrès US (fiche squelette)
- [Corrective-AI](Corrective-AI/) : Corrective AI / meta-labeling (Ch08-02) — stub planifié, pas de main.py
- [Ensemble-DLinear-TFT](Ensemble-DLinear-TFT/) : recherche DL ensemble DLinear + TFT — pas de main.py (research)
- [Filing-Language-Stability](Filing-Language-Stability/) : recherche NLP stabilité du langage des filings (qc-research #20966)
- [GlobalMacro-Regime](GlobalMacro-Regime/) : rotation macro par régime — PSR 16.7 % (plus haut de la cohorte, sous le seuil de tri de 50 %)
- [GraphSAGE-MultiAsset-Ranking](GraphSAGE-MultiAsset-Ranking/) : recherche GNN ranking multi-actifs — pas de main.py (research)
- [HAR-RV-J-Kelly](HAR-RV-J-Kelly/) : volatilité HAR-RV + Kelly (variante J) — Needs-improvement (Sharpe 0.479 depuis la correction de la variance prévue, 0.527 avant, #34669)
- [HAR-RV-Kelly](HAR-RV-Kelly/) : volatilité HAR-RV + Kelly — Needs-improvement (Sharpe 0.146)
- [LowBeta-Industries-QC](LowBeta-Industries-QC/) : vérification de l'article AFP « Low Beta Portfolios Across Industries » (qc-research #18469) — 3 bras QC Cloud 2010-2026, même harnais : bras article Sharpe 0.623 vs SPY 0.615, alpha CAPM 0.042 %/mois (t = 0.27) → **NO BEATS** (See #17500, projet livré par #17509)
- [Mamba-Crypto-Ranking](Mamba-Crypto-Ranking/) : recherche DL Mamba ranking crypto — pas de main.py (research)
- [MomentumRegime-AdaptiveWeights](MomentumRegime-AdaptiveWeights/) : momentum à poids adaptatifs par régime — Needs-improvement / near-cash
- [OpeningRangeBreakout](OpeningRangeBreakout/) : opening range breakout « stocks in play » (fiche squelette)
- [Portfolio-IBKR-Coinbase-Hybrid](Portfolio-IBKR-Coinbase-Hybrid/) : portefeuille hybride IBKR 50 % + Coinbase 50 % — Vivant
- [RL-Options-Hedging](RL-Options-Hedging/) : RL couverture d'options (Ch07-01) — vérifié tranche 12 (backtests QC Cloud MCP)
- [Research-Executor](Research-Executor/) : harness d'exécution de recherche (main.py + runner.ipynb + MockQB) — pas une stratégie
- [Sparse-Index-Tracking-QC](Sparse-Index-Tracking-QC/) : réplication creuse d'indice (fiche squelette)
- [ShortTermReversalFutures-QC](ShortTermReversalFutures-QC/) : vérification de l'article « Short Term Reversal With Futures » (qc-research 15366, draft) — 2 bras QC Cloud sous frais IBKR : longue 2016-2026 Sharpe **−0.474** (net −31.7 %, MaxDD 44.9 %), alignée 2018-2025 Sharpe **−0.345** (net −9.9 %) → **NO BEATS** contre le cash, aucun chiffre article à battre (liens morts) (See #18466)
- [TFT-Crypto-Ranking](TFT-Crypto-Ranking/) : recherche DL TFT ranking crypto — pas de main.py (research)
- [Vol-Ensemble-Conservative](Vol-Ensemble-Conservative/) : ensemble volatilité conservateur — Needs-improvement (Sharpe 0.312 depuis la correction de la variance prévue, 0.269 avant, #34669)
- [Vol-GARCH-Target](Vol-GARCH-Target/) : vol targeting GARCH — Needs-improvement (Sharpe 0.325)
- [VolTarget-Momentum](VolTarget-Momentum/) : vol-target momentum — Needs-improvement (Sharpe 0.500)
- [composite-c1-multiasset](composite-c1-multiasset/) : composite multi-actifs (jumeau de composite-c2-equityfactor) — Needs-improvement / near-cash

---

Voir aussi : [README.md](README.md) (résumé) · [Leçons](../../../docs/qc/quantconnect.md) · [Catalogue QC Cloud](../docs/qc_strategies_catalog.md)
