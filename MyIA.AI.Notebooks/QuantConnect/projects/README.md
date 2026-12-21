# QuantConnect Algorithmic Trading Projects

**Catalogue de projets** de trading algorithmique sur QuantConnect Cloud. Chaque stratégie illustre un concept pédagogique ; les performances varient volontairement pour montrer ce qui survive au backtest réaliste. Le compte exact et le statut de chaque dossier sont portés par le catalogue régénéré (`CATALOG-STATUS`) et par `STRATEGIES_DETAIL.md`.

> **Visiteur ?** Lire le [Quick Tour](../QUICK_TOUR.md) (2 min) pour comprendre l'ensemble.

## Comment lire ce README — de la stratégie publiée à sa reproduction

Choisissez un projet dont vous savez formuler la règle en une phrase. Avant de regarder son meilleur résultat, retrouvez dans le code la date de constitution de l’univers, la donnée qui déclenche l’ordre et le traitement d’une position déjà ouverte. Les exemples ci-dessous demandent des contrôles différents.

| Projet | Ce qu’on y apprend | Comparaison à conserver |
|---|---|---|
| [Sélection de valeurs moyennes](InvestmentPayoff-MidCaps/README.md) | Relier la décision de sélection aux [règles de calcul](InvestmentPayoff-MidCaps/payoff_rules.py). | Retrouver les titres éligibles à la date du choix. |
| [Arbitrage statistique](PCA-StatArbitrage/README.md) | Séparer la construction des [résidus](PCA-StatArbitrage/residuals.py), leur modélisation et le [témoin placebo](PCA-StatArbitrage/placebo.py). | Garder les mêmes coûts et dates lorsqu’on retire l’information supposée utile. |
| [TrendWeather avec univers historique](TrendWeatherPointInTime/README.md) | Reconstruire la liste des titres connus à chaque date. | Distinguer une répétition du calcul avec la liste finale et une décision possible ce jour-là. |

Les indicateurs historiques du catalogue servent à retrouver une expérience. Avant de les rapprocher, consultez la période, le capital, le mode de sélection et les réserves de reproduction qui accompagnent les projets.

## Classification

| Label | Sharpe | Action |
|-------|--------|--------|
| **Robuste** | > 0.5 | Conserver, itérer |
| **Historique** | 0-0.5 | Contre-exemple, documenter les régimes favorables |
| **Exploratoire** | < 0 | Retravailler si pédagogique |

## Performance Summary

### Robuste (Sharpe > 0.5) — 18 stratégies

| Projet | Sharpe | CAGR | MaxDD | Période | Niveau |
|--------|--------|------|-------|---------|--------|
| [Framework_Composite_TrendWeather](Framework_Composite_TrendWeather/) | **1.155** | 27.4% | 27.7% | 2015-2026 | Avancé |
| [CSharp-BTC-EMA-Cross](CSharp-BTC-EMA-Cross/) | **1.094** | 36.2% | 40.7% | 2017-2026 | Débutant |
| [EMA-Cross-Stocks](EMA-Cross-Stocks/) | **0.872** | 25.7% | 35.7% | 2015-2026 | Débutant |
| [Portfolio-Optimization-ML](Portfolio-Optimization-ML/) | **0.896** | 27.6% | 41.6% | 2015-2026 | Avancé |
| [CausalEventAlpha](CausalEventAlpha/) | **0.779** | 16.8% | 22.1% | 2015-2026 | Avancé |
| [Gaussian-Direction-Classifier](Gaussian-Direction-Classifier/) | **0.761** | — | 25.6% | 2015-2026 | Avancé |
| [TrendStocksLite](TrendStocksLite/) | **0.719** | 18.2% | 33.7% | 2015-2026 | Intermédiaire |
| [ML-Temporal-CNN](ML-Temporal-CNN/) | **0.734** | 20.5% | 21.6% | 2019-2024 | Avancé |
| [ML-LLM-Summarization](ML-LLM-Summarization/) | **0.686** | 15.5% | 22.7% | 2015-2026 | Avancé |
| [ML-RandomForest](ML-RandomForest/) | **0.682** | 20.1% | 36.4% | 2015-2026 | Avancé |
| [ML-Trend-Scanning](ML-Trend-Scanning/) | **0.656** | 19.1% | 34.8% | 2015-2026 | Intermédiaire |
| [AllWeather](AllWeather/) | **0.667** | 9.3% | 16.4% | 2010-2026 | Débutant |
| [SectorMomentum](SectorMomentum/) | **0.621** | 13.2% | 22.8% | 2010-2026 | Intermédiaire |
| [BlackLitterman-Momentum](BlackLitterman-Momentum/) | **0.604** | 13.7% | 33.1% | 2015-2026 | Avancé |
| [MomentumStrategy](MomentumStrategy/) | **0.565** | 11.8% | 25.8% | 2010-2026 | Intermédiaire |
| [ML-XGBoost](ML-XGBoost/) | **0.566** | 14.8% | 38.6% | 2015-2026 | Avancé |
| [ML-FeatureEngineering](ML-FeatureEngineering/) | **0.571** | 10.5% | 19.6% | 2015-2026 | Avancé |
| [RegimeSwitching](RegimeSwitching/) | **0.553** | 11.7% | 33.0% | 2008-2026 | Avancé |

### Historique (Sharpe 0-0.5) — 13 stratégies

[Multi-Layer-EMA](Multi-Layer-EMA/) (0.928, non robuste) · [EMA-Cross-Index](EMA-Cross-Index/) (0.470) · [DualMomentumNoTLT](DualMomentumNoTLT/) (0.469) · [Adaptive-Conformal-Risk](Adaptive-Conformal-Risk/) (0.423) · [RiskParity](RiskParity/) (0.399) · [DualMomentum](DualMomentum/) (0.350) · [MeanReversion](MeanReversion/) (0.294) · [BTC-ML](BTC-ML/) (0.282) · [EMA-Cross-Crypto](EMA-Cross-Crypto/) (0.244) · [OptionsIncome](OptionsIncome/) (0.207) · [FuturesTrend](FuturesTrend/) (0.136) · [TurnOfMonth](TurnOfMonth/) (0.128) · [VIX-TermStructure](VIX-TermStructure/) (0.051)

### Exploratoire (Sharpe < 0) — 4 stratégies

[TrendFilteredMeanReversion](TrendFilteredMeanReversion/) (-0.000) · [ForexCarry](ForexCarry/) (-0.324) · [PairsTrading](PairsTrading/) (-0.361) · [ETF-Pairs](ETF-Pairs/) (-0.706)

### ML / DL / RL — 35+ stratégies

Stratégies ML/AI basées sur *Hands-On AI Trading* et implémentations internes. Toutes backtestées sur QC Cloud.

Voir [STRATEGIES_DETAIL.md](STRATEGIES_DETAIL.md#machine-learning--deep-learning--rl-intermédiaireavancé) pour le catalogue complet.

### QC Strategy Library Clones — 8 projets

Références avancées clonées depuis la QC Cloud Library (avril 2026). Top performer : [LongShortHarvest-QC](LongShortHarvest-QC/) (OOS Sharpe 3.39).

Voir [STRATEGIES_DETAIL.md](STRATEGIES_DETAIL.md#qc-strategy-library-clones-avancé) pour le catalogue complet.

### Livrables en attente de classement (présents sur disque, non encore départis par robustesse)

Dossiers de `projects/` livrés par les lanes de recherche mais **sans verdict de backtest classant** à ce jour : ils n'entrent dans aucune des sections « Robuste / Historique / Exploratoire » ci-dessus — qui exigent un Sharpe vérifié — et sont listés ici pour que **chaque dossier du disque soit joignable depuis ce catalogue** (critère d'audit #17526). Les évaluations sous frais et le classement suivent les campagnes de backtest ; la description est celle du dossier lui-même.

**Évaluations de stratégies publiques ou d'articles de recherche** :

- [BTC-ETH-Rotation](BTC-ETH-Rotation/) — rotation crypto BTC/ETH.
- [BitcoinRegimeGate-QC](BitcoinRegimeGate-QC/) — distillation de l'article QC Research « Bitcoin Regime Signal for Growth Equities » (Derek Melchin, août 2026).
- [CAPMAlphaRankingDow30-QC](CAPMAlphaRankingDow30-QC/) — classement par alpha CAPM des composantes du Dow Jones.
- [Crypto-Momentum-TopN](Crypto-Momentum-TopN/) — momentum Top-N sur un panier de 11 cryptomonnaies en USD.
- [FourSleeve774](FourSleeve774/) — évaluation sous frais de courtier de la stratégie publique 774 « Four-Sleeve ».
- [IchimokuEnergySector-QC](IchimokuEnergySector-QC/) — portage QC Cloud de l'article de recherche 9031 « Ichimoku Clouds In The Energy Sector ».
- [Markov-Regime-Detection-Equity-Options](Markov-Regime-Detection-Equity-Options/) — détection de régime markovien, actions US (SPY) et options sur action.
- [Markov-Regime-Detection-Index-Options](Markov-Regime-Detection-Index-Options/) — détection de régime markovien, indice S&P 500 (SPX) et options sur indice.
- [MultiHorizonMomentum676](MultiHorizonMomentum676/) — évaluation sous frais de courtier de la stratégie publique 676 « Multi-Horizon ETF Momentum ».
- [Paradox46VolScaledMomentum](Paradox46VolScaledMomentum/) — momentum vol-scalé sur ETFs US (indices + secteurs, versions levier x3 et équivalents 1x).
- [SplitEventsLongOnly](SplitEventsLongOnly/) — projet d'évaluation dérivé de [Positive-Negative-Splits-ML](Positive-Negative-Splits-ML/).
- [Stoploss-Benchmark-FixedPercentage](Stoploss-Benchmark-FixedPercentage/) — benchmark stop-loss pourcentage fixe (KO).
- [Stoploss-Put-Hedge](Stoploss-Put-Hedge/) — couverture par puts hebdomadaires (actions US KO + options KO).
- [ThreeZoneSPYDrawdownRotation](ThreeZoneSPYDrawdownRotation/) — évaluation sous frais IBKR de la stratégie publique 781 « Three-Zone SPY Drawdown Rotation ».

**Dossiers d'appui (benchmarks, corrélations, documentation interne)** — compagnons des évaluations ci-dessus, pas des stratégies autonomes :

- [FourSleeve774Benchmarks](FourSleeve774Benchmarks/) — benchmarks de frais pour l'évaluation 774.
- [Paradox46Benchmarks](Paradox46Benchmarks/) — benchmarks de l'évaluation Paradox46.
- [Paradox46Correlation](Paradox46Correlation/) — corrélations de l'évaluation Paradox46.
- [ThreeZone781Benchmarks](ThreeZone781Benchmarks/) — benchmarks de comparaison pour l'évaluation 781.
- [ThreeZone781Correlation](ThreeZone781Correlation/) — corrélations hebdomadaires entre la stratégie 781 réimplémentée et ses références.
- [_docs](_docs/) — documentation interne de la zone projets (backlog d'optimisation, audits, analyses de régime).

---

## État vérifié sous frais réels (#1630, 2018-2025)

> **Caveat important.** Les Sharpes du tableau « Robuste » ci-dessus sont des valeurs **catalogue (pré-frais, fenêtres variables)**. La campagne #1630 a re-vérifié 36+ de ces stratégies sous **frais IBKR réels** (`PercentFeeModel` explicite) sur une **fenêtre alignée 2018-2025**. Plusieurs stars du catalogue **s'effondrent** dans ces conditions — le label « Robuste » ci-dessus ne préjuge pas de la robustesse sous frais réels.

### Effondrements confirmés (catalogue → aligné 2018-2025)

| Stratégie | Sharpe catalogue | Sharpe aligné | Delta | Cause |
|-----------|------------------|---------------|-------|-------|
| PuppiesOfTheDow | 1.99 | **0.30** | -85% | Value/factor + frais réels |
| ML-Trend-Scanning | 0.66 | **0.33** | -50% | Rebalancement quotidien SPY/TLT/GLD multi-actifs = turnover écrasé |
| AllWeather | 0.67 | **0.47** | -30% | Sleeve bonds/gold multi-actifs = friction de panier |

> HighBookToMarketFScore (2.09 → 0.41) figurait dans ce tableau. Son 2.09 est le Sharpe OOS d'un an de la fiche de bibliothèque, mesuré sur une autre fenêtre, et sa copie de juin ne déclare pas de modèle de courtier. Mesures et verdict (historique, perte de 64 % entre 2018 et 2020) : [README du projet](HighBookToMarketFScore-QC/README.md) (#25264).

### Leaders vérifiés alignés (backbone no-ML)

| Stratégie | Sharpe aligné | PSR | Caveat |
|-----------|---------------|-----|--------|
| Framework_Composite_EMATrend | **0.611** | 19.8% | Sleeve EMA 100% Mag7 → biais de survivorship ; Sharpe le plus haut mais constitution concentrée |
| composite-c2-equityfactor | **0.574** | 25.8% | **Constitution la plus robuste** (25 actions factor-diversifiées) ; tient juste au-dessus du seuil |

> **TrendFollowing** (catalogue 1.072) n'est **pas reproductible** depuis le `main.py` du dépôt : le baseline-clone (2015-2024, IBKR) donne un Sharpe bien inférieur (~0.36-0.41, PSR < 9%). Le 1.072 provient d'un état du code cloud antérieur — à citer avec ce caveat (diagnostic finding #18).

> **Framework_Composite_TrendWeather** (catalogue 1.155) se reproduit sur sa fenêtre : QC Cloud rend 1,15 sur 2015-01-01 → 2025-12-31 (#19393). Mais sa liste de 15 titres a été écrite en 2026 et porte une information que l'algorithme ne pouvait pas avoir. Avec les 15 plus grandes capitalisations connues à chaque date, le verdict préinscrit est `NO BEATS` contre SPY et 60/40 : voir [TrendWeatherPointInTime](TrendWeatherPointInTime/).

### Le discriminateur (leçon durable)

La résistance aux frais **n'est pas** l'asset-class ni ML-vs-indicateur : c'est le **realized-turnover** = fréquence × taille par trade × homogénéité des frais du panier. Un composite equity-only fee-homogeneous en rebalancement mensuel (**c2 0.574**) tient là où un multi-asset rotationnel (**AllWeather 0.47**) s'effondre — même architecture, c'est l'univers qui décide.

Détail complet, comparatifs best-vs-aligned et diagnostics par stratégie : [docs/qc/qc-comparative-backtests.md](../../../docs/qc/qc-comparative-backtests.md) (See #1630).

---

## Approfondissements — reproduire un chiffre et reproduire une décision

Le backtest de TrendWeather sur sa fenêtre d’origine peut redonner un Sharpe voisin de 1,15. Une partie de la recette est une liste de titres écrite en 2026. Pour rejouer une date antérieure, il faut établir que l’on aurait su choisir ces mêmes titres à l’époque.

Dans la [variante à univers reconstruit](TrendWeatherPointInTime/README.md), l’avantage ne passe plus les critères face à SPY et au portefeuille 60/40. Conservez les deux relevés, chacun avec son univers. Le premier documente la reproductibilité du calcul publié. Le second met à l’épreuve la sélection qui aurait été accessible à la date de l’ordre. Même à paramètres identiques, le rejeu de cette variante donne un Sharpe de 0,92 contre 1,05 initialement. Conservez aussi la version et la date des données fondamentales. Même à paramètres identiques, le rejeu de cette variante donne un Sharpe de 0,92 contre 1,05 initialement. Conservez aussi la version et la date des données fondamentales. Le [pipeline d’entraînement](../ML-Training-Pipeline/README.md) soumet les variables fournies aux modèles au même contrôle de disponibilité.

## Structure d'un Projet

```
MonProjet/
  main.py / Main.cs     # Algorithme (déployé sur QC Cloud)
  alpha.py / helpers     # Modules auxiliaires
  research.ipynb         # Recherche exploratoire
  quantbook.ipynb        # QuantBook (données QC natives, optionnel)
  README.md              # Documentation
```

## Utilisation

**Sur QuantConnect Cloud** : Créer un projet Python → copier `main.py` → lancer le backtest.

**En local** : `pip install yfinance pandas matplotlib` puis `jupyter notebook projects/MonProjet/research.ipynb`

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Ce catalogue est un **zoo de stratégies backtestées**, organisé non pas par thème mais par **robustesse** (Robuste / Historique / Exploratoire). Le compte exact et la classification à jour sont portés par `STRATEGIES_DETAIL.md` (catalogue complémentaire inclus). La classification elle-même est la leçon :

- **La robustesse prime sur le Sharpe brut** : une stratégie à Sharpe 1.6 qui s'effondre hors-échantillon vaut moins qu'une stratégie à Sharpe 0.6 stable à travers les régimes. Le label *Robuste* (> 0.5 soutenu) est la barre pédagogique, pas le chiffre spectaculaire.
- **Les contre-exemples sont aussi importants que les succès** : les stratégies *Exploratoire* (Sharpe < 0) et *Historique* (0-0.5) sont conservées **délibérément** pour montrer *ce qui ne marche pas* et pourquoi — PairsTrading sur ETF corrélés, ForexCarry, MeanReversion naïf. On apprend autant d'un edge négatif bien diagnostiqué que d'un edge positif.
- **La diversité des régimes compte** : un projet backtesté 2015-2026 (bull/bull) n'a pas la même valeur probante qu'un projet backtesté 2008-2026 (incluant le GFC). La colonne *Période* est lue comme un indice de robustesse, pas comme une métadonnée.

Le fil rouge : **chaque projet est reproductible** — `main.py` (ou `Main.cs`) se déploie tel quel sur QuantConnect Cloud, et `research.ipynb` documente l'exploration qui a mené à la stratégie.

### Prochaines étapes

1. **Parcourir par niveau** : débutant (`CSharp-BTC-EMA-Cross`, `EMA-Cross-Stocks`, `AllWeather`) avant d'aborder les avancés (`Framework_Composite_TrendWeather`, `Portfolio-Optimization-ML`).
2. **Lire les contre-exemples** : ouvrir `PairsTrading/` et `ForexCarry/` pour comprendre *pourquoi* ils échouent — le diagnostic négatif est formateur.
3. **Consulter le détail** : `STRATEGIES_DETAIL.md` donne le contexte complet de chaque stratégie (catégorie, ML/DL/RL, clones QC Library).
4. **Reproduire sur QC Cloud** : créer un projet, copier le `main.py`, lancer le backtest, et comparer vos métriques au tableau ci-dessus.
5. **Étendre un projet Robuste** : choisir une stratégie *Robuste* (ex. `RegimeSwitching`, `SectorMomentum`) et itérer — changer l'univers, ajouter un filtre de risque, tester la sensibilité aux coûts de transaction.
6. **Voir les leçons transversales** : `docs/qc/quantconnect.md` recense les 20 patterns confirmés et les anti-patterns observés à travers l'ensemble du catalogue (cf. `STRATEGIES_DETAIL.md` pour le détail projet par projet).

> **Rappel honnête** : un Sharpe de backtest, même *Robuste*, n'est pas une garantie live. Les coûts de transaction réels, le slippage et l'impact de marché dégradent systématiquement la performance paper. La barre *Robuste* (> 0.5 soutenu sur la période) est nécessaire mais pas suffisante — le walk-forward et l'out-of-sample strict restent obligatoires avant tout déploiement.

---

## Ressources

- [Descriptions détaillées](STRATEGIES_DETAIL.md) — Toutes les stratégies par catégorie
- [Leçons et patterns](../../../docs/qc/quantconnect.md) — 20 patterns confirmés + anti-patterns
- [Catalogue QC Cloud](../docs/qc_strategies_catalog.md) — Métriques par stratégie avec Cloud IDs
- [Quick Tour](../QUICK_TOUR.md) — Vue d'ensemble en 2 minutes
- [QuantConnect Lab](https://www.quantconnect.com/terminal) · [Documentation](https://www.quantconnect.com/docs) · [Forum](https://www.quantconnect.com/forum)
