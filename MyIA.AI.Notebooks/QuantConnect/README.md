---
pagetitle: "QuantConnect AI Trading - Série Éducative CoursIA"
---

<!-- CATALOG-STATUS
series: QuantConnect
pedagogical_count: 138
breakdown: Python=72, projects=49, kelly_lean=11, ML-Training-Pipeline=4, CSharp=2
maturity: BETA=95, DRAFT=35, ALPHA=7, TEMPLATE=1
-->

[← Notebooks](../README.md) | [↑ ..](../README.md) | [→ CaseStudies](../CaseStudies/README.md)

# Trading algorithmique avec QuantConnect et LEAN

Le trading algorithmique consiste à traduire une règle de décision en ordres exécutables sur un marché. Avec **LEAN**, le moteur open source de QuantConnect, vous apprendrez à construire une stratégie, à la tester sur des données historiques et à préparer son déploiement. Vous examinerez en particulier les conditions qui permettent de comparer deux backtests. Le parcours va des fondements (cycle de vie d'un algorithme, gestion des données) aux frontières de l'IA (Transformers, RL, LLMs pour signaux de trading).

Le parcours principal progresse par blocs : les **fondations** de l'écosystème QuantConnect (architecture LEAN, univers dynamiques, classes d'actifs), le **trading avancé et la gestion du risque**, l'**Algorithm Framework** modulaire, la **préparation ML** (données alternatives, feature engineering), puis le **machine learning** classique et profond appliqué aux séries temporelles financières, jusqu'à la **production** (RL, LLMs, déploiement). L’offre gratuite de QuantConnect Cloud permet de commencer sans installation locale. Selon le carnet, vous exécuterez le calcul dans QuantBook, reprendrez un exemple dans un projet LEAN ou travaillerez en local avec des données publiques. Les ressources et les données accessibles dépendent du compte.

**À qui s'adresse cette série** : étudiants en finance quantitative, ingénieurs ML souhaitant appliquer leurs compétences aux marchés, et développeurs curieux de trading algorithmique. Le livre de référence est *"Hands-On AI Trading"* (Jared Broad, 2025) — le fichier [BOOK_MAPPING.md](BOOK_MAPPING.md) rattache chaque exemple du livre aux notebooks et projets de la série. Aucun capital de départ n'est nécessaire : tout se passe en backtest et en paper trading.

## Comment lire ce README

- **Vous voulez apprendre** : suivez le [parcours principal](#parcours-principal) dans l'ordre, de 01 à 28. Les carnets sont des supports de cours, à lire sur GitHub ou en local ; les compléments numérotés au-delà de 28 approfondissent un palier ou ouvrent une voie de recherche.
- **Vous voulez backtester une stratégie** : allez directement dans [`projects/`](projects/README.md), copiez un `main.py` dans votre projet QuantConnect Lab, cliquez Backtest.
- **Vous voulez comprendre la rigueur méthodologique** : lisez [Pour aller plus loin](#pour-aller-plus-loin) — baselines vérifiées, échelle de complexité des modèles, formalisation Lean du critère de Kelly.
- Les nombres d'inventaire (carnets par sous-série, maturité) vivent dans le [catalogue généré](../../COURSE_CATALOG.generated.md) et dans les README feuilles ; ce README ne les recopie pas.

### Suivre un signal depuis la donnée jusqu’au résultat du portefeuille

Le plus court chemin pour comprendre un backtest consiste à choisir une seule décision et à reconstruire ce que l’algorithme savait lorsqu’il l’a prise. Gardez côte à côte la date de l’observation, celle où elle devient disponible, celle de l’ordre et celle de l’exécution.

| Étape | Lecture | Contrôle à faire |
|---|---|---|
| Construire le signal | [Indicateurs techniques](Python/QC-Py-11-Technical-Indicators-Python.ipynb) et [sentiment des nouvelles](Python/QC-Py-17-Sentiment-Analysis-Python.ipynb) | À quelle heure la barre de prix est-elle complète ? L’article était-il publié à cette heure ? |
| Apprendre une direction | [Classification supervisée](Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb) et [campagnes d’entraînement](ML-Training-Pipeline/README.md) | Reconstituer la cible et la comparer à une règle simple avec les mêmes informations disponibles à la date du signal. |
| Passer au portefeuille | [Projets exécutables](projects/README.md) et [critère de Kelly](kelly_lean/README.md) | Retrouver la quantité commandée, les limites de risque et les frais. Quelles hypothèses du modèle de dimensionnement s’appliquent encore ? |
| Éprouver le résultat | [Validité des backtests en C#](CSharp/QC-12b-Validite-Backtests-CSharp.ipynb) et [recherche sur données locales](research/README.md) | Changer de période et compter les variantes essayées avant de retenir la stratégie. |

**Comment lire une statistique de marché ?** Prenez l’affirmation selon laquelle le trading algorithmique représenterait « plus de 60 % des volumes aux États-Unis ». Pour la vérifier, il faudrait connaître la période, les marchés couverts et l’unité de mesure. Un gérant qui choisit ses titres lui-même et délègue à un algorithme le découpage de ses ordres entre-t-il dans le décompte ? Cette distinction entre décision et exécution se retrouve dans les modèles de LEAN.

## Parcours principal

La séquence 01 à 28 se lit dans l'ordre : chaque palier suppose le précédent. Le livre de référence couvre les mêmes notions au fil des chapitres.

| # | Carnet | Durée | Ce qu'on y apprend | Pour approfondir |
|---|--------|------|--------------------|------------------|
| 01 | [QC-Py-01-Setup-Python](Python/QC-Py-01-Setup-Python.ipynb) | 45 min | Compte QC, premier backtest cloud, architecture LEAN | |
| 02 | [QC-Py-02-Platform-Fundamentals-Python](Python/QC-Py-02-Platform-Fundamentals-Python.ipynb) | 60 min | Cycle de vie `QCAlgorithm`, `Initialize`/`OnData`, croisement de moyennes mobiles | |
| 03 | [QC-Py-03-Data-Management-Python](Python/QC-Py-03-Data-Management-Python.ipynb) | 75 min | History API, normalisation des données, consolidators, multi-timeframe | |
| 04 | [QC-Py-04-Research-Workflow-Python](Python/QC-Py-04-Research-Workflow-Python.ipynb) | 75 min | QuantBook, intégration pandas, transition notebook vers algorithme | |
| 05 | [QC-Py-05-Universe-Selection-Python](Python/QC-Py-05-Universe-Selection-Python.ipynb) | 75 min | Sélection dynamique d'univers, coarse/fine, rebalancement | [05b — F-Score de Piotroski](Python/QC-Py-05b-FScore-Piotroski-Python.ipynb) |
| 06 | [QC-Py-06-Options-Trading-Python](Python/QC-Py-06-Options-Trading-Python.ipynb) | 75 min | Chaînes d'options, grecques, covered calls, protective puts | [06b — valorisation from scratch](Python/QC-Py-06b-Derivatives-Valuation-From-Scratch-Python.ipynb) |
| 07 | [QC-Py-07-Futures-Forex-Python](Python/QC-Py-07-Futures-Forex-Python.ipynb) | 75 min | Contrats à terme, rollover, paires Forex, levier | |
| 08 | [QC-Py-08-Multi-Asset-Strategies-Python](Python/QC-Py-08-Multi-Asset-Strategies-Python.ipynb) | 75 min | Portefeuille Equity + Options + Futures, corrélations | [08b — Couvertures et All-Weather](Python/QC-Py-08b-Hedging-All-Weather-Python.ipynb) |
| 09 | [QC-Py-09-Order-Types-Python](Python/QC-Py-09-Order-Types-Python.ipynb) | 75 min | Market, Limit, Stop, Stop-Limit, ordres combinés | |
| 10 | [QC-Py-10-Risk-Portfolio-Management-Python](Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) | 90 min | Position sizing (Kelly, fixed fractional), stop-loss, take-profit | |
| 11 | [QC-Py-11-Technical-Indicators-Python](Python/QC-Py-11-Technical-Indicators-Python.ipynb) | 75 min | Indicateurs intégrés, indicateurs custom, génération de signaux | |
| 12 | [QC-Py-12-Backtesting-Analysis-Python](Python/QC-Py-12-Backtesting-Analysis-Python.ipynb) | 75 min | Métriques de performance (Sharpe, Sortino, max drawdown), courbe d'équité | [12b — validité statistique d'un backtest](Python/QC-Py-12b-Backtest-Validity-Python.ipynb) |
| 13 | [QC-Py-13-Alpha-Models-Python](Python/QC-Py-13-Alpha-Models-Python.ipynb) | 75 min | Algorithm Framework, modèles Alpha, insights | |
| 14 | [QC-Py-14-Portfolio-Construction-Execution-Python](Python/QC-Py-14-Portfolio-Construction-Execution-Python.ipynb) | 90 min | Modèles de construction de portefeuille, d'exécution, de risque | [14b — liquidité et coûts d'exécution](Python/QC-Py-14b-Liquidity-Execution-Costs-Python.ipynb) |
| 15 | [QC-Py-15-Parameter-Optimization-Python](Python/QC-Py-15-Parameter-Optimization-Python.ipynb) | 75 min | Grilles de paramètres, cibles d'optimisation, prévention de l'overfitting | |
| 16 | [QC-Py-16-Alternative-Data-Python](Python/QC-Py-16-Alternative-Data-Python.ipynb) | 75 min | NewsAPI, fundamentals, sources de données custom | |
| 17 | [QC-Py-17-Sentiment-Analysis-Python](Python/QC-Py-17-Sentiment-Analysis-Python.ipynb) | 75 min | Scoring de sentiment (TextBlob, VADER), agrégation de news | |
| 18 | [QC-Py-18-ML-Features-Engineering-Python](Python/QC-Py-18-ML-Features-Engineering-Python.ipynb) | 90 min | Extraction de features, labellisation, train/test split, importance | |
| 19 | [QC-Py-19-ML-Supervised-Classification-Python](Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb) | 75 min | Random Forest, XGBoost, prédiction de direction, walk-forward | |
| 20 | [QC-Py-20-ML-Regression-Prediction-Python](Python/QC-Py-20-ML-Regression-Prediction-Python.ipynb) | 75 min | Régression linéaire, SVR, prédiction de cible de prix | [20b — Signal de trading](Python/QC-Py-20b-Regression-Trading-Signals-Python.ipynb), [20c — Ancrage canonique](Python/QC-Py-20c-Regression-Canonical-Anchoring-Python.ipynb) |
| 21 | [QC-Py-21-Portfolio-Optimization-ML-Python](Python/QC-Py-21-Portfolio-Optimization-ML-Python.ipynb) | 80 min | Markowitz augmenté ML, estimation de covariance par ML | [21b — Intégration QuantConnect](Python/QC-Py-21b-QuantConnect-ML-Portfolio-Integration-Python.ipynb) |
| 22 | [QC-Py-22-Deep-Learning-LSTM-Python](Python/QC-Py-22-Deep-Learning-LSTM-Python.ipynb) | 90 min | Architectures de séries temporelles (LSTM, Transformers, DLinear), fenêtres glissantes, baseline DLinear en PyTorch | [22b — TimeMixer et déploiement](Python/QC-Py-22b-TimeMixer-Benchmark-Deployment-Python.ipynb), [22c — Substrats de régime](Python/QC-Py-22c-Regime-Substrates-Python.ipynb) |
| 23 | [QC-Py-23-State-Space-Models-Python](Python/QC-Py-23-State-Space-Models-Python.ipynb) | 90 min | State Space Models (S4, Mamba) pour séries temporelles | [23b — PatchTST et iTransformer](Python/QC-Py-23b-PatchTST-iTransformer-Python.ipynb) |
| 24 | [QC-Py-24-Autoencoders-Anomaly-Python](Python/QC-Py-24-Autoencoders-Anomaly-Python.ipynb) | 75 min | Autoencodeurs pour détection d'anomalies et changement de régime | |
| 25 | [QC-Py-25-Reinforcement-Learning-Python](Python/QC-Py-25-Reinforcement-Learning-Python.ipynb) | 90 min | Agents PPO/DQN, Stable-Baselines3, environnement Gym custom | |
| 26 | [QC-Py-26-LLM-Trading-Signals-Python](Python/QC-Py-26-LLM-Trading-Signals-Python.ipynb) | 90 min | APIs OpenAI/Anthropic, prompt engineering, signaux LLM + indicateurs | |
| 27 | [QC-Py-27-Production-Deployment-Python](Python/QC-Py-27-Production-Deployment-Python.ipynb) | 75 min | Paper trading, passage en live, monitoring, déploiement | |
| 28 | [QC-Py-28-Market-Regime-Detection-Python](Python/QC-Py-28-Market-Regime-Detection-Python.ipynb) | 75 min | HMM, détection de régime, allocation adaptative | |

Temps de lecture du parcours principal : 36 h 05 au total — fondations 4 h 15, univers et classes d'actifs 5 h, trading avancé et gestion du risque 5 h 15, Algorithm Framework 4 h, données alternatives et préparation ML 4 h, machine learning classique 3 h 50, deep learning 4 h 15, IA avancée et production 5 h 30. Les compléments de la section [Approfondissements](#approfondissements) s'ajoutent selon la voie choisie.

### L'Algorithm Framework (paliers 13 à 15)

Les paliers 13 à 15 portent sur l'architecture modulaire de QuantConnect pour des stratégies scalables :

```mermaid
flowchart LR
    U["Universe Selection<br/>quels actifs ?"] --> A["Alpha Model<br/>quels signaux ?"]
    A --> PC["Portfolio Construction<br/>quelles tailles ?"]
    PC --> RM["Risk Management<br/>quels filtres ?"]
    RM --> E["Execution<br/>quels ordres ?"]
    RM -. "ajustement temps reel" .-> U
    style A fill:#e1f5ff,color:#004085
    style PC fill:#e8f5e9,color:#1b5e20
    style RM fill:#fff3e0,color:#bf360c
```

Le flux de données traverse cinq modules découplables : l'**Universe** sélectionne les actifs, l'**Alpha** produit les signaux directionnels, la **Portfolio Construction** transforme les signaux en tailles cibles, le **Risk Management** filtre et ajuste ces cibles en continu, et l'**Execution** route les ordres. Chaque module est remplaçable indépendamment — c'est ce qui permet de composer une stratégie complexe sans réécrire l'ensemble.

### Reconstituer la première transaction d’une stratégie

Choisissez une journée où le portefeuille change. Dans le [parcours Python](Python/README.md), repartez du relevé de positions et remontez jusqu’aux observations qui ont déclenché l’ordre. Le premier jour où un indicateur peut être calculé, celui où le modèle le consulte et celui où l’ordre s’exécute peuvent être différents. Une moyenne qui inclut la clôture du jour ne pouvait pas servir à négocier à l’ouverture du même jour.

| Étape | Pièce à conserver | Erreur que l’on peut détecter |
|---|---|---|
| [Sélection des titres](Python/QC-Py-05-Universe-Selection-Python.ipynb) | La liste admissible datée et l’information qui a permis d’y entrer | Un titre retenu parce que l’on sait déjà qu’il survivra |
| [Indicateurs](Python/QC-Py-11-Technical-Indicators-Python.ipynb) | Les barres terminées et la première valeur disponible | Une donnée du futur ou une période d’initialisation incomplète |
| [Allocation](Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) et [couverture](Python/QC-Py-08b-Hedging-All-Weather-Python.ipynb) | Les positions cibles et les risques déjà pris par les autres composantes | Plusieurs paris exposés au même mouvement du marché |
| [Ordres](Python/QC-Py-09-Order-Types-Python.ipynb) | Les quantités demandées, exécutées et encore ouvertes | Un gain calculé sur un ordre que le marché n’a jamais exécuté |

L’Algorithm Framework sépare ces responsabilités. Pour le comprendre, remplacez une composante à la fois. Conservez par exemple les prévisions et modifiez le calcul des poids. Deux portefeuilles provenant des mêmes signaux peuvent avoir des frais et des pertes très différents.

## Approfondissements

Ces carnets approfondissent un palier du parcours principal. Ils se lisent après le palier auquel chacun se rattache ; ils ne sont pas des étapes supplémentaires de la progression principale.

| Carnet | Rattaché à | Ce qu'on y apprend |
|--------|------------|--------------------|
| [05b — F-Score de Piotroski](Python/QC-Py-05b-FScore-Piotroski-Python.ipynb) | Palier 05 | Les neuf sous-scores du F-Score sur données réelles, convention de datation, critique de liquidité, variance d'un petit univers |
| [06b — Valorisation from scratch](Python/QC-Py-06b-Derivatives-Valuation-From-Scratch-Python.ipynb) | Palier 06 | Les trois moteurs de valorisation reconstruits à la main, put américain, asiatique arithmétique, variables de contrôle |
| [06b C# — Valorisation from scratch (jumeau .NET)](CSharp/QC-06b-Valorisation-Derives-CSharp.ipynb) | Palier 06 | Les mêmes trois moteurs de valorisation en C#/.NET — Black-Scholes à fonction normale implémentée depuis le bas, arbre CRR, Monte-Carlo — et les mêmes chiffres, en BCL pur sans package |
| [08b — Couvertures et All-Weather](Python/QC-Py-08b-Hedging-All-Weather-Python.ipynb) | Palier 08 | Protective put, collar et hedge par futures : payoff à l'échéance sur un exemple résolu, lecture des backtests de référence, puis l'assemblage en portefeuille All-Weather |
| [12b — Backtest Validity](Python/QC-Py-12b-Backtest-Validity-Python.ipynb) | Palier 12 | Erreur-type du Sharpe (Lo 2002), PSR (Bailey et López de Prado 2012) et ses pièges de saisie, signification statistique d'un backtest |
| [12b C# — Validité du backtest (jumeau .NET)](CSharp/QC-12b-Validite-Backtests-CSharp.ipynb) | Palier 12 | Les mêmes tests de validité en C#/.NET — erreur-type du Sharpe, PSR et ses pièges de saisie, surapprentissage, fenêtre ouverte — avec les mêmes chiffres analytiques, en BCL pur sans package ; le carnet lit en plus dans la source de LEAN le seuil de référence que le moteur applique réellement |
| [14b — Liquidité et coûts d'exécution](Python/QC-Py-14b-Liquidity-Execution-Costs-Python.ipynb) | Palier 14 | Impact de la liquidité sur l'exécution, modélisation des coûts |
| [20b — De la prédiction au signal](Python/QC-Py-20b-Regression-Trading-Signals-Python.ipynb) | Palier 20 | Seuil de signal, rendement brut et net de coûts, cadran de régime, stratégie QuantConnect de référence |
| [20c — Ancrage canonique, mesuré](Python/QC-Py-20c-Regression-Canonical-Anchoring-Python.ipynb) | Palier 20 | Linéaire, arbres et réseau sous walk-forward, multi-graines et Diebold-Mariano, contrôle négatif, net de coûts, confrontés à Gu, Kelly et Xiu |
| [21b — Intégration QuantConnect : le portefeuille ML en production](Python/QC-Py-21b-QuantConnect-ML-Portfolio-Integration-Python.ipynb) | Palier 21 | Portfolio Construction Model QuantConnect (garde-fous, plafond par actif), stratégie complète qui l'entoure, coût in-sample du plafond mesuré avec l'optimiseur du modèle |
| [22b — TimeMixer, comparaison et déploiement](Python/QC-Py-22b-TimeMixer-Benchmark-Deployment-Python.ipynb) | Palier 22 | TimeMixer face à DLinear sur le même protocole, contrôle CPU contre GPU, intégration QuantConnect (ObjectStore, alpha model) |
| [22c — Le classement dépend-il du substrat ?](Python/QC-Py-22c-Regime-Substrates-Python.ipynb) | Palier 22 | Cadran de régime, trois substrats et quatre graines face à la prévision naïve, régime à cible directement prévisible |
| [23b — PatchTST et iTransformer](Python/QC-Py-23b-PatchTST-iTransformer-Python.ipynb) | Palier 23 | Patching de PatchTST, axes inversés d'iTransformer, prévision financière |
| [23c — TimesFM foundation models](Python/QC-Py-23c-TimesFM-Foundation-Models-Python.ipynb) | Palier 23 | Modèle de fondation zéro-shot (TimesFM), univarié/multivarié/covariables, quantiles |
| [28b — Macro et cycles](Python/QC-Py-28b-Macro-Cycle-Regimes-Python.ipynb) | Palier 28 | Diagnostic composite borné, des indicateurs macro vers un budget de risque |
| [28c — Prétraitement de facteurs](Python/QC-Py-28c-Factor-Preprocessing-Regime-Python.ipynb) | Palier 28 | Prétraitement FFD, standardisation, ACP pour la détection de régime, comparaison à la classe majoritaire |
| [29 — Valorisation de dérivés](Python/QC-Py-29-Derivatives-Valuation-Python.ipynb) | Paliers 06 et 10 | Black-Scholes, arbre binomial CRR et Monte-Carlo sur le même contrat : précision, convergence, flexibilité, coût, liquidité |

### Entraînement de modèles (checkpoints)

| Carnet | Ce qu'on y apprend |
|--------|--------------------|
| [QC-Py-30-LSTM-Training-Python](Python/QC-Py-30-LSTM-Training-Python.ipynb) | Entraînement complet d'un LSTM avec checkpoints PyTorch |
| [QC-Py-31-Transformer-Training-Python](Python/QC-Py-31-Transformer-Training-Python.ipynb) | Entraînement complet d'un Transformer avec checkpoints PyTorch |
| [QC-Py-32-RL-DQN-Trading-Python](Python/QC-Py-32-RL-DQN-Trading-Python.ipynb) | Entraînement d'un agent DQN avec checkpoints PyTorch |

### Reinforcement Learning avancé

| Carnet | Ce qu'on y apprend |
|--------|--------------------|
| [QC-Py-33-RL-PPO-Trading-Python](Python/QC-Py-33-RL-PPO-Trading-Python.ipynb) | Proximal Policy Optimization, clipped surrogate, Stable-Baselines3 |
| [QC-Py-34-RL-SAC-A2C-Trading-Python](Python/QC-Py-34-RL-SAC-A2C-Trading-Python.ipynb) | Soft Actor-Critic et A2C, comparatif d'algorithmes RL |
| [QC-Py-35-RL-Portfolio-Construction-Python](Python/QC-Py-35-RL-Portfolio-Construction-Python.ipynb) | RL pour l'allocation multi-actifs sous contraintes de risque |

### Paper trading

| Carnet | Ce qu'on y apprend |
|--------|--------------------|
| [QC-Py-40-PaperTrading-Binance-Python](Python/QC-Py-40-PaperTrading-Binance-Python.ipynb) | Paper trading crypto via Binance |
| [QC-Py-41-PaperTrading-IBKR-Python](Python/QC-Py-41-PaperTrading-IBKR-Python.ipynb) | Paper trading via Interactive Brokers |

### Recherche

Ces carnets portent chacun une question de recherche avec protocole complet (walk-forward, multi-seed, Diebold-Mariano, verdicts nets de frais). Le verdict mesure ce que le protocole a réellement établi — `BEATS`, `NO BEATS` ou `INCONCLUSIVE` — jamais une impression.

| Carnet | Question et verdict |
|--------|---------------------|
| [QC-Py-42-Alpha-Mining-Evolution-Python](Python/QC-Py-42-Alpha-Mining-Evolution-Python.ipynb) | Un moteur de recherche peut-il **produire** des alphas plausibles ? Évolution génétique d'expressions et bras LLM au même budget : l'évolution passe la conjonction (`BEATS` net de frais), le bras LLM, plus précis au quotidien mais plus dispersé entre seeds, reste `INCONCLUSIVE` |
| [QC-Py-43-Diffusion-Series-Synthetiques-Python](Python/QC-Py-43-Diffusion-Series-Synthetiques-Python.ipynb) | La diffusion synthétise-t-elle mieux qu'un bootstrap i.i.d. ? Oui sur le vol-clustering, sans égaler le réel ; l'augmentation de données reste `INCONCLUSIF` |
| [QC-Py-44-Agent-Trading-Multi-LLM-Python](Python/QC-Py-44-Agent-Trading-Multi-LLM-Python.ipynb) | La délibération multi-agents bat-elle le single-shot ? Un cadre complet (débat bull/bear, mémoire) ne se décrète pas significatif : verdict `INCONCLUSIVE` — l'edge mesuré vient de la précision, pas du biais |
| [QC-Py-45-Noyau-Risque-Deterministe-Python](Python/QC-Py-45-Noyau-Risque-Deterministe-Python.ipynb) | Un noyau de risque déterministe réduit-il le drawdown sans coûter de rendement ? Verdict `BEATS` sur le drawdown contre les deux témoins ; sur ces ETF, ce sont les stops qui font le travail |
| [QC-Py-46-External-Etalon-FinanceBench-Python](Python/QC-Py-46-External-Etalon-FinanceBench-Python.ipynb) | Que mesure un étalon externe ? Le même modèle s'effondre de 92,1 % à 25,0 % sans le cadre — l'étalon mesure la compétence du pipeline, pas la question seule |

### Stratégies déployées sur QC Cloud

| Carnet | Ce qu'on y apprend |
|--------|--------------------|
| [QC-Py-Cloud-01-FinBERT-Sentiment-Python](Python/QC-Py-Cloud-01-FinBERT-Sentiment-Python.ipynb) | Sentiment financier par FinBERT |
| [QC-Py-Cloud-02-ML-Classification-Python](Python/QC-Py-Cloud-02-ML-Classification-Python.ipynb) | Classification ML de signaux |
| [QC-Py-Cloud-03-Risk-Parity-Python](Python/QC-Py-Cloud-03-Risk-Parity-Python.ipynb) | Parité des risques |
| [QC-Py-Cloud-03b-RiskParity-Composite-Python](Python/QC-Py-Cloud-03b-RiskParity-Composite-Python.ipynb) | Parité des risques en composite |
| [QC-Py-Cloud-04-MeanReversion-Python](Python/QC-Py-Cloud-04-MeanReversion-Python.ipynb) | Retour à la moyenne |
| [QC-Py-Cloud-05-MLP-Forecasting-Python](Python/QC-Py-Cloud-05-MLP-Forecasting-Python.ipynb) | Prévision par perceptron multicouche |
| [QC-Py-Cloud-06-PCA-StatArb-Python](Python/QC-Py-Cloud-06-PCA-StatArb-Python.ipynb) | Arbitrage statistique par ACP |
| [QC-Py-Cloud-07-TemporalCNN-Python](Python/QC-Py-Cloud-07-TemporalCNN-Python.ipynb) | CNN temporel |
| [QC-Py-Cloud-08-ValueFactor-ZScore-Python](Python/QC-Py-Cloud-08-ValueFactor-ZScore-Python.ipynb) | Facteur value par z-scores |
| [QC-Py-Cloud-09-OptionWheel-Python](Python/QC-Py-Cloud-09-OptionWheel-Python.ipynb) | Wheel d'options (pédagogie du risque) |
| [QC-Py-Cloud-10-RL-DQN-Trading-Python](Python/QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb) | RL DQN avancé |
| [QC-Py-Cloud-11-RegimeSwitching-Python](Python/QC-Py-Cloud-11-RegimeSwitching-Python.ipynb) | Changement de régime |
| [QC-Py-Cloud-12-SectorRotation-Momentum-Python](Python/QC-Py-Cloud-12-SectorRotation-Momentum-Python.ipynb) | Rotation sectorielle et momentum multi-actifs |
| [QC-Py-Cloud-13-VolTargeting-Python](Python/QC-Py-Cloud-13-VolTargeting-Python.ipynb) | Ciblage de volatilité |
| [QC-Py-Cloud-14-DualMomentum-Python](Python/QC-Py-Cloud-14-DualMomentum-Python.ipynb) | Dual momentum |

### Gestion des datasets

| Carnet | Ce qu'on y apprend |
|--------|--------------------|
| [QC-Py-Outils-01-Dataset-Workflow-Python](Python/QC-Py-Outils-01-Dataset-Workflow-Python.ipynb) | Workflow de gestion des datasets QuantConnect |

### Une prévision correcte suffit-elle à rendre une stratégie rentable ?

Dans [QC-Py-19](Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb), la forêt aléatoire classe correctement **84,76 %** des observations de test. Une règle qui prédit toujours la classe majoritaire de l’entraînement obtient **36,59 %**. Si l’on attend la fin de la période de test pour choisir sa classe majoritaire, on obtient **63,41 %**. La première règle pouvait être fixée le jour du départ. Le second calcul décrit, après coup, le changement de composition de l’échantillon.

Les observations bien classées ont toutes le même poids dans ce score. Une petite hausse anticipée et une forte baisse évitée ont pourtant des effets différents sur un portefeuille. Reprenez les fenêtres chronologiques du carnet et ajoutez pour chaque ordre la taille de position et le coût de transaction. Cherchez une fenêtre où le classement des modèles par exactitude change lorsqu’on les classe par résultat net.

Le [cas des nouvelles financières](Python/QC-Py-17-Sentiment-Analysis-Python.ipynb) fait apparaître une autre limite. Le statut *Completed* de l’essai sur QC Cloud entre 2015 et 2024 atteste que l’algorithme a terminé son exécution. Le rendement annualisé, la baisse maximale et le ratio de Sharpe se lisent dans le rapport du backtest référencé dans le carnet. Conservez ce rapport avec le code et les paramètres quand vous comparez deux variantes.

### Choisir le témoin avant d’entraîner le modèle

Le [parcours C#](CSharp/README.md) permet de revenir sur les calculs qui servent d’étalons. Pour une option européenne, on peut comparer l’arbre binomial et Monte-Carlo à un prix de référence en fixant échéance, volatilité et convention de taux. Pour un backtest, on dispose rarement d’une telle référence exacte. Il faut construire un portefeuille témoin accessible aux mêmes dates et lui appliquer les mêmes coûts.

Dans les [recherches autonomes](research/README.md), commencez donc par reconstruire les périodes sur lesquelles les paramètres ont été choisis et celles sur lesquelles on les juge. Ouvrez ensuite le [pipeline d’entraînement](ML-Training-Pipeline/README.md). Le [momentum temporel](ML-Training-Pipeline/QCPipeline-04-L1-TSMOM-Python.ipynb) donne une règle sans apprentissage. Le [LSTM de tendance](ML-Training-Pipeline/QCPipeline-06-L3-Trend-Python.ipynb) exploite plusieurs horizons. Avant de rapprocher deux verdicts, retrouvez pour chacun le panier de titres, les fenêtres, le nombre de répétitions et le test employé. Une comparaison commune peut exiger une nouvelle exécution.

## Sous-séries du dossier

Le matériel QuantConnect se répartit en zones, chacune avec son README feuille :

| Zone | Contenu | Entrée |
|------|---------|--------|
| **`Python/`** | Le parcours pédagogique et ses compléments, détaillés ci-dessus — parcourus en Python (kernel Jupyter), exécutables sur QC Cloud ou en local selon le carnet | [README Python](Python/README.md) |
| **`projects/`** | Les stratégies prêtes à backtester (`main.py`), classées par robustesse ; l'inventaire et le statut de chaque entrée vivent dans le doc canonique | [README projects](projects/README.md) · [statut des stratégies](../../docs/qc/qc-strategies-status.md) |
| **`Python/research/`** | Les notebooks de recherche **compagnons** du parcours : chacun approfondit sur QuantBook le notebook de cours auquel il est apparié (catégorie (b), exécution QC Cloud) | [README Python research](Python/research/README.md) |
| **`research/`** | Le hub de recherche autonome sur données locales (yfinance, sklearn) : effets calendaires, anomalie IVOL, composites, volatilité HAR-RV-J, reinforcement learning, écriture d'options | [README research](research/README.md) |
| **`ML-Training-Pipeline/`** | Campagnes d'entraînement systématiques (échelle de complexité des modèles, curriculum, registre des runs et checkpoints) | [README ML pipeline](ML-Training-Pipeline/README.md) |
| **`partner-course-quant-trading/`** | Exemples de recherche avancée du cours partenaire, kit de transition et templates de projets étudiants | [README cours partenaire](partner-course-quant-trading/README.md) |
| **`examens/`** | Sujets de rattrapage 2024 et 2025 avec corrigés et sources LaTeX, rattachés notion par notion aux notebooks | [README examens](examens/README.md) |

Les deux zones « research » de la série ne sont pas la même chose : `research/` est le hub de recherche autonome (données locales, hors QC Cloud), `Python/research/` regroupe les companions du parcours, exécutés sur QuantConnect Cloud. Chaque zone porte son README feuille.

Le parcours principal et les travaux de recherche utilisent **Python**. Les [jumeaux C#](CSharp/README.md) permettent d’étudier localement la valorisation des dérivés et la validité des backtests avec .NET Interactive. De son côté, la preuve formelle du dimensionnement de position (critère de Kelly) vit dans le lake **Lean 4** [`kelly_lean/`](kelly_lean/README.md) — présenté sous [Pour aller plus loin](#pour-aller-plus-loin), car il formalise le parcours sans en être une étape.

Les carnets de la famille relèvent de quatre modalités d'exécution : **(a)** quantbook exécuté sur QC Cloud, **(b)** recherche compagnon d'un quantbook, **(c)** recherche autonome locale, **(d)** support de cours à lire (code à copier dans un projet QC). La classification détaillée par carnet vit dans [docs/qc/qc-strategies-status.md](../../docs/qc/qc-strategies-status.md).

## Installation

1. **Créer un compte gratuit** sur [QuantConnect](https://www.quantconnect.com/signup). Le parcours a été conçu pour des backtests sans limite de nombre dans un quota mensuel de calcul, avec un historique remontant à 2010 et l’accès au paper trading. Vérifiez sur votre compte le quota actuel et la profondeur de l’historique pour chaque classe d’actifs. Le trading réel, certaines données pour l’apprentissage profond et les GPU distants peuvent exiger une offre payante.
2. **Créer un projet Python** dans QC Lab (File > New Project).
3. **Copier un `main.py`** depuis `projects/` (par exemple `EMA-Cross-Stocks/`) dans votre projet, puis cliquer Backtest.

Les notebooks QC-Py du parcours sont des supports de cours à lire, pas à uploader dans QC Lab. Pour le travail local (carnets de recherche, entraînement) :

```bash
python -m venv venv
venv\Scripts\activate           # Windows
source venv/bin/activate        # Linux/macOS
pip install -r requirements.txt
python -m ipykernel install --user --name=quantconnect --display-name "Python (QuantConnect)"
```

Copiez `.env.example` vers `.env` et renseignez vos clés : `QC_API_USER_ID` et `QC_API_ACCESS_TOKEN` pour le cloud QuantConnect ; `OPENAI_API_KEY` / `ANTHROPIC_API_KEY` / `HUGGINGFACE_TOKEN` (notebooks 17 et 26) et `NEWSAPI_KEY` (notebook 17) en option. Le dossier [`shared/`](shared/SHARED_LIBRARY.md) fournit les modules Python réutilisables de la série : feature engineering, indicateurs custom, utilitaires ML, visualisations, helpers de backtest.

## Pour aller plus loin

### Formalisation Lean — le critère de Kelly

Le dépôt ne se limite pas aux notebooks Python : le lake Lean 4 [`kelly_lean/`](kelly_lean/README.md) (Mathlib, modules bilingues français/anglais `Bet`/`Growth`/`Kelly`) prouve l'**optimalité du critère de Kelly** pour le position sizing. Le théorème : pour un pari de Bernoulli (probabilité `p` de gain, cote nette `b`, `q = 1 − p`), la fraction optimale du capital à risquer est

> **f\* = (b·p − q) / b**

qui maximise de façon unique le taux de croissance espéré du capital composé. Pour `0 < p < 1` et `b > 0`, dans le domaine admissible `−1/b < f < 1`, tout sur-pari (`f > f*`) ou sous-pari (`f < f*`) est strictement sous-optimal. Référence : J. L. Kelly Jr., *A New Interpretation of Information Rate*, BSTJ (1956).

```mermaid
flowchart LR
    QC["Strategie QuantConnect<br/>QC-Py-10 Risk Management<br/>Kelly fraction sizing"]
    KELLY["kelly_lean lake<br/>kelly_optimal : g(f) <= g(f*)<br/>kelly_unique : f != f* => g(f) < g(f*)"]
    ML["ML-Training-Pipeline<br/>dimensionnement Kelly<br/>HMM-regime + fee-aware"]
    BACKTEST["Backtests QC Cloud<br/>Sharpe aligned 2018-2025<br/>walk-forward + multi-seed"]
    QC -. "frequence risquee f" .-> KELLY
    KELLY -. "theoreme-prouve f*" .-> ML
    ML --> BACKTEST
    style KELLY fill:#e8f5e9,color:#1b5e20
    style BACKTEST fill:#e1f5ff,color:#004085
```

Sans la couche Lean, la pratique risquerait de s'appuyer sur une formule réputée « standard » mais jamais démontrée ; avec elle, la justification du fractionnement du capital est formellement garantie. Le détail des preuves : [`kelly_lean/README.md`](kelly_lean/README.md) et [`kelly_lean/Kelly.en.md`](kelly_lean/Kelly.en.md).

La [suite sur le biais d’optimisme](kelly_lean/Kelly-02-Companion-Optimist-Bias-Python.ipynb) revient sur une hypothèse décisive de cette formule. La probabilité de réussite du pari y était connue. Remplacez-la par celle du meilleur modèle choisi après de nombreux essais et vous risquez d’augmenter la mise précisément parce que l’estimation était trop favorable. Le [projet Lean](kelly_lean/README.md) distingue le cas canonique, l’extension à deux paris indépendants et les hypothèses qu’il faudrait revoir pour des actifs corrélés.

### La rigueur méthodologique — baselines vérifiées

Les projets de `projects/` ont été backtestés sur des périodes standardisées via QC Cloud. Le fil rouge de la série : un Sharpe spectaculaire en backtest court est presque toujours un artefact.

```mermaid
flowchart TD
    BT["Backtest in-sample<br/>(Sharpe brut)"] --> WF["Walk-forward<br/>5-fold"]
    WF --> OOS["Out-of-sample strict<br/>(fenetre alignee 2018-2025)"]
    OOS --> MS["Multi-seed<br/>0/1/7/42/99"]
    MS --> PSR{"PSR > 50% ?"}
    PSR -->|"oui"| FEES["Test frais reels<br/>5bps equity / 10bps crypto"]
    PSR -->|"non"| ART["Artefact :<br/>edge illusoire"]
    FEES --> VERD{"Sharpe net<br/>survit aux frais ?"}
    VERD -->|"oui"| KEEP["Strategie robuste"]
    VERD -->|"non"| DROP["Edge evapore"]
    style PSR fill:#fff3e0,color:#bf360c
    style VERD fill:#fff3e0,color:#bf360c
    style KEEP fill:#e8f5e9,color:#1b5e20
    style ART fill:#ffebee,color:#721c24
    style DROP fill:#ffebee,color:#721c24
```

Extrait du [classement historique](../../docs/qc/qc-comparative-backtests.md) sur la fenêtre alignée 2018–2025. Les réserves sur la composition des univers et la reproductibilité figurent sous le tableau.

| Stratégie | Type | Sharpe | CAGR % | MaxDD % | PSR % |
|-----------|------|--------|--------|---------|-------|
| LeveragedETFMomentum\* | IND | **1.779** | 126.4 | 53.3 | 79.8 |
| TrendFollowing | IND | **1.072** | 23.2 | 9.3 | 81.8 |
| Framework_Composite_TrendWeather | COMP | 0.948 | 24.6 | 27.5 | 56.6 |
| EMA-Cross-Stocks | IND | **0.891** | 26.2 | 35.7 | 40.5 |
| VolTarget-Momentum | COMP | 0.648 | 14.7 | 21.2 | 22.3 |

\* LeveragedETFMomentum utilise des ETF à levier 3x : profil de risque extrême (MaxDD 53 %), non comparable aux stratégies non leveragées. **TrendFollowing** : ce Sharpe vient d'un état du code cloud antérieur, non reproductible depuis le code versionné du dépôt (le clone du `main.py` du dépôt donne un Sharpe bien inférieur sur une fenêtre différente) — à citer avec ce caveat, pas comme leader incontesté.

Aligner les fenêtres permet de comparer le Sharpe net après frais sur des dates communes. Il reste à vérifier l’univers et la version du code. Le résultat historique de TrendFollowing provient d’un état cloud que le code versionné ne reproduit pas. TrendWeather utilise une liste de titres fixée a posteriori. [L’essai avec univers reconstruit](projects/TrendWeatherPointInTime/README.md) ne franchit pas le seuil préinscrit contre SPY et le portefeuille 60/40. Le [catalogue](projects/README.md) conserve les réserves avec les résultats.

### L'échelle de complexité des modèles

La sous-série [`ML-Training-Pipeline/`](ML-Training-Pipeline/README.md) applique la même rigueur (walk-forward, multi-seed, Diebold-Mariano) à une question systématique : **quelle complexité de modèle apporte réellement un edge en trading ?**

- **L’échelle de complexité** va des références linéaires au **Decision Transformer**. Son avantage initial provenait d’une information future dans le rendement restant à atteindre (*return-to-go*). Après correction, le registre du protocole causal indique `NO BEATS` pour les échelons L1 à L5, y compris le modèle qui choisit directement une action et celui qui prévoit un rendement (PatchTST). Ce résultat est borné aux stratégies, aux panels et aux critères étudiés.
- **Le curriculum** balaye des familles de modèles sur des tâches de volatilité et de régime : seules quelques familles survivent aux coûts une fois la validation appliquée, le reste — y compris des architectures réputées — ne bat pas les baselines.

Le détail (registre des runs, checkpoints, carnets de recherche, curriculum) vit dans [`ML-Training-Pipeline/README.md`](ML-Training-Pipeline/README.md), [`CURRICULUM.md`](ML-Training-Pipeline/CURRICULUM.md) et [`REGISTRY.md`](ML-Training-Pipeline/REGISTRY.md).

Le [carnet du Decision Transformer](ML-Training-Pipeline/QCPipeline-07-L4-Decision-Transformer-Python.ipynb) permet de situer l’erreur. En entraînement, on connaît le rendement qui a suivi chaque décision. En exploitation, l’agent peut se fixer un objectif, mais il ignore encore le rendement qu’il va réaliser. Remplacer le second par le premier au moment du test change l’information dont dispose le modèle. Le carnet donne zéro réussite sur son panel de 25 selon sa règle sigma, avec 24 symboles statistiquement testables. Le registre causal travaille sur 26 symboles. Gardez les dénominateurs et leurs règles avec les résultats.

Pour un projet de fin de cours, partez des [modèles de travaux pratiques](partner-course-quant-trading/README.md) et choisissez dans le [catalogue des projets](projects/README.md) un résultat assorti d’une réserve. Reconstituez le calcul publié, puis modifiez l’hypothèse en cause. Présentez les deux versions en soutenance. Les [sujets d’examen](examens/README.md) donnent des objections à préparer sur le risque, l’exécution des ordres et la validité du test.

### Ponts vers les autres séries

| Série | Lien |
|-------|------|
| [ML](../ML/README.md) | Les modèles de prédiction (régression, classification, XGBoost) s'appliquent directement aux stratégies (paliers 19 à 21) |
| [GenAI](../GenAI/README.md) | L'analyse de sentiment (palier 17) et les signaux LLM (palier 26) utilisent les LLMs couverts dans GenAI/Texte |
| [RL](../ML/ApprentissageParRenforcement/README.md) | Les stratégies RL (palier 25, compléments 32 à 35) prolongent les fondamentaux RL de cette série |
| [Probas](../Probas/README.md) | La modélisation bayésienne des rendements et la gestion du risque s'appuient sur les modèles probabilistes |
| [Search](../Search/README.md) | L'optimisation d'hyperparamètres (grid search, bayésienne) rejoint les techniques de recherche |
| [ML.NET](../ML/ML.Net/README.md) | L'analyse technique (palier 11) partage les fondements du forecasting par SSA |

### Guides et documentation du dossier

- **[QUICK_TOUR.md](QUICK_TOUR.md)** : visite rapide de l'ensemble du matériel.
- **[GETTING-STARTED.md](GETTING-STARTED.md)** : guide de démarrage détaillé.
- **[BOOK_MAPPING.md](BOOK_MAPPING.md)** : inventaire des exemples de *Hands-On AI Trading*, rattachés aux notebooks et projets, avec leur statut de couverture.
- **[LEAN_INVENTORY.md](LEAN_INVENTORY.md)** : inventaire du lake Lean de la famille.
- **[docs/](docs/)** : guides spécialisés — [architecture du paper trading](docs/PAPER_TRADING_ARCHITECTURE.md), [transition paper vers live](docs/PAPER_TO_LIVE_TRANSITION.md), [procédure de déploiement](docs/PROCEDURE_DEPLOIEMENT.md), [catalogue des stratégies QC Cloud](docs/qc_strategies_catalog.md), [datasets requis](docs/HANDSON_DATA_REQUIREMENTS.md), protocole de veille et grille de preuves du socle RNCP41881, [rapports d'audit historiques](docs/audits/).

## Ressources

- [Documentation QuantConnect](https://www.quantconnect.com/docs) · [LEAN Engine sur GitHub](https://github.com/QuantConnect/Lean) · [Algorithm Framework](https://www.quantconnect.com/docs/v2/writing-algorithms/algorithm-framework/overview)
- Livre de référence : **"Hands-On AI Trading with Python, QuantConnect, and AWS"** (Janvier 2025, Wiley) — [site officiel](https://www.hands-on-ai-trading.com), [GitHub du livre](https://github.com/QuantConnect/HandsOnAITradingBook), [Amazon](https://www.amazon.com/dp/1394268432)
- [Forum QuantConnect](https://www.quantconnect.com/forum) · [Discussions LEAN](https://github.com/QuantConnect/Lean/discussions)

### Questions fréquentes

**Sharpe ou CAGR ?** Le CAGR mesure le rendement annualisé ; le Sharpe mesure le rendement ajusté au risque : Sharpe = (rendement − taux sans risque) / volatilité. Un CAGR élevé avec un Sharpe faible signale une stratégie volatile. La valeur de 0,5 est un repère de classement historique. Pour juger la robustesse, il faut aussi examiner l’incertitude, les coûts et les périodes hors échantillon.

**Les performances backtestées sont-elles réalistes en live ?** Non, ou avec une décote significative. Les backtests souffrent de biais connus (look-ahead, survivorship, overfitting) et ignorent le slippage et l'impact de marché réels. La série enseigne le walk-forward et les coûts de transaction précisément pour évaluer la robustesse hors échantillon.

**Peut-on tout exécuter localement sans compte QuantConnect ?** Les recherches autonomes fonctionnent en local avec leurs données et dépendances. Les supports de cours fournissent du code à reprendre dans un projet LEAN. Les expériences reposant sur `QuantBook()` dans QC Cloud nécessitent un compte. Consultez la catégorie du carnet avant de configurer l’accès.

**QuantBook ou QCAlgorithm ?** `QuantBook` est l'API interactive de QuantConnect pour les notebooks : charger des données, calculer des indicateurs, analyser. `QCAlgorithm` est la version production : callbacks (`OnData`, `OnEndOfDay`), portefeuille, moteur d'exécution. Le workflow standard explore en notebook, puis implémente en projet.

**Pourquoi LEAN plutôt que Backtrader ou Zipline ?** LEAN gère les données corporate (splits, dividendes, spinoffs), le slippage, les frais réels, la marge et le live trading. Backtrader et Zipline sont d'excellents outils pédagogiques mais ne gèrent pas ces aspects en production ; les compétences LEAN sont directement transférables au trading réel.

**Comment limiter le coût en calcul ?** Limiter la période historique (deux à trois ans suffisent pour un prototype), préférer la fréquence Daily à Minute, utiliser `qb.history()` avec des dates précises plutôt que l'historique complet. Les carnets de deep learning du parcours sont optimisés CPU pour le free tier.

**Peut-on trader avec de l'argent réel ?** Techniquement oui (LEAN supporte les brokers live : IBKR, Binance…), mais pas dans le cadre de cette série : tout y est conçu pour le backtest et le paper trading. Le passage en live exige un compte broker, du capital, et la discipline de validation enseignée tout au long du parcours.
