<!-- CATALOG-STATUS
series: QuantConnect-partner-course-quant-trading
pedagogical_count: 0
breakdown: 
maturity: 
-->

# Trading Quantitatif avec QuantConnect — Template de Cours Partenaire

Espace de travail pour les cours de trading quantitatif des écoles partenaires.
Sponsorisé par Jared Broad (CEO QuantConnect) via le tier « Trading Firm ».

---

## Inscription des Étudiants

### Procédure d'Inscription

Pour participer et bénéficier du sponsoring QuantConnect (tier Trading Firm) :

1. **Créer un compte gratuit** sur [quantconnect.com](https://www.quantconnect.com) avec votre **email d'école**
2. **Envoyer votre nom d'utilisateur** à l'instructeur
3. **Attendre d'être ajouté** à l'organisation Trading Firm
4. **Commencer les exercices** : notebooks QC-Py-01 à QC-Py-04, puis les exercices du cours

### Workflow Cloud-First

Tout le développement se fait sur **QuantConnect Cloud** (QC Lab), pas en local.

- **Avantages** : pas d'installation locale, accès aux données historiques QC, compilation instantanée
- **Projets** : créez vos projets directement dans QuantConnect Lab

### Vérifier le paramétrage avant de lancer

Chaque gabarit a ses propres réglages. Notez-les avant de lancer la simulation : ils font partie du résultat.

- Le gabarit de départ demande BTCUSDT à l'heure, de janvier 2023 à décembre 2024, avec un capital de 10 000.
- Le gabarit intermédiaire utilise la composition historique de SPY et les cours journaliers des actions, de janvier 2021 à décembre 2024, avec 100 000 dollars sur un compte sur marge.
- Le gabarit avancé revient à BTCUSDT au jour, de 2022 à 2024, avec 10 000 USDT et les bibliothèques NumPy et scikit-learn.

Copiez le `main.py` choisi dans un projet Python personnel de QC Lab : l'environnement Cloud fournit le moteur de simulation LEAN, et un carnet de recherche s'ouvre dans QuantBook. Conservez ensuite le rapport, les ordres et le journal avec la version du code et les paramètres : un relevé sans ces informations ne peut pas être reproduit.

Pour le gabarit avancé, réservez une clé `ObjectStore` propre à l'expérience. Le modèle y est enregistré sous `advanced_ml_model.pkl` ; un ancien fichier de cette clé peut donner à une simulation passée un modèle déjà instruit de son avenir.

---

## Templates Étudiants

Les templates dans `templates/` sont des points de départ pour vos projets. Chaque niveau correspond à une difficulté croissante.

### Starter (Débutant)

**Fichier** : `templates/starter/main.py`

**Stratégie** : crossover EMA sur BTCUSDT (Golden Cross / Death Cross)

**Prérequis** :
- Notebooks QC-Py-01 à QC-Py-04 terminés
- Comprendre les bases : `Initialize`, `OnData`, indicateurs

**Concepts couverts** :
- `AddCrypto` : ajouter un actif crypto avec marché et résolution
- `self.EMA(...)` : créer un indicateur Exponential Moving Average
- `SetWarmUp` : préchauffer les indicateurs avant de trader
- `SetHoldings` : allouer un pourcentage du portefeuille
- `Liquidate` : vendre toute la position
- `OnOrderEvent` : recevoir les notifications d'exécution

**Modifications suggérées** :
- Changer les périodes EMA : (5, 20), (20, 50) ou (50, 200)
- Ajouter un filtre RSI : ne pas acheter si RSI > 70
- Implémenter un stop-loss à -5 %
- Tester sur d'autres cryptos : ETHUSDT, SOLUSDT

**Documentation complète** : [templates/starter/README.md](templates/starter/README.md)

---

### Intermediate (Intermédiaire)

**Fichier** : `templates/intermediate/main.py`

**Stratégie** : classement momentum sur actions S&P 500 avec l'Alpha Framework

**Prérequis** :
- QC-Py-13 (Alpha Models) terminé
- Comprendre le QC Algorithm Framework

**Modules de l'Alpha Framework** :

| Module | Rôle | Classe |
|--------|------|--------|
| **AlphaModel** | Générer les signaux (Insights) | `MomentumAlphaModel` |
| **PortfolioConstructionModel** | Convertir les Insights en allocations | `EqualWeightingPortfolioConstructionModel` |
| **RiskManagementModel** | Ajuster pour le risque | `TrailingStopRiskManagementModel(0.05)` |
| **ExecutionModel** | Envoyer les ordres | `ImmediateExecutionModel` |

**Modifications suggérées** :
- Changer le lookback momentum : 60, 120 ou 252 jours
- Ajouter un filtre RSI pour éviter les actions surachetées
- Filtrage sectoriel : se concentrer sur des secteurs spécifiques
- Changer le modèle de construction : InsightWeighting, MeanVariance, RiskParity

**Documentation complète** : [templates/intermediate/README.md](templates/intermediate/README.md)

---

### Advanced (Avancé)

**Fichier** : `templates/advanced/main.py`

**Stratégie** : Machine Learning (RandomForest) sur BTCUSDT

**Prérequis** :
- QC-Py-18 (ML Features Engineering) et QC-Py-19 (ML Classification) terminés
- Familier avec sklearn : `RandomForestClassifier`, feature engineering

**Pipeline ML** :
```
Données (BTCUSDT Daily)
    -> Feature Engineering (SMA, RSI, ratios EMA, rendements)
    -> Entraînement RandomForest (100 arbres, max_depth=5)
    -> Prédiction quotidienne (1 = long, 0 = cash)
    -> Ré-entraînement mensuel automatique
```

**Modifications suggérées** :
- Ajouter des features : ADX, ATR, Bollinger Bands, volume
- Essayer d'autres modèles : XGBoost, SVC
- Ajouter des positions courtes (requiert un compte Margin)
- Walk-forward optimization : entraîner sur N mois, tester sur le mois suivant
- Gestion du risque : stop-loss, take-profit, position sizing

**Documentation complète** : [templates/advanced/README.md](templates/advanced/README.md)

---

## Exemples de l'Instructeur

Le répertoire `examples/` contient des projets validés avec des backtests positifs.

### Python - Crypto

| Projet | Cloud ID | Description |
|---------|----------|-------------|
| **Multi-Layer-EMA** | 20216947 | EMA crossover multi-crypto (BTC/ETH/LTC) + filtre RSI |

### Python - Actions/ETFs

| Projet | Cloud ID | Description |
|---------|----------|-------------|
| **Sector-Momentum** | 20216980 | Dual momentum SPY/TLT/GLD + PCM Risk Parity |
| **Trend-Following** | 20216930 | Multi-oracle (MACD/RSI/Bollinger) + ATR trailing stop |

### Python - Options

| Projet | Cloud ID | Description |
|---------|----------|-------------|
| **Options-VGT** | 21113806 | Vente de PUT OTM sur 5 actions tech (NVDA, ORCL, CSCO, AMD, QCOM) |
| **Option-Wheel-Strategy** | 20216898 | Stratégie Wheel SPY : vente PUT -> assignment -> CALL couvert |

### Python - ML

| Projet | Cloud ID | Description |
|---------|----------|-------------|
| **ML-RandomForest** | 29686996 | RandomForest sur large caps, 6 features, ré-entraînement mensuel |
| **Framework-Composite** | 29687005 | Alpha Framework : alphas EMAMomentum + SectorMomentum, MaxDD 15 % |

### C#

| Projet | Cloud ID | Description |
|---------|----------|-------------|
| **CSharp-BTC-MACD-ADX** | 19898232 | BTC MACD+ADX daily sur Binance Cash |
| **CSharp-BTC-EMA-Cross** | 19050970 | Crossover EMA BTC classique (18/23) |
| **CSharp-CTG-Momentum** | 19225388 | « Stocks on the Move » (Clenow) — Momentum ranking |

Les instructions de backtest des variantes optimisées (URLs des projets Cloud, noms des runs, paramètres et Sharpe attendus — BTC-MACD-ADX, ETF-Pairs-Trading, Sector-Momentum) vivent dans [`BACKTEST_INSTRUCTIONS.md`](BACKTEST_INSTRUCTIONS.md), à la racine du cours partenaire.

---

## Kit de Transition — Stratégies ML & Framework

Le répertoire [`kit-transitoire/`](kit-transitoire/README.md) regroupe **trois stratégies progressives de rotation sectorielle** (univers de 9 ETFs `XLK`..`XLRE`), chacune livrée avec un `main.py` déployable sur QC Cloud et un notebook de recherche QuantBook (`QCPartner-01-Research-*.ipynb`) documentant les itérations et le calibrage. Backtests validés sur 2015-2024.

| # | Stratégie | Type | Sharpe | CAGR | Max DD |
|---|-----------|------|--------|------|--------|
| 01 | **ML RandomForest** | Classification (14 features, ré-entraînement mensuel) | 0.556 | 11.43 % | 17.2 % |
| 02 | **ML XGBoost** | Régression (20 features, ré-entraînement bi-hebdomadaire) | 0.521 | 12.81 % | 39.1 % |
| 03 | **Framework Composite** | Alpha Models (`SectorMomentum` + `Defensive`, `MultiStrategyPCM` 70/30, `MaxDrawdownCircuitBreaker` 15 %) | 0.376 | 7.60 % | 20.6 % |

Les trois stratégies partagent un filtre baissier (`SPY < SMA200` -> max 2 positions) et illustrent la progression pédagogique : ML supervisé -> ML avancé avec features riches -> architecture QC Framework propre (alpha models + PCM + risk). Documentation détaillée et comparaison complète : [`kit-transitoire/README.md`](kit-transitoire/README.md).

---

## Notebooks de Recherche (QuantBook)

Cinq projets Researcher avec des notebooks QuantBook opérationnels pour explorer les données QC Cloud :

| Projet | Cloud ID | QuantBook | Contenu de recherche |
|---------|----------|-----------|----------------------|
| **Multi-Layer-EMA-Researcher** | 28433748 | research.ipynb | Grid search EMA/RSI/stop-loss sur BTC/ETH/LTC |
| **BTC-ML-Researcher** | 28433750 | research.ipynb | Feature importance, walk-forward, confidence grid |
| **MomentumStrategy-Researcher** | 28657837 | quantbook.ipynb | H1-H4 : top-N, lookback, fenêtre de vol, filtre de régime |
| **AllWeather-Researcher** | 28657833 | quantbook.ipynb | Grid search allocations All-Weather (SPY/IEF/GLD/XLP) |
| **Sector-Momentum-Researcher** | 28433643 | quantbook.ipynb + research.ipynb | Dual Momentum SPY/TLT/GLD, refonte complète |

Ces notebooks illustrent le workflow QuantBook -> QCAlgorithm : idée -> recherche -> backtest.

---

## Recherche ML 2026 — Modèles du pipeline V2 et leur revalidation

Le pipeline de recherche ML (`ML-Training-Pipeline/`) suit un curriculum en 7 étapes
basé sur *Hands-On AI Trading* (Broad/QuantConnect, 2025). Les modèles ci-dessous avaient passé
la gate du 2026-05-16 (walk-forward 5-fold, 4 seeds). Aucun n'a tenu sa revalidation : les
p-values de la gate venaient d'un sign-test sur 84 combinaisons, pas du test de Diebold-Mariano
qu'annonçait cette section, et
l'étiquette « OOS strict 2027 » ne correspondait à aucune mesure (#21055). Le détail et les
dates de retrait sont dans le [README du pipeline](../ML-Training-Pipeline/README.md).

### S1 — Prévision de volatilité multi-coin (keepers retirés)

| Modèle | Tâche | Verdict | p de la gate (sign-test) | Architecture |
|-------|------|---------|-----------|--------------|
| **M12 HAR-RV-J** | Prévision de vol à 5 jours | Gate : BEATS RW + GARCH. Revalidation : **NO BEATS** (0/7, #16004) | 0,0015 | Heterogeneous Autoregressive + composante de Jump (Corsi 2009) |
| **M15 LSTM h=32** | Prévision de vol court-terme | Gate : BEATS RW. Re-run §C : **NO BEATS** (44/84, p=0,372, #11395) | 0,0107 | LSTM hidden=32, 53/84 combos BEAT cross-coin (BTC/XRP/DOT/ADA) |

La complémentarité annoncée à la gate (M12 sur ETH/SOL, M15 sur DOT) reposait sur ces mesures
retirées.

### S3 — HMM Regime daily (retiré le 2026-10-20)

Hidden Markov Model 2-régimes (calme vs stress) sur les rendements daily SPY+VIX+BTC.
La sortie discrète est utilisée comme switch dans les stratégies vol-target (réduction de l'exposition en régime stress).
Re-mesuré en causal (fit sur le passé strict, décalage d'un jour), S3 est **NO BEATS** (#21633) :
son avantage venait d'un HMM lissé qui lisait le futur de son propre bloc.

### S4 v2 — Inverse-Vol Ridge + HMM Regime (retiré le 2026-10-20)

Allocation pondérée inverse-vol avec régression Ridge sur les features
(momentum + prévision de vol M12) et switch HMM. Le Delta Sharpe **+0,325 vs EqW**
(baseline Equal Weight) était une mesure intra-échantillon du script `s4_inverse_vol_ridge_v2.py`
(HMM ajusté sur le bloc qu'il étiquette), pas un backtest QC Cloud ; re-mesuré en causal, il
devient **INCONCLUSIVE** (Δ+0,24, Holm p=0,38, #21633).

### L4 Decision Transformer — Trading basé actions (NO BEATS)

Le Decision Transformer classe chaque jour une action (buy/hold/sell) au lieu de prévoir un rendement. Son ancien
BEATS (24/26 symboles, AUC médian 0,5582) venait d'un return-to-go de test tiré des rendements futurs réalisés (#21187).
Re-mesuré sous protocole causal, il ne bat le buy-and-hold sur aucun symbole : 0/26 avec signal,
AUC médian 0,4962, 104 combinaisons (`../ML-Training-Pipeline/scripts/results/l4_decision_transformer/results.json`).
Il imite son teacher momentum sans le dépasser : l'approche par actions ne bat pas mieux le marché que la prévision
(PatchTST). Détail : [carnet L4](../ML-Training-Pipeline/QCPipeline-07-L4-Decision-Transformer-Python.ipynb).

### Stratégies QC Cloud alimentées par ces modèles

| Projet QC Cloud | Cloud ID | Modèle source | Description |
|-----------------|----------|-------------|-------------|
| **HAR-RV-Kelly** | 31456164 | M12 HAR-RV-J | Prévision de vol -> sizing Kelly 1/4 sur SPY/EFA/EEM/TLT/GLD/DBC |
| **Vol-GARCH-Target** | 31456084 | GARCH(1,1) baseline | Vol-targeting 10 % annualisé (référence pour M12) |
| **Vol-Ensemble-Conservative** | 31456204 | Ensemble M12+M15 | Pondération inverse-vol + cap de levier |

Ces projets sont disponibles dans `../projects/`. Ils reprennent des modèles retirés depuis
(M12, M15) : ce sont des exemples de branchement d'une prévision de volatilité dans un
`QCAlgorithm`, pas des stratégies validées.

---

## Concepts Pédagogiques Couverts

Les exemples et templates couvrent **4 classes d'actifs** et **8+ concepts de trading** :

| Niveau | Concepts | Stratégies |
|-------|----------|------------|
| **1 - Fondations** | EMA Crossover, MACD+ADX, Options de base | Multi-Layer-EMA, CSharp-BTC-EMA-Cross, Options-VGT |
| **2 - Intermédiaire** | Alpha Framework, Multi-indicateurs, Wheel Strategy | Sector-Momentum, Option-Wheel-Strategy, Trend-Following |
| **3 - Avancé** | Momentum ranking, Risk Parity, ML | CSharp-CTG-Momentum, Sector-Momentum, ML-RandomForest |

---

## Résultats de Backtest

### Exemples de l'instructeur — 8 projets validés

| # | Projet | Sharpe | CAGR | Max DD |
|---|---------|--------|------|--------|
| 1 | **Sector-Momentum** | 2.530 | 66.1 % | 5.6 % |
| 2 | **Trend-Following** | 2.157 | 136.0 % | 20.5 % |
| 3 | **Multi-Layer-EMA** | 1.891 | 120.9 % | 54.4 % |
| 4 | **CSharp-BTC-MACD-ADX** | 1.224 | 38.1 % | 48.8 % |
| 5 | **CSharp-BTC-EMA-Cross** | 1.094 | 36.2 % | 40.7 % |
| 6 | **Options-VGT** | 0.892 | 25.3 % | 15.6 % |
| 7 | **Option-Wheel-Strategy** | 0.524 | 12.7 % | 26.4 % |
| 8 | **CSharp-CTG-Momentum** | 0.507 | 17.7 % | 36.1 % |

### Retrouver une expérience du cours

Les noms du cours ont parfois survécu à plusieurs versions du code. Pour retrouver un essai, demandez son identifiant de simulation, sa période et sa révision : l'identifiant du projet Cloud seul peut conduire à un programme plus récent, et l'accès aux données dépend de l'espace QuantConnect du cours.

Le tableau ci-dessus conserve les **relevés historiques de l'enseignant**. Les fenêtres, l'exposition et les frais ne sont pas harmonisés : la croissance annuelle composée et la baisse maximale depuis un sommet sont exprimées en pourcentage.

Pourquoi la première ligne donne-t-elle 2,530 quand le carnet de robustesse donne 0,697 ? Le relevé historique porte sur moins de sept mois de hausse, du 1er janvier au 20 juillet 2024 ; l'étude de robustesse du même dossier mesure 410 semaines et aboutit à un ratio de Sharpe de 0,697 avec une baisse maximale de 45,8 %. Commencez par retrouver la courte fenêtre de 2024, puis vérifiez l'univers, les règles de sélection et le levier avant d'attribuer l'écart à la durée. Pour Trend-Following, il faudrait également retrouver la version exacte du programme qui a produit le relevé.

Les [instructions de relance](BACKTEST_INSTRUCTIONS.md) proposent d'autres variantes, dont les valeurs visées :

| Variante | Identifiant Cloud | Réglage proposé | Sharpe visé |
|---|---:|---|---:|
| BTC-MACD-ADX | 19898232 | fenêtre 140 -> 80, percentiles 6/86 -> 5/85 | +0,35 |
| ETF-Pairs-Trading | 19865767 | filtre de demi-vie sous 30 jours | 0,3 à 0,7 |
| Sector-Momentum | 20216980 | filtre VIX au-dessus de 25, levier 1,5 | 0,8 à 1,0 |

Ces valeurs sont des objectifs, pas des mesures. Fixez votre propre critère avant de lancer un essai dans une copie personnelle.

---

## Parcours d'Apprentissage Recommandé

### Pour les débutants

1. **Notebooks de fondation** : QC-Py-01 à QC-Py-04 (~4,5h)
2. **Template Starter** : comprendre et modifier `templates/starter/main.py`
3. **Premier projet personnel** : adapter le template avec vos idées
4. **Itération** : backtester, analyser les résultats, améliorer

### Pour les intermédiaires

1. **Notebooks Alpha Framework** : QC-Py-13 à QC-Py-15 (~4h)
2. **Template Intermediate** : étudier `templates/intermediate/main.py`
3. **Projets exemples** : analyser `Sector-Momentum`, `Trend-Following`
4. **Projet personnel** : créer votre propre stratégie avec l'Alpha Framework

### Pour les avancés

1. **Notebooks ML** : QC-Py-18 à QC-Py-21 (~4h)
2. **Template Advanced** : étudier `templates/advanced/main.py`
3. **Projets ML** : analyser `BTC-MachineLearning`, `Sector-ML-Classification`
4. **Recherche avancée** : features engineering, hyperparameter tuning, walk-forward

---

## Du premier ordre à la soutenance

Votre algorithme vient d'écrire `ACHAT` dans le journal. Vous ouvrez la liste des ordres et le prix que vous y trouvez diffère de celui du message. Lequel des deux allez-vous montrer à la soutenance ?

Gardez les deux. L'un vous aide à expliquer pourquoi le programme a voulu acheter du bitcoin à cette heure précise. L'autre vous dit à quel prix le simulateur lui a permis de le faire. Entre ces deux instants se joue une bonne partie du cours.

Le parcours ci-dessous suit l'ordre des questions qu'un lecteur attentif se pose : une première décision, une opinion qui doit survivre au temps, une prévision datée, une mise à l'épreuve, puis la soutenance. Chaque étape renvoie au fichier où vérifier l'affirmation.

### La première heure — le gabarit de départ

Le [gabarit de départ](templates/starter/main.py) suit la paire BTCUSDT heure par heure, avec une moyenne mobile exponentielle rapide (12 périodes) qui donne plus de poids aux cours récents qu'une moyenne lente (26 périodes). Une fois les indicateurs prêts, la rapide vaut 101 et la lente 100. Le compte ne détient encore aucun bitcoin. Avez-vous vu les deux courbes se croiser ?

Il manque l'heure précédente. Pourtant `OnData` demande déjà d'investir tout le portefeuille. Le test `fast > slow` décrit la situation présente. Pour repérer un passage au-dessus, il faudrait aussi avoir observé `fast <= slow` à l'heure précédente.

Supposez que la première demande soit entièrement exécutée avant la deuxième observation. Voici ce que vous devriez retrouver dans le journal de décision pour ces valeurs fictives.

| Heure | EMA 12 périodes | EMA 26 périodes | Position à l'arrivée du cours | Demande du programme |
|---|---:|---:|---|---|
| 10 h | 101 | 100 | Aucune | Viser 100 % en BTC |
| 11 h | 100 | 100 | BTC | Aucune |
| 12 h | 99 | 100 | BTC | Liquider la position |

Le prix affiché à côté de `ACHAT` est la clôture de la bougie qui a déclenché la décision. Le programme écrit aussi un message dans `OnOrderEvent` lorsque l'état vaut `Filled`. C'est là que vous trouverez le prix et la quantité de l'exécution qui termine l'ordre. En cas d'exécutions partielles, reprenez le détail des événements pour reconstituer le prix moyen.

**Première variante.** Exigez un croisement observé et conservez les périodes 12 et 26. Comment traitez-vous la toute première observation ? Écrivez votre convention, comparez le premier achat des deux versions, puis mesurez le temps passé en bitcoin. Gardez pour un autre essai le changement des périodes ou l'ajout d'un filtre RSI. Vous pourrez alors attribuer la différence à une règle précise.

### Une opinion peut survivre au signal — le gabarit intermédiaire

Le [gabarit intermédiaire](templates/intermediate/main.py) part des composants du fonds SPY, qui suit le S&P 500. Lisez `filter_universe`. Malgré le commentaire sur le volume échangé, le tri porte sur le **poids dans le fonds** et retient jusqu'à cent constituants. À quelle date cette composition était-elle connue ?

Prenez un titre retenu dont l'indicateur de variation sur 90 séances est prêt. Les 15 et 16 du mois, les variations sont de +3 % puis +2,5 %. Le 17, elles retombent à zéro. Le modèle émet une opinion haussière, appelée `Insight`, à chacun des deux premiers appels, avec une échéance de fin de mois. Le troisième appel n'en produit aucune. Ce silence suffit-il à demander la vente du titre ?

Suivez les décisions dans l'ordre où elles sont prises.

1. Relevez les opinions encore valides. Une période de préparation de cent jours calendaires peut laisser certains titres sans les 90 séances nécessaires.
2. Cherchez quelle cible l'équipondération attribue au titre. Le constructeur reçoit un calendrier de début de mois. Le drapeau levé trente minutes après l'ouverture sert au message de suivi. Il ne commande pas l'émission des opinions.
3. Vérifiez si le stop suiveur de 5 % modifie la cible avant l'exécution immédiate. Même une opinion haussière valide peut coïncider avec une demande de liquidation.

Pour votre variante, faites passer la fenêtre de 90 à 60 séances. Si le premier ordre arrive plus tôt, vérifiez d'abord quand l'indicateur est devenu disponible. Vous éviterez de prêter au nouveau signal le simple effet d'une préparation plus courte.

### Prédire le mercredi avec les cours du mardi — le gabarit avancé

Le [gabarit avancé](templates/advanced/main.py) revient au bitcoin, cette fois à la journée. Imaginez trois clôtures successives de 100, 102 et 99. Mardi soir, `BuildFeatures` ajoute le rendement de +2 % aux variables de la forêt aléatoire. Le programme prend le signe de cette même variable pour construire la classe à apprendre. Un test sur la dernière colonne suffirait pour répondre juste.

| Question posée avec les variables du mardi | Quand connaît-on la réponse ? | Classe |
|---|---|---:|
| Le cours a-t-il monté depuis lundi ? | Mardi, à 102 | 1 |
| Le cours montera-t-il d'ici mercredi ? | Mercredi, à 99 | 0 |

Pour étudier la seconde question, gardez le vecteur du mardi en attente. Mercredi, associez-lui la classe 0, puis mettez de côté le vecteur du mercredi. La toute dernière ligne n'aura pas de réponse avant la prochaine clôture. C'est précisément celle pour laquelle vous aimeriez obtenir une prévision.

Le score `model.score(X, y)` du journal porte sur les exemples qui viennent de servir à l'ajustement. Conservez les prévisions émises avant chaque nouvelle clôture et notez leur réussite à mesure que les réponses arrivent. Comparez-les à une règle qui prévoit toujours la classe majoritaire de l'échantillon d'apprentissage.

### Trois façons de mettre une idée à l'épreuve

**Peut-on tracer la figure le jour où l'on veut s'en servir ?** Dans [Crypto-MultiCanal](examples/Crypto-MultiCanal/README.md), trois sommets régulièrement espacés valent 100, 105 et 102. La droite qui relie le premier au dernier passe à 101 au milieu. Le prix l'a déjà dépassée. Même une droite acceptable à la fin de la période peut avoir été impossible à tracer au moment de l'achat, car il faut attendre un retournement pour confirmer le dernier sommet. Datez la confirmation sur le graphique. Faites ensuite démarrer la stratégie et l'achat conservé à la même date. Le carnet de recherche du dossier compare la stratégie à un simple achat conservé de 10 000 USDT, qui se termine à 18 478,67 USDT ; ce montant dépend de la fenêtre et du point d'entrée, il ne se compare à rien sans les règles qui l'ont produit.

**La règle peut-elle se déclencher ?** Dans [Trend-Following](examples/Trend-Following/README.md), suivez le vote des indicateurs de Bollinger et MACD quand `trend` reste fixé à 1. Chacune de ces fonctions renvoie au plus 1 alors que le test de vente attend 2. Une vente observée malgré tout peut venir du stop fondé sur l'amplitude des mouvements du marché, mesurée par l'ATR. Inscrivez la cause de chaque sortie dans le journal. Le dossier permet de vérifier les conditions dans le code, mais ne livre aucun relevé qui établirait la performance de cette version.

**Le solde annoncé peut-il être juste ?** Dans [Sector-Momentum](examples/Sector-Momentum/README.md), partez de 100 et appliquez successivement +10 % puis −10 %. Il reste 99. Une addition des rendements ferait disparaître la perte. La [grille de recherche](examples/Sector-Momentum/QCPartner-01-Deep-Research-Optimization-Python.ipynb) balaie 320 combinaisons de fenêtre, de seuil VIX, de levier et de nombre de titres ; le relevé de départ, à levier 1,5, affiche un ratio de Sharpe de 1,653 et une baisse maximale de 120,7 %, soit plus que tout le capital de départ. Avant de retenir le meilleur réglage, reprenez le calcul de la richesse et l'exposition des positions simultanées. Sur 410 semaines, [l'étude de robustesse](examples/Sector-Momentum/QCPartner-02-Research-Robustness-Python.ipynb) des fonds sectoriels à exposition double donne un ratio de Sharpe de 0,697 et une baisse maximale de 45,8 %. Le programme de simulation peut, lui, acheter des actions au sein des secteurs. Que faudrait-il maintenir identique pour mesurer l'effet du choix des titres ?

### Un bon pronostic peut rester sans ordre

Dans le [kit de rotation sectorielle](kit-transitoire/README.md), la forêt aléatoire essaie de dire si un fonds montera sur vingt séances. Elle atteint 59,86 % de bonnes réponses en validation croisée sur les données d'apprentissage. Le découpage en plis laisse des séances futures dans l'apprentissage de certaines prévisions : ce score risque donc de surestimer la justesse des prévisions à venir. En répondant toujours « hausse » sur l'échantillon du carnet, on obtient déjà 58,88 %, soit un écart de 0,98 point. Avant de chercher un arbre de plus, demandez ce que rapportent les bonnes réponses et ce que coûtent les erreurs.

Pour que la mesure soit honnête, reculez la fin de l'apprentissage jusqu'à ce que chaque réponse soit connue avant le premier test. Gardez tous les fonds d'une même séance du même côté de la frontière et ajustez la normalisation et la sélection des variables sur le passé seul.

La régression estime directement l'amplitude du mouvement. Le 31 décembre 2024, le [carnet de régression](kit-transitoire/02-ML-XGBoost/QCPartner-01-Research-ML-XGBoost-Python.ipynb) affiche `BUY` pour XLI, le fonds industriel : +0,39 % de rendement prévu sur vingt séances, contre six fonds en `HOLD`. Présentée telle quelle au [programme](kit-transitoire/02-ML-XGBoost/main.py), elle échouerait au seuil de 1 %. Pour reproduire cet exemple, cherchez `GradientBoostingRegressor` de scikit-learn derrière le nom historique `XGBoost` du dossier. L'erreur de régression y vaut 0,0553 contre un écart-type de cible de 0,0564 : le modèle ne réduit presque pas l'erreur par rapport au simple fait de prédire la moyenne.

Il reste à partager le capital. Dans le [programme composite](kit-transitoire/03-Framework-Composite/main.py), XLU peut servir à la fois de pari sur le secteur des services aux collectivités et de protection contre une baisse du marché. Les deux enveloppes sont de 70 % pour le momentum sectoriel et 30 % pour la défense. Si deux fonds se partagent les 70 % de l'enveloppe sectorielle et trois les 30 % de la défense, XLU peut prétendre à 35 % + 10 %. Que devient la première part si le constructeur ne reçoit que la consigne défensive ? Les modes `base` et `intent` permettent de suivre cette différence jusqu'aux ordres et aux frais.

### Défendre un résultat

Préparez votre [présentation](templates/student-presentation/README.md) autour d'une décision que vos camarades pourront reconstruire. Montrez le cours disponible, l'indicateur, le poids demandé et l'exécution. Revenez ensuite à l'ensemble de la période. Placez la valeur du compte et celle du témoin sur une même échelle, puis montrez la baisse depuis le dernier sommet. À quel moment auriez-vous eu le plus de mal à tenir la règle ?

Le ratio de Sharpe rapporte le rendement excédentaire moyen à sa dispersion. Indiquez la fréquence des observations, le taux sans risque et l'annualisation employés. Accompagnez-le du rendement annuel composé et de la baisse maximale. Terminez par une expérience où votre explication risquait d'échouer. Si elle a échoué, montrez exactement ce que vous avez appris sur la règle.

---

## Notebooks Compagnons

La série Python progressive dans [`../Python/`](../Python/README.md) (notebooks `QC-Py-*`) accompagne ce cours partenaire. Elle couvre l'écosystème QC de bout en bout, du premier algorithme au déploiement live :

1. **Setup** : compte, IDE, premier algorithme
2. **Fondations** : API, Resolution, Consolidators, QuantBook
3. **Indicateurs** : MACD, RSI, Bollinger, EMA
4. **Stratégies** : Mean Reversion, Momentum, Pairs Trading, Options
5. **Framework** : Alpha, Portfolio Construction, Risk, Execution
6. **ML/AI** : Features, modèles, ObjectStore, RL, NLP
7. **Production** : paper trading, live, monitoring

Le catalogue détaillé et les comptes à jour (les notebooks `QC-Py-*` continuent de croître) se trouvent dans le README canonique [`../Python/README.md`](../Python/README.md).

---

## Documentation

- **[GETTING-STARTED.md](../GETTING-STARTED.md)** : guide de démarrage détaillé
- **[projects/README.md](../projects/README.md)** : catalogue de stratégies

---

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Ce cours partenaire est une **plateforme de démarrage structurée** vers le trading algorithmique professionnel sur QuantConnect, pensée pour des étudiants partant de zéro jusqu'à un projet personnel ML. Il s'appuie sur deux piliers :

- **Le workflow Cloud-First** : tout le développement se fait sur QuantConnect Cloud (QC Lab), sans installation locale — accès direct aux données historiques QC, compilation instantanée, et sponsoring *Trading Firm* offert par Jared Broad / QuantConnect. On apprend que la plateforme gère l'infrastructure pour que l'étudiant se concentre sur la *stratégie*, pas sur le plumbing.
- **Les templates progressifs** : trois points de départ (`starter` → `intermediate` → `advanced`) calibrés par difficulté croissante. Le `starter` (EMA crossover sur BTCUSDT) enseigne le `QCAlgorithm` lifecycle ; l'`intermediate` introduit l'Algorithm Framework modulaire ; l'`advanced` ajoute le machine learning. On apprend qu'**un bon template est un échafaudage** : il code les bonnes pratiques (Initialize, Risk Management, execution) pour que l'étudiant itère sur l'alpha, pas sur la plomberie.
- **Les exemples de projets** (`Sector-Momentum`, `Trend-Following`, `BTC-MachineLearning`, `Sector-ML-Classification`) montrent des stratégies *achevées* à étudier puis adapter. On apprend que **lire du code qui marche** est aussi formateur que d'en écrire.

Le fil rouge : la **progression pédagogique** — les notebooks compagnons (`../Python/`, QC-Py-01 à 28) fournissent la théorie, et ce cours fournit la *pratique guidée* via templates et exemples. Les deux sont conçus pour avancer ensemble.

### Prochaines étapes

1. **Créer votre compte** sur [quantconnect.com](https://www.quantconnect.com) avec votre email d'école, puis envoyer votre username à l'instructeur pour rejoindre l'organisation *Trading Firm*.
2. **Faire les fondations** : notebooks QC-Py-01 à 04 avant tout (compte, lifecycle, data, QuantBook).
3. **Démarrer avec le template `starter`** : copier `templates/starter/main.py` dans un projet QC Lab, le backtester, puis le modifier (changer la paire, la période EMA).
4. **Monter de niveau** : passer à `intermediate` (Algorithm Framework) puis `advanced` (ML) à mesure que vous maîtrisez le niveau précédent.
5. **Étudier puis adapter un exemple** : analyser `Sector-Momentum` ou `Trend-Following`, comprendre chaque module, puis créer votre propre variante comme projet personnel.
6. **Consulter le catalogue** : `../projects/README.md` recense les 50+ stratégies backtestées de la série complète pour inspiration et comparaison.

> **Rappel honnête** : un template qui backteste bien n'est pas une stratégie déployable. Le sponsoring vous donne l'infrastructure, pas l'edge. La même discipline que dans toute la série QuantConnect s'applique : walk-forward, out-of-sample, et Sharpe *net* après frais avant de croire à un résultat.

---

## Ressources

- [QuantConnect Documentation](https://www.quantconnect.com/docs)
- [Hands-On AI Trading Book](https://www.hands-on-ai-trading.com)
- [Book GitHub](https://github.com/QuantConnect/HandsOnAITradingBook)
- **Version anglaise (snapshot pré-bascule)** : [README.en.md](README.en.md)
