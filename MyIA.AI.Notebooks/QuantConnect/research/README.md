<!-- CATALOG-STATUS
series: QuantConnect-research
pedagogical_count: 0
breakdown: 
maturity: 
-->

# Notebooks de recherche standalone

Recherche indépendante utilisant des données locales (yfinance, pandas, sklearn). La majorité des notebooks s'exécutent en local sans QuantConnect Cloud ; les notebooks des familles M11/M12 (`QCResearch-19-BTC-ML-Python`, `QCResearch-20-M11ef-Ensemble-Python`, `QCResearch-15-M12-HAR-RV-J-Python`, `QCResearch-16-M12-HAR-RV-J-Minute-Python`) chargent leurs données crypto via `QuantBook` QC Cloud (type (b), signalés dans le tableau ci-dessous).

## Comment lire ce README

- **Vous voulez une carte du dossier** : la colonne « Ce qu'on y apprend » de la table ci-dessous
  dit, pour chaque carnet, la question qu'il tranche et le verdict qu'il publie.
- **Vous débutez** : `QCResearch-01-Intraday-Volume-Periodicity-Python.ipynb` est la seule illustration entièrement
  synthétique — elle ne demande ni compte QuantConnect ni données téléchargées.
- **Vous cherchez un résultat publiable** : commencez par les carnets qui portent un verdict
  explicite (`NO BEATS`, `INCONCLUSIVE`) — la colonne le nomme, et la section [Ce que vous avez
  appris](#ce-que-vous-avez-appris) dit ce que chaque famille en tire.
- **Vous voulez la famille volatilité haute fréquence** : les carnets M12 forment une paire —
  l'estimation, puis le test qui la valide.
- **Vous devez choisir votre environnement** : la colonne « Type » sépare les carnets locaux des
  carnets QuantBook ; la [Conclusion](#conclusion--prochaines-étapes) donne la commande
  d'installation locale.
- Les nombres d'inventaire vivent dans le bloc `CATALOG-STATUS` et le catalogue généré ; ce README
  ne les recopie pas.

## Parcours principal

| Notebook | Ce qu'on y apprend | Type | Source de données |
|----------|-------|------|-------------------|
| `QCResearch-01-Intraday-Volume-Periodicity-Python.ipynb` | Periodicite intraday du volume (illustration pedagogique CPU-only) | (c) Standalone | simulation synthetique (numpy) |
| `QCResearch-19-BTC-ML-Python.ipynb` | Caractéristiques de prédiction ML BTC | (b) QuantBook QC Cloud | QC Cloud crypto (BTCUSDT Binance) |
| `QCResearch-09-Composite-FF-AW-Python.ipynb` | Composite FamaFrench + AllWeather | (c) Standalone | yfinance |
| `QCResearch-10-Composite-Mom-Regime-Python.ipynb` | Composite Momentum + Régime | (c) Standalone | yfinance |
| `QCResearch-02-Day-Of-Week-Python.ipynb` | Effet jour de la semaine (DOW, calendrier) — verdict NO BEATS net de coûts | (c) Standalone | yfinance (SPY/QQQ/EFA) |
| `QCResearch-05-Fifty-Two-Week-High-Python.ipynb` | Effet plus-haut 52 sem (George–Hwang 2004) : cross-section 20 grandes caps, verdict NO BEATS net de coûts | (c) Standalone | yfinance |
| `QCResearch-06-Idio-Vol-Anomaly-Python.ipynb` | Anomalie de volatilité idiosyncratique (IVOL) : backtest long-short, verdict INCONCLUSIVE | (c) Standalone | panier local CSV (SPY + 14 ETF) |
| `QCResearch-13-IV-Rank-Strike-Clusters-Python.ipynb` | Facteurs IV-Rank et strike-availability (article QC #18766, verdicts NO-BEATS) | (c) Standalone | yfinance (VIX/SPY) + resultats QC Cloud mesures |
| `QCResearch-20-M11ef-Ensemble-Python.ipynb` | Méthodes d'ensemble | (b) QuantBook QC Cloud | QC Cloud crypto (Bitstamp/Coinbase) |
| `QCResearch-15-M12-HAR-RV-J-Python.ipynb` | Modèle de volatilité HAR-RV-J (horaire) | (b) QuantBook QC Cloud | QC Cloud crypto (Hour) |
| `QCResearch-16-M12-HAR-RV-J-Minute-Python.ipynb` | M12-HF : variante minute (QuantBook QC Cloud) | (b) QuantBook QC Cloud | QC Cloud crypto (Minute, non exécuté) |
| `QCResearch-17-M12-HF-BTC-Local-Python.ipynb` | M12-HF : verdict BTC minute vs hourly (local) | (c) Standalone | BTC tick Bitstamp |
| `QCResearch-18-M12-HF-DM-Test-Python.ipynb` | M12-HF : test de significativité Diebold-Mariano | (c) Standalone | BTC tick Bitstamp |
| `QCResearch-03-Month-Of-Year-Python.ipynb` | Saisonnalité mensuelle (effet de mois / « January effect », calendrier) — verdict NO BEATS net de coûts | (c) Standalone | yfinance (SPY/QQQ/EFA) |
| `QCResearch-07-Quality-Lowvol-Python.ipynb` | Facteur Quality + Low Vol | (c) Standalone | yfinance |
| `QCResearch-11-Regime-Pairs-Python.ipynb` | Pairs trading a changement de regime (Vasicek 2-regime + filtre de Hamilton, article QC #21678) : confrontation OOS au z-score classique, verdict INCONCLUSIVE net de 10 bps | (c) Standalone | yfinance (49 grandes caps S&P 500) |
| `QCResearch-08-Risk-Parity-Python.ipynb` | Allocation risk parity | (c) Standalone | yfinance |
| `QCResearch-27-Correlation-States-Python.ipynb` | Etats de structure de correlation (Munnik et al. 2012) : k-means sur la distance de similarite, temoin HMM, usage covariance conditionnee pour HRP — verdict NO BEATS net de couts | (c) Standalone | yfinance (SPY + 10 ETF sectoriels) |
| `QCResearch-04-Turn-Of-Month-Python.ipynb` | Effet de calendrier turn of the month (brut, net de coûts, walk-forward + DM, verdict NO BEATS) | (c) Standalone | yfinance (SPY/QQQ/EFA) |
| `QCResearch-26-RL-GRPO-Python.ipynb` | Agent de trading RL GRPO | (c) Standalone | yfinance |
| `QCResearch-21-RL-Intro-Python.ipynb` | Introduction au RL | (c) Standalone | yfinance |
| `QCResearch-24-RL-Multi-Asset-Python.ipynb` | Allocation multi-actifs RL | (c) Standalone | yfinance |
| `QCResearch-22-RL-PPO-Python.ipynb` | Agent de trading PPO | (c) Standalone | yfinance |
| `QCResearch-23-RL-Reward-Shaping-Python.ipynb` | Reward shaping RL | (c) Standalone | yfinance |
| `QCResearch-25-RL-Tactical-Overlay-Python.ipynb` | Overlay tactique RL | (c) Standalone | yfinance |
| `QCResearch-12-VRP-Putwrite-Python.ipynb` | Stratégie VRP put-write | (c) Standalone | yfinance |

Sur l'ensemble de la série, la **majorité est de type (c) standalone research** (exécution locale avec `pip install yfinance pandas matplotlib scikit-learn` ; la famille M12-HF utilise des données tick BTC Bitstamp possédées agrégées en minute localement) ; le reste est de type (b), research lié au quantbook QC Cloud (`QCResearch-19-BTC-ML-Python`, `QCResearch-20-M11ef-Ensemble-Python`, `QCResearch-15-M12-HAR-RV-J-Python` exécutés, et la variante `_minute` qui instancie `QuantBook` sans outputs committés — à exécuter sur QC Cloud). Le décompte par type se lit dans le tableau ci-dessus ; les totaux relèvent de la régénération du catalogue.

## Approfondissements

| Fil | Carnets | Ce qu'on y apprend |
|---|---|---|
| Effets de calendrier | `QCResearch-02-Day-Of-Week-Python`, `QCResearch-03-Month-Of-Year-Python`, `QCResearch-04-Turn-Of-Month-Python` | trois anomalies calendaires testées de la même façon — brut, net de coûts, walk-forward et test de significativité — et trois verdicts négatifs, ce qui est le résultat |
| Facteurs et allocation | `QCResearch-05-Fifty-Two-Week-High-Python`, `QCResearch-06-Idio-Vol-Anomaly-Python`, `QCResearch-07-Quality-Lowvol-Python`, `QCResearch-08-Risk-Parity-Python`, `QCResearch-09-Composite-FF-AW-Python`, `QCResearch-10-Composite-Mom-Regime-Python`, `QCResearch-11-Regime-Pairs-Python`, `QCResearch-12-VRP-Putwrite-Python` | un facteur se teste en cross-section et net de frais ; un composite assemble des briques mesurées séparément au lieu d'empiler des signaux non validés |
| Volatilité et haute fréquence | `QCResearch-15-M12-HAR-RV-J-Python`, `QCResearch-16-M12-HAR-RV-J-Minute-Python`, `QCResearch-17-M12-HF-BTC-Local-Python`, `QCResearch-18-M12-HF-DM-Test-Python` | la chaîne complète : estimer la variance réalisée, la décomposer, puis établir par un test de significativité que le gain vient de l'estimation et non du décor |
| Structure de correlation et regimes | `QCResearch-27-Correlation-States-Python` | la structure de correlation porte une information **distincte** de celle des rendements (accord ajusté proche de zero) et localise les crises, mais conditionner l'allocation à l'état ne prédit pas mieux (Diebold-Mariano non significatif) et ne bat pas les références naïves — identification qui marche, usage qui ne paie pas |
| Reinforcement learning | `QCResearch-21-RL-Intro-Python`, `QCResearch-22-RL-PPO-Python`, `QCResearch-26-RL-GRPO-Python`, `QCResearch-23-RL-Reward-Shaping-Python`, `QCResearch-24-RL-Multi-Asset-Python`, `QCResearch-25-RL-Tactical-Overlay-Python` | le RL se prototype localement ; la spécification de la récompense décide de la politique convergée, et un verdict négatif se publie comme un autre |
| Lecture méthodologique | section [Ce que vous avez appris](#ce-que-vous-avez-appris) | pourquoi un edge mesuré mais non significatif reste `INCONCLUSIVE`, et pourquoi une moyenne d'experts corrélés dilue au lieu de diversifier |

Pour prolonger hors du dossier : le parcours de cours [QC-Py](../Python/README.md), le pipeline
d'entraînement [ML-Training-Pipeline](../ML-Training-Pipeline/README.md), les stratégies portées en
`main.py` dans [`projects/`](../projects/), et les companions pédagogiques de
[`Python/research/`](../Python/research/README.md).

---

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Ces notebooks sont le **laboratoire de recherche** de la série QuantConnect. La **majorité (16/20) sont standalone** et s'exécutent en local avec `yfinance` (données gratuites) + `pandas` / `scikit-learn` (la famille M12-HF utilise des données tick BTC possédées) ; les notebooks des familles M11/M12 (btc_ml, m11ef_ensemble, m12_har_rv_j, m12_har_rv_j_minute) chargent leurs données crypto via `QuantBook` QC Cloud (type (b)). Ils illustrent deux familles de recherche :

- **Recherche factorielle & allocation** (HAR-RV-J vol, FamaFrench + AllWeather composite, Momentum + Regime, Quality/LowVol, Risk Parity, VRP put-write, anomalie de volatilité idiosyncratique (IVOL)) — on apprend que les modèles de volatilité et d'allocation robuste sont reproductibles en local sur données publiques, et que les composites (M12, M11ef) sont les briques des stratégies *Robuste* du catalogue. **Verdict honnête M12-HF** (`QCResearch-17-M12-HF-BTC-Local-Python.ipynb` + `QCResearch-18-M12-HF-DM-Test-Python.ipynb`) : l'estimation de la realized variance en minute **bat** celle en hourly (delta médian +0.548, MSE minute ~moitié hourly), statistiquement validée par un test de Diebold-Mariano (HAC, p≈0.000) et un block-bootstrap dont l'IC95 est entièrement négatif. La cause du gain est cependant la **fréquence d'échantillonnage** (qualité de l'estimateur RV, Andersen-Bollerslev-Diebold 2003), **pas** la composante de jump — HAR-Classic sans jump montre le même gain. Leçon méthodologique : la résolution hourly (24 bars/jour) est trop bruitée pour le vol-targeting Kelly ; la minute (1440 bars/jour) l'est beaucoup moins. Le carnet `QCResearch-06-Idio-Vol-Anomaly-Python.ipynb` montre le cas symétrique d'un edge **mesuré mais non significatif** : Sharpe long-short net +0.18 sur 132 mois, mais t de Newey-West p=0.45 et test de randomisation p=0.16 (100 permutations) — le verdict INCONCLUSIVE est conservé tel quel plutôt que présenté comme un gain.
- **Recherche Reinforcement Learning** (intro, PPO, GRPO, reward shaping, multi-asset, tactical overlay) — on apprend que le RL trading se prototypé localement avant tout déploiement QC Cloud, et que le *reward shaping* est le levier le plus sensible (un reward mal spécifié fige la policy). **Leçon d'intégrité #3360** : diviser la reward portfolio-level par le nombre d'actifs (`reward / N_ASSETS`) détruit le signal du critic per-asset → la policy gèle près de l'uniforme → l'argmax collapse vers Buy (fingerprint buy-and-hold, Sharpe 0.657 identique au collapse PPO). Corrigé : la reward portfolio complète alimente chaque transition per-asset (cohérence #3359/#3360). Verdict ré-évalué honnête après fix : NO BEATS (A2C Sharpe 0.000, SAC −0.063 sur univers non-FAANG) — pour la bonne raison.

Le fil rouge : **l'indépendance de la plateforme**. Ces notebooks prouvent que l'idéation et la validation ML peuvent se faire hors QC Cloud pour la majorité des sujets (16/20 standalone) ; QC Cloud devient nécessaire dès que la recherche porte sur des données crypto natives (les notebooks M11/M12 qui instancient `QuantBook`), et reste la porte d'entrée du backtest haute-fidélité sur données natives.

### Prochaines étapes

1. **Installer l'environnement local** : `pip install yfinance pandas matplotlib scikit-learn` puis ouvrir un notebook dans `jupyter`.
2. **Commencer par l'intro RL** : `QCResearch-21-RL-Intro-Python.ipynb` avant les avancés (PPO, GRPO, reward shaping).
3. **Reproduire un keeper** : `QCResearch-15-M12-HAR-RV-J-Python.ipynb` (modèle de volatilité HAR-RV-J, un des 4 KEEPERS du curriculum ML-V2).
4. **Tester le reward shaping** : `QCResearch-23-RL-Reward-Shaping-Python.ipynb` — modifier la fonction de reward et observer l'impact sur la policy convergée.
5. **Combiner en composite** : `QCResearch-10-Composite-Mom-Regime-Python.ipynb` montre comment assembler Momentum + Regime en une stratégie multi-signal.
6. **Déployer le meilleur sur QC Cloud** : une fois une idée validée en local, la porter en `main.py` dans `../projects/` pour un backtest réaliste avec coûts de transaction.

> **Rappel honnête** : les données `yfinance` (gratuites) ont des limitations (ajustements, splits, profondeur historique) par rapport aux données QC natives. Un edge confirmé en local doit être **re-validé** sur QC Cloud avant toute conclusion de robustesse.
