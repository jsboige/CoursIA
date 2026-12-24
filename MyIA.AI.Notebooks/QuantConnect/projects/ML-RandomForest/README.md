# ML-RandomForest — Random Forest sur grandes capitalisations US

Ce projet QuantConnect entraîne chaque mois une forêt aléatoire (scikit-learn `RandomForestClassifier`) qui estime, pour dix grandes capitalisations américaines, la probabilité d'une hausse le lendemain, puis répartit 90 % du capital entre au plus cinq titres au-dessus de 0,54. On y apprend à mesurer une stratégie contre des références détenues — SPY, un portefeuille 60/40 et les dix titres à poids égaux — et à lire un balayage d'hyperparamètres comme un signal de sur-ajustement plutôt que comme une recette. Sur 2015-2024, les dix titres détenus à poids égaux font mieux que la forêt : l'essentiel du rendement vient de l'univers, choisi après coup. Le projet forme un triptyque avec [ML-SVM](../ML-SVM/README.md) et [ML-XGBoost](../ML-XGBoost/README.md).

**Classe d'actifs :** Actions US grandes capitalisations (10 titres)
**Cloud project ID :** 29434751
**Période backtestée :** 2015-01-01 → 2024-12-31

**Version anglaise préservée** : [README.en.md](README.en.md).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Sur la décennie 2015–2024, la forêt aléatoire sélectionne jusqu'à cinq titres et le portefeuille croît de 24,10 % par an dans la simulation de contrôle. En achetant les dix actions et en rétablissant des poids égaux chaque mois, on obtient 32,42 %. Lequel de ces chiffres nous renseigne sur la qualité du modèle ? C'est leur comparaison qui rend l'expérience intéressante : avant que le premier arbre apprenne quoi que ce soit, quelqu'un a déjà choisi les dix entreprises dont les titres pourront entrer dans le portefeuille. Pour étudier ce que la forêt apporte à ce choix, gardons la liste et retirons la sélection.

Pour suivre une décision, partez de [la probabilité de hausse](#de-la-prévision-au-portefeuille). Pour comprendre les résultats, comparez [les quatre portefeuilles](#mesure-contre-des-références-détenues-21804). Pour expérimenter, choisissez entre [les deux carnets](#carnets-de-recherche--deux-carnets-pour-deux-questions) puis retrouvez [les paramètres de simulation](#comment-exécuter). Pour situer la forêt face aux deux autres architectures, allez au [triptyque](#triptyque-ml--trois-architectures-une-même-forme-de-chaîne).

## Description

Stratégie de classification par **Random Forest** (scikit-learn `RandomForestClassifier`) sur 10 grandes capitalisations US. Utilise 12 variables techniques (RSI, bandes de Bollinger, MACD, momentum, volatilité, volume, ratios de prix) pour prédire le signe du rendement du lendemain.

Entraînement mensuel du modèle, rebalancement bimensuel (un lundi sur deux). Seuil de prédiction 0,54, au plus 5 positions, qui se partagent 90 % du portefeuille à parts égales : 18 % chacune quand cinq titres passent le seuil, 90 % sur un seul titre quand il est seul à le passer.

## Configuration déployée (v3, `main.py` Cloud 29434751)

| Composant | Paramètre | Rôle |
|-----------|-----------|------|
| Univers | AAPL, MSFT, GOOGL, AMZN, NVDA, META, TSLA, JPM, V, WMT | 10 large-caps |
| Variables | 12 (RSI, BB, MACD, mom 5/10/20, vol 20, volume, prix/SMA) | Signal technique |
| Cible | signe du rendement du lendemain | Classification binaire (vs régression à 10 séances pour ML-XGBoost) |
| `n_estimators` | 100 | Taille de la forêt |
| `max_depth` | 5 | Profondeur (conservative — *pas* le « 10 optimal » de H2) |
| `min_samples_split` | 10 | Régularisation |
| Lookback | 120 jours | Fenêtre d'entraînement, par titre |
| Seuil | 0,54 | Probabilité minimale, strictement dépassée, pour ouvrir |
| Positions max | 5, à 90 % / n chacune | Concentration |
| Rebalance | Bimensuel | Un lundi sur deux |
| Entraînement | Mensuel | Recalibrage en début de mois |
| Graine | `random_state=42` | **Graine unique** (voir la lecture honnête) |

### De la prévision au portefeuille

Chaque mois, [main.py](main.py) demande les 120 dernières séances de chaque titre. Une observation réunit douze variables techniques et une réponse binaire : le cours a-t-il monté à la clôture suivante ? La forêt apprend sur les observations mises en commun ; ses arbres se répartissent le travail en examinant des échantillons et des sous-ensembles de variables différents.

La probabilité fournie par `predict_proba` concerne le **lendemain**. Le portefeuille, lui, ne change de composition qu'un lundi sur deux. Entre deux décisions, même une prévision exacte sur la première séance laisse ouverts tous les mouvements suivants.

Au rééquilibrage, le programme classe les titres dont la probabilité dépasse strictement 0,54. Il conserve les cinq premiers au maximum et leur partage 90 % du capital. Cinq titres reçoivent chacun 18 %, deux en reçoivent 45 % chacun, un seul peut en recevoir 90 %. Quand des prévisions sont disponibles mais qu'aucune ne passe, le programme liquide les positions. Si toutes les prévisions manquent, il rend la main avant d'envoyer des ordres.

<details>
<summary>Examiner les bords de la fenêtre d'apprentissage</summary>

En début de fenêtre, `calculate_features` remplace par zéro les indicateurs qui manquent encore d'historique. À la fin, `future_return > 0` transforme en faux l'absence de rendement futur. La dernière observation de chaque titre reçoit ainsi la classe zéro et survit à `dropna()`. Comparez les effectifs de classes avant et après retrait explicite de cette date.

La graine est 42. Pour apprécier la sensibilité à l'aléa, il faudrait répéter la mesure sur les mêmes dates avec d'autres graines.

</details>

## Backtest réel (QC Cloud, frais IBKR inclus)

> **Chiffres non reproduits.** Le backtest de contrôle de #21804, même code sur 2015-2024, donne 0,834 / 24,10 % / 49,6 % de drawdown sur 2516 jours tradés. La table ci-dessous correspond à un backtest plus long (2914 jours) et son drawdown ne s'explique pas par la longueur : voir « Écart avec la baseline ci-dessus », dans la section « Mesure contre des références détenues (#21804) ».

| Métrique | Valeur |
|----------|--------|
| Sharpe ratio | **0,819** |
| CAGR | **24,25 %** |
| Drawdown max | **40,50 %** |
| Rendement total net | 1141,6 % (+1 119 957 $ sur 100 k $ — les deux expressions ne coïncident pas) |
| PSR (Probabilistic Sharpe Ratio) | **14,52 %** |
| Ordres exécutés | 1250 |
| Jours tradés | 2914 |

*Relevé via QC Cloud project 29434751 (compile `BuildSuccess`, 2026-08-06). Ces métriques sont celles du relevé ; le contrôle de #21804 ne les reproduit pas.*

### Lecture honnête — beta Mag7 avec vernis ML, pas d'alpha statistique

Le CAGR de 24,25 % semble élevé, mais **trois réserves** l'atténuent sévèrement :

1. **Biais Mag7/FAANG dans l'univers** : 7 des 10 tickers (AAPL, MSFT, GOOGL, AMZN, **NVDA**, META, **TSLA**) sont des Mag7/FAANG. Un univers composé majoritairement de Mag7 choisi après coup gonfle la mesure : une affirmation d'alpha ne doit pas reposer sur un univers choisi après coup. Plusieurs de ces titres ont connu une très forte hausse sur 2015-2024 : l'essentiel du CAGR vient de **l'exposition beta au bull run Mag7**, pas de la capacité prédictive du Random Forest. Les dix titres de l'univers détenus à poids égaux, rééquilibrés chaque mois, font mieux que la stratégie sur la même fenêtre : CAGR QC de 32,42 % contre 24,10 % (mesure ci-dessous, #21804).

2. **Graine unique (`random_state=42`)** : aucune robustesse multi-graine. Une affirmation de supériorité (« BEATS ») demande plusieurs graines (par exemple 0, 1, 7, 42, 99) et un écart ≥ 2σ entre elles. **PSR 14,52 %** (< 50 %) : le Sharpe observé reste sous le Sharpe annuel de 1 pris comme référence par LEAN ; ce chiffre ne renseigne pas sur l'écart à zéro.

3. **Signaux de sur-ajustement dans le balayage de recherche** : les figures H2 et H4 célèbrent « depth=10 S=1.064 BAT TOUTES LES STRATÉGIES » et « Universe=5 S=1.118 OPTIMAL MASSIF » (les sorties actuelles du carnet donnent 1,084 et 1,046, voir [le balayage](#modifier-une-hypothèse-à-la-fois)). Ce sont des **signatures classiques de sur-ajustement in-sample** sur le Mag7 : arbres plus profonds = mémorisation de la tendance haussière ; univers plus petit = concentration sur les titres qui ont le plus monté. Notamment, **la configuration déployée (v3) utilise `max_depth=5` et `universe=10` — le choix CONSERVATEUR, pas les « optimaux » du balayage**. Le choix de production revient implicitement à reconnaître que depth=10 et universe=5 étaient du sur-ajustement : ces « optimaux » se lisent comme des **avertissements**, pas comme des victoires.

**Conclusion honnête** : ne PAS présenter le CAGR 24 % comme de l'alpha ML. C'est du **beta Mag7 filtré par un classifieur entraîné sur la même période** — la valeur pédagogique réside dans le **diagnostic de sur-ajustement** (balayage H1-H5) et la démonstration d'une chaîne ML complète (variables → entraînement → prédiction → rééquilibrage), pas dans la performance. Le drawdown maximal de 40,5 % appartient à l'ancienne baseline non reproduite du tableau initial, publiée sous l'en-tête 2015-2024 avec 2 914 séances ; sa période effective n'est pas établie ici. Cette valeur ne décrit pas le contrôle de la fenêtre codée 2015-2024, dont le drawdown est de 49,6 % sur 2 516 séances. C'est ce dernier chiffre qui illustre le risque de baisse associé à l'exposition concentrée sur les Mag7.

## Mesure contre des références détenues (#21804)

`main.py` est mesuré contre deux références détenues : SPY détenu et le 60/40 (SPY 60 %, BND 40 %). Les paramètres qui le permettent sont décrits plus bas, dans « Paramètres de `main.py` ». Le protocole est écrit dans #21804 avant le premier backtest. Chaque backtest tourne sur les nœuds QC. Les tests viennent de `Paradox46Benchmarks/significance.py`, à taux sans risque nul : écart de Sharpe de Ledoit-Wolf, bootstrap stationnaire et écart de moyennes de Newey-West.

- **Verdict.** Il compare la stratégie à SPY détenu et au 60/40, avec une correction de Holm sur six p-valeurs. `BEATS` exige un écart de Sharpe positif et une p de Holm (Ledoit-Wolf) inférieure à 0,05 contre les deux références. `NO BEATS` signifie un Sharpe inférieur à celui de SPY détenu. Tous les autres cas sont `INCONCLUSIVE`.
- **Diagnostic.** `ew10`, les dix titres de l'univers à 10 % chacun, passe dans une exécution séparée, avec Holm sur trois p-valeurs. Il retire la forêt et garde l'univers : il demande si la sélection fait mieux que les dix titres détenus. Il ne change pas le verdict.

**Contrôle d'innocuité : tenu.** En mode `strategy`, sur la fenêtre codée, le code instrumenté reproduit le backtest du `main.py` d'origine : 1069 ordres sur 1069 identiques (date, symbole, quantité) et 27 statistiques QC sur 27. Tous les ordres sont remplis, aucun n'est refusé. Tous sont créés à 10:00, heure de New York, 30 minutes après l'ouverture.

**Fenêtres.**

- **Fenêtre codée.** Le premier ordre de la stratégie date du 2015-01-12. Ses six premières séances, passées en liquidités, sont comprises dans la mesure.
- **Après la fenêtre codée.** Les backtests partent du 2024-11-01, et le premier ordre de la stratégie tombe le 2024-11-04. Les traces des quatre modes sont coupées à la première séance de 2025, pour une mesure sur des portefeuilles déjà investis. La fenêtre s'arrête au 2026-07-23 : les nœuds QC ont coupé le backtest demandé jusqu'au 2026-10-21, et la fin a été lue sur la trace.

Sharpe annualisé de la trace `shadow`, taux sans risque nul. L'écart est celui de la stratégie moins la référence.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p LW, p Holm) | 60/40 (écart, p LW, p Holm) | Verdict |
|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 2516 | 1,056 | 0,786 (+0,270 ; 0,277 ; 1,0) | 0,802 (+0,255 ; 0,327 ; 1,0) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | 1,256 | 1,047 (+0,210 ; 0,677 ; 1,0) | 1,157 (+0,099 ; 0,852 ; 1,0) | `INCONCLUSIVE` |

Sur la fenêtre codée, une p du verdict passe sous 0,05 après Holm : celle de l'écart de moyennes contre le 60/40 (p brute 0,0041, p de Holm 0,0245). La stratégie gagne en moyenne 0,063 % de plus par séance que le 60/40. Contre SPY détenu, le même test donne une p brute de 0,046 et une p de Holm de 0,232. Toutes les autres p de Holm du verdict valent 1,0, sur les deux fenêtres.

Diagnostic contre `ew10`, même convention.

| Fenêtre | Stratégie | `ew10` | Corrélation journalière | Écart | p LW | p Holm (3 tests) |
|---|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 1,056 | 1,327 | 0,763 | −0,271 | 0,215 | 0,597 |
| 2025-01-02 → 2026-07-23 | 1,256 | 0,849 | 0,798 | +0,407 | 0,355 | 0,844 |

Les trois p brutes du diagnostic (Ledoit-Wolf, bootstrap, écart moyen) valent 0,215, 0,215 et 0,199 sur la fenêtre codée, puis 0,355, 0,338 et 0,281 après elle. Holm les range par ordre croissant, multiplie la plus petite par 3, la suivante par 2 et la dernière par 1, puis reporte à chaque rang le maximum déjà atteint. Sur les deux fenêtres, la plus petite est celle de l'écart moyen : 3 × 0,199 = 0,597, puis 3 × 0,281 = 0,844. Ce maximum s'impose aux deux autres p.

Volatilité annualisée, rendement annualisé et drawdown maximal des mêmes traces :

| Mode | Fenêtre | Volatilité | Rendement annualisé | Drawdown max |
|---|---|---|---|---|
| stratégie | 2015-2024 | 23,2 % | 24,4 % | 49,6 % |
| SPY détenu | 2015-2024 | 17,6 % | 13,0 % | 33,7 % |
| 60/40 | 2015-2024 | 10,9 % | 8,5 % | 21,7 % |
| `ew10` | 2015-2024 | 23,4 % | 32,7 % | 37,7 % |
| stratégie | 2025-01 → 2026-07-23 | 24,0 % | 31,3 % | 16,1 % |
| SPY détenu | 2025-01 → 2026-07-23 | 17,6 % | 18,4 % | 18,7 % |
| 60/40 | 2025-01 → 2026-07-23 | 10,8 % | 12,7 % | 11,2 % |
| `ew10` | 2025-01 → 2026-07-23 | 22,2 % | 17,8 % | 24,1 % |

Statistiques QC des mêmes backtests. Le Sharpe QC déduit un taux sans risque, celui de la trace non : les deux tableaux ne se comparent pas colonne à colonne. Pour la seconde fenêtre, les statistiques QC portent sur tout le backtest, du 2024-11-01 au 2026-07-23.

| Mode | Backtest | Sharpe QC | CAGR | Drawdown max | Ordres |
|---|---|---|---|---|---|
| stratégie | 2015-2024 | 0,834 | 24,10 % | 49,6 % | 1069 |
| SPY détenu | 2015-2024 | 0,533 | 12,97 % | 33,7 % | 1 |
| 60/40 | 2015-2024 | 0,442 | 8,41 % | 21,7 % | 201 |
| `ew10` | 2015-2024 | 1,109 | 32,42 % | 37,7 % | 844 |
| stratégie | 2024-11 → 2026-07-23 | 0,989 | 32,85 % | 16,1 % | 204 |
| SPY détenu | 2024-11 → 2026-07-23 | 0,606 | 17,41 % | 18,7 % | 1 |
| 60/40 | 2024-11 → 2026-07-23 | 0,479 | 11,79 % | 11,2 % | 31 |
| `ew10` | 2024-11 → 2026-07-23 | 0,659 | 21,44 % | 24,1 % | 171 |

**Lecture.** Sur la fenêtre codée, la stratégie rend 24,4 % par an contre 13,0 % pour SPY détenu, avec une volatilité plus forte (23,2 % contre 17,6 %) et un drawdown plus profond (49,6 % contre 33,7 %). Par unité de risque, à taux nul, elle dépasse en point SPY détenu et le 60/40, sans écart mesurable. Son rendement moyen dépasse significativement celui du 60/40, mais avec deux fois sa volatilité : un rendement plus haut n'est pas un Sharpe plus haut, et le verdict porte sur le Sharpe. Après la fenêtre codée, la stratégie reste au-dessus en point ; 389 séances ne suffisent pas à distinguer ses écarts de zéro. Ces écarts héritent aussi de l'univers choisi après coup, décrit plus bas.

**La forêt ne fait pas mieux que son univers sur la fenêtre codée.** Les dix titres détenus à poids égaux rendent 32,7 % par an contre 24,4 % pour la stratégie, à volatilité égale (23,4 % contre 23,2 %), avec un drawdown plus faible (37,7 % contre 49,6 %). Leur Sharpe est plus haut (1,327 contre 1,056), sans écart significatif (p de Holm 0,597). Après la fenêtre codée, l'ordre s'inverse : la stratégie passe devant `ew10` (1,256 contre 0,849), sans écart significatif non plus (0,844). Sur la fenêtre longue, rien ne dit que la sélection apporte quelque chose par rapport à l'univers dans lequel elle choisit ; sur la fenêtre courte, la question reste ouverte. Les prédictions écrites dans #21804 tiennent : contrôle tenu, verdict `INCONCLUSIVE` sur la fenêtre codée, `ew10` au-dessus de la stratégie avec une corrélation journalière de 0,763. Le panier `ew10` partage ce biais de sélection avec la forêt : il permet de discuter l'apport de la sélection, mais les écarts de fréquence, de concentration et de liquidités comptent eux aussi.

**La convention de Sharpe change un classement.** Sous la convention QC, SPY détenu passe devant le 60/40 (0,533 contre 0,442) ; à taux nul, c'est l'inverse (0,786 contre 0,802). Le 60/40 est moins volatil (10,9 % contre 17,6 % par an sur les traces) : la même déduction du taux sans risque pèse plus sur son Sharpe. La place de la stratégie ne change pas : elle est devant les deux références sous les deux conventions.

**Écart avec la baseline ci-dessus.** Le backtest de contrôle donne un Sharpe QC de 0,834, un CAGR de 24,10 %, un drawdown de 49,6 %, un PSR de 18,0 % et un rendement net de 767 %, avec 1069 ordres sur 2516 jours tradés. Sous l'en-tête 2015-2024, la baseline publie 0,819, 24,25 %, 40,5 %, 14,52 % et 1141,6 %, avec 1250 ordres sur 2914 jours. Seuls le Sharpe et le CAGR sont proches. 2914 jours tradés et 1141,6 % de rendement net correspondent à environ 11,6 ans à 24,25 % par an : un backtest qui courait jusque vers août 2026, et non jusqu'au 2024-12-31. Parti de la même date avec le même code et les mêmes données, un tel backtest aurait un drawdown au moins égal aux 49,6 % mesurés sur 2015-2024 : la longueur seule n'explique donc pas les 40,5 %. La baseline n'est pas reproduite. Le relevé exprime en outre son gain de deux façons qui ne coïncident pas : 1141,6 % de rendement net, et 1 119 957 $ pour 100 k $ investis, soit environ 1 120 %.

**Propriétés du code, gardées telles quelles dans cette mesure.**

- **Univers choisi après coup.** Les dix titres sont des gagnants connus aujourd'hui. Le verdict contre SPY détenu et le 60/40 hérite de ce biais en faveur de la stratégie. `ew10` partage le même univers : le diagnostic ne voit pas ce biais ; il retire la sélection mais change aussi les poids, le calendrier et les liquidités.
- **Données d'entraînement.** `calculate_features` remplace les valeurs manquantes par zéro avant le `dropna()`. Les premières séances de chaque fenêtre de 120 entrent donc dans l'entraînement avec des indicateurs nuls. La dernière séance de chaque titre reçoit la cible 0, faute de lendemain.
- **Une seule graine.** `random_state=42` : la mesure porte sur cette graine.
- **Liquidités.** La stratégie garde au moins 10 % en liquidités, et tout en liquidités quand aucun titre ne passe le seuil. Sa trace ne bouge pas d'une séance à l'autre sur 343 des 2515 rendements de la fenêtre codée (13,6 %) et sur 42 des 388 de la seconde (10,8 %), signe qu'elle ne détient alors aucun titre. Cette part variable de liquidités entre dans son Sharpe. Pour connaître les positions exactes, il faut consulter les avoirs.
- **Compte.** Il est déclaré sur marge ; les poids visés somment au plus à 90 %, sans emprunt voulu.

## Comment exécuter

**QC Cloud :** déployé comme project 29434751 ([config.json](config.json)).

**Lean CLI :** avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt :

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-RandomForest"
```

### Paramètres de `main.py` (#21804)

Sans paramètre, `main.py` exécute la stratégie sur sa fenêtre codée (2015-01-01 → 2024-12-31). Trois paramètres de backtest servent à la mesurer contre des références détenues, sans toucher à sa décision :

- `mode` : `strategy` (défaut), `spy` (SPY détenu), `6040` (SPY 60 %, BND 40 %) ou `ew10` (les dix titres de l'univers, 10 % chacun). Les trois références se rééquilibrent le premier jour de cotation de chaque mois, une minute après l'ouverture ; l'entraînement et le rééquilibrage de la stratégie n'y font rien. SPY n'est abonné qu'en modes `spy` et `6040`, BND qu'en mode `6040` : le mode `strategy` garde les seuls abonnements du code d'origine ;
- `start_date` et `end_date` (format `%Y%m%d`) : remplacent les bornes de la fenêtre.

Chaque mode trace aussi `shadow` : la valeur du portefeuille à l'ouverture de chaque séance de SPY, répartie sur les séries e0 à e4 (contrat #18923). Pour reconstituer `shadow`, réunissez les séries `e0` à `e4` dans l'ordre des dates. Ni ordre ni trace pendant le préchauffage de 60 séances, qui donne un prix à chaque titre abonné.

## Fichiers

- [`main.py`](main.py) — Stratégie `MLRandomForestAlgorithm` v3.
- [`research.ipynb`](research.ipynb) — Recherche (balayage H1-H5 sur les hyperparamètres, importance des variables).
- [`quantbook.ipynb`](quantbook.ipynb) — QuantBook de recherche : classification Random Forest de la direction du marché.
- `assets/readme/*.png` — Figures du balayage (H1 n_estimators, H2 max_depth, H3 threshold, H4 universe, H5 fréquence) ; provenance dans [`MANIFEST.md`](assets/readme/MANIFEST.md).

## Carnets de recherche : deux carnets pour deux questions

### Reconnaître la direction de SPY

Dans [QuantBook](quantbook.ipynb), vérifiez la première et la dernière date des cours chargés. L'initialisation indique 2020–2024, mais la requête rétrospective donne 1 825 séances du 28 septembre 2012 au 31 décembre 2019. Le carnet construit seize variables par actif pour cinq actifs, puis extrait les colonnes de SPY pour la classification.

Sur les 365 observations qui suivent les 1 460 exemples d'apprentissage, la forêt retrouve 55,07 % des signes. La grille de 108 configurations donne un meilleur score de validation de 53,97 %. En avançant la fenêtre par blocs de 63 séances après 252 séances d'apprentissage, on obtient 53,24 %. Ces trois taux répondent à des découpages différents.

La simulation finale réajuste des modèles par actif et peut retenir deux positions au-dessus de 0,55 tous les cinq jours de cotation. Elle transforme 100 000 dollars en 134 263,41 dollars. Son univers et sa règle de décision diffèrent de ceux du programme LEAN.

### Modifier une hypothèse à la fois

Le [carnet de recherche](research.ipynb) teste cinq hypothèses sur les hyperparamètres du Random Forest — nombre d'estimateurs, profondeur maximale, seuil de prédiction, taille de l'univers et intervalle entre rééquilibrages — puis synthétise l'importance des variables. Il charge 2 011 séances de 2018 à 2025 avec `yfinance`. Les valeurs ci-dessous sont celles des sorties conservées du carnet ; les figures archivées (provenance : [`MANIFEST.md`](assets/readme/MANIFEST.md)) viennent d'une autre série de calculs et leurs légendes portent d'autres chiffres — pour cinquante arbres, par exemple, la figure donne 0,841 et la sortie actuelle 0,888.

| Expérience | Réglages comparés dans l'ordre | Sharpe du carnet dans cet ordre |
|---|---|---|
| H1 — Nombre d'arbres | 50 · 100 · 200 | 0,888 · 0,754 · 0,698 |
| H2 — Profondeur | 3 · 5 · 10 | 0,658 · 0,754 · 1,084 |
| H3 — Seuil de probabilité | 0,50 · 0,54 · 0,58 | 0,778 · 0,754 · 0,708 |
| H4 — Taille de l'univers | 5 · 10 · 15 titres | 1,046 · 0,754 · 0,868 |
| H5 — Intervalle entre rééquilibrages | 5 · 10 · 20 séances | 0,488 · 0,754 · 0,857 |

> **Lecture critique** : les « optimaux » identifiés par ce balayage (depth=10, Universe=5) sont des **artefacts de sur-ajustement sur le bull run Mag7**, comme l'atteste le choix de production v3 (depth=5, Universe=10). Les lire comme des victoires serait se tromper soi-même ; les lire comme des **avertissements** (« ici le modèle mémorise le bruit ») est la bonne interprétation pédagogique.

Dans chaque figure, le panneau supérieur représente la valeur du portefeuille, le panneau inférieur la perte depuis le dernier sommet.

**H1 — Nombre d'estimateurs.** Combien d'arbres (*n_estimators*) suffit-il d'agréger pour stabiliser la prédiction ? Trop peu d'arbres, la forêt reste bruitée ; au-delà d'un certain seuil, le gain marginal s'amenuise et l'on paie un coût de calcul croissant pour un plateau de performance.

<p align="center">
  <img src="assets/readme/mrf-h1-nestimators.png" alt="Nombre d'arbres, avec la courbe bleue des cinquante arbres en tête à droite et un creux vert marqué en 2023." width="460"/><br>
  <em>H1 — au dernier point, la courbe des cinquante arbres dépasse les deux autres forêts ; suivez son recul au début de 2025 pour voir ce que le classement final laisse de côté. La production utilise n_est=100.</em>
</p>

**H2 — Profondeur maximale.** Jusqu'où laisser chaque arbre croître (*max_depth*) : une profondeur faible sous-ajuste, une profondeur élevée sur-ajuste (mémorisation du bruit). Le bon régime sépare le signal du bruit.

<p align="center">
  <img src="assets/readme/mrf-h2-maxdepth.png" alt="Profondeur des arbres, avec une courbe verte de profondeur dix qui dépasse six fois la mise initiale." width="460"/><br>
  <em>H2 — depth=10 « bat B&H » (Sharpe 1,064 sur la figure) = signature de sur-ajustement (mémorisation du trend Mag7). La production choisit depth=5 (conservatif), pas 10. Le contrôle pertinent serait de figer cette profondeur avant d'observer une nouvelle période.</em>
</p>

**H3 — Seuil de prédiction.** Une position ne s'ouvre que si la probabilité prédite dépasse le seuil (0,54 en production). Un seuil bas multiplie les trades (bruit, coûts), un seuil haut restreint l'univers (concentration).

<p align="center">
  <img src="assets/readme/mrf-h3-threshold.png" alt="Seuil de probabilité, avec la courbe orange qui culmine début 2025 et la bleue qui la dépasse en fin de période." width="460"/><br>
  <em>H3 — les seuils 0,50 et 0,54 échangent leur place selon la date à laquelle on arrête la lecture ; la production utilise 0,54.</em>
</p>

**H4 — Taille de l'univers.** Élargir l'univers au-delà des 10 large-caps de référence : plus de candidats diversifie, mais peut diluer le signal. Modifier la taille de l'univers change en même temps les titres auxquels on s'expose.

<p align="center">
  <img src="assets/readme/mrf-h4-universe.png" alt="Taille de l'univers, avec une courbe bleue de cinq titres qui se détache fortement à partir de 2024." width="460"/><br>
  <em>H4 — « Universe=5 OPTIMAL MASSIF » (Sharpe 1,118 sur la figure) = concentration sur les plus fortes hausses (sur-ajustement). La production garde Universe=10, pas 5.</em>
</p>

**H5 — Intervalle entre rééquilibrages.** L'expérience garde un apprentissage toutes les 21 séances et ne fait varier que la fréquence des décisions. Une cadence plus courte capte un régime changeant mais multiplie les transactions ; plus longue, elle lisse le signal au risque de rater les ruptures de marché.

<p align="center">
  <img src="assets/readme/mrf-h5-trainfreq.png" alt="Fréquence de rééquilibrage, avec la courbe verte mensuelle au-dessus de la courbe orange et de la bleue hebdomadaire en fin de période." width="460"/><br>
  <em>H5 — la cadence mensuelle finit au-dessus ; l'écart entre les courbes grandit après 2022 — comparez le nombre de transactions de chaque cadence pour l'interpréter. La production rééquilibre un lundi sur deux (compromis).</em>
</p>

Le nom du fichier (`mrf-h5-trainfreq.png`) est hérité de l'ancien intitulé : l'expérience H5 fait varier l'intervalle de rééquilibrage, pas la fréquence d'entraînement.

Sur la [figure des importances](assets/readme/mrf-synthese.png), la position dans les bandes de prix occupe la première place. Elle décrit les séparations retenues par les arbres. Pour savoir si cette variable améliore les décisions futures, retirez-la puis comparez les deux modèles sur des dates restées à l'écart de tous ces essais.

## Triptyque ML — trois architectures, une même forme de chaîne

ML-RandomForest, [ML-SVM](../ML-SVM/README.md) et [ML-XGBoost](../ML-XGBoost/README.md) partagent la forme de leur chaîne : variables techniques, apprentissage périodique, classement des titres au-dessus d'un seuil, rééquilibrage un lundi sur deux. Leurs réglages, eux, diffèrent (relevés dans chaque `main.py`) :

| Projet | Modèle | Cible | Univers | Variables | Fenêtre | Sélection et poids | Mode d'échec relevé |
|---|---|---|---|---:|---:|---|---|
| **ML-RandomForest** | `RandomForestClassifier` (bagging) | signe du rendement du lendemain | 10 actions, dont 7 Mag7 | 12 | 120 | probabilité > 0,54, au plus 5 titres, 90 % / n | ne fait pas mieux que ses dix titres détenus à poids égaux ; optima du balayage sur-ajustés |
| ML-SVM | `SVC` linéaire (marge) | signe du rendement à 10 séances | 8 ETF | 8 | 120 | probabilité > 0,55, au plus 4 fonds, 90 % / n | sous-ajustement ; PSR 0,028 % (Sharpe observé < 1) |
| ML-XGBoost | `GradientBoostingRegressor` (boosting) | rendement à 10 séances (continu) | 15 actions, dont 7 Mag7 | 23 | 90 | prévision > 0,1 %, au plus 9 titres, 10 % chacun | régresseur utilisé en classement ; ne fait pas mieux que ses quinze titres détenus |

Comparer les trois résultats tels quels mélange donc l'effet de l'architecture avec ceux de l'univers, de l'horizon, des variables et de la pondération. Pour isoler l'architecture, fixez d'abord ces réglages, puis ne changez que le modèle.

## Concepts enseignés

- **Chaîne ML complète** : variables techniques → `RandomForestClassifier` → `predict_proba` → rééquilibrage seuillé.
- **Balayage d'hyperparamètres** : la méthodologie H1-H5 (varier un paramètre, tracer valeur + drawdown) est pédagogiquement saine — **à condition de lire les optima comme des signaux de sur-ajustement in-sample, pas comme des recettes de production** (cf. le choix conservateur de la v3).
- **Biais de sélection et d'entraînement** : entraîner et tester sur le même univers Mag7 en période de bull market gonfle artificiellement les métriques — une affirmation d'alpha ne doit pas reposer sur un univers choisi après coup.
- **Garder l'univers, retirer le modèle** : la référence `ew10` (les dix titres à poids égaux) discute l'apport de la sélection sans l'isoler complètement (les poids, la fréquence et les liquidités changent aussi) ; ici elle fait mieux que la forêt sur la fenêtre codée.
- **Horizon de prévision vs durée de détention** : une probabilité de hausse pour le lendemain pilote un portefeuille conservé deux semaines.
- **Probabilistic Sharpe Ratio (PSR)** : le PSR que calcule LEAN mesure la probabilité que le Sharpe vrai dépasse un Sharpe annuel de 1 ; à 14,52 %, le Sharpe observé (0,819) reste sous ce seuil.
- **Graine unique vs multi-graines** : `random_state=42` seul ne prouve pas la robustesse — une affirmation de performance exige plusieurs graines (au moins quatre) et un écart ≥ 2σ entre elles.

[Comparer avec le SVM](../ML-SVM/README.md) · [Étudier les arbres ajustés successivement](../ML-XGBoost/README.md) · [Retrouver les projets](../README.md)
