# ML-XGBoost — Gradient Boosting sur grandes capitalisations US (régresseur de rendement)

Ce projet QuantConnect entraîne un régresseur de gradient boosting (scikit-learn `GradientBoostingRegressor`) qui prévoit le rendement à dix séances de quinze grandes capitalisations américaines, puis investit 10 % du capital dans chacun des neuf titres au plus dont la prévision dépasse 0,1 %. On y apprend ce qui sépare la régression de la classification, ce que devient un signal continu quand le portefeuille ne retient que son rang, et à mesurer une stratégie contre SPY, un portefeuille 60/40 et les quinze titres détenus à poids égaux. Le nom du dossier correspond au carnet QuantBook, qui utilise la bibliothèque `xgboost` ; le programme LEAN et le carnet de recherche utilisent l'implémentation de scikit-learn. Le projet clôt le triptyque ouvert par [ML-RandomForest](../ML-RandomForest/README.md) et [ML-SVM](../ML-SVM/README.md).

**Classe d'actifs :** Actions US grandes capitalisations (15 titres)
**Cloud project ID :** 29434753
**Période backtestée :** 2015-01-01 → 2024-12-31

**Version anglaise préservée** : [README.en.md](README.en.md).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Une action devrait gagner 0,2 % en dix séances, une autre 3 %. Toutes deux figurent parmi les neuf premières du classement. Quels poids leur attribuer ? Le programme vise 10 % du portefeuille pour chacune. La différence entre les prévisions a servi à les ordonner ; une fois la sélection arrêtée, elle disparaît de la répartition du capital. À quel moment cette différence aurait-elle pu changer le portefeuille ? Suivre la valeur prédite, de l'apprentissage jusqu'à l'ordre, permet de le voir.

Pour découvrir les arbres ajustés successivement, commencez par [la construction du score](#du-rendement-prévu-au-poids-dune-action). Pour reproduire une expérience, [choisissez le fichier selon la cible](#carnets-de-recherche--trois-expériences-à-distinguer). Pour évaluer le portefeuille, examinez [la mesure contre des références détenues](#mesure-contre-des-références-détenues-21894) et [l'écart entre deux simulations aux mêmes dates](#backtest-réel-qc-cloud-frais-ibkr-inclus). Pour situer le boosting face aux deux autres architectures, allez au [triptyque](#triptyque-ml--trois-architectures-une-même-forme-de-chaîne).

## Description

Stratégie de **régression par Gradient Boosting** (scikit-learn `GradientBoostingRegressor`) sur 15 grandes capitalisations US liquides. **Différence majeure vs ML-RandomForest et ML-SVM** : le modèle prédit le **rendement futur à 10 jours** (valeur continue, régression), pas le **signe** du rendement (classification). Utilise 23 variables techniques (RSI, bandes de Bollinger, MACD, stochastique, ATR, momentum, volatilité, volume, ratios prix/SMA).

Entraînement bimensuel (un lundi sur deux, alterné avec le rebalancement). Le modèle est **mis en commun** (un seul régresseur entraîné sur les 15 tickers réunis), 9 positions max, 10 % par position, soit au plus 90 % investis.

**Note d'honnêteté sur le nom** : le nom du répertoire « ML-XGBoost » correspond au carnet [QuantBook](quantbook.ipynb), qui utilise `XGBRegressor` de la bibliothèque `xgboost` (Chen & Guestrin, 2016). Le code déployé, [main.py](main.py), et le [carnet de recherche](research.ipynb) utilisent `sklearn.ensemble.GradientBoostingRegressor` (J. Friedman, 2001). Les deux implémentent le gradient boosting mais diffèrent (gestion des valeurs manquantes, objectif régularisé, vitesse). La référence Friedman 2001 citée plus bas correspond bien à l'implémentation de la stratégie.

## Configuration déployée (v2, `main.py` Cloud 29434753)

| Composant | Paramètre | Rôle |
|-----------|-----------|------|
| Univers | AAPL, MSFT, GOOGL, AMZN, NVDA, META, TSLA, JPM, V, WMT, DIS, NFLX, PYPL, ADBE, CRM | 15 large-caps (7 Mag7 + 4 tech/média + 4 finance/distribution) |
| Variables | 23 (RSI, BB, MACD, stoch, ATR, mom, vol, volume, prix/SMA) | Signal technique |
| Modèle | `GradientBoostingRegressor` (scikit-learn, **pas** la bibliothèque xgboost) | Régression du rendement 10j |
| Cible | rendement futur 10 jours (continu) | Régression (vs classification RF/SVM) |
| `n_estimators` | 100 | Nombre d'arbres |
| `max_depth` | 5 | Profondeur |
| `learning_rate` | 0,03 | Pas de boosting (conservatif vs v1 0,05) |
| `subsample` | 0,8 | Stochastic gradient boosting |
| `min_samples_leaf` | 10 | Régularisation |
| Lookback | 90 jours | Fenêtre d'entraînement (vs 120 RF/SVM) |
| Seuil | **0,001** | Rendement prédit minimal (0,1 %), strictement dépassé, pour ouvrir |
| Positions max | 9 @ 10 % | 10 % par titre quel que soit le nombre retenu, donc au plus 90 % |
| Rebalance | Bimensuel | Lundis alternés : entraînement, puis classement et ordres |
| Graine | `random_state=42` | **Graine unique** (voir la lecture honnête) |

### Du rendement prévu au poids d'une action

Une [forêt aléatoire](../ML-RandomForest/README.md) agrège les estimations de nombreux arbres. Ici, chaque nouvel arbre apprend à corriger ce que les précédents ont laissé inexpliqué. Pour une perte quadratique, on peut lire cette correction comme une prévision du résidu. Le taux d'apprentissage règle la fraction ajoutée à chaque étape.

Dans [main.py](main.py), un seul `GradientBoostingRegressor` apprend sur les quinze titres. Le premier lundi programmé, il ajuste ses arbres. Le lundi suivant, il classe les titres et envoie les ordres. Les deux opérations alternent ensuite.

Le seuil de `0.001` représente un rendement prévu de **0,1 %**. Un titre qui l'atteint exactement reste à l'écart. Au-dessus, le rang décide de l'admission dans la limite de neuf titres. Pour un seul titre retenu, le portefeuille vise 10 % d'exposition ; pour neuf, il en vise 90 %. Dans [ML-SVM](../ML-SVM/README.md), le seul fonds retenu recevrait à lui seul ces 90 %.

<details>
<summary>Suivre les données d'apprentissage et vérifier le calcul des poids</summary>

Les quinze titres ont été choisis rétrospectivement, ce qui favorise des titres dont la trajectoire est déjà connue.

Le programme demande jusqu'à 180 séances pour en retenir 90 par titre. Les 23 variables décrivent les rendements, le volume, la tendance, la position du cours dans sa plage récente et la volatilité. Les indicateurs indisponibles ou infinis sont remplacés par zéro. En revanche, le rendement futur des dix dernières séances reste manquant jusqu'à `dropna()` : ces observations quittent l'apprentissage. Au moment du classement, le programme redemande soixante séances par titre pour construire la dernière observation.

La [fiche de la simulation historique](c799-cloud-id-29434753.json) indique à la fois 90 % à répartir, neuf places et 11,11 % par place. Le calcul du programme tranche cette ambiguïté : `position_size = 0.90 / self.max_positions` donne bien 10 % par titre, quel que soit le nombre effectivement retenu.

</details>

## Backtest réel (QC Cloud, frais IBKR inclus)

> **Chiffres non reproduits.** Le backtest de contrôle de #21894, lancé avec le code du dépôt sur la même fenêtre 2015-2024, donne 0,752 / 18,70 % / 40,6 % de drawdown, avec 2009 ordres sur 2516 jours tradés. La cause est mesurée : l'historique ajusté de dix des quinze titres a été réécrit entre août et octobre (#22788). Voir « Écart avec la baseline ci-dessus », dans la section « Mesure contre des références détenues (#21894) ».

| Métrique | Relevé publié (lancé le 2026-07-22) | Contrôle du 2026-10-21 (#21894) |
|----------|---:|---:|
| Sharpe ratio | **0,787** | 0,752 |
| CAGR | **19,49 %** | 18,70 % |
| Drawdown max | **35,90 %** | 40,6 % |
| Rendement total net | 494,3 % (+497 083 $ sur 100 k $) | — |
| PSR (Probabilistic Sharpe Ratio) | **15,40 %** | 12,89 % |
| Ordres exécutés | 1994 | 2009 |
| Jours tradés | 2516 | 2516 |

*Relevé via QC Cloud project 29434753 (compile `BuildSuccess`, 2026-08-06). Les deux expressions du gain du relevé (494,3 % et 497 083,44 $ pour 100 000 $) ne coïncident pas par conversion directe. Le README anglais documentait Sharpe 0,566 / CAGR 14,8 % / MaxDD 38,6 % : la docstring de `main.py` (« Results v2 (2015-2026) ») et la [fiche de la simulation](c799-cloud-id-29434753.json) rattachent ces valeurs à un backtest antérieur (`7aefec67`, 2026-03-28) sur une fenêtre prolongée jusqu'en 2026, d'environ onze ans — elles ne décrivent donc pas la fenêtre 2015-2024. Une passe intermédiaire (PR #8049) mesurait Sharpe 0,787 / CAGR 19,5 % / MaxDD 35,9 %, que le relevé d'août reproduit au dixième près.*

### Lecture honnête — régresseur utilisé en classement, beta grandes capitalisations, nom à double sens

1. **Nom vs implémentation** : le projet s'appelle « ML-XGBoost » ; le carnet QuantBook utilise bien la bibliothèque `xgboost`, mais la stratégie et le carnet de recherche utilisent `sklearn.ensemble.GradientBoostingRegressor` (Friedman 2001). Le nom induit en erreur sur le moteur de la stratégie. À lire comme un **cas d'école** : le nom d'un artefact peut diverger de son implémentation, et un même dossier peut contenir plusieurs implémentations.

2. **Régresseur utilisé en classement (le point le plus important)** : le modèle prédit un **rendement continu** à 10 jours, mais le code de rebalancement fait `set_holdings(symbol, position_size)` avec une `position_size` **fixe** (10 %). Autrement dit, la **magnitude** prédite est ignorée — seul le **rang** compte (les 9 premiers dont le rendement prédit > seuil). Un régresseur utilisé pour **trier puis équipondérer** est en pratique un **régresseur utilisé en classement** : la sophistication de la régression continue est largement gaspillée par un dimensionnement indifférent à la prédiction.

3. **Seuil 0,001 = quasi pleine exposition** : un seuil de 0,1 % sur un rendement prédit à 10 jours est **extrêmement bas** (les actions US ont une dérive annuelle de l'ordre de 10 %, soit environ 0,4 % par 10 jours en moyenne). Conséquence attendue : le portefeuille est **presque toujours pleinement investi** dans les 9 meilleures prédictions dès qu'au moins 9 titres ont une prédiction supérieure au seuil. Ce n'est pas de la sélectivité, c'est du **timing de l'exposition** — la stratégie est structurellement **long market**. La mesure de #21894, plus bas, en confirme une partie : la stratégie détient au moins un titre sur 96,4 % des séances de la fenêtre codée ; le nombre de titres détenus n'est pas mesuré.

4. **Univers Mag7 et autres grandes capitalisations** : 7 des 15 tickers (AAPL, MSFT, GOOGL, AMZN, NVDA, META, TSLA) sont des Mag7 ; les 8 autres (JPM, V, WMT, DIS, NFLX, PYPL, ADBE, CRM) mêlent quatre valeurs tech/média (DIS, NFLX, ADBE, CRM) et quatre valeurs de la finance, des paiements ou de la distribution (JPM, V, PYPL, WMT). Un univers sélectionné après coup peut gonfler la mesure ; il ne suffit pas pour établir un alpha. Comme ML-RandomForest, l'essentiel du CAGR est du **beta Mag7 et grandes capitalisations** sur le bull run 2015-2024, pas de la capacité prédictive du gradient boosting. La mesure de #21894, plus bas, le confirme : les quinze titres détenus à poids égaux font mieux que la stratégie sur les deux fenêtres mesurées, sans écart significatif.

5. **Graine unique (`random_state=42`)** : aucune robustesse multi-graine. Une affirmation de supériorité (« BEATS ») demande plusieurs graines (par exemple 0, 1, 7, 42, 99) et un écart ≥ 2σ entre elles. **PSR 15,40 %** (12,89 % au contrôle), sous 50 % : le Sharpe observé reste sous le Sharpe annuel de 1 pris comme référence par LEAN ; ce chiffre ne renseigne pas sur l'écart à zéro.

6. **Triptyque ML pédagogique** : ML-XGBoost complète le triptyque avec [ML-RandomForest](../ML-RandomForest/README.md) (classifieur, sur-ajustement, Mag7) et [ML-SVM](../ML-SVM/README.md) (classifieur linéaire, sous-ajustement, ETF). Trois familles ML, trois modes d'échec différents : RF mémorise la tendance (over-fit), SVM ne la capture pas (under-fit), GBoost prédit un rendement mais n'utilise que le rang et reste long market. **Aucun des trois n'est de l'alpha** — la valeur est dans la **comparaison des architectures** (classification vs régression, bagging vs boosting vs marge) et de leurs **pièges respectifs**, à condition de fixer les autres réglages (voir [le triptyque](#triptyque-ml--trois-architectures-une-même-forme-de-chaîne)).

**Conclusion honnête** : ne PAS présenter ML-XGBoost comme une stratégie « boosting qui bat le marché ». C'est un **régresseur de rendement utilisé en classement**, sur un **univers Mag7 et grandes capitalisations** en **bull market**, avec un **seuil qui maintient une exposition quasi totale** — et qui perd de l'argent après la fenêtre codée (−4,8 % par an du 2025-01-02 au 2026-07-23). Sa valeur pédagogique est triple : (a) l'**honnêteté documentaire** (nom XGBoost vs GBR de scikit-learn dans la stratégie), (b) la **régression-vs-classification** et le gaspillage du signal continu par un dimensionnement fixe, (c) le **capstone du triptyque ML**, qui confronte trois choix d'architecture (bagging, boosting, marge) — en sachant que l'univers, l'horizon et la pondération diffèrent aussi d'un projet à l'autre.

## Mesure contre des références détenues (#21894)

`main.py` est mesuré contre deux références détenues : SPY détenu et le 60/40 (SPY 60 %, BND 40 %). Les paramètres qui le permettent sont décrits plus bas, dans « Paramètres de `main.py` ». Le protocole est écrit dans #21894 avant le premier backtest. Chaque backtest tourne sur les nœuds QC. Les tests viennent de `Paradox46Benchmarks/significance.py`, à taux sans risque nul : écart de Sharpe de Ledoit-Wolf, bootstrap stationnaire et écart de moyennes de Newey-West.

- **Verdict.** Il compare la stratégie à SPY détenu et au 60/40, avec une correction de Holm sur six p-valeurs. `BEATS` exige un écart de Sharpe positif et une p de Holm (Ledoit-Wolf) inférieure à 0,05 contre les deux références. `NO BEATS` signifie un Sharpe inférieur à celui de SPY détenu. Tous les autres cas sont `INCONCLUSIVE`.
- **Diagnostic.** `ew15`, les quinze titres de l'univers à un quinzième chacun, passe dans une exécution séparée, avec Holm sur trois p-valeurs. Il retire le modèle et garde l'univers : il demande si la sélection fait mieux que les quinze titres détenus. Il ne change pas le verdict.

**Contrôle d'innocuité : tenu.** En mode `strategy`, sur la fenêtre codée, le code instrumenté reproduit le backtest du `main.py` d'origine : les mêmes 2009 ordres (date, symbole, quantité, aucun écart) et les mêmes 27 statistiques QC. Les 2009 ordres sont exécutés, aucun n'est refusé ; il en va de même dans les autres backtests de la stratégie et d'`ew15`. Le premier ordre date du 2015-01-12, le lundi qui suit le premier entraînement.

**Fenêtres.**

- **Fenêtre codée.** La stratégie n'a pas de préchauffage : son premier entraînement a lieu au premier lundi de 2015 et ses premiers ordres au lundi suivant. Ces séances passées en liquidités sont comprises dans la mesure.
- **Après la fenêtre codée.** Les backtests partent du 2024-11-01. Les traces des quatre modes sont coupées à la première séance de 2025, pour une mesure sur des portefeuilles déjà investis. La fenêtre s'arrête au 2026-07-23 : les nœuds QC ont coupé le backtest demandé jusqu'au 2026-10-21, et la fin a été lue sur la trace.

Sharpe annualisé de la trace `shadow`, taux sans risque nul. L'écart est celui de la stratégie moins la référence.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p LW, p Holm) | 60/40 (écart, p LW, p Holm) | Verdict |
|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 2516 | 1,010 | 0,786 (+0,224 ; 0,249 ; 0,995) | 0,802 (+0,208 ; 0,317 ; 0,995) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | −0,239 | 1,047 (−1,286 ; 0,036 ; 0,170) | 1,157 (−1,396 ; 0,034 ; 0,170) | `NO BEATS` |

Sur la fenêtre codée, une p du verdict passe sous 0,05 après Holm : celle de l'écart de moyennes contre le 60/40 (p brute 0,0049, p de Holm 0,030). La stratégie gagne en moyenne 0,041 % de plus par séance que le 60/40. Contre SPY détenu, le même test donne une p brute de 0,150 et une p de Holm de 0,752. Après la fenêtre codée, les deux p brutes de Ledoit-Wolf passent sous 0,05 (0,036 contre SPY détenu, 0,034 contre le 60/40), et les intervalles à 95 % du bootstrap excluent zéro ; après Holm, aucune p du verdict ne passe sous 0,05, la plus petite étant 0,123 (écart de moyennes contre SPY détenu).

Diagnostic contre `ew15`, même convention.

| Fenêtre | Stratégie | `ew15` | Corrélation journalière | Écart | p LW | p Holm (3 tests) |
|---|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 1,010 | 1,181 | 0,869 | −0,171 | 0,280 | 0,464 |
| 2025-01-02 → 2026-07-23 | −0,239 | 0,224 | 0,859 | −0,463 | 0,335 | 1,0 |

Sur la fenêtre codée, l'écart de moyennes contre `ew15` a une p brute de 0,019 : les quinze titres détenus gagnent en moyenne 0,034 % de plus par séance que la stratégie. Après Holm sur les trois tests du diagnostic, cette p vaut 0,058, juste au-dessus de 0,05.

Volatilité annualisée, rendement annualisé et drawdown maximal des mêmes traces :

| Mode | Fenêtre | Volatilité | Rendement annualisé | Drawdown max |
|---|---|---|---|---|
| stratégie | 2015-2024 | 18,9 % | 18,8 % | 40,6 % |
| SPY détenu | 2015-2024 | 17,6 % | 13,0 % | 33,7 % |
| 60/40 | 2015-2024 | 10,9 % | 8,5 % | 21,7 % |
| `ew15` | 2015-2024 | 23,4 % | 28,2 % | 43,5 % |
| stratégie | 2025-01 → 2026-07-23 | 15,5 % | −4,8 % | 20,1 % |
| SPY détenu | 2025-01 → 2026-07-23 | 17,6 % | 18,4 % | 18,7 % |
| 60/40 | 2025-01 → 2026-07-23 | 10,8 % | 12,7 % | 11,2 % |
| `ew15` | 2025-01 → 2026-07-23 | 21,0 % | 2,5 % | 24,1 % |

Statistiques QC des mêmes backtests. Le Sharpe QC déduit un taux sans risque, celui de la trace non : les deux tableaux ne se comparent pas colonne à colonne. Pour la seconde fenêtre, les statistiques QC portent sur tout le backtest, du 2024-11-01 au 2026-07-23.

| Mode | Backtest | Sharpe QC | CAGR | Drawdown max | Ordres |
|---|---|---|---|---|---|
| stratégie | 2015-2024 | 0,752 | 18,70 % | 40,6 % | 2009 |
| SPY détenu | 2015-2024 | 0,533 | 12,97 % | 33,7 % | 1 |
| 60/40 | 2015-2024 | 0,442 | 8,41 % | 21,7 % | 201 |
| `ew15` | 2015-2024 | 0,962 | 28,01 % | 43,5 % | 1060 |
| stratégie | 2024-11 → 2026-07-23 | −0,341 | −1,33 % | 20,1 % | 342 |
| SPY détenu | 2024-11 → 2026-07-23 | 0,606 | 17,41 % | 18,7 % | 1 |
| 60/40 | 2024-11 → 2026-07-23 | 0,479 | 11,79 % | 11,2 % | 31 |
| `ew15` | 2024-11 → 2026-07-23 | 0,132 | 7,18 % | 24,5 % | 206 |

**Lecture.** Sur la fenêtre codée, la stratégie rend 18,8 % par an contre 13,0 % pour SPY détenu, avec une volatilité à peine plus forte (18,9 % contre 17,6 %) et un drawdown plus profond (40,6 % contre 33,7 %). Par unité de risque, à taux nul, son Sharpe dépasse ceux de SPY détenu et du 60/40, sans écart significatif. Son rendement moyen dépasse significativement celui du 60/40, mais avec presque deux fois sa volatilité : un rendement plus haut n'est pas un Sharpe plus haut, et le verdict porte sur le Sharpe. Ces écarts héritent aussi de l'univers choisi après coup, décrit plus bas.

**Après la fenêtre codée, la stratégie perd de l'argent.** Du 2025-01-02 au 2026-07-23, elle rend −4,8 % par an quand SPY détenu rend 18,4 % et le 60/40 12,7 %. Son Sharpe est sous celui de SPY détenu : le verdict est `NO BEATS`. Les écarts sont grands (−1,29 et −1,40 de Sharpe), mais 389 séances ne suffisent pas à les rendre significatifs après correction pour six tests. L'univers lui-même a peu rendu sur cette fenêtre (`ew15` : 2,5 % par an) : une partie de l'échec tient aux quinze titres choisis, une autre à la sélection, qui fait moins bien qu'eux sans écart significatif (p de Holm 1,0).

**Le modèle ne fait pas mieux que son univers.** Sur la fenêtre codée, les quinze titres détenus à poids égaux rendent 28,2 % par an contre 18,8 % pour la stratégie, avec plus de volatilité (23,4 % contre 18,9 %) et un drawdown un peu plus profond (43,5 % contre 40,6 %). Leur Sharpe est plus haut (1,181 contre 1,010), sans écart significatif (p de Holm 0,464) ; la corrélation journalière est de 0,869. Après la fenêtre codée, `ew15` reste devant (0,224 contre −0,239). Sur les deux fenêtres, rien ne dit que la sélection apporte quelque chose par rapport à l'univers dans lequel elle choisit. C'est la mesure de la phrase du point 4 ci-dessus : le rendement de la stratégie vient de son univers, et le modèle en retire une partie plutôt qu'il n'en ajoute. Le panier `ew15` partage le biais de sélection initial ; il enlève le classement du régresseur et modifie aussi les poids, le calendrier des achats et les liquidités.

**Exposition.** La trace de la stratégie ne bouge pas d'une séance à l'autre sur 90 des 2515 rendements de la fenêtre codée (3,6 %) et sur 27 des 388 de la seconde (7,0 %), signe qu'elle ne détient alors aucun titre. Le reste du temps, elle détient au moins un titre. C'est la mesure de la phrase du point 3 ci-dessus : la stratégie est presque toujours investie. Le nombre de titres détenus, de un à neuf, n'est pas mesuré ici : pour connaître les positions exactes, il faut consulter les avoirs.

**La convention de Sharpe change un classement.** Sous la convention QC, SPY détenu passe devant le 60/40 (0,533 contre 0,442) ; à taux nul, c'est l'inverse (0,786 contre 0,802). Le 60/40 est moins volatil (10,9 % contre 17,6 % par an sur les traces) : la même déduction du taux sans risque pèse plus sur son Sharpe. La place de la stratégie ne change pas : sur la fenêtre codée, elle est devant les deux références sous les deux conventions.

**Écart avec la baseline ci-dessus.** La table de backtest en tête de ce README donne 0,787 de Sharpe, 19,49 % par an, 35,9 % de drawdown, un PSR de 15,40 % et 1994 ordres. Le contrôle de cette mesure, lancé le 2026-10-21 avec le code du dépôt sur la même fenêtre, donne 0,752, 18,70 %, 40,6 %, 12,89 % et 2009 ordres. Le code de la stratégie n'a pas changé entre le 2026-06-11 et #21487, qui a doublé la fenêtre demandée à `history()` dans `train_models` ; le code d'avant #21487, rejoué le même jour, redonne exactement le contrôle : #21487 n'explique pas l'écart. La mesure publiée a été lancée le 2026-07-22, et la source envoyée ce jour-là n'est pas épinglée. Ses ordres, relus sur QC, ont la même sélection que le contrôle le premier jour de trading (2015-01-12, huit titres), avec des quantités qui diffèrent d'une action sur deux d'entre eux ; les rééquilibrages suivants gardent les mêmes titres et les mêmes sens, à une action près, jusqu'au 2015-05-18, où les sélections se séparent. Sur l'ensemble, 195 ordres seulement sont communs aux deux backtests.

**Cause mesurée (#22788).** Le code étant le même, l'écart vient des données. Un run du 2026-08-06 (`3649d90f`) reproduit la mesure publiée (`9cc2bcb4`) ordre par ordre : 1994 ordres, mêmes quantités, mêmes prix. Entre ce run et un run du 2026-10-21 sur le code d'avant #21487 (`82416fb2`, dont les 2009 ordres sont ceux du contrôle), la comparaison des ordres remplis, titre par titre, montre que les prix d'un même titre le même jour diffèrent d'un facteur constant sur toute la fenêtre pour 10 des 15 titres : de 1,00064 (GOOGL) à 1,00499 (JPM), sur 91 à 154 remplissages par titre. Les cinq autres (ADBE, AMZN, DIS, NFLX, TSLA) sont remplis exactement au même prix. Un facteur constant par titre est la trace d'une réécriture de l'historique ajusté entre les deux dates, comme en produit un dividende ajouté à la série : les prix sont ajustés des dividendes. Les cinq titres inchangés comprennent les quatre titres de l'univers qui ne versent pas de dividende (ADBE, AMZN, NFLX, TSLA) ; les dates de détachement ne sont pas relevées ici. La première différence tombe le premier jour de trading, sur la quantité de JPM (2015-01-12). Les quantités dépendent des prix, ainsi que quatre des 23 indicateurs, exprimés en unités de prix (`atr`, `macd`, `macd_signal`, `macd_hist`) ; une petite différence suffit à changer un classement de prédictions, et les trajectoires divergent ensuite. Le run « avant » de #21471, lancé le 2026-10-25 (`c19f5417`), redonne exactement les 2009 ordres du contrôle : sur les mêmes données, le backtest se reproduit. La table d'en-tête reste en place : ses chiffres sont ceux des données de juillet et août, et la mesure de cette section repose sur le contrôle d'octobre.

**Propriétés du code, gardées telles quelles dans cette mesure.**

- **Univers choisi après coup.** Les quinze titres sont pour la plupart des gagnants connus aujourd'hui. Le verdict contre SPY détenu et le 60/40 hérite de ce biais en faveur de la stratégie. `ew15` partage le même univers : le diagnostic ne voit pas ce biais ; il retire la sélection mais change aussi les poids, le calendrier des achats et les liquidités.
- **Données d'entraînement.** `calculate_features` remplace les valeurs manquantes et infinies par zéro avant l'ajout de la cible. Les premières séances de chaque fenêtre de 90 entrent donc dans l'entraînement avec des indicateurs nuls : la moyenne à 50 séances n'existe qu'à partir de la 50ᵉ. Les dix dernières séances n'ont pas de cible et sont écartées par `dropna()`.
- **Une seule graine.** `random_state=42` fixe aussi le sous-échantillonnage. La mesure porte sur cette graine.
- **Taille des positions.** Chaque titre retenu reçoit 10 %, quel que soit le nombre de titres retenus : moins de neuf titres au-dessus du seuil laissent plus de liquidités. Cette part variable de liquidités entre dans le Sharpe.
- **Compte.** Il est déclaré sur marge ; les poids visés somment au plus à 90 %, sans emprunt voulu.

## Comment exécuter

**QC Cloud :** déployé comme project 29434753 ([config.json](config.json)).

**Lean CLI :** avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt :

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-XGBoost"
```

### Paramètres de `main.py` (#21894)

Sans paramètre, `main.py` exécute la stratégie sur sa fenêtre codée (2015-01-01 → 2024-12-31). Trois paramètres de backtest servent à la mesurer contre des références détenues, sans toucher à sa décision :

- `mode` : `strategy` (défaut), `spy` (SPY détenu), `6040` (SPY 60 %, BND 40 %) ou `ew15` (les quinze titres de l'univers, un quinzième chacun). Les trois références se rééquilibrent le premier jour de cotation de chaque mois, une minute après l'ouverture ; le lundi de la stratégie (entraînement ou rééquilibrage) n'y fait rien. SPY est abonné dans tous les modes, comme dans le code d'origine qui s'en sert pour planifier ; BND ne l'est qu'en mode `6040` ;
- `start_date` et `end_date` (format `%Y%m%d`) : remplacent les bornes de la fenêtre.

Chaque mode trace aussi `shadow` : la valeur du portefeuille à l'ouverture de chaque séance de SPY, répartie sur les séries e0 à e4 (contrat #18923). Pour relire `shadow`, réunissez les séries `e0` à `e4` dans l'ordre des dates. Les trois références ont un préchauffage de 60 séances, qui donne un prix à chaque titre abonné, sans ordre ni trace. Le mode `strategy` n'en a pas, comme le code d'origine : LEAN déclenche les événements planifiés pendant un préchauffage, et l'alternance de ses lundis pourrait changer.

## Fichiers

- [`main.py`](main.py) — Stratégie `MLXGBoostAlgorithm` v2 (`GradientBoostingRegressor`).
- [`research.ipynb`](research.ipynb) — Recherche (balayage H1-H5 sur les hyperparamètres + importance des variables, `GradientBoostingRegressor`).
- [`quantbook.ipynb`](quantbook.ipynb) — QuantBook : prévision du rendement du lendemain avec `XGBRegressor` (bibliothèque `xgboost`).
- [`c799-cloud-id-29434753.json`](c799-cloud-id-29434753.json) — Fiche de la simulation historique (relevé, hyperparamètres, backtest antérieur).
- `assets/readme/*.png` — Figures du balayage (H1 learning rate, H2 n_estimators, H3 threshold, H4 max positions, H5 subsample, synthèse importance) ; provenance dans [`MANIFEST.md`](assets/readme/MANIFEST.md).

## Carnets de recherche : trois expériences à distinguer

| Support | Modèle et horizon | Question |
|---|---|---|
| [QuantBook](quantbook.ipynb) | `XGBRegressor` de la bibliothèque `xgboost`, une séance | Le modèle prévoit-il les rendements de dates qu'il n'a pas vues ? |
| [Recherche sur cours ajustés](research.ipynb) | `GradientBoostingRegressor`, dix séances | La trajectoire résiste-t-elle à un changement de réglage ? |
| [Stratégie LEAN](main.py) | `GradientBoostingRegressor`, dix séances | Que rapporte le classement une fois traduit en ordres ? |

### Prévoir le rendement du lendemain

QuantBook initialise une période de 2020 à 2024. Les dates effectivement utilisées pour les exemples vont du 28 septembre 2012 au 30 décembre 2019. Quatorze titres sont disponibles. Chaque observation associe un titre et une date à 24 variables. La séparation chronologique réserve quatorze observations à la frontière entre apprentissage et test pour éviter qu'un rendement traverse la coupure.

Le R² passe de 0,200 en apprentissage à **−0,014** sur les 5 110 observations de test. Sur les 20 398 prédictions de la validation glissante, il atteint **−0,107**. Un R² négatif signifie ici que les erreurs quadratiques dépassent celles que donnerait la moyenne des réponses de la période évaluée. Cette moyenne, connue après coup, sert de repère statistique.

Le carnet simule aussi une sélection de cinq titres au maximum au-dessus de 0,2 %. Il affiche +193,04 % contre +871,00 % pour la détention équipondérée. Avant d'interpréter l'écart, inspectez `bfill()` : pour un titre dont les premières données manquent, cette opération peut reporter vers le passé un cours observé plus tard. Refaire la comparaison en attendant le premier cours disponible de chaque titre permettrait d'évaluer cet effet.

### Modifier un réglage à la fois

Le carnet de recherche utilise `yfinance` du 2 janvier 2018 au 31 décembre 2025, soit 2 011 séances. Son message d'initialisation annonce 24 variables, mais le tableau construit par sa fonction en contient 23 ; on retrouve ces mêmes noms dans le programme LEAN.

Les valeurs suivantes viennent des sorties du carnet. Les liens ouvrent les graphiques historiques décrits dans le [manifeste](assets/readme/MANIFEST.md). Les deux séries de résultats diffèrent : pour un pas de 0,03, par exemple, la figure affiche un Sharpe de 0,564 et le carnet 0,509.

| Expérience | Valeurs essayées dans l'ordre | Sharpe du carnet dans cet ordre |
|---|---|---|
| [H1 — Taux d'apprentissage](assets/readme/xgb-h1-learningrate.png) | 0,01 · 0,03 · 0,10 | 0,596 · 0,509 · 0,462 |
| [H2 — Nombre d'arbres](assets/readme/xgb-h2-nestimators.png) | 50 · 100 · 200 | 0,529 · 0,509 · 0,531 |
| [H3 — Seuil de rendement](assets/readme/xgb-h3-threshold.png) | 0 % · 0,1 % · 1 % | 0,502 · 0,509 · 0,485 |
| [H4 — Nombre maximal de positions](assets/readme/xgb-h4-maxpositions.png) | 3 · 7 · 12 | 0,427 · 0,524 · 0,569 |
| [H5 — Fraction des observations](assets/readme/xgb-h5-subsample.png) | 0,6 · 0,8 · 1 | 0,592 · 0,509 · 0,661 |

Dans ces essais, le Sharpe de SPY atteint 0,778. La quatrième expérience ne teste même pas la limite de neuf titres de la stratégie LEAN. Sur la [figure des importances](assets/readme/xgb-synthese.png), la volatilité à vingt séances arrive en tête ; dans la sortie du carnet, son importance moyenne atteint 0,1265. Pour savoir si elle améliore les prévisions, comparez deux ajustements qui ne diffèrent que par la présence de cette variable, sur une période tenue à part.

## Triptyque ML — trois architectures, une même forme de chaîne

ML-XGBoost, [ML-RandomForest](../ML-RandomForest/README.md) et [ML-SVM](../ML-SVM/README.md) partagent la forme de leur chaîne : variables techniques, apprentissage périodique, classement des titres au-dessus d'un seuil, rééquilibrage un lundi sur deux. Leurs réglages, eux, diffèrent (relevés dans chaque `main.py`) :

| Projet | Modèle | Cible | Univers | Variables | Fenêtre | Sélection et poids | Mode d'échec relevé |
|---|---|---|---|---:|---:|---|---|
| ML-RandomForest | `RandomForestClassifier` (bagging) | signe du rendement du lendemain | 10 actions, dont 7 Mag7 | 12 | 120 | probabilité > 0,54, au plus 5 titres, 90 % / n | ne fait pas mieux que ses dix titres détenus à poids égaux ; optima du balayage sur-ajustés |
| ML-SVM | `SVC` linéaire (marge) | signe du rendement à 10 séances | 8 ETF | 8 | 120 | probabilité > 0,55, au plus 4 fonds, 90 % / n | sous-ajustement ; PSR 0,028 % (Sharpe observé < 1) |
| **ML-XGBoost** | `GradientBoostingRegressor` (boosting) | rendement à 10 séances (continu) | 15 actions, dont 7 Mag7 | 23 | 90 | prévision > 0,1 %, au plus 9 titres, 10 % chacun | régresseur utilisé en classement ; ne fait pas mieux que ses quinze titres détenus |

Comparer les trois résultats tels quels mélange donc l'effet de l'architecture avec ceux de l'univers, de l'horizon, des variables et de la pondération. Pour isoler l'architecture, fixez d'abord ces réglages, puis ne changez que le modèle.

## Concepts enseignés

- **Régression vs classification** : prédire le rendement (continu) vs le signe (binaire). ML-XGBoost est le seul régresseur du triptyque ML — mais n'utilise que le rang de la prédiction, neutralisant l'avantage du signal continu.
- **Gradient boosting (Friedman 2001)** : modélisation additive par étapes, chaque arbre corrige les résidus du précédent. `subsample=0.8` = stochastic gradient boosting (introduit du hasard pour la robustesse). Distinct du **bagging** de Random Forest (arbres indépendants).
- **Honnêteté documentaire (nom vs implémentation)** : « XGBoost » le nom ≠ le moteur de la stratégie. Le code déployé utilise `sklearn.GradientBoostingRegressor` ; seul le QuantBook utilise `xgboost`. Toujours vérifier l'implémentation réelle de chaque artefact, pas le label du dossier.
- **Seuil et exposition** : un seuil de décision très bas (0,001) sur une prédiction à dérive positive = exposition quasi totale = stratégie long market, pas de la sélectivité.
- **R² négatif hors échantillon** : un R² de 0,200 en apprentissage qui tombe à −0,014 en test signale un modèle qui fait moins bien que la moyenne des réponses.
- **Probabilistic Sharpe Ratio (PSR)** : le PSR que calcule LEAN mesure la probabilité que le Sharpe vrai dépasse un Sharpe annuel de 1 ; à 15,40 %, le Sharpe observé (0,787) reste sous ce seuil.
- **Graine unique vs multi-graines** : `random_state=42` seul ne prouve pas la robustesse — une affirmation de performance exige plusieurs graines (au moins quatre) et un écart ≥ 2σ entre elles.
- **Triptyque ML** : RF (bagging, over-fit) / SVM (marge, under-fit) / GBoost (boosting, régresseur-en-classement) — comparer n'isole l'effet de l'architecture qu'à univers, horizon et pondération fixés.

## Références

- Friedman (2001), *Greedy Function Approximation: A Gradient Boosting Machine* — **implémentation de la stratégie** (scikit-learn GBR).
- Chen & Guestrin (2016), *XGBoost: A Scalable Tree Boosting System* — la bibliothèque du carnet QuantBook, dont le projet porte le nom.
- *Hands-On AI Trading* (Jared Broad), Section 06 — ces deux approches dans la construction d'un portefeuille.
- Triptyque : [ML-RandomForest](../ML-RandomForest/README.md) (bagging, sur-ajustement, Mag7) · [ML-SVM](../ML-SVM/README.md) (marge linéaire, sous-ajustement, ETF).

[Retrouver les projets](../README.md) · [Comparer avec la régression Ridge](../ML-Regression/README.md)
