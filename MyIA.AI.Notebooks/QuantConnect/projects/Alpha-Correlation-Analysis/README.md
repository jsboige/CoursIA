# Alpha Correlation Analysis — choisir deux stratégies qui se complètent

[↑ Projets QuantConnect](../README.md) · [Carnet de recherche](quantbook.ipynb) · [Version anglaise](README.en.md)

On cherche à associer deux stratégies à parts égales. Parmi les paires étudiées, l’une cumule la corrélation la plus faible, **0,082**, et le meilleur ratio de Sharpe combiné du tableau, **1,429**. Le carnet la classe troisième. Quelle propriété des deux autres paires mérite de renoncer à une partie du rendement par unité de risque ?

Pour répondre, suivez le même signal de retour à la moyenne, `Mean-Reversion`, dans les trois premières lignes. Il s’agit chaque fois de savoir ce qu’il apporte à sa partenaire au moment où celle-ci perd de l’argent.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Examinez [les trois associations](#résultats--trois-manières-dassocier-le-retour-à-la-moyenne), puis [refaites le classement](#comment-la-protection-change-le-classement). [Les fenêtres de test](#la-stabilité-de-la-paire-au-fil-du-temps) permettent de discuter la stabilité du choix.

## Objectif — passer de deux signaux à deux séries comparables

La question vient des stratégies composites du dépôt ([#140](https://github.com/jsboige/CoursIA/issues/140)), qui associaient des alphas corrélés :

- **TrendWeather** réunit TrendStocks et AllWeather, mais TrendStocks domine. Le Sharpe de 1.155 affiché à l’origine n’est pas mesuré dans ce carnet.
- **FamaFrench et AllWeather** : le balayage des poids s’améliore de façon monotone vers AllWeather seul, donc la jambe factorielle ne diversifie pas.
- **MomentumSector et RegimeSwitching** : les deux deviennent défensives en même temps, au moment du stress.

Ce projet est une recherche analytique : un carnet, sans algorithme de trading.

Un « alpha » désigne ici une règle qui prend position en fonction des prix. Le [carnet](quantbook.ipynb) construit sept séries de rendements journaliers à partir de cours ajustés. Plusieurs règles de tendance observent le même fonds SPY. Même si leurs décisions reposent sur des calculs différents, leur exposition peut devenir très proche. À l’inverse, une règle qui achète après une baisse peut être active quand le suivi de tendance a déjà quitté le marché.

Les sorties enregistrées proviennent de `yfinance` en local. La cellule 6 affiche 18 symboles et 1 258 dates du 2 janvier 2020 au 31 décembre 2024 (2020-01-02 → 2024-12-31). La cellule 20 assemble les rendements, en appliquant les signaux aux variations de prix qui suivent. Ce calcul compare des séries théoriques. Il laisse de côté le passage d’ordres et les frais d’un portefeuille simulé dans LEAN.

## Résultats — trois manières d’associer le retour à la moyenne

Les chiffres de la cellule 32 correspondent à un partage 50/50. Le rendement annualisé est la moyenne journalière multipliée par 252. Le Sharpe rapporte cette moyenne annualisée à la volatilité annuelle, sans déduction de taux sans risque.

| Paire | Rendement combiné (ann.) | Volatilité | Sharpe combiné | Corrélation |
|-------|--------------------------|------------|----------------|-------------|
| EMA-Cross-Tech / Mean-Reversion | 13.93 % | 12.09 % | 1.15 | 0.152 |
| EMA-Cross-SPY / Mean-Reversion | 8.11 % | 7.57 % | 1.07 | 0.128 |
| Momentum-SPY / Mean-Reversion | 9.93 % | 6.95 % | 1.43 | 0.082 |

La première ligne associe le retour à la moyenne à un croisement de moyennes mobiles exponentielles sur des valeurs technologiques. La deuxième reprend le croisement sur SPY. La troisième mesure directement la progression du cours de SPY. C’est elle qui présente la volatilité combinée la plus faible.

Les trois premières paires partagent la même jambe `Mean-Reversion` : le classement désigne d’abord un diversificateur, plus qu’une paire.

### Comment la protection change le classement

Les cellules 22 et 24 classent les relations linéaires entre les séries. La cellule 30 fait intervenir trois critères dans une somme pondérée.

| Part du score | Calcul | Conséquence |
|---|---|---|
| 40 % | Un moins la valeur absolue de la corrélation | Une forte corrélation négative est pénalisée autant qu’une forte corrélation positive. |
| 40 % | Moyenne des écarts de Sharpe retenus par régime de marché, plafonnée à 1. Le détail du calcul figure sous le tableau des régimes. | Les deux valeurs 1,433 et 1,452 rapportent autant de points. |
| 20 % | Rendement moyen annualisé du second signal pendant certaines pertes du premier, borné entre 0 et 1 | Inverser les signaux peut changer le résultat. |

La protection ne tient compte que des jours où la valeur cumulée de la première stratégie est à la fois sous son sommet et sous sa première valeur. Il faut plus de dix jours de ce type. Un zéro peut donc traduire un manque d’observations ou un rendement nul ou négatif de la seconde stratégie sur ces jours.

Avec les chiffres arrondis, `EMA-Cross-Tech` reçoit 0,339 de la corrélation, 0,400 des régimes et 0,140 de la protection. Le score publié atteint **0,880**. Pour `Momentum-SPY`, le gain sur la corrélation ne compense pas une protection mesurée à zéro. Son score et celui du croisement sur SPY s’affichent tous deux à 0,767 après arrondi. La paire de tête doit donc sa place à la protection en baisse (0,702).

<details>
<summary>Retrouver les dix associations de la cellule 34 et vérifier trois intuitions</summary>

`Synergy` mesure l’écart entre le Sharpe du mélange et la moyenne des deux Sharpe individuels. Il est positif pour les dix lignes. `Regime_Div` et `DD_Protection` sont les composantes avant plafonnement.

| # | Paire | Corrélation | Sharpe α₁ | Sharpe α₂ | **Sharpe combiné (50/50)** | Synergy | Regime_Div | DD_Protection |
|---|-------|-------------|-----------|-----------|----------------------------|---------|------------|---------------|
| 1 | EMA-Cross-Tech / Mean-Reversion | **0.152** | 1.015 | 0.796 | **1.153** | 0.247 | 1.433 | 0.702 |
| 2 | EMA-Cross-SPY / Mean-Reversion | **0.128** | 0.855 | 0.796 | **1.071** | 0.245 | 0.828 | 0.436 |
| 3 | **Momentum-SPY / Mean-Reversion** | **0.082** | 1.249 | 0.796 | **1.429** | 0.407 | 1.452 | 0.000 |
| 4 | Dual-Momentum / Mean-Reversion | **0.283** | 0.574 | 0.796 | **0.735** | 0.050 | 1.056 | 0.341 |
| 5 | EMA-Cross-Tech / All-Weather | **0.368** | 1.015 | 0.517 | **1.001** | 0.235 | 1.572 | 0.064 |
| 6 | Momentum-SPY / All-Weather | **0.400** | 1.249 | 0.517 | **1.065** | 0.182 | 1.446 | 0.000 |
| 7 | Mean-Reversion / All-Weather | **0.152** | 0.796 | 0.517 | **0.799** | 0.143 | 0.727 | 0.000 |
| 8 | EMA-Cross-Tech / Dual-Momentum | **0.434** | 1.015 | 0.574 | **0.951** | 0.157 | 1.210 | 0.000 |
| 9 | EMA-Cross-SPY / Dual-Momentum | **0.450** | 0.855 | 0.574 | **0.795** | 0.081 | 1.013 | 0.000 |
| 10 | EMA-Cross-SPY / All-Weather | **0.428** | 0.855 | 0.517 | **0.825** | 0.139 | 0.843 | 0.183 |

La première version de ce README proposait trois paires choisies à la main, sans renvoi aux sorties du carnet. Voici ce qu’elles deviennent sur la fenêtre figée :

| Ligne d’origine | Mesure | Verdict |
|---|---|---|
| EMA-Cross + All-Weather : corrélation ~0.3, Sharpe combiné > 0.8 | Cellule 34, rang 5 : **0.368** et **1.001** | Sharpe vérifié ; corrélation plus proche de 0.4 que de 0.3 |
| Dual-Momentum + Mean-Reversion : corrélation ~0.1, Sharpe combiné > 0.7 | Cellule 34, rang 4 : **0.283** et **0.735** | **Corrélation fausse** (≈ 0.3) ; Sharpe tout juste au-dessus de 0.7 |
| Trend-Following + Mean-Reversion : corrélation ~0.0, Sharpe combiné > 0.6 | Cellule 22 : **0.194** ; cinquième paire la moins corrélée (cellule 24), absente des cellules 30 et 34 | **Faux** : 0.194, pas ~0.0 |

Aucune de ces trois lignes ne désigne la paire de tête du classement.

Associer `All-Weather` et `EMA-Cross-Tech` donne 0,368 de corrélation pour un Sharpe combiné de 1,001. Les deux stratégies `Dual-Momentum` et `Mean-Reversion` affichent 0,283, loin d’une corrélation de 0,1, pour un Sharpe de 0,735. Enfin, la corrélation de `Trend-Following` avec `Mean-Reversion` vaut 0,194 dans la matrice. Cinquième parmi les plus faibles corrélations, cette paire ne figure plus parmi les dix premiers scores.

</details>

<details>
<summary>Examiner les régimes de marché des cellules 26 et 28</summary>

La somme des rendements de SPY sur 60 séances situe la tendance par rapport aux seuils de −5 % et +5 %. La volatilité sur 20 séances est répartie selon ses quantiles à 33 % et 67 %. En baisse très volatile (`Bear-High-Vol`), on dispose de 128 séances. Le retour à la moyenne et l’allocation diversifiée ont tous deux un Sharpe supérieur à 2. La colonne voisine `Bear-Med-Vol` ne comporte que 13 séances. Ses valeurs extrêmes de 4,79 et −4,91 sont particulièrement fragiles : elles ne se lisent pas comme des mesures. Ce qui se lit : `Mean-Reversion` et `All-Weather` tiennent en `Bear-High-Vol`, où les alphas de tendance sur SPY sont à plat ou faibles, et c’est ce qui fait leur valeur de diversificateurs.

| Alpha | Bear-High-Vol | Bear-Med-Vol | Bull-High-Vol | Bull-Low-Vol | Bull-Med-Vol | Sideways-High-Vol | Sideways-Low-Vol | Sideways-Med-Vol |
|-------|---------------|--------------|---------------|--------------|--------------|-------------------|------------------|------------------|
| All-Weather | 2.05 | 4.79 | 2.59 | -0.45 | 0.94 | -1.59 | 0.19 | 0.61 |
| Dual-Momentum | 0.52 | 0.32 | 1.61 | 0.20 | 2.25 | 0.75 | 0.41 | 1.47 |
| EMA-Cross-SPY | 0.00 | 0.00 | 1.95 | 0.76 | 1.10 | 2.57 | 1.27 | 0.13 |
| EMA-Cross-Tech | 1.29 | -4.91 | 1.96 | 1.49 | 0.21 | -0.52 | 1.96 | 1.90 |
| Mean-Reversion | 2.74 | 2.49 | 0.00 | -0.35 | 0.92 | 0.38 | 0.17 | -0.12 |
| Momentum-SPY | 0.52 | -4.40 | 1.90 | 0.76 | 1.42 | 2.14 | 1.02 | 1.56 |
| Trend-Following | 2.22 | 2.10 | 1.75 | 0.76 | 1.46 | 0.38 | 1.18 | 1.07 |

Pour le score, seuls les groupes de plus de dix observations sont examinés. Si les deux Sharpe sont positifs, le programme retient leur écart absolu. Si leurs signes sont opposés, il en retient la moitié. Les autres cas ne contribuent pas à cette moyenne.

</details>

## La stabilité de la paire au fil du temps

La cellule 36 prend la paire arrivée en tête, mesure sa corrélation pendant 252 séances puis calcule sa performance pendant les 63 suivantes. Après chaque test, elle décale le début de la fenêtre de 63 séances. Le Sharpe moyen des tests vaut **0,55**, avec des valeurs allant de **−3,30 à +4,15**. Deux trimestres aussi différents peuvent suivre des périodes de faible corrélation. La paire alterne trimestres très positifs et très négatifs, au rythme des régimes : reprise de 2020-2021, baisse de 2022, hausse de 2023. La corrélation d’apprentissage reste basse sur toute la période, ce qui est le résultat recherché ; la performance, elle, n’est pas stable.

<details>
<summary>Lire les quinze fenêtres de la cellule 36</summary>

Chaque période va du début de l’apprentissage à la fin du test. `Test_Return` exprime en rythme annuel (×252) la moyenne journalière du seul test : ce n’est pas le rendement du trimestre.

| Période | Train_Corr | Test_Return (ann.) | Test_Sharpe |
|---------|-----------|--------------------|-------------|
| 2020-01-02 → 2021-04-01 | 0.196 | -1.6 % | -0.13 |
| 2020-04-02 → 2021-07-01 | 0.071 | +31.6 % | +3.31 |
| 2020-07-02 → 2021-09-30 | 0.082 | +9.3 % | +1.04 |
| 2020-10-01 → 2021-12-30 | 0.130 | +35.5 % | +2.75 |
| 2020-12-31 → 2022-03-31 | 0.121 | -19.4 % | -2.84 |
| 2021-04-05 → 2022-07-01 | 0.080 | -8.1 % | -1.14 |
| 2021-07-02 → 2022-09-30 | 0.059 | -30.9 % | -3.30 |
| 2021-10-01 → 2022-12-30 | 0.034 | -1.4 % | -1.65 |
| 2021-12-31 → 2023-04-03 | 0.012 | +24.7 % | +2.00 |
| 2022-04-01 → 2023-07-05 | 0.010 | +47.0 % | +3.95 |
| 2022-07-05 → 2023-10-03 | 0.022 | -2.3 % | -0.21 |
| 2022-10-03 → 2024-01-03 | 0.031 | -11.5 % | -1.35 |
| 2023-01-03 → 2024-04-04 | 0.017 | +44.2 % | +4.15 |
| 2023-04-04 → 2024-07-05 | 0.022 | +43.1 % | +3.96 |
| 2023-07-06 → 2024-10-03 | 0.141 | -28.0 % | -2.31 |
| **Moyenne** | — | — | **+0.55** |

</details>

La paire a été choisie sur toute la période, tests compris. Ces fenêtres ne sont donc pas hors échantillon pour le choix de la paire, et la moyenne de 0,55 est optimiste. Le test porte en outre sur une seule fenêtre de cinq ans. Les seuils de volatilité utilisent eux aussi l’ensemble des observations. Pour éprouver la règle de choix sur des données encore inconnues, recalculer à chaque étape les seuils et le classement sur les seules 252 séances passées, figer le choix pour les 63 suivantes et répéter l’expérience sur plusieurs cycles de marché.

## Exécution et vérification des données

Depuis la racine du dépôt, avec Jupyter et les dépendances du carnet, écrire une copie exécutée pour pouvoir la comparer aux sorties conservées.

```bash
jupyter nbconvert --execute "MyIA.AI.Notebooks/QuantConnect/projects/Alpha-Correlation-Analysis/quantbook.ipynb" \
  --to notebook --output alpha-rejoue.ipynb --ExecutePreprocessor.timeout=600
```

Vérifier le message `Local environment detected - yfinance will be used for data` dans la cellule 1, puis la plage 2020-01-02 → 2024-12-31 dans la cellule 6. Les tableaux obtenus doivent être identiques à ceux de ce README une fois arrondis : d’une exécution à l’autre, les écarts n’apparaissent qu’au-delà de la troisième décimale. La fenêtre est figée (#21836). Les deux chemins de chargement demandent les mêmes bornes : `qb.History(symbole, début, fin)` côté `QuantBook`, `history(start=..., end=...)` côté `yfinance`. L’ancienne requête `period="5y"` déplaçait la fenêtre à chaque exécution, et les chiffres de ce README avec elle, avec notamment une mesure du 1er juin 2021 au 29 mai 2026.

Dans l’environnement enregistré, `QuantBook()` était indisponible (`NameError`), d’où le repli déclaré sur `yfinance` (#8772, note de la cellule 2). Une reproduction sur QC Cloud avec `qb.History` reste à faire : elle seule donnera des sorties `QuantBook` authentiques. Avec `lean research`, examiner aussi les dernières variations de chaque titre. Si les données locales s’arrêtent avant fin 2024 (#8734), `fillDataForward=True` peut prolonger le dernier cours jusqu’à la date demandée, ce qui dessine une ligne plate (#8719) : lisez la plage de la cellule 6 avant les chiffres.

## Fichiers et prolongements

Le [carnet analytique](quantbook.ipynb) réunit les signaux, les tableaux et les graphiques. Il est la source unique des chiffres de ce README, qui viennent tous de ses sorties :

| Cellule | Contenu |
|---|---|
| 6 et 20 | Chargement des prix, puis séries de rendements des sept alphas |
| 22 et 24 | Matrice de corrélation, paires les moins corrélées |
| 26 et 28 | Régimes de marché, Sharpe par régime |
| 30 et 34 | Score de complémentarité, classement final |
| 32 | Détail des trois paires de tête |
| 36 | Fenêtres glissantes, apprentissage puis test |

Suivi : #140 (combinaisons d’alphas), #21836 (carnets à fenêtre glissante), #1621 (écarts entre la prose et les mesures du dépôt).

 Pour passer des rendements combinés à des positions, étudiez ensuite [deux stratégies qui demandent le même fonds](../Framework_Composite_MomentumRegime/README.md), [une poche factorielle qui peut rester vide](../Framework_Composite_FamaFrenchAllWeather/README.md) et [la sélection d’actions de TrendWeather](../Framework_Composite_TrendWeather/README.md).
