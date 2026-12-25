# TrendWeather — du signal de tendance au poids d’une action

[↑ Projets QuantConnect](../README.md) · [Carnet de recherche](quantbook.ipynb) · [Univers reconstruit chaque mois](../TrendWeatherPointInTime/README.md) · [Version anglaise](README.en.md) · [Version française antérieure](README.fr.md)

Quinze actions sont candidates. Deux seulement passent les filtres de tendance. Si la première progresse de 12 % en trois mois et la seconde de 8 %, quelle part du portefeuille revient à chacune ?

Dans la simulation principale, elles reçoivent **45 % et 30 % du capital**. Le quart restant finance quatre fonds diversifiés. Dans le carnet de recherche, les mêmes deux actions se partageraient à égalité la moitié du portefeuille. Pour interpréter une courbe de performance, il faut d’abord retrouver laquelle de ces décisions l’a produite.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Reconstituez [les deux budgets](#objectif--passer-des-prix-aux-positions), comparez [les allocations simulées](#mesures--faire-varier-la-part-des-actions) et examinez [les trois titres du carnet](#ce-que-montre-le-carnet). L’étape suivante consiste à se demander quels titres on pouvait choisir à l’époque.

## Objectif — passer des prix aux positions

[`main.py`](main.py), classe `FrameworkCompositeStrategy` dans sa version 1.5, fixe une liste de quinze grandes capitalisations américaines. On y trouve AAPL, MSFT, GOOGL, AMZN, NVDA, JPM, V, MA, UNH, JNJ, XOM, CVX, HD, PG et KO. Chaque mois, [`TrendStocksAlpha`](alpha_models.py) évalue deux conditions pour les titres dont les indicateurs sont prêts.

1. Le cours doit dépasser sa moyenne mobile simple sur 200 séances. Cette condition situe le prix par rapport à sa tendance longue.
2. La moyenne mobile exponentielle sur 20 séances doit dépasser celle sur 50 séances. Les observations récentes pèsent davantage dans la première.

Le modèle attribue aux actions retenues un poids proportionnel à leur variation sur 63 séances, avec un plancher de 0,001. Dans l’exemple, les deux scores totalisent 0,20. La première action représente 0,12 / 0,20, soit 60 % de la poche de tendance. À raison de 75 % du capital pour cette poche, sa cible vaut 45 %. Une action évaluable qui échoue à l’un des filtres reçoit un signal de sortie. Si aucune ne passe, le budget de tendance peut rester en espèces.

La seconde poche, [AllWeather](../AllWeather/README.md), répartit les 25 % restants entre SPY, IEF, GLD et XLP à raison de 30 %, 30 %, 30 % et 10 %. Les cibles dans le portefeuille entier valent donc 7,5 %, 7,5 %, 7,5 % et 2,5 %. Le [constructeur de portefeuille](../SharedPCM/pouches_pcm.py), classe `MultiStrategyPouchesPCM`, applique les deux budgets à des ensembles de titres disjoints.

## Mesures — faire varier la part des actions

Le [balayage du 9 novembre 2026](https://github.com/jsboige/CoursIA/issues/25533), issue #25533, porte sur les simulations QuantConnect du 1er janvier 2015 au 31 décembre 2025. Le projet `38458884` et le témoin SPY `39161857` ont le même capital initial de 100 000 et les mêmes frais IBKR. T désigne la poche de tendance, AW la poche diversifiée. Le CAGR est la croissance annuelle composée, le PSR le ratio de Sharpe probabiliste.

| Allocation | Sharpe | CAGR | Pire baisse | Bêta | Volatilité annuelle | PSR |
|---|---|---|---|---|---|---|
| T60 / AW40 | 1,120 | 23,4 % | 24,5 % | 0,683 | 0,127 | 53,5 % |
| T65 / AW35 | 1,131 | 24,7 % | 25,6 % | 0,711 | 0,134 | 54,5 % |
| T70 / AW30 | 1,140 | 25,9 % | 26,6 % | 0,740 | 0,140 | 55,2 % |
| **T75 / AW25 (défaut)** | **1,148** | **27,1 %** | **27,6 %** | **0,769** | **0,148** | **55,7 %** |
| T80 / AW20 | 1,156 | 28,4 % | 28,7 % | 0,798 | 0,155 | 56,1 % |
| SPY détenu (témoin, même fenêtre 2015-01-01 → 2025-12-31) | 0,537 | 13,4 % | 33,5 % | 0,994 | 0,147 | 2,5 % |

À 75 %, la volatilité annuelle est voisine de celle de SPY, 14,8 % contre 14,7 %. À volatilité égale, la composite rend 27,1 % par an contre 13,4 % pour SPY détenu, pour une pire baisse de 27,6 % contre 33,5 %. En parcourant le tableau de 60 % à 80 %, chaque hausse de cinq points de la part de tendance ajoute en moyenne environ 0,009 de Sharpe, 1,1 point de pire baisse et 0,029 de bêta. Même à 80 %, le bêta reste juste sous 0,80. La progression continue sur la plage observée. Le choix de 75 % traduit donc un compromis de risque. La docstring d’origine justifiait ce choix par un bêta qui dépasserait 0,80 au-delà ; la mesure ne le confirme pas.

### Qui pouvait connaître la liste en 2015 ?

Les quinze titres ont été choisis en 2026. Le lecteur qui remonte en 2018 sait déjà que NVDA fait partie de la sélection. À lui seul, ce titre représente 49 % du résultat des positions clôturées de la poche de tendance dans la comparaison à liste fixe. Le balayage d’allocation ne corrige pas cette lecture du futur, et le verdict contre SPY détenu et le 60/40 reste `NO BEATS`.

Le [projet à univers daté](../TrendWeatherPointInTime/README.md#résultats) reconstruit chaque mois la liste des quinze premières capitalisations alors connues. Dans sa comparaison initiale du 1er janvier 2018 au 25 septembre 2026, le Sharpe recalculé à taux nul passe de 1,22 à 1,05, soit un écart de 0,18 avant arrondi des deux valeurs. Cet écart reste incertain. Face à SPY et au portefeuille 60/40, les écarts de l’univers daté sont positifs sur l’ensemble de la période mais négatifs de 2024 à septembre 2026. Le test annoncé conclut à `NO BEATS` (p corrigée de Holm de 0,31). Ce verdict était inscrit avant la mesure. Un rejeu ultérieur de l’univers daté a donné des chiffres différents.

Ces mesures portent sur une autre période et une autre convention de Sharpe que le tableau. La [simulation à liste fixe du 6 octobre](https://github.com/jsboige/CoursIA/issues/19393), issue #19393 avec `universe=fixed`, sur 2015–2025 retrouve bien le Sharpe QC de 1,15, une croissance de 27,1 % et une pire baisse de 27,6 %. Son PSR est de 55,7 %. L’ancienne valeur de 77,9 % ne se retrouve pas sur cette exécution. L’hypothèse d’un Sharpe effectif de 0,6 à 0,9, que ce README avançait auparavant, est réfutée.

## Ce que montre le carnet

Dans [`quantbook.ipynb`](quantbook.ipynb), la sortie `In [2]` donne 3 057 dates du 2 janvier 2014 au 27 février 2026 et trois colonnes, **AAPL, GOOGL et SPY**. La préparation des indicateurs commence en 2014, la simulation en 2015. Les poids des fonds disponibles sont renormalisés. Toute la composante AllWeather se retrouve donc sur SPY. La composante tendance se réduit à deux actions équipondérées quand elles sont toutes deux éligibles.

La construction hebdomadaire 50/50 de `In [4]` laisse en moyenne 23,3 % du capital en espèces. Sans frais, `In [5]` affiche une croissance de 10,88 %, une volatilité de 13,06 %, un Sharpe de 0,680, une pire baisse de 23,53 % et une valeur finale de 316 435. Avec des frais de cinq points de base, `In [11]` donne un Sharpe de 0,674 en rythme hebdomadaire et 1,064 en rythme mensuel : un rééquilibrage moins fréquent réduit la rotation et laisse courir les tendances. Cette comparaison porte sur les trois titres effectivement chargés, et ses chiffres ne se comparent pas au tableau du balayage : le carnet applique une autre construction, avec des poids égaux entre titres haussiers dans `build_composite_weights`.

<details>
<summary>Examiner les plages de résultats et le déclenchement du seuil de vente</summary>

Les plages suivantes donnent les extrêmes observés pour chaque indicateur. Ils peuvent provenir de réglages différents.

| Cellule | Variante | Sharpe | CAGR | Pire baisse |
|---|---|---:|---:|---:|
| `In [8]` | De 0 % à 100 % de tendance par pas de dix points, sans 75 % | 0,382 à 0,738 | 7,22 à 14,02 % | −33,72 à −17,29 % |
| `In [9]` | Sans seuil ou avec seuil de vente de 5 % à 20 % | 0,684 à 2,124 | 10,93 à 21,29 % | −23,53 à −4,86 % |
| `In [11]` | Une semaine, deux semaines ou un mois, avec et sans frais | 0,619 à 1,070 | 9,92 à 16,13 % | −23,94 à −23,53 % |
| `In [12]` | De 30 % à 70 % de tendance, trois fréquences, cinq points de base de frais | 0,544 à 1,239 | 8,90 à 19,60 % | −27,88 à −19,43 % |

Le Sharpe de 2,124 au seuil de 5 % invite à relire `simulate_with_trailing_stop`. Le rendement du jour sert à détecter une baisse depuis le sommet. Le code peut alors annuler le poids du titre **pour ce même jour** avant de multiplier les poids par les rendements. La perte qui déclenche la sortie peut ainsi disparaître du portefeuille. On peut le vérifier avec une position de 100 000 sur un seul titre et une baisse de 6 % le deuxième jour. Avec un seuil de 5 %, la fonction conserve 100 000 ce soir-là. Avec un seuil de 10 %, elle affiche 94 000. Pour tester une vente réalisable, conserver la perte déjà subie et appliquer la décision au premier cours d’exécution disponible.

</details>

## Exécution

Avec [LEAN configuré](../../GETTING-STARTED.md), ouvrir la recherche ou lancer l’algorithme depuis la racine du dépôt.

```bash
lean research "MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_TrendWeather" --notebook quantbook.ipynb
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_TrendWeather"
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_TrendWeather" --parameter trend_alloc 0.6
```

Le premier test de marché prend `trend_alloc=0.75`, le suivant 0,60. AllWeather reçoit le complément. Le journal rapporte les deux parts. Les signaux sont mensuels, le constructeur est réglé à 31 jours et les indicateurs disposent de 270 séances de préparation. L’exécution est immédiate, sans modèle supplémentaire de réduction du risque. Le paramètre `trend_alloc` se règle à chaque simulation, dans les paramètres du projet ou par l’argument `parameters` de l’API.

## Fichiers et contrôles de reproduction

Sur le Cloud, joindre [SharedPCM](../SharedPCM/README.md) comme bibliothèque au projet contenant [`main.py`](main.py) et [`alpha_models.py`](alpha_models.py). Cette bibliothèque est la première brique de la ligue de stratégies (#19821) : elle n’est écrite qu’en un seul endroit et importée par tous les composites. Le [script de recherche local](iter4_research.py) explore une grille de 5 × 5 × 3 réglages avec `yfinance`. Sa liste inclut META et TSLA à la place de CVX et KO. Elle couvre 2014–2026. Le script avertit lui-même (`iter4_research.py:176`) que son estimation du Sharpe peut atteindre deux à trois fois le résultat Cloud. Ce facteur ne constitue pas une règle de conversion.

<details>
<summary>Vérifier le réglage par défaut et le passage au constructeur partagé</summary>

Sans paramètre, la simulation retrouve les 27 statistiques du réglage T75. Les [identifiants des simulations](https://github.com/jsboige/CoursIA/pull/25541), consignés dans la PR #25541, permettent de situer les mesures par rapport à l’annonce du 9 mars 2026 (`fa122ae7e`, de 0,622 en version 1.0 à 1,155 en version 1.5). À l’époque, aucune date de fin n’était fixée. Les écarts de 0,007 à 0,010 sur le Sharpe et de 0,3 à 0,4 point sur la croissance pourraient venir de cette borne variable. La pire baisse diffère d’au plus 0,1 point. L’effet isolé de la date reste à mesurer. Avant la mesure de #19393 et ce balayage, ce README tenait le Sharpe 1,155 de la docstring pour une affirmation que rien ne permettait de reproduire dans le dépôt (drainage #9434, épique #1621).

Depuis #21134, `main.py` importe `MultiStrategyPouchesPCM` de `SharedPCM/pouches_pcm.py` au lieu d’une copie locale `portfolio_construction.py`. Le [contrôle du 26 octobre 2026](https://github.com/jsboige/CoursIA/issues/20188) met en regard `54f9b9eec1` avec le module partagé et le même projet avec la copie de `portfolio_construction.py` issue de `777f502a2a^`, sans les deux arguments `additive=True` et `algorithm=self`.

| | A (module partagé) | B (ancienne copie) |
|---|---|---|
| Ordres | 2 094 | 2 094 |
| Valeurs relevées | 4 410 | 4 410 |
| Dernière valeur relevée | 1 408 249,00 | 1 408 249,00 |
| Sharpe (QC) | 1,148 | 1,148 |
| CAGR | 27,121 % | 27,121 % |
| Pire baisse | 27,6 % | 27,6 % |

L’instrumentation ne passe aucun ordre : elle relève la valeur du portefeuille chaque jour à minuit et calcule en fin de simulation une empreinte SHA-256 par année des ordres (identifiant, date, titre, quantité, statut, prix) et des valeurs relevées. Les relevés à minuit incluent la préparation. Les empreintes annuelles coïncident pour les ordres (12 sur 12) et les valeurs (13 sur 13). Les 27 statistiques QC sont identiques. Les traces `QC-traces/20188-nr/` sont conservées hors dépôt.

</details>
