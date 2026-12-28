# Multi-Layer-EMA — faut-il pouvoir vendre quand les achats sont suspendus ?

[↑ Projets QuantConnect](../README.md) · [Programme LEAN](main.py) · [Recherche sur les cryptomonnaies](research.ipynb) · [Expérience sur fonds indiciels](quantbook.ipynb)

Une position achetée à 100 monte à 110. Le seuil de vente qui suit la hausse atteint 101,20. À la clôture suivante, le prix revient à 100, au moment précis où les variations du bitcoin deviennent assez fortes pour interdire de nouveaux achats. La stratégie vend-elle ?

La réponse dépend de l’endroit où le programme s’arrête. Si le filtre interrompt toute la séance, le prix passe sous le seuil sans provoquer de vente. Si le filtre ne porte que sur les entrées, la stratégie demande la liquidation. **Un seul retour anticipé dans la fonction change ce que mesure la simulation.**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Refaites le calcul du seuil](#objectif--suivre-une-position-déjà-ouverte), puis [comptez les sorties suspendues](#résultats--les-jours-où-la-surveillance-sarrêtait). Une [seconde expérience](#mesures--deux-façons-de-définir-une-journée-agitée) examine ce que signifie ici une volatilité de 60 %.

## Objectif — suivre une position déjà ouverte

Le portefeuille suit BTCUSDT, ETHUSDT et LTCUSDT en données quotidiennes. Malgré le nom du dossier, le programme n’est pas un alignement de moyennes exponentielles sur actions américaines : c’est une stratégie crypto à plusieurs indicateurs, portée par la classe `OptimizedCryptoAlgorithm`. Chaque paire peut recevoir 70 % du capital divisés par trois, soit environ 23,3 %. Une seule position ne mobilise donc pas à elle seule tout le budget. Les trois décisions d’entrée partagent un filtre calculé sur BTC.

Quand le filtre autorise les achats, le programme vérifie trois conditions sur la paire considérée. La moyenne mobile exponentielle rapide (10 périodes) dépasse la lente (50). L’indice de force relative (RSI sur 14 périodes) est strictement compris entre 30 et 75. Le prix reste sous la bande supérieure de Bollinger, calculée sur 20 périodes à deux écarts types de la moyenne.

Le seuil initial vaut 88 % du prix d’entrée. Pour une ligne détenue, le programme conserve le plus élevé du seuil précédent et de 92 % du nouveau cours. À 110, il monte donc à 101,20. À 100, il ne redescend pas. Le programme demande la vente si le prix est strictement inférieur à ce seuil. Il examine ensuite la prise de bénéfice au-dessus de 125 % du prix d’entrée, puis la sortie lorsque la moyenne rapide passe sous la lente **et** que le RSI dépasse 75.

Dans [`OnData`](main.py), comparer les deux réglages de `gate`. En mode `legacy`, un jour de filtre actif, le programme compte les clôtures sous le seuil puis quitte la fonction. Avec `entries`, valeur par défaut, il passe dans la boucle des positions. Les achats sont bloqués et la surveillance des sorties continue. Un `return` en tête de `OnData` saute toute la gestion des positions, pas seulement les entrées ; le compteur `suspended_breaches` mesure ce que la version d’origine laissait passer. Avec `gate=legacy`, le code d’origine est gardé à l’identique. La décision (moyennes 10/50, RSI, Bollinger, seuils, ventes et allocation 0,7/3) ne change pas, et aucun paramètre n’a été re-réglé.

## Résultats — les jours où la surveillance s’arrêtait

Le 30 octobre 2026, huit simulations QC ont confronté ces deux règles aux témoins détenus. Le protocole en a été écrit dans #23460 avant les simulations ; les huit ont été lues à `completed: true`, avec un même code vérifié par empreinte. La période w1 reprend les années de réglage, de 2018 à 2024. La période w2 commence en 2025 et va jusqu’au 1ᵉʳ juillet 2026.

| Fenêtre | Bras | Jours de filtre actif | dont avec une ligne détenue | Clôtures sous le stop sans sortie | Sorties sur stop | Dépassement max au déclenchement |
|---|---|---|---|---|---|---|
| w1 | `legacy` | 1603 | 1206 | 699 | 69 | 22,9 % |
| w1 | `entries` | 1603 | 176 | 0 | 78 (dont 36 un jour de filtre) | 18,3 % |
| w2 | `legacy` | 186 | 38 | 61 | 29 | 19,7 % |
| w2 | `entries` | 186 | 5 | 0 | 29 (dont 4 un jour de filtre) | 16,4 % |

Le filtre est actif 1 603 jours sur les 2 557 de w1. L’ancienne version conserve des positions sans les surveiller pendant 1 206 jours. Les 699 franchissements sans vente se comptent par position et par jour. Une même position peut donc en produire plusieurs.

Avec les sorties rétablies, la pire baisse de w1 passe de 57,1 % à 37,3 %, la croissance annualisée de 24,99 % à 8,30 %. Même surveillée chaque jour, une position peut clôturer très en dessous de son seuil. Le plus grand dépassement observé au déclenchement atteint 18,3 % avec `entries`. Ces sauts de prix n’expliquent pas la pire baisse de 57 % de la version d’origine : elle venait surtout des sorties suspendues.

<details>
<summary>Comparer les deux programmes, BTC seul et le panier détenu</summary>

Le témoin `btc` vise 98 % du portefeuille sur BTC. Le témoin `ew70` vise un tiers de 70 % sur chaque paire. Les deux attendent des données sur les trois actifs avant leur achat initial.

| Fenêtre | Bras | Sharpe QC | CAGR | Drawdown max | PSR |
|---|---|---|---|---|---|
| w1 2018-2024 | `legacy` (publié) | 0.798 | 24.99 % | 57.1 % | 19.2 % |
| w1 | `entries` (corrigé) | 0.415 | 8.30 % | 37.3 % | 5.2 % |
| w1 | `btc` détenu | 1.075 | 39.28 % | 76.4 % | 30.4 % |
| w1 | `ew70` détenu | 0.717 | 22.09 % | 71.2 % | 14.5 % |
| w2 2025 → 2026-07-01 | `legacy` | -0.636 | -10.73 % | 29.7 % | 1.9 % |
| w2 | `entries` | -0.572 | -8.79 % | 29.8 % | 2.3 % |
| w2 | `btc` détenu | -0.489 | -24.31 % | 52.0 % | 3.1 % |
| w2 | `ew70` détenu | -0.604 | -23.62 % | 47.0 % | 2.1 % |

Pour les [tests de significativité](../Paradox46Benchmarks/significance.py), le Sharpe est recalculé à taux nul avec une annualisation en racine de 252. La correction de Holm regroupe les comparaisons aux deux témoins. La comparaison à `legacy` est un diagnostic séparé. Les PSR du tableau se lisent contre un Sharpe de 1 : 19,2 % publié et 5,2 % corrigé sont les probabilités que le vrai Sharpe dépasse 1. Aucun des deux n’atteint 50 %, valeur que prend le PSR quand le Sharpe estimé égale cette référence de 1 ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)).

| Fenêtre | `entries` contre | Sharpe `entries` / bras | p Holm Ledoit-Wolf | p Holm bootstrap |
|---|---|---|---|---|
| w1 | `btc` | 0.46 / 0.72 | 1.0 | 1.0 |
| w1 | `ew70` | 0.46 / 0.55 | 1.0 | 1.0 |
| w1 | `legacy` (diagnostic) | 0.46 / 0.62 | 1.0 | 1.0 |
| w2 | `btc` | -0.31 / -0.42 | 1.0 | 1.0 |
| w2 | `ew70` | -0.31 / -0.50 | 1.0 | 1.0 |
| w2 | `legacy` (diagnostic) | -0.31 / -0.38 | 1.0 | 1.0 |

Sur w2, le Sharpe à taux nul de `entries` dépasse celui de BTC (−0,31 contre −0,42), sans écart significatif. Le résultat est `INCONCLUSIVE` sur cette échelle. QC déduit un taux sans risque et inverse le classement (−0,572 contre −0,489), ce qui donnerait `NO BEATS`. Le protocole ne précisait pas quelle convention appliquer à cette décision. Aucune des deux lectures n’établit une supériorité. Sur w2, la stratégie perd moins que BTC détenu en croissance annualisée (−8,79 % contre −24,31 %), avec une pire baisse de 29,8 % contre 52,0 %. Sur w1, prise à titre indicatif puisque les paramètres y ont été réglés, la stratégie corrigée reste sous BTC détenu et sous le panier détenu, sans écart significatif ; la version publiée était déjà sous BTC détenu (Sharpe 0,798 contre 1,075).

</details>

<details>
<summary>Identifier la version qui produisait 24,99 % par an</summary>

La simulation de confirmation du 6 août 2026 sur le projet `28433748` reproduit la règle qui suspendait aussi les sorties.

| Métrique | Publication | Confirmation du 6 août |
|----------|--------|------------------------------|
| Sharpe ratio | 0.798 | **0.799** |
| CAGR | 24.99 % | **24.99 %** |
| Drawdown max | 57.1 % | **57.1 %** |
| Ordres exécutés | 196 | **196** |
| PSR | — | **19.26 %** |
| Rendement total net | — | 377.4 % |

La proximité des résultats montre que l’on sait reproduire le comportement de la version initiale. La vérification des prix sous le seuil révèle ce que cette version laissait passer. Un chiffre reproductible n’est pas pour autant un chiffre juste : le Sharpe de 0,798 se reproduit au centième, mais il mesurait un code qui ne surveillait pas ses positions, alors que le README d’alors affirmait que la stratégie sortait des krachs grâce au filtre ATR.

</details>

Il ne faut pas présenter la croissance annualisée publiée comme de l’alpha : elle mesurait une stratégie qui gardait ses lignes sans surveillance pendant 1 206 jours de filtre actif, soit 47 % des jours de w1. La stratégie corrigée ne bat ni BTC ni le panier détenus sur aucune des deux fenêtres. Sur w1, la pire baisse est le seul point où elle fait mieux que BTC détenu (37,3 % contre 76,4 %), au prix des deux tiers de la croissance annualisée.

## Mesures — deux façons de définir une journée agitée

Le filtre `atr` prend la moyenne sur 14 jours des amplitudes vraies, qui tiennent compte du plus haut, du plus bas et de la clôture précédente. Il divise cette amplitude par le cours de BTC et multiplie le résultat par √252. Pour une amplitude moyenne de 5 et un prix de 100, le résultat approche 79,4 %. Le seuil de 60 % est dépassé.

Le filtre `std` calcule l’écart type de 30 rendements logarithmiques à partir de 31 clôtures et l’annualise avec √365, puisque ces actifs cotent tous les jours. Les deux nombres ne mesurent pas la même propriété. Une journée de fortes oscillations peut finir au cours de la veille. Pour une marche aléatoire sans mémoire, l’amplitude vraie moyenne vaut environ 1,6 fois l’écart type journalier. Le seuil de 60 % du filtre `atr` correspond donc à une volatilité bien plus basse que celle qu’il annonce, d’où ses 1 603 jours de filtre actif sur w1.

**Quelle mesure retenir sur une nouvelle période ?** La comparaison du 24 novembre 2026 conserve `gate=entries`. Sur la période de découverte D, du 1ᵉʳ janvier 2018 au 31 décembre 2022, elle sélectionne le meilleur Sharpe QC de `std` parmi les seuils de 60 %, 80 % et 100 %. Elle fixe ce choix avant de lire la période de contrôle C, du 1ᵉʳ janvier 2023 au 1ᵉʳ juillet 2026. Le protocole, avec ses deux prédictions P1 et P2, est publié sur #28409 avant le premier backtest.

Le seuil de 100 % arrive premier sur D avec un Sharpe QC de 1,041. **Il ne s’active jamais sur C.** Les 244 ordres coïncident alors avec ceux de la variante sans filtre. Le Sharpe vaut −0,152 contre 0,011 pour `atr`. La différence de −0,163 dépasse en défaveur de `std` la marge de 0,10 fixée pour cette expérience. Le verdict `NO BEATS` repose ici sur une marge de comparaison, sans test de significativité. Le seuil retenu ne se déclenche jamais sur C : la volatilité de BTC sur 30 jours n’y dépasse pas 100 %, et le bras `std` se confond avec `off`, ordre pour ordre.

<details>
<summary>Lire les douze mesures du projet 38654913</summary>

| Fenêtre | Bras | Sharpe QC | CAGR | Drawdown max | PSR | Ordres | Jours de filtre actif |
|---|---|---|---|---|---|---|---|
| D 2018-2022 | `atr` 0,60 | 0.370 | 6.22 % | 28.4 % | 7.3 % | 109 | 1302 |
| D | `off` | 0.905 | 24.59 % | 40.7 % | 31.4 % | 425 | 0 |
| D | `std` 0,60 | 0.414 | 8.13 % | 39.8 % | 8.7 % | 195 | 977 |
| D | `std` 0,80 | 0.996 | 25.40 % | 38.9 % | 37.8 % | 343 | 379 |
| D | `std` 1,00 | **1.041** | 28.37 % | 38.7 % | 40.0 % | 395 | 140 |
| D | `btc` détenu | 0.602 | 12.59 % | 76.4 % | 13.3 % | — | — |
| D | `ew70` détenu | 0.365 | 4.62 % | 71.2 % | 6.8 % | — | — |
| C 2023 → 2026-07-01 | `atr` 0,60 | **0.011** | 2.90 % | 29.8 % | 3.1 % | 174 | 487 |
| C | `off` | -0.152 | -1.71 % | 33.1 % | 1.5 % | 244 | 0 |
| C | `std` 1,00 (θ\*) | **-0.152** | -1.71 % | 33.1 % | 1.5 % | 244 | 0 |
| C | `btc` détenu | 1.208 | 44.57 % | 52.8 % | 44.1 % | — | — |
| C | `ew70` détenu | 0.498 | 15.06 % | 53.7 % | 14.3 % | — | — |

Sur D, le seuil `std` à 80 % bloque 379 jours contre 1 302 pour `atr`, comme prévu (P1). Le filtre `atr` réduit les frais à 3,6 % du capital initial contre 22,5 % sans filtre et le dépassement maximal du seuil de vente à 18,3 % contre 42,2 %. En revanche, la prévision d’un écart inférieur à 0,10 entre `off` et `atr` sur C ne se vérifie pas (P2) : le filtre `atr` y améliore le Sharpe QC de 0,163 par rapport à `off`, il sert, contrairement à ce qui était attendu.

Les douze mesures ont été lues à `completed: true`, avec la même compilation et un code vérifié par empreinte. Sur D, `std` à 80 % ou 100 % bat BTC détenu en Sharpe QC (environ 1,0 contre 0,60) avec une perte maximale proche de la moitié de la sienne, mais ce gain tient aux années 2018-2022 : sur C, la stratégie, filtrée ou non, reste loin sous BTC et le panier détenus. Le filtre `atr` échange de la croissance contre de la perte maximale : 6,22 % contre 24,59 % par an, pour 28,4 % contre 40,7 % de baisse maximale.

</details>

La leçon de méthode : un seuil choisi sur une fenêtre agitée ne dit rien d’une fenêtre plus calme. Sans la période de contrôle, `std` à 100 % serait passé pour un filtre près de trois fois supérieur à l’original en Sharpe (1,041 contre 0,370 sur D).

## Fichiers — choisir le bon carnet

Dans [la recherche sur BTC, ETH et LTC](research.ipynb), commencer par la comparaison des mesures sur 2020–2025. Le filtre initial bloque 59,6 % des jours. L’écart type du carnet porte ici sur **20 jours**, contre 30 dans le programme. Dans la simulation simplifiée, les moyennes 5/100, premières sur 2020–2022, passent au rang 18 sur 36 sur 2023–2025. Le couple 10/50 arrive alors au rang 13. La comparaison finale montre aussi la dispersion entre les trois paires.

[QuantBook](quantbook.ipynb) travaille sur SPY, QQQ et IWM, du 4 janvier 2010 au 31 décembre 2025. Son Sharpe de 0,254 avec cinq points de base de frais concerne ces fonds de substitution. Le dossier contient également [une figure d’analyse](ml_ema_analysis.png) et une [présentation anglaise antérieure](README.en.md).

## Exécution

Après [configuration de LEAN](../../GETTING-STARTED.md) et des données, lancer le [projet](config.json) depuis la racine.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Multi-Layer-EMA"
```

Le compte au comptant est libellé en USDT et initialisé à 100 000. Commencer par `mode=strategy` avec `start_date=2018-01-01` et `end_date=2024-12-31`. Modifier uniquement `gate` pour reproduire la première comparaison. Garder ensuite `entries` et faire varier `vol` (`atr`, `std`, `off`) et `vol_threshold` (`0.60` par défaut). Laisser `fastPeriod` et `slowPeriod` à 10 et 50. Les modes `btc` et `ew70` servent de témoins détenus.

Rapprocher le graphique `shadow` (#18923) des compteurs `gate_days` et `gate_days_invested`. Comparer `suspended_breaches`, `stop_exits` et `gate_stop_exits`, puis examiner `max_stop_overshoot` pour mesurer la distance entre le seuil et la clôture de déclenchement.

## Références

Dans [EMA-Cross-Crypto](../EMA-Cross-Crypto/README.md), un autre mécanisme limite l’effet de la sortie. La même tendance peut autoriser un nouvel achat dès la clôture suivante.
