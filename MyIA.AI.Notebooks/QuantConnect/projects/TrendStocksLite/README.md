# TrendStocksLite — combien reste-t-il en espèces le lundi ?

[↑ Projets QuantConnect](../README.md) · [Carnet de recherche](research.ipynb) · [Version à signaux séparés](../TrendStocks-Alpha/README.md)

Sur quinze actions suivies, deux seulement sont en hausse selon les critères du modèle. Que fait le programme des treize parts qui auraient pu revenir aux autres ? Il partage **tout le capital entre les deux actions retenues**. Si une seule passe encore les filtres la semaine suivante, elle peut recevoir la totalité du portefeuille.

Ce choix concentre le risque précisément quand les tendances favorables se raréfient. Pour juger la règle, on peut comparer le portefeuille à un indice large, à une allocation associant actions et obligations, puis aux quinze actions elles-mêmes. Chacune de ces comparaisons pose une question différente.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [la décision du lundi](#objectif--refaire-la-décision-du-lundi), puis examinez [le rôle des témoins](#résultats--changer-de-témoin). Le [carnet](#fichiers--explorer-les-paramètres) permet de faire varier les moyennes et le rythme des décisions.

## Objectif — refaire la décision du lundi

[`main.py`](main.py) suit AAPL, MSFT, GOOGL, AMZN, NVDA, JPM, V, MA, UNH, JNJ, XOM, CVX, HD, PG et KO. Le lundi, trente minutes après l’ouverture de SPY, la fonction `rebalance` examine les titres dont la moyenne longue est prête et dont le prix est positif.

- Le cours doit dépasser la moyenne mobile simple des 200 dernières séances (SMA200).
- La moyenne mobile exponentielle sur 20 séances doit dépasser celle sur 50 séances (EMA20 et EMA50). Seul l’ordre des deux moyennes intervient. Le programme ne calcule pas leur pente.

| Titre fictif | Cours | SMA200 | EMA20 | EMA50 | Décision |
|---|---:|---:|---:|---:|---|
| A | 120 | 100 | 110 | 104 | Retenu |
| B | 120 | 100 | 105 | 104 | Retenu |
| C | 100 | 100 | 110 | 104 | Écarté dès le premier filtre |

Supposons que les autres titres soient déjà écartés. Le programme liquide les positions exclues et vise 50 % sur A et B. Si l’EMA20 de B revient à 104, l’égalité l’écarte et la cible de A passe à 100 %. Si, de plus, A tombe à 99, le programme liquide tout. La [version TrendStocks-Alpha](../TrendStocks-Alpha/README.md) emploie la même liste et les mêmes filtres, mais transmet les décisions à un constructeur de portefeuille distinct.

### De la cible à l’exposition observée

Le compte sur marge démarre avec 100 000. Les cibles d’achat totalisent 100 % quand la sélection est non vide. L’exposition effectivement relevée a atteint 1,042 en avril 2020 et dépassé 1 sur 203 des 3 654 points du graphique quotidien. Sur la période suivante, elle a culminé à 1,023 en avril 2025 et dépassé 1 sur 14 points sur 569. Les ordres observés partaient à 10 h, heure de New York.

## Résultats — changer de témoin

Le protocole #21594 a été écrit avant le premier backtest, sur le modèle de #21329. Les deux témoins du verdict tournent dans le même algorithme et sous le même modèle de courtage que la stratégie ; le troisième, `ew15`, ne sert qu'au diagnostic. La règle écrite avant la mesure est : `BEATS` si l'écart de Sharpe Ledoit-Wolf corrigé par Holm est positif et inférieur à 0,05 contre les deux témoins ; `NO BEATS` si le Sharpe de la stratégie est inférieur à celui de SPY ; `INCONCLUSIVE` dans tous les autres cas. La [comparaison du 20 octobre 2026](https://github.com/jsboige/CoursIA/issues/21594) utilise les valeurs du portefeuille relevées à chaque ouverture de SPY. Le ratio de Sharpe est recalculé à taux sans risque nul. Les deux témoins du test détiennent respectivement SPY seul et un portefeuille à 60 % de SPY et 40 % de BND.

| Fenêtre | Séances | Sharpe stratégie (taux nul) | SPY détenu (taux nul) | 60/40 (taux nul) | p Holm (Ledoit-Wolf, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| Codée, 2015-01-02 → 2024-12-31 | 2516 | 1,217 | 0,786 | 0,802 | 0,0276 / 0,0575 | **INCONCLUSIVE** |
| Hors échantillon, 2025-01-02 → 2026-07-22 | 388 | −0,120 | 1,063 | 1,180 | 0,71 / 0,71 | **NO BEATS** |

La règle annoncée exige une avance significative face **aux deux témoins**, avec une valeur de p corrigée inférieure à 0,05 au test de Ledoit-Wolf. Sur la première période, le premier seuil est franchi et le second manqué de peu. Le résultat reste donc indécis. Sur la période suivante, le Sharpe de la stratégie passe sous celui de SPY. C’est le critère de `NO BEATS`. Aucun écart n’y est significatif. La demande allait jusqu’au 20 octobre 2026, mais le service limitait l’historique aux données antérieures d’environ 90 jours. Les 388 séances disponibles réduisent la puissance du test. Aucun paramètre n’a été réglé sur cette période hors échantillon.

### Que reste-t-il de l’avance sans les filtres ?

Le mode `ew15` détient les quinze titres à parts égales. Il donne 1,168 sur la première période, déjà bien au-dessus des 0,786 de SPY. Cette dernière comparaison n’a pas fait l’objet d’un test. La liste a été choisie rétrospectivement parmi des valeurs qui ont prospéré au cours de la décennie.

Par rapport au panier de quinze actions, la stratégie gagne 0,048 point de Sharpe avant arrondi, avec un intervalle de −0,21 à +0,33. Les trois valeurs de p corrigées valent 1,0. Sur la période suivante, le panier affiche 1,357 contre −0,120 pour la stratégie. La valeur de p brute de 0,029 passe à 0,087 après correction. Le diagnostic reste incertain, même si les deux courbes ont divergé.

<details>
<summary>Examiner le protocole et les statistiques des simulations</summary>

Le [programme statistique `Paradox46Benchmarks/significance.py`](../Paradox46Benchmarks/significance.py) combine un test d’écart de Sharpe de Ledoit-Wolf, un rééchantillonnage stationnaire et un test d’écart de moyennes de Newey-West. Pour chaque fenêtre, la correction de Holm porte sur les six valeurs de p des deux témoins. Le diagnostic `ew15` a sa propre correction sur trois valeurs.

Sur la première fenêtre, les intervalles de rééchantillonnage à 95 % vont de +0,13 à +0,79 face à SPY et de +0,08 à +0,81 face au 60/40. Le protocole fonde le verdict sur le test de Ledoit-Wolf corrigé. Les intervalles seuls ne suffisent donc pas à conclure.

Le rapport QuantConnect (QC) part de ses propres séries journalières et soustrait un taux sans risque. Ses Sharpe sont sur une autre échelle. Le CAGR est la croissance annuelle composée.

| Fenêtre | Mode | Sharpe QC (taux de QC, autre échelle) | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|
| Codée | stratégie | 0,943 | 22,66 % | 29,3 % | 3671 | `151248dbe1529177fd1a2905b8479330` |
| Codée | SPY détenu | 0,533 | 12,97 % | 33,7 % | 1 | `78eda14c58a44477faf101f87b4e11b4` |
| Codée | 60/40 | 0,441 | 8,41 % | 21,7 % | 201 | `e15ee3c4fb623a4af21043494272957b` |
| Codée | 15 titres à poids égal | 0,900 | 21,78 % | 33,7 % | 978 | `32df005386137a97519a88e574a18bb4` |
| Hors échantillon | stratégie | −0,404 | −2,95 % | 25,0 % | 548 | `ca04e64b6ba588be663a0c021979481d` |
| Hors échantillon | SPY détenu | 0,646 | 18,37 % | 18,7 % | 2 | `5a72e4abfca5c374c3fad6254b2a411f` |
| Hors échantillon | 60/40 | 0,546 | 12,68 % | 11,2 % | 30 | `2af5e094a8b6c49f8631395089d8b9f7` |
| Hors échantillon | 15 titres à poids égal | 0,825 | 18,87 % | 13,9 % | 189 | `b42acdc71f09577e33f1363ec348be8d` |

Sur 2015–2024, le projet instrumenté `38163246` reproduit les 3 671 ordres de la simulation `b78394a166cf681bc471760cc20f92b7` du projet témoin `38163245`. Dates, symboles, quantités et 27 statistiques QC concordent. Les deux identifiants désignent des projets de mesure. Le dossier ne déclare pas d'identifiant de projet cloud d'origine ; la mesure de référence date du 20 octobre 2026.

</details>

## Fichiers — explorer les paramètres

Dans [`research.ipynb`](research.ipynb), `yfinance` fournit 4 023 dates pour seize actifs, du 4 janvier 2010 au 30 décembre 2025. En configuration hebdomadaire sur les quinze actions avec SMA200 et EMA20/50, la sortie donne une croissance annuelle de 18,2 %, une pire baisse de 33,7 % et un indicateur nommé Sharpe de 1,05. Le carnet divise ici la croissance composée par la volatilité annualisée.

Faites varier un seul paramètre à la fois. À liste inchangée, le calcul hebdomadaire et le calcul mensuel donnent 1,05 et 1,18. La combinaison SMA150, EMA10/30 et début de mois, choisie après exploration de ces mêmes données, donne 1,31. Elle reste à tester sur une période indépendante.

Pour comparer le carnet à celui de [TrendStocks-Alpha](../TrendStocks-Alpha/quantbook.ipynb), repérez `prev_date`. Le jour d’un rééquilibrage, le carnet Lite utilise le signal de la séance précédente. Si le premier franchissement des seuils provient d’une hausse soudaine le lundi, le gain de ce lundi est déjà passé au moment où le signal devient observable.

## Exécution

Après [configuration de LEAN](../../GETTING-STARTED.md), lancer les deux simulations suivantes depuis la racine du dépôt.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/TrendStocksLite"
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/TrendStocksLite" --parameter mode ew15
```

Le paramètre `mode` accepte `strategy` par défaut, `spy`, `6040` et `ew15`. Seul `6040` souscrit à BND. Les témoins rétablissent leurs poids une minute après l’ouverture de la première séance du mois. La stratégie prépare ses indicateurs sur 200 séances et utilise le modèle de courtage IBKR.

Les paramètres `start_date` et `end_date` s’écrivent au format `AAAAMMJJ` (`%Y%m%d` dans le code). Sans paramètres, le programme demande le 1er janvier 2015 et le 31 décembre 2024. Pour suivre chaque simulation, réunir par date les points `e0` à `e4` du graphique `shadow`. Ils se relayent à l’ouverture de SPY, avant les ordres du jour.
