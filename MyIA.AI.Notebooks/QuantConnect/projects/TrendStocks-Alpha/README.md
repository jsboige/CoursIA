# TrendStocks-Alpha — que gagne-t-on à filtrer les mêmes quinze actions ?

[↑ Projets QuantConnect](../README.md) · [Le calcul direct de TrendStocksLite](../TrendStocksLite/README.md) · [Carnet de recherche](quantbook.ipynb)

Un portefeuille qui suit les tendances fait mieux que SPY. Avant d’attribuer l’avance à ses indicateurs, gardons les quinze mêmes actions et retirons les filtres. Sur la décennie 2015–2024, cette seconde stratégie obtient un ratio de Sharpe plus élevé en passant environ cinq fois moins d’ordres.

Ce changement de témoin pose deux questions distinctes. Comment une observation sur un cours devient-elle une décision d’achat ? Quelle part du résultat subsiste si l’on détient simplement les titres que le programme avait le droit de choisir ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Suivez un signal](#objectif--suivre-une-action-pendant-une-semaine) jusqu’au poids demandé, puis [comparez les témoins](#résultats-sur-les-quinze-actions). Pour refaire le calcul, vérifiez [les titres et les dates du carnet](#le-carnet-et-la-date-du-signal).

## Objectif — suivre une action pendant une semaine

Au premier appel d’une nouvelle semaine civile après la préparation des indicateurs, [`TrendStocksAlpha`](alpha_models.py) examine chaque titre disposant d’un prix positif et de ses trois indicateurs. Le cours doit dépasser sa moyenne mobile simple sur 200 séances. La moyenne mobile exponentielle rapide sur 20 séances doit aussi dépasser la lente sur 50 séances. Les quinze titres de l’univers sont des actions américaines de grande capitalisation, réparties entre plusieurs secteurs.

Imaginons un cours de 120, une moyenne longue de 100 et deux moyennes exponentielles de 105 et 104. Les deux inégalités sont strictes. Le signal est `UP` pour sept jours. Si la moyenne rapide vaut exactement 104, le titre reçoit `FLAT` et sa cible devient nulle. Un titre dont les indicateurs manquent est laissé de côté. Le modèle ne réémet rien au deuxième appel de la même semaine.

[`main.py`](main.py) confie tout le capital à cette seule source, `TrendStocks`. Les signaux ne précisent aucun poids. Le [constructeur partagé](../SharedPCM/README.md) (`MultiStrategyPouchesPCM`) répartit donc le budget également entre les titres en hausse. Depuis la PR #21140, `main.py` importe ce constructeur depuis `SharedPCM/pouches_pcm.py` au lieu d’une copie locale ; ce module est la brique 1 de l’issue #19821. Si deux titres sur quinze passent les filtres, chacun reçoit la moitié du portefeuille. L’algorithme prévoit une exécution immédiate, sans modèle supplémentaire de réduction du risque.

## Résultats sur les quinze actions

Les [simulations du 26 octobre 2026](https://github.com/jsboige/CoursIA/issues/22654#issuecomment-6416680701) portent sur la période du 1er janvier 2015 au 31 décembre 2024. Elles partagent un capital initial de 100 000 et le même modèle de courtage. Le code mesuré est celui du dépôt (`main.py`, `alpha_models.py`, `SharedPCM/pouches_pcm.py`), sans modification. La règle de lecture a été fixée avant le lancement ([#22654](https://github.com/jsboige/CoursIA/issues/22654#issuecomment-6416680701)). Le panier témoin rétablit les poids égaux le premier jour de marché de chaque mois. Le rapport QuantConnect (QC) retranche un taux sans risque dans le calcul du Sharpe. Le CAGR mesure la croissance annuelle composée.

| Métrique | Stratégie | Mêmes titres, détention passive | SPY |
|----------|-----------|---------------------------------|-----|
| Sharpe (QC) | 0,842 | 0,905 | 0,536 |
| CAGR | 20,7 % | 21,9 % | 13,0 % |
| Pire baisse | 33,7 % | 33,8 % | 33,7 % |
| Ordres | 4 883 | 985 | 2 |

Le filtre cède 1,2 point de croissance annuelle au panier passif et réduit la pire baisse de 0,1 point. L’écart de Sharpe entre le panier et SPY rappelle l’importance de la liste de départ. Les deux variantes sur actions partagent une sélection rétrospective de grandes capitalisations. Elles diffèrent aussi par la fréquence de rééquilibrage. Le tableau décrit ce qui s’est produit sur cette période. Il ne permet pas d’isoler statistiquement la contribution des seuls indicateurs.

<details>
<summary>Retrouver les simulations et distinguer les anciennes estimations</summary>

| Portefeuille | Identifiant de simulation |
|---|---|
| Suivi de tendance | `a275a2974bce9f0503ae969ec3adc611` |
| Panier équipondéré | `d937f2dcbb0d88f931e5ee19f16a327f` |
| SPY | `c0967e1598a659a37a50aaff8006b02a` |

L’estimation de 0,61 annoncée pour 2020–2025 n’apparaît pas dans les sorties du carnet ; elle avait été attribuée au carnet de recherche ([#19570](https://github.com/jsboige/CoursIA/issues/19570), inscription du 7 octobre 2026). Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) du 18 juillet 2026 (tranche 8 de l’épic #1621) mentionne aussi un Sharpe de 0,512 sur 2 516 séances. Le projet ayant produit cette mesure reste à identifier. La revue de #22703 n’a pas pu retrouver le projet associé à ce run ; il n’est donc attribué ni au code du dépôt ni au carnet.

</details>

## Le carnet et la date du signal

La sortie du [carnet QuantBook](quantbook.ipynb) recense 2 766 jours de marché du 2 janvier 2015 au 31 décembre 2025. Elle ne contient de cours exploitables que pour **AAPL et GOOGL**. Après 250 séances de préparation, le calcul hebdomadaire utilise un pas de cinq séances. Il rapporte un Sharpe de 0,281, un CAGR de 7,2 % et une pire baisse de 20,9 % pour les moyennes 20/50 et 200. Son indicateur appelé Sharpe est le CAGR diminué de trois points puis divisé par la volatilité annualisée.

Le carnet donne aussi 0,478 pour les moyennes 15/45 et 0,324 pour la moyenne longue sur 250 séances dans deux explorations séparées. À paramètres de départ, la fréquence quotidienne donne 0,595 et la fréquence mensuelle 0,239. Pour interpréter ces écarts, examiner l’ordre des opérations dans `backtest_trend_stocks`.

Supposons un titre stable à 100 pendant 250 séances, puis à 110 dès le lundi suivant et stable ensuite. Le lundi, la hausse suffit à faire passer les deux filtres. Le calcul choisit les titres à l’indice `i` puis leur attribue le rendement du même indice. Il crédite donc au portefeuille la hausse de 10 % qui vient de révéler le signal. Avec `signals.shift(1)`, le gain tombe à zéro dans cet exemple. Cette précaution est essentielle pour examiner la fréquence des décisions avant tout rapprochement avec les ordres du simulateur.

## Exécution et fichiers

Dans [l’environnement LEAN](../../GETTING-STARTED.md), rendre disponible [`SharedPCM/pouches_pcm.py`](../SharedPCM/pouches_pcm.py), puis lancer depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/TrendStocks-Alpha"
```

Depuis le dossier du projet, `lean backtest --project .` lance la même simulation.

Le programme utilise 210 séances de préparation, un intervalle de construction de sept jours et `additive=False`. Le paramètre `brokerage` vaut `ibkr` par défaut. La valeur `none` laisse le modèle de courtage par défaut de LEAN.

[La configuration](config.json) désigne le projet Cloud `28885507`. En octobre 2026, son contenu différait encore du code mesuré : les résultats de la section précédente, mesurés le 26 octobre 2026, ne décrivent pas cette version ([#22654](https://github.com/jsboige/CoursIA/issues/22654)). Le [déploiement documenté le 25 novembre, #28076](https://github.com/jsboige/CoursIA/issues/28076) y a installé les deux fichiers Python et rattaché la bibliothèque. Vérifier cet attachement avec **Add Library** ou le champ `libraries` de `POST /projects/update`.

<details>
<summary>Contrôler le passage au constructeur partagé sur 4 883 ordres</summary>

La [comparaison du 26 octobre](https://github.com/jsboige/CoursIA/issues/20188) garde les signaux et la période 2015–2024. A utilise le module partagé de la révision `54f9b9eec1`. B reprend la copie de `portfolio_construction.py` issue de `fb3d05db0a^` et omet le paramètre `additive=False` que cette copie ne connaît pas. Les valeurs sont relevées chaque jour à minuit, préparation comprise. Le projet n’a qu’une poche. A et B ne passent aucun ordre : la même instrumentation calcule en fin de backtest une empreinte SHA-256 par année des ordres (identifiant, date, titre, quantité, statut, prix) et des valeurs relevées.

| | A (module partagé) | B (ancienne copie) |
|---|---|---|
| Ordres | 4 883 | 4 883 |
| Valeurs relevées | 3 955 | 3 955 |
| Dernière valeur relevée | 661 576,85 | 661 576,85 |
| Sharpe (QC) | 0,842 | 0,842 |
| CAGR | 20,701 % | 20,701 % |
| Pire baisse | 33,7 % | 33,7 % |

Les empreintes annuelles concordent pour les dix années d’ordres et les onze années de valeurs. Les 27 statistiques QC sont identiques, rotation comprise. Ce contrôle vérifie la conservation des décisions au changement de bibliothèque ; il porte sur la même fenêtre 2015–2024 que le tableau précédent, mais ne mesure pas l’apport de la stratégie face aux témoins. Les traces `QC-traces/20188-nr/` sont conservées hors dépôt.

</details>

## Références

Pour replacer le filtre de tendance dans une approche d’allocation tactique, lire *A Quantitative Approach to Tactical Asset Allocation* (2007). Le code suit le cadre QC « modèle alpha + modèle de construction de portefeuille ». Pour examiner l’influence d’une liste choisie après coup, comparer [les deux univers de TrendWeather](../TrendWeatherPointInTime/README.md).
