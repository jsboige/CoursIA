# TrendWeather — quels titres pouvait-on choisir à l’époque ?

[↑ Projets QuantConnect](../README.md) · [Stratégie à liste fixe](../Framework_Composite_TrendWeather/README.md) · [Portefeuilles témoins](../FourSleeve774Benchmarks/main.py)

En janvier 2018, un programme a déjà le droit d’acheter NVDA. Un autre attend septembre 2020 pour examiner le titre. Les deux utilisent les mêmes moyennes mobiles et la même règle de pondération. La différence se joue avant le premier calcul de tendance, au moment où l’on décide quelles actions peuvent entrer dans le portefeuille.

La liste initiale de TrendWeather a été composée en mars 2026. La projeter sur des années antérieures revient à donner au modèle une information venue du futur. Ce projet remplace la liste par une question que l’on peut poser à chaque début de mois avec les données alors disponibles. Quelles sont les quinze plus grandes capitalisations admissibles ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [une action de la sélection à l’ordre](#objectif--distinguer-sélection-signal-et-achat), puis comparez [les deux univers](#résultats). Pour comprendre pourquoi le même programme a produit deux historiques différents, passez au [rejeu de novembre](#rejouer-la-sélection-du-mois).

## Objectif — distinguer sélection, signal et achat

En mode `fixed`, le modèle suit AAPL, MSFT, GOOGL, AMZN, NVDA, JPM, V, MA, UNH, JNJ, XOM, CVX, HD, PG et KO. En mode `pit` (*point in time*, à la date considérée), il reconstruit son univers chaque mois.

1. **Sélection.** Parmi les actions américaines disposant de données fondamentales, [`_select`](main.py) retient les lignes principales dont le prix dépasse 5 dollars et la capitalisation est positive. Il écarte les certificats de dépôt, trie les capitalisations par ordre décroissant et garde les `top_n` premières.
2. **Tendance.** [Le modèle de signal](alpha_models.py) prépare les indicateurs d’un nouvel entrant sur son historique. Il exige un cours supérieur à la moyenne mobile simple sur 200 séances et une moyenne exponentielle sur 20 séances supérieure à celle sur 50 séances. Un titre détenu qui sort de la sélection reçoit une instruction de sortie au prochain rééquilibrage. L’identifiant `Symbol` assure la continuité lors d’un changement de code boursier.
3. **Poids.** [Le constructeur de portefeuille](portfolio_construction.py) réserve par défaut 75 % aux actions. Les titres retenus se partagent cette somme en proportion de leur variation sur 63 séances, avec un plancher de 0,001. Les 25 % d’AllWeather se répartissent entre SPY, IEF, GLD et XLP dans les proportions 30/30/30/10.
4. **Ordre.** Le compte sur marge démarre à 100 000. Avec les paramètres d’origine, les cibles totalisent au plus 100 %. Encore faut-il pouvoir acheter au moins une action au prix proposé.

BRK.A figure ainsi dans chacun des 89 mois de sélection visibles dans le journal initial. Sa ligne principale coûte davantage que le budget d’achat disponible. Aucun ordre n’est passé et le montant reste en espèces. Pendant ces mois, quinze titres sélectionnés autorisent au plus quatorze positions dans la poche de tendance. L’effet sur le verdict n’est pas mesuré. Pour évaluer le coût de cette contrainte, on pourrait comparer deux règles de sélection de la catégorie d’actions à capital initial identique.

## Résultats

La [comparaison initiale](https://github.com/jsboige/CoursIA/issues/19393) du 6 octobre 2026 porte sur la période du 1er janvier 2018 au 25 septembre 2026. Le projet d’évaluation dérive du composite de l’Algorithm Framework de QuantConnect, [TrendWeather à liste fixe](../Framework_Composite_TrendWeather/README.md) ; la règle de verdict et la grille de paramètres ont été fixées dans l’issue #19393 avant le premier backtest. Les valeurs proviennent des relevés de clôture de la simulation, après frais. Le ratio de Sharpe est calculé à taux sans risque nul et le CAGR mesure la croissance annuelle composée. Les témoins sont [SPY et un portefeuille à 60 % de SPY et 40 % d’IEF](../FourSleeve774Benchmarks/main.py) (#19139).

| Simulation | Sharpe | CAGR | Pire baisse | Rotation / an | Frais / an | Ordres |
|-----|--------|------|-------------|---------------|------------|--------|
| **univers ex ante** (`universe=pit`) | **1,05** | 21,7 % | 24,3 % | 7,1 | 0,22 % | 1 727 |
| univers ex ante, frais doublés | 1,04 | 21,6 % | 24,4 % | 7,1 | 0,44 % | 1 729 |
| règle d'origine (`universe=fixed`) | 1,22 | 23,0 % | 27,6 % | 7,0 | 0,25 % | 1 679 |
| SPY détenu | 0,79 | 13,9 % | 33,6 % | 0,1 | 0,00 % | — |
| 60/40 SPY/IEF | 0,81 | 8,9 % | 21,2 % | 0,3 | 0,02 % | — |

Les comparaisons reposent sur 2 194 rendements communs. La dernière séance du 25 septembre manque au relevé `fixed`. Les frais annuels sont rapportés au capital de départ. La rotation cumule, à chaque exécution, le montant échangé en proportion de la valeur courante du portefeuille.

**La ligne `pit` décrit la simulation du 6 octobre.** Le [rejeu de novembre](#rejouer-la-sélection-du-mois) a donné un Sharpe de 0,92 et une pire baisse de 36,6 %. Conserver la date du calcul avec les chiffres est ici indispensable.

### Quel écart peut-on attribuer à la liste ?

La différence de Sharpe `fixed` moins `pit`, calculée avant arrondi, vaut +0,18 dans la première comparaison. Son intervalle de confiance à 95 % va de −0,21 à +0,63 (p unilatérale de 0,18). Elle vaut −0,03 en 2018–2020, +0,15 en 2021–2023 et +0,55 de 2024 à septembre 2026. L’exposition à l’information future est certaine. L’ampleur de son effet reste incertaine.

Les positions clôturées éclairent l’écart. NVDA produit 49 % du résultat de la poche de tendance à liste fixe, contre 31 % après son entrée plus tardive dans l’univers daté. Sur XOM, la liste fixe gagne 32 000 dollars, dont 33 700 sur les positions clôturées en 2021 et 2022. L’univers daté perd 29 000 dollars sur ce titre, dont 26 600 en 2025 et 2026. Une règle de tendance identique observe ainsi des phases différentes de la vie d’une action.

Parmi les 32 titres passés par la poche de tendance datée, cinq concentrent 85 % du résultat des positions clôturées. Il s’agit de NVDA, TSLA, MU, FB devenu META et GOOGL. À lui seul, MU contribue pour 50 600 dollars entre son premier achat en mai 2026 et septembre.

### L’univers daté dépasse-t-il les deux références ?

| Référence | Différence | IC 95 % | p unilatérale | p Holm | Frais doublés | 2018-2020 | 2021-2023 | 2024 → 2026-09 |
|-----------|-----------:|---------|--------------:|-------:|--------------:|----------:|----------:|---------------:|
| SPY détenu | +0,26 | [−0,25 ; +0,72] | 0,15 | 0,31 | +0,26 | +0,47 | +0,55 | −0,38 |
| 60/40 SPY/IEF | +0,23 | [−0,30 ; +0,74] | 0,19 | 0,31 | +0,23 | +0,20 | +0,79 | −0,37 |

Le protocole fixé avant la première simulation rééchantillonne des blocs circulaires de 21 séances (10 000 tirages, graine 18921) et applique la correction de Holm aux deux comparaisons. Les intervalles contiennent zéro. Le verdict initial est **`NO BEATS`**. La grille de cinq réglages supplémentaires n’a donc pas été lancée, comme prévu : elle ne pouvait plus changer le verdict.

La croissance plus rapide s’accompagne d’une volatilité annuelle de 20,9 %, contre 18,9 % pour SPY et 11,2 % pour le 60/40. Sur la dernière sous-période, les deux écarts de Sharpe deviennent négatifs.

<details>
<summary>Comparer les corrélations hebdomadaires et les mesures du rapport standard</summary>

Sur cette période, l’univers daté affiche une corrélation hebdomadaire de 0,67 avec chacun des deux témoins, 0,68 avec `vt2`, 0,57 avec `aw`, 0,68 avec la stratégie 774, 0,64 avec la [stratégie 676](../MultiHorizonMomentum676/README.md) et 0,78 avec la liste fixe. Les [paniers de comparaison](https://github.com/jsboige/CoursIA/issues/18904) ont leurs propres conventions de pondération.

Le rapport QuantConnect (QC) retranche un taux sans risque. Sur la fenêtre principale, il indique un Sharpe de 0,77 et un ratio de Sharpe probabiliste (PSR) de 14,5 % pour `pit`, contre 0,91 et 26,8 % pour `fixed`.

Une simulation supplémentaire de `fixed` reprend les dates du [projet d’origine](../Framework_Composite_TrendWeather/README.md), du 1er janvier 2015 au 31 décembre 2025. Elle permet de situer les anciennes valeurs du [catalogue](../README.md) et du [registre comparatif](../../../../docs/qc/qc-comparative-backtests.md) sur la même échelle QC.

| Mesure | Catalogue | Registre comparatif | Simulation à liste fixe |
|--------|----------:|--------------------:|-------:|
| Sharpe | 1,155 | 1,14 | 1,15 |
| PSR | — | 77,9 % | 55,7 % |
| CAGR | 27,4 % | 27,1 % | 27,1 % |
| Pire baisse | 27,7 % | 27,7 % | 27,6 % |

Le Sharpe de 1,148 et le CAGR de 27,123 % avant arrondi sont proches des valeurs historiques. Le PSR de 77,9 % ne se retrouve pas sur cette exécution. Ces valeurs sont proches, pas identiques, et une tolérance commune de 0,01 ne les décrit pas. La note de prudence du README d’origine, qui supposait un Sharpe effectif de 0,6 à 0,9, est réfutée sur le seul point du Sharpe ; le défaut est ailleurs : la liste des quinze titres a été choisie en 2026, et elle porte sur toute fenêtre antérieure une information que l’algorithme ne pouvait pas avoir.

</details>

## Rejouer la sélection du mois

Le 4 novembre 2026, le même code et les mêmes paramètres redonnent en mode `fixed` un Sharpe net de 1,2222, un CAGR de 23,01 %, une pire baisse de 27,59 %, des frais annuels de 0,25 %, une rotation annuelle de 7,0 et 1 679 ordres. La dernière séance manque encore. En revanche, `pit` passe de 1 727 à 1 744 ordres et de 21,7 % à 19,9 % de croissance annuelle. Ce contrôle `fixed` valide le code, les paramètres, l’instrument, l’environnement et le modèle de frais : tous sont hors de cause. Les deux runs `pit`, celui d’octobre et celui de novembre, portent le même code, celui des trois empreintes données plus bas. Seule la sélection des titres distingue les deux univers : `fixed` applique une liste écrite en dur, `pit` retient chaque mois les plus grandes capitalisations d’après les données fondamentales.

Pour isoler l’effet du constructeur de portefeuille, la [comparaison de novembre](https://github.com/jsboige/CoursIA/issues/24628) a aussi rejoué `pit` avec deux implémentations sur la période principale. La variante A est la copie gelée de `portfolio_construction.py`, antérieure au correctif `additive` de #19740 ; le manifeste de source unique de #20188 la déclare épinglée par le registre de l’ombre, et le gel était donc la seule raison de ne pas l’avoir remplacée. Les frais de cette table sont **cumulés** sur toute la période.

| Variante | Sharpe net | CAGR | Pire baisse | Frais | Rotation / an | Ordres |
|-----------|-----------:|-----:|------------:|------:|--------------:|-------:|
| A — copie gelée | 0,92 | 19,9 % | 36,6 % | 2,12 % | 7,3 | 1 744 |
| B — module partagé | 0,92 | 19,9 % | 36,6 % | 2,12 % | 7,3 | 1 744 |

Sur 2 194 rendements, l’écart absolu maximal entre les deux séries de valeurs est de 0,000000 dollar, et l’écart relatif maximal est de 0. Toutes deux terminent à 486 462 dollars. Comme les poches n’ont aucun symbole en commun, additionner les contributions par symbole donne ici les mêmes cibles. L’égalité est donc structurelle plutôt qu’accidentelle : le correctif `additive` du module partagé n’a pas d’effet observable sur ce projet. La copie gelée peut être remplacée par le module partagé sans changer le résultat ; la décision de dégel relève du coordinateur (#20188), cette mesure ne fournit que la pièce qui manquait.

Cette égalité laisse ouverte la question de l’écart entre octobre et novembre. Une révision des capitalisations ou un changement de couverture des données fondamentales pourrait modifier la composition mensuelle. Pour le vérifier, chercher le premier mois où les sélections diffèrent, puis comparer les données des titres de part et d’autre du quinzième rang. Les journaux disponibles ne permettent pas de trancher. Le test de significativité n’a pas été refait sur la série de novembre, donc le verdict `NO BEATS` n’est pas reformulé ici.

## Exécution et lecture des traces

Dans [QuantConnect](../../GETTING-STARTED.md), fournir les deux dates au format `AAAA-MM-JJ`. Pour reproduire la comparaison principale, choisir `start=2018-01-01` et `end=2026-09-25`, puis lancer successivement `fixed` et `pit`. Le programme prévoit 270 séances de préparation et un intervalle de construction de 31 jours.

| Paramètre | Défaut | Rôle |
|---|---|---|
| `start`, `end` | Obligatoires | Bornes de la simulation, contrat du rejeu en ombre (#18923) |
| `universe` | `fixed` | Liste fixe ou sélection mensuelle `pit` |
| `trend_alloc` | 0,75 | Part de la tendance, le complément revient à AllWeather |
| `top_n` | 15 | Nombre de titres retenus en mode `pit` |
| `weighting` | `momentum` | Variation sur 63 séances ou parts égales avec `equal` |
| `fee_mult` | 1 | Multiplicateur des frais du modèle de courtage IBKR, 2 pour les doubler |

Dans le journal, rapprocher `select` (date et liste des codes en mode `pit`), `fill` (date, code, quantité et prix) et `end` (nombre de clôtures, séances investies, univers et valeur finale). Les lignes ont la forme exacte `select <date> <codes>`, `fill <date> <code> <quantité> @ <prix>` et `end closes=<séances> invested=<séances investies> universe=<mode> final=<valeur>`. La limite de 100 ko, par backtest et par jour, a interrompu le premier journal au 1er mai 2025. Les simulations suivantes de cette journée n’ont pas de journal disponible. Les ordres et les positions clôturées du rapport couvrent, eux, toute la fenêtre ; les ordres se relisent par l’API `/backtests/orders/read`. Le décompte des mois de sélection vient du journal tronqué.

[Le suivi des valeurs de clôture](../../ML-Training-Pipeline/shadow/README.md) répartit les observations du graphique `shadow` à tour de rôle entre `e0` et `e4`. Conserver également `fees` et `turnover`. [Le script de rejeu](../../ML-Training-Pipeline/scripts/shadow_replay.py) exploite ces séries.

<details>
<summary>Identifier les fichiers des deux simulations de novembre</summary>

Le [registre](../../ML-Training-Pipeline/shadow/registry.json) identifie la version `tw-pit` du 6 octobre 2026, avec `universe=pit` et les autres réglages par défaut, dans le cadre du contrat du rejeu en ombre (#18923). Son suivi débute à la première séance de novembre. Les empreintes abrégées des fichiers de la variante A sont `9618cea1d839` pour [`main.py`](main.py), `de37af8068da` pour [`alpha_models.py`](alpha_models.py) et `6c325cd73df0` pour [`portfolio_construction.py`](portfolio_construction.py).

La variante B importe [`MultiStrategyPouchesPCM`](../SharedPCM/pouches_pcm.py) au lieu de `MultiStrategyPCM`, avec `additive=True` et `algorithm=self`. Les trois fichiers de la variante B ont été poussés octet pour octet, puis relus depuis QC. Les empreintes relues sont `5d0618bc480c` pour le module partagé, `de37af8068da` pour le modèle de signal et `77e9ff7e9156` pour le programme principal. Les journaux, ordres, identifiants de simulations et fichiers `results.json` se trouvent hors dépôt dans `QC-traces/19393-trendweather`.

</details>
