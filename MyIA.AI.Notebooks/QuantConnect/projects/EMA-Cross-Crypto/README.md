# EMA-Cross-Crypto — que se passe-t-il le lendemain d’une vente ?

[↑ Projets QuantConnect](../README.md) · [Programme BTCUSDT](main.py) · [Recherche BTC-USD](research.ipynb) · [Expérience sur SPY](quantbook.ipynb)

Le bitcoin monte de 100 à 120, puis revient à 108. Il a perdu exactement 10 % depuis son sommet. La stratégie vend. Le lendemain, le prix remonte à 109. La moyenne rapide dépasse toujours la lente et le cours reste au-dessus de sa moyenne sur 200 jours. Faut-il attendre un nouveau croisement pour racheter ?

Le programme peut revenir sur le marché dès cette nouvelle clôture. Sur les 40 sorties provoquées par le stop suiveur dans la simulation QC, **33 sont suivies d’un rachat dans les deux jours**. Pour mesurer la protection du stop, il faut donc suivre aussi ce qui se passe après la vente.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Reconstituez la chronologie des ordres](#objectif--suivre-le-sommet-depuis-lachat), puis [retirez une règle à la fois](#résultats--que-coûtent-les-allers-retours). Les [deux carnets](#fichiers--trois-séries-de-prix-trois-calculs) éclairent des questions différentes. Les [figures de recherche](#choisir-les-périodes-et-la-taille) permettent de retrouver les variantes que le programme laisse de côté.

## Objectif — suivre le sommet depuis l’achat

[`main.py`](main.py) suit uniquement BTCUSDT au comptant. La moyenne mobile exponentielle de période 20 doit dépasser celle de période 50 : les attributs `fast_period` et `slow_period` portent ces deux périodes, lues dans les paramètres `fast` et `slow`. Avec le filtre activé, le cours doit atteindre ou dépasser la moyenne mobile simple sur 200 jours (SMA200). À égalité avec cette dernière, l’entrée reste possible.

Supposons que les deux moyennes exponentielles soient déjà dans le bon ordre et que la SMA200 vaille 100. Avec 1 000 USDT libres et un cours de 100, le programme demande huit unités. Il engage 80 % des **liquidités disponibles**, arrondit la quantité à cinq décimales et exige plus de 10 USDT disponibles.

Le sommet de suivi commence au prix observé à l’achat. À 120, le seuil de sortie vaut 108. Une clôture à ce niveau déclenche la vente et termine le traitement de la barre. Si ce seuil n’est pas atteint, la stratégie vérifie si la moyenne rapide est strictement sous la lente. À égalité, cette règle ne vend pas. La SMA200 filtre uniquement les achats. La franchir à la baisse ne commande aucune vente.

## Résultats — que coûtent les allers-retours

Les simulations QC du 9 octobre 2026 exécutent `main.py` dans le moteur Lean de QC Cloud, sans modifier sa logique de trading. Elles suivent le protocole commun de la ligue de stratégies (#19821), avec une règle de décision inscrite sur l’issue #20054 avant le premier backtest.

Les cours journaliers sont disponibles à partir du 1ᵉʳ mai 2018. Les trois indicateurs sont prêts le 16 novembre. Un écart à la règle est déclaré sur #20054 avant le lancement des runs : la fenêtre de mesure commence à cette date. La comparaison porte donc sur les 2 783 jours du 17 novembre 2018 au 30 juin 2026. La stratégie paie les frais de son modèle de courtage. Le témoin détient BTC sans frais sur les mêmes cours.

| Run | Sharpe | CAGR | Pire baisse | Ordres | Jours investis |
|---|---|---|---|---|---|
| `base` (candidate) | 1,05 | 34,6 % | −45,4 % | 98 | 48 % |
| BTC détenu | 0,81 | 35,9 % | −76,6 % | — | 100 % |

| Différence de Sharpe | Écart | IC 95 % | p | 2018-11 → 2020 | 2021-2023 | 2024 → 2026-06 |
|---|---|---|---|---|---|---|
| `base` − BTC détenu | +0,24 | [−0,33 à 0,81] | 0,21 | +0,01 | +0,48 | +0,15 |

**`NO BEATS`.** Le Sharpe à taux nul, annualisé sur 365 jours, dépasse celui du témoin dans les trois sous-périodes. L’intervalle de confiance de l’écart contient cependant zéro. Le test par blocs circulaires de 21 jours utilise 10 000 tirages et la graine 18921. La comparaison étant unique, la correction de Holm laisse la probabilité inchangée. Le protocole réservait la grille de paramètres et les frais doublés à un résultat significatif.

La stratégie est investie près d’un jour sur deux, avec une corrélation hebdomadaire de 0,71 à BTC. QC affiche de son côté un Sharpe de 1,07 après déduction d’un taux sans risque et un ratio de Sharpe probabiliste de 38,2 %.

### Que change la suppression du stop ?

Les 49 entrées de la version de référence se répartissent entre 40 sorties sur stop et 9 sorties sur croisement. Désactiver le stop réduit le nombre d’ordres de 98 à 32. Sans stop, le Sharpe est plus élevé dans les trois sous-périodes, pour environ trois fois moins d’ordres. Sur cette période, même le recul maximal est plus faible sans stop : le stop de 10 % multiplie les allers-retours sans réduire la pire baisse.

| Variante | Sharpe | CAGR | Pire baisse | Ordres | Entrées | Sorties sur stop |
|---|---|---|---|---|---|---|
| `base` | 1,05 | 34,6 % | −45,4 % | 98 | 49 | 40 |
| `notrail` (stop suiveur coupé) | 1,16 | 43,2 % | −37,4 % | 32 | 16 | 0 |
| `nofilter` (filtre SMA200 coupé) | 1,04 | 36,1 % | −39,6 % | 116 | 58 | 44 |

<details>
<summary>Comparer les écarts de Sharpe par sous-période</summary>

| Différence de Sharpe | Écart | IC 95 % | 2018-11 → 2020 | 2021-2023 | 2024 → 2026-06 |
|---|---|---|---|---|---|
| `base` − `notrail` | −0,12 | [−0,25 à 0,02] | −0,27 | −0,05 | −0,04 |
| `base` − `nofilter` | +0,01 | [−0,22 à 0,24] | −0,32 | +0,17 | +0,19 |

Retirer la SMA200 change peu le Sharpe sur l’ensemble de la période. Pourtant, en 2022, la stratégie de référence ne négocie pas et la variante sans filtre clôt neuf positions. C’est ce que laissait attendre le carnet de recherche. Ces comparaisons descriptives utilisent les mêmes données que le test principal. Elles ne constituent pas une validation indépendante d’une nouvelle règle.

</details>

## Fichiers — trois séries de prix, trois calculs

| Source | Série et période observées | Calcul à reconnaître |
|---|---|---|
| [Programme LEAN](main.py) | BTCUSDT, novembre 2018 à juin 2026 pour la mesure | Valeur quotidienne avant décision dans `shadow`, Sharpe à taux nul annualisé sur 365 jours |
| [Recherche locale](research.ipynb) | BTC-USD, du 1ᵉʳ janvier 2020 au 31 décembre 2025, 2 192 jours | Simulation avec `yfinance`, frais de 0,1 % à l’achat et à la vente, ratio moyenne sur écart type annualisé avec √252 |
| [QuantBook](quantbook.ipynb) | SPY parmi les trois fonds chargés, du 4 janvier 2010 au 31 décembre 2025, 4 024 séances | Croissance annualisée moins 3 %, divisée par la volatilité, avec une année de 365 jours |

Le premier carnet mesure l’effet de modifications successives sur BTC-USD. Dans le second, les fonds SPY, QQQ et IWM remplacent les cryptomonnaies indisponibles dans l’environnement de recherche local. La série `closes` retient uniquement le premier fonds, SPY. Les résultats des trois calculs ne se combinent donc pas en une performance unique. Ce constat est consigné sur l’issue #1621 (drainage #9434). Pour la stratégie crypto telle qu’elle tourne sur QC Cloud, le carnet de recherche est la référence. Le QuantBook sert de banc d’essai méthodologique : il ne mesure pas la performance de la stratégie EMA-Cross-Crypto.

<details>
<summary>Pourquoi les tailles de 60 %, 80 % et 100 % donnent-elles le même résultat dans QuantBook ?</summary>

La fonction `backtest_ema_cross_crypto` accepte `position_size` mais n’en tient pas compte dans le rendement. Pour chaque taille, la sortie donne un Sharpe de 0,377, une croissance de 7,6 % et une pire baisse de −22,1 %. Le premier rang affiché pour 60 % correspond à une égalité.

Sur une série fabriquée — entrée à 100, clôture à 110, puis sortie sur croisement à 108 —, la valeur vaut 1, puis 1,10, puis encore 1,10 avec les trois tailles. Le prix d’entrée est effacé avant le calcul du gain de sortie, qui vaut alors zéro. Sur stop, la fonction applique le recul depuis le sommet comme rendement du jour.

Pour 25/55, le carnet donne 0,436 de Sharpe, 8,4 % de croissance et −19,0 % de pire baisse. Le comparatif final reprend le 20/50, avec 18 entrées, deux sorties sur stop et quinze sur croisement. Le témoin détenu affiche 0,453 de Sharpe, 9,4 % de croissance et −33,7 % de baisse. Vérifier la comptabilité de cette simulation avant d’en tirer un classement.

</details>

### Retrouver chaque mesure dans les carnets

Le rang est la position de la cellule dans le fichier, comptée à partir de zéro. L’identifiant et le numéro d’exécution permettent de la retrouver si une cellule s’ajoute.

| Mesure citée ici | Carnet | Cellule |
|---|---|---|
| Référence 20/50 à 95 % : 0,939, 30,5 %, −47,3 % | [`research.ipynb`](research.ipynb) | rang 7, `0b025f92`, exécution 3 |
| Périodes des moyennes (H1) | `research.ipynb` | rang 9, `29f5aff1`, exécution 4 |
| Montant investi (H2) | `research.ipynb` | rang 14, `df3153bb`, exécution 6 |
| Stops (H3) | `research.ipynb` | rang 17, `e48bf0f2`, exécution 7 |
| Filtre SMA200 (H4) : 1,016, 31,7 %, −41,7 % | `research.ipynb` | rang 22, `f9dcb7b2`, exécution 9 |
| Vente d’une partie de la position (H5) | `research.ipynb` | rang 27, `198653c8`, exécution 11 |
| Neuf combinaisons, dont 20/50 avec filtre, plafond et stop : 0,983, 25,6 %, −34,1 % | `research.ipynb` | rang 30, `b899b4a0`, exécution 12 |
| Baisses des deux portefeuilles et réduction de 13,1 points | `research.ipynb` | rang 34, `6942510e`, exécution 14 |
| Quatre sous-périodes | `research.ipynb` | rang 36, `d83d6dfa`, exécution 15 |
| Périodes des moyennes sur SPY, dont 25/55 : 0,436, 8,4 %, −19,0 % | [`quantbook.ipynb`](quantbook.ipynb) | rang 12, exécution 6 |
| Trois tailles au même résultat | `quantbook.ipynb` | rang 16, exécution 8 |
| Comparaison avec le fonds détenu : 0,377, 7,6 %, −22,1 % | `quantbook.ipynb` | rang 20, exécution 10 |

Les cellules du QuantBook n’ont pas d’identifiant.

## Choisir les périodes et la taille

La recherche sur BTC-USD commence avec 95 % du capital et les moyennes 20/50. Elle teste cinq moyens de réduire la plus forte baisse : changer les périodes des moyennes (H1), moduler le montant investi (H2), ajouter un stop (H3), filtrer les achats avec la SMA200 (H4), vendre une partie de la position (H5). Elle combine ensuite les règles et les relit sur quatre sous-périodes. Le carnet s’ouvre sur un avertissement `[DATA-ONLY]` : son moteur de backtest a connu des erreurs d’accès aux données (`KeyError close`) sur certains régimes de marché. Les chiffres cités ici sont ceux des sorties enregistrées dans le carnet. Lire les figures comme des comparaisons sur un seul historique. Les dates effectivement chargées se terminent en décembre 2025, même lorsque le titre du graphique indique 2026.

![Valeur des six portefeuilles sur BTC-USD en USDT, avec le couple 20/50 en rouge tireté](assets/readme/emacrypto-btc-emas.png)

Les paliers horizontaux permettent de repérer les périodes en liquidités. Le couple lent 30/70 donne un recul de 42,2 % contre 47,3 % pour 20/50, en neuf entrées contre dix-sept. Le réglage du programme ne minimise donc pas à lui seul la baisse dans ce tableau.

Le carnet note que les moyennes courtes (10/30, 12/26) réagissent plus vite aux retournements mais subissent davantage d’allers-retours en marché latéral (29 et 31 entrées contre 17), et que les périodes seules réduisent la plus forte baisse de moins de cinq points. Elles ne sont pas le levier principal. Pour la version retenue, les deux périodes sont donc inchangées depuis la première implémentation : c’est la gestion du risque, non le signal, que ce projet modifie.

<details>
<summary>H1 et H2 — changer les moyennes puis le montant investi</summary>

Le CAGR mesure la croissance annualisée et le MaxDD la plus forte perte depuis un sommet.

| Variante | Sharpe | CAGR | MaxDD | Entrées |
|--------|--------|------|-------|--------|
| EMA 10/30 (plus réactif) | 0.998 | 32.6 % | -56.0 % | 29 |
| EMA 12/26 (MACD-like) | 0.951 | 30.5 % | -56.4 % | 31 |
| EMA 15/40 (intermédiaire) | 0.959 | 30.5 % | -47.1 % | 22 |
| **EMA 20/50 (référence)** | **0.939** | **30.5 %** | **-47.3 %** | **17** |
| EMA 20/100 (plus lent) | 0.941 | 30.9 % | -48.1 % | 9 |
| EMA 30/70 (lent) | 0.983 | 32.4 % | -42.2 % | 9 |

| Variante | Sharpe | CAGR | MaxDD |
|--------|--------|------|-------|
| Référence 95 % fixe | 0.939 | 30.5 % | -47.3 % |
| Taille variable 40–95 % (cible 70 %) | 0.995 | 31.5 % | -43.7 % |
| Taille variable 30–90 % (cible 70 %) | 0.990 | 30.6 % | -42.5 % |
| Taille variable 30–80 % (cible 60 %) | 0.985 | 28.2 % | -39.9 % |
| Plafond fixe 70 % | 0.930 | 25.2 % | -37.5 % |
| Plafond fixe 80 % | 0.935 | 27.5 % | -41.6 % |

Passer de 95 % à 80 % de taille fixe conserve les 17 entrées. Le recul diminue de 5,7 points, tandis que la croissance annualisée perd trois points. Les tailles variables demandent un calcul de volatilité glissante sur trente jours : elles améliorent ici le Sharpe, mais le carnet retient le plafond fixe de 80 % pour sa simplicité d’implémentation.

</details>

### Choisir une règle de sortie

![À gauche, valeur des portefeuilles selon neuf règles de stop. À droite, croissance annualisée en fonction du recul maximal](assets/readme/emacrypto-cagr.png)

Le point rouge représente la version sans stop. Le stop fixe à 8 % et le stop suiveur à 10 % utilisent deux repères différents, le prix d’entrée et le plus haut atteint. Dans le carnet, le second ramène le recul de 47,3 % à 44,8 % mais porte le nombre d’entrées de 17 à 42. Sur la fenêtre QC plus longue, la comparaison avec et sans stop donne l’ordre inverse pour le recul. Les prix, les règles associées et les dates diffèrent : l’écart entre les deux mesures n’est pas analysé ici.

Le carnet lit la table de deux façons. Les stops suiveurs serrés (6 et 8 %) coupent des positions sur de simples replis avant rebond, la variation quotidienne du bitcoin atteignant 3 à 5 %. Le suiveur à 10 % retire environ cinq points de recul pour un point de croissance annuelle en moins. Au-delà de 12 %, il change peu les grands effondrements, qui dépassent 30 % en une semaine. Le stop fixe à 8 % a le meilleur Sharpe de cette table et le plus faible recul.

<details>
<summary>H3 et H5 — comparer les stops et les ventes partielles</summary>

| Variante | Sharpe | CAGR | MaxDD | Entrées |
|--------|--------|------|-------|--------|
| Pas de stop (référence) | 0.939 | 30.5 % | -47.3 % | 17 |
| Stop suiveur 6 % | 0.827 | 24.5 % | -45.5 % | **79** |
| Stop suiveur 8 % | 0.876 | 26.7 % | -47.8 % | 60 |
| **Stop suiveur 10 %** | **0.933** | **29.5 %** | **-44.8 %** | **42** |
| Stop suiveur 12 % | 0.915 | 28.5 % | -46.5 % | 35 |
| Stop suiveur 15 % | 0.852 | 26.1 % | -49.2 % | 29 |
| Stop fixe 8 % | 0.982 | 32.3 % | -40.6 % | 20 |
| Stop fixe 10 % | 0.947 | 30.9 % | -48.1 % | 19 |
| Suiveur 10 % et fixe 8 % | 0.863 | 26.3 % | -49.5 % | 45 |

Le carnet teste aussi la vente de la moitié de la position : la moitié restante, laissée sous stop suiveur, sort souvent au même moment que la sortie complète, sans amélioration mesurable. Le programme LEAN liquide la ligne entière.

| Variante | Sharpe | CAGR | MaxDD | Entrées |
|--------|--------|------|-------|--------|
| Sortie 100 % sur croisement (référence) | 0.939 | 30.5 % | -47.3 % | 17 |
| Vente de 50 % + stop suiveur 10 % sur reste | 0.892 | 27.2 % | -46.5 % | 38 |
| Vente de 50 % + stop suiveur 8 % sur reste | 0.797 | 23.2 % | -50.6 % | 57 |
| Vente de 50 % + stop suiveur 12 % sur reste | 0.829 | 23.8 % | -52.6 % | 31 |
| Vente de 50 % + sortie EMA sur reste | 0.939 | 30.5 % | -47.3 % | 17 |

</details>

### Filtrer les achats

![En haut, BTC en échelle logarithmique et SMA200 en pointillé bleu, les jours sous la moyenne en rouge. En bas, capital avec le filtre en orange et sans filtre en bleu](assets/readme/emacrypto-metrics.png)

Dans l’expérience H4, BTC passe 58,3 % du temps au-dessus de sa SMA200. Suivre la zone rouge de 2022 jusqu’au panneau inférieur. Une longue période sans nouvel achat peut modifier le trajet du portefeuille même lorsque la moyenne ne déclenche jamais directement de vente. Sur cette fenêtre, le filtre améliore le Sharpe et réduit le recul de 5,6 points. C’est le levier le plus puissant du carnet : il bloque les faux rebonds de 2022, marqués par les effondrements de LUNA et de FTX.

| Variante | Sharpe | CAGR | MaxDD | Entrées |
|--------|--------|------|-------|--------|
| Pas de filtre SMA200 (référence) | 0.939 | 30.5 % | -47.3 % | 17 |
| **Avec filtre SMA200** | **1.016** | **31.7 %** | **-41.7 %** | 13 |

### Combiner les règles

![Valeurs des portefeuilles puis nuage des couples recul maximal et Sharpe. La zone verte marque les reculs inférieurs à 35 % avec un Sharpe supérieur à 1](assets/readme/emacrypto-sharpe.png)

Un point entre dans la zone verte. Les moyennes **10/30 avec SMA200 et plafond de 80 %**, sans stop suiveur, donnent 1,063 de Sharpe et −31,8 % de pire baisse. Cette variante figure dans la sortie de comparaison des combinaisons. La combinaison dont le programme reprend les paramètres, 20/50 avec filtre, plafond et stop à 10 %, respecte la limite de baisse mais reste sous la cible de Sharpe à 0,983. Le choix après observation de cette grille demande de nouvelles données pour être évalué.

<details>
<summary>Retrouver les neuf combinaisons et les quatre sous-périodes</summary>

| Variante | Sharpe | CAGR | MaxDD | Entrées |
|--------|--------|------|-------|--------|
| Référence EMA 20/50, 95 % | 0.939 | 30.5 % | -47.3 % | 17 |
| + Filtre SMA200 | 1.016 | 31.7 % | -41.7 % | 13 |
| + SMA200 + Plafond 80 % | 1.005 | 28.2 % | -37.4 % | 13 |
| **+ SMA200 + Plafond 80 % + Stop suiveur 10 % (paramètres du programme)** | **0.983** | **25.6 %** | **-34.1 %** | **33** |
| + SMA200 + Plafond 80 % + suiveur 10 % + fixe 8 % | 0.924 | 23.4 % | -38.9 % | 35 |
| + SMA200 + Taille variable (cap 80 %) | 1.027 | 28.7 % | -35.5 % | 13 |
| + SMA200 + Taille variable + Stop suiveur 10 % | 0.950 | 22.4 % | -30.5 % | 33 |
| EMA 10/30 + SMA200 + plafond 80 % | 1.063 | 28.4 % | -31.8 % | 20 |
| EMA 15/40 + SMA200 + plafond 80 % | 1.002 | 26.7 % | -36.5 % | 16 |

Pour la configuration 20/50 avec filtre, plafond et stop, le carnet décompose ensuite les mêmes données.

| Période | Sharpe | Croissance annualisée | Pire baisse |
|---|---:|---:|---:|
| 2020–2021 | 1,335 | 49,2 % | −23,4 % |
| 2022 | Indéfini, aucune opération | 0 % | 0 % |
| 2023 | 1,183 | 18,8 % | −9,0 % |
| 2024–2025 | 0,382 | 5,4 % | −25,0 % |

Le filtre coupe toute négociation en 2022. Les hausses de 2020-2021 et la reprise de 2023 sont capturées. En 2024-2025, la croissance retombe : le carnet attribue ce résultat au plafond de 80 % et au stop de 10 %, qui sortent sur les corrections à l’intérieur de la tendance.

</details>

![Cours logarithmique de BTC-USD puis baisses du portefeuille initial en rouge et de la combinaison 20/50 filtrée en bleu, avec un seuil vert à −35 %](assets/readme/emacrypto-drawdowns.png)

Le creux de 2022 sépare nettement les deux portefeuilles. En 2024, leurs replis se rapprochent. Le carnet affiche une réduction de 13,1 points sur les valeurs non arrondies. La soustraction des reculs affichés à une décimale, 47,3 % et 34,1 %, donne 13,2 points.

## Exécution

Après [configuration de LEAN](../../GETTING-STARTED.md) et des données BTCUSDT, lancer depuis la racine du dépôt.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Crypto"
```

Le compte démarre à 10 000 USDT. Par défaut, `start` et `end` couvrent 2015–2024. Pour reproduire la comparaison, étendre la fin et contrôler les dates de la première cotation et des premiers indicateurs prêts. Le programme prévoit 210 jours d’initialisation. Même avec `filter=0`, il attend que la SMA200 soit prête.

Les paramètres `start`, `end`, `fast`, `slow`, `trail`, `filter` et `fee_mult` sont tous optionnels. Garder `fast=20`, `slow=50` et `fee_mult=1`. Désactiver seulement le stop avec `trail=0` ou seulement le filtre avec `filter=0`. Rapprocher les entrées, sorties et rachats des valeurs du graphique `shadow`. Le projet `37570206` a servi à la mesure. Les traces des runs (plans, empreintes, graphiques, statistiques, positions fermées, `results.json`) sont conservées hors dépôt, sous `QC-traces/20054-ema-cross-crypto/`.

Pour l’exécuter sur QC Cloud, copier les fichiers du dossier dans un projet de cet espace.

## Références

Consulter le [manifeste des figures](assets/readme/MANIFEST.md) pour leur provenance. Pour suivre l’effet d’un filtre qui peut également suspendre les ventes, poursuivre avec [Multi-Layer-EMA](../Multi-Layer-EMA/README.md). La règle des moyennes mobiles est étudiée dans Brock et al. (1992), *Simple Technical Trading Rules and the Stochastic Properties of Stock Returns*.
