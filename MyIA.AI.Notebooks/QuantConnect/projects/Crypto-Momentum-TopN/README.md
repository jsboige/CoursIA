# Momentum sur onze cryptoactifs — les places qui restent libres

Lundi matin, le classement donne +30 %, +15 % et 0 % aux trois premiers. À combien s’élève la position du premier ? La réponse ne dépend ni de son avance ni du nombre de concurrents encore en hausse. Avec trois places, il reçoit 33 % du portefeuille, le deuxième autant. Le troisième reste à la porte et 34 % du compte restent en dollars, avant frais et arrondis.

Ce calcul associe deux décisions. Le classement relatif désigne les candidats. Leur progression absolue détermine quelles places seront occupées. Pour découvrir ce que chaque décision apporte, on peut inverser le classement ou supprimer le seuil de progression en gardant les dates et les cours.

On parle de momentum **en coupe** : la stratégie compare plusieurs actifs à une même date, au lieu de suivre la tendance d’un seul. La question posée est simple. Détenir chaque semaine les plus forts bat-il BTC détenu, ou le panier entier détenu à parts égales ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Reconstituez un lundi](#objectif--remplir-le-panier) puis essayez de choisir un réglage en ne regardant que la première colonne de [résultats](#résultats--choisir-avant-de-voir-la-suite). Les [expériences de contrôle](#mesures--séparer-le-classement-du-filtre) permettent d’interpréter le temps passé en dollars.

## Objectif — remplir le panier

Le programme observe onze paires cotées en dollars, BTC, ETH, XRP, LTC, EOS, ETC, XMR, ZEC, DASH, NEO et IOTA. Pour chacune, il calcule la variation relative sur les `L` dernières barres journalières. Chaque lundi, il prend les `N` premiers puis écarte les scores nuls ou négatifs. Le poids cible d’une ligne reste **99 % divisé par N**, quelle que soit la taille de la sélection finale.

Dans [main.py](main.py), suivez le passage de `on_data` à `_rebalance`. Une barre de BTC et des indicateurs prêts pour tout l’univers sont nécessaires. Pour les autres actifs, le dernier cours connu peut précéder la revue. Les quantités visées sont arrondies à six décimales. Le moteur reçoit d’abord les réductions et les ventes, puis les achats. Un fonds de 1 000 dollars qui vise 33 % sur une paire à 10 dollars demande ainsi 33 unités s’il part de zéro.

Le classement peut faire sortir un actif encore en hausse si un autre le dépasse. À l’inverse, un actif classé premier peut chuter pendant la semaine et rester détenu jusqu’au lundi suivant. Cette cadence explique pourquoi le seuil positif ne constitue pas une protection continue.

## Résultats — choisir avant de voir la suite

Le [protocole de simulation](https://github.com/jsboige/CoursIA/issues/20214) (#20214, sur le modèle commun de la ligue de stratégies, #19821) a été écrit avant le premier backtest. Il essaie trois horizons (14, 28 et 56 barres) et deux tailles de portefeuille (2 et 3 places). La première décision rapportée tombe le 1er janvier 2018 après initialisation. Chaque configuration parcourt la fenêtre entière une seule fois. La coupure du 1er janvier 2022 sépare les 1 460 jours de développement (2018-01-02 au 2021-12-31) des 1 642 jours d’évaluation, jusqu’au 30 juin 2026. Seule la seconde période porte le verdict : sans période hors échantillon distincte, un verdict `BEATS` ne peut pas se poser (arbitrage c.6092954192 sur la PR #19599).

Cachez les colonnes de droite. Le Sharpe le plus élevé en développement désigne `L14N2`, soit 14 barres et deux places. À égalité au centième, l’horizon le plus long puis le plus grand panier auraient prévalu. Ouvrez maintenant la suite du tableau.

| Point | Sharpe dév. | Sharpe hors éch. | CAGR hors éch. | Pire baisse hors éch. |
|---|---|---|---|---|
| **`L14N2` (retenu)** | **0,91** | **0,22** | **−9,9 %** | **−84,3 %** |
| `L14N3` | 0,90 | −0,01 | −19,4 % | −85,1 % |
| `L28N2` | 0,50 | 0,42 | 2,8 % | −76,4 % |
| `L28N3` | 0,58 | 0,10 | −14,0 % | −80,6 % |
| `L56N2` | 0,39 | 0,74 | 31,8 % | −74,3 % |
| `L56N3` | 0,55 | 0,59 | 19,4 % | −66,2 % |
| BTC détenu | 0,80 | 0,36 | 5,4 % | −67,0 % |
| Panier équipondéré | 0,54 | 0,14 | −11,7 % | −67,4 % |

Le classement s’inverse d’une période à l’autre. Les deux premiers du développement, `L14N2` et `L14N3`, finissent parmi les trois derniers. Le dernier du premier classement, `L56N2`, devient premier. L’adopter à la lecture de ce tableau reviendrait à utiliser les données d’évaluation pour un nouveau choix. Une autre période indépendante serait alors nécessaire pour le tester.

Le réglage retenu passe de 0,91 à 0,22 de Sharpe. Il termine derrière BTC détenu et légèrement devant le panier à parts égales. Son recul maximal atteint 84,3 % après la coupure, contre 83,7 % avant. La comparaison donne **`NO BEATS`** : aucun des deux écarts n’est significatif. Même le signe de l’écart à BTC change entre 2023–2024 et les dix-huit mois suivants.

| Différence de Sharpe de `L14N2` | Écart | IC 95 % | p | p corrigée | 2022 | 2023-2024 | 2025 → 2026-06 |
|---|---|---|---|---|---|---|---|
| contre BTC détenu | −0,14 | [−1,24 à 0,91] | 0,62 | 0,89 | +0,19 | −1,63 | +1,29 |
| contre le panier équipondéré | +0,08 | [−0,67 à 0,79] | 0,45 | 0,89 | −0,22 | −0,65 | +0,91 |

<details>
<summary>Vérifier la sélection, les écarts et les critères statistiques</summary>

Le Sharpe de comparaison utilise un taux nul et 365 jours par an. Les intervalles reposent sur 10 000 tirages de blocs circulaires de 21 jours, graine 18921. La correction de Holm porte sur les deux témoins hors échantillon. Tous deux sont calculés sans frais, sur les clôtures que reçoit l’algorithme ; le script d’analyse vérifie que ces séries sont identiques d’un essai à l’autre. La stratégie paie les frais du modèle de courtier Bitfinex de LEAN.

Le protocole demande, face à chaque témoin, un écart positif avec probabilité corrigée inférieure à 0,05, un avantage conservé à frais doublés, deux sous-périodes positives sur trois et quatre autres configurations positives sur cinq. Les deux probabilités corrigées de 0,89 rendent inutile l’essai à frais doublés.

| Point de grille, hors éch. | Contre BTC détenu | Contre le panier |
|---|---|---|
| `L14N3` | −0,37 | −0,15 |
| `L28N2` | +0,06 | +0,28 |
| `L28N3` | −0,26 | −0,04 |
| `L56N2` | +0,38 | +0,60 |
| `L56N3` | +0,24 | +0,46 |

En développement, les écarts de `L14N2` valaient +0,11 contre BTC et +0,36 contre le panier, avec des probabilités brutes de 0,43 et 0,14 : là non plus, rien de significatif. Sur la fenêtre entière, les statistiques propres au moteur QC indiquent un Sharpe de 0,72, une croissance annualisée de 15,5 % et un recul maximal de 94,0 %. Cette fenêtre et cette convention diffèrent de celles du verdict.

</details>

## Mesures — séparer le classement du filtre

Le contrôle `bottom` commence par les deux plus faibles. Si aucun ne monte, les deux places restent libres. Le compte passe ainsi environ 72 % du temps en liquidités. Son moindre recul s’explique en partie par une moindre exposition. Son Sharpe de développement (0,78) reste proche de celui de `L14N2` (0,91) : sur cette période, une fois le filtre appliqué, le classement ne sépare guère les plus forts des plus faibles. Le contrôle `nofilter` prend les deux premiers même quand tous les cours reculent. Face à cette variante, le seuil positif améliore le Sharpe dans chacune des trois sous-périodes, avec un intervalle global qui inclut zéro : l’écart reste descriptif.

<details>
<summary>Comparer les deux contrôles aux mêmes dates</summary>

Les jours en liquidités et le nombre moyen de positions proviennent des compteurs de la simulation complète. Les taux de croissance et les reculs du tableau portent sur l’évaluation après la coupure.

| Essai | Sharpe dév. | Sharpe hors éch. | CAGR hors éch. | Pire baisse hors éch. | Jours en liquidités | Lignes en moyenne |
|---|---|---|---|---|---|---|
| `L14N2` | 0,91 | 0,22 | −9,9 % | −84,3 % | 493 | 1,55 |
| `bottom` | 0,78 | −0,10 | −6,5 % | −47,3 % | 2236 | 0,47 |
| `nofilter` | 0,64 | 0,026 | −27,3 % | −91,8 % | 1 | 2,00 |

| Différence de Sharpe, hors éch. | Écart | IC 95 % | p | 2022 | 2023-2024 | 2025 → 2026-06 |
|---|---|---|---|---|---|---|
| `L14N2` − `bottom` | +0,33 | [−0,83 à 1,47] | 0,30 | −0,76 | −0,41 | +2,19 |
| `L14N2` − `nofilter` | +0,20 | [−0,17 à 0,55] | 0,15 | +0,08 | +0,01 | +0,33 |

Sur 444 revues et 1 085 ordres, `L14N2` compte 493 jours entièrement en dollars sur 3 104 observations avant décision, environ 16 %. La sélection mémorisée comprend en moyenne 1,55 actif. Avec 56 barres, le compteur de jours en liquidités atteint 549. Pour comparer le coût des changements de lignes, rapportez le montant échangé à la valeur du compte à chaque opération.

</details>

## Fichiers — construire un témoin cohérent

Le graphique `shadow` de [main.py](main.py) enregistre avant décision la valeur du compte (`e0` à `e4`), BTCUSD (`b0` à `b4`) et l’indice du panier (`w0` à `w4`). Pour cet indice, le rendement du jour s’applique aux poids déjà en place. Les poids dérivent avec les cours jusqu’au lundi, où ils reviennent à égalité après le calcul du rendement. En l’absence d’une barre pour une autre paire que BTC, sa contribution du jour est nulle. Le cours précédent sert au calcul suivant. Si c’est la barre de BTC qui manque, le programme met à jour les autres cours disponibles sans valoriser l’indice. Une variation déjà absorbée par cette mise à jour peut alors manquer dans le rendement suivant.

Pour interpréter les compteurs, suivez `held` à la fin de `_rebalance`. Cette variable mémorise les actifs sélectionnés après envoi des ordres. Les jours en dollars et le nombre moyen de positions décrivent donc les cibles retenues. Seul le journal des exécutions permet de contrôler les quantités réellement détenues.

La sélection de l’univers pose une autre difficulté. La sonde conserve les paires dont l’historique s’étend du 1er novembre 2017 au 30 juin 2026. Savoir dès 2018 qu’une paire disparaîtra en 2025 suppose de connaître l’avenir. La stratégie et l’indice partagent cette sélection de survivants. Dans la comparaison avec BTC seul, elle peut avantager la stratégie. La liste des candidates, elle, a été fixée avant toute mesure : les plus grosses cryptomonnaies du début 2018 cotées en dollars sur Bitfinex.

<details>
<summary>Retrouver les exclusions et les lacunes du flux</summary>

La sonde du 10 octobre 2026 utilise `Market.BITFINEX` et désactive la recopie des cours absents. Elle retient le premier symbole reconnu pour chaque actif.

| Paire | Motif |
|---|---|
| BCH | Le symbole a changé après la scission de 2020. Le premier ticker que Lean résout, `BCHNUSD`, commence le 2020-11-15. La sonde ne chaîne pas les tickers successifs |
| TRX | première barre le 2018-02-02 |
| XLM | première barre le 2018-05-02 |
| OMG | dernière barre le 2025-07-16 |

Les plus grands écarts entre barres atteignent huit jours sur BTC, ETH, LTC et ETC, contre trois jours au plus pour les paires cotées plus tard. La sonde ne date pas le plus grand écart. Les quatre premières paires sont exactement celles qui étaient cotées avant août 2016 : le trou de huit jours précède donc, selon toute vraisemblance, la fenêtre de mesure. La simulation ordinaire autorise la recopie du dernier cours. Un univers recomposé chaque année demanderait aussi les capitalisations connues à chaque date.

</details>

## Ce que la mesure ne dit pas

- **La pire baisse reste énorme** : −84,3 % hors échantillon et −83,7 % en développement pour `L14N2`. Le filtre de tendance ne protège pas d’une baisse qui commence pendant qu’un actif est détenu : la sortie n’a lieu qu’au lundi suivant, et seulement si le rendement sur `L` jours est devenu négatif ou si un autre actif passe devant.
- **Une période hors échantillon de quatre ans et demi reste courte** pour une classe d’actifs dont le régime change d’une année à l’autre. Contre BTC détenu, l’écart passe de −1,63 sur 2023-2024 à +1,29 sur 2025 → 2026-06.
- **Le panier est petit et daté.** Un panier recomposé chaque année selon la capitalisation du moment serait une autre stratégie.

## Exécution

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la simulation par défaut. Pour retrouver le choix évalué, précisez **`lookback=14` et `top_n=2`** dans les paramètres du projet.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Crypto-Momentum-TopN"
```

| Paramètre | Défaut | Rôle |
|---|---|---|
| `start` / `end` | `2018-01-01` / `2026-06-30` | dates de la fenêtre |
| `lookback` | `28` | `L`, nombre de barres du rendement comparé |
| `top_n` | `3` | `N`, nombre d'actifs retenus |
| `mode` | `top` | `bottom` (les `N` plus faibles, même filtre), `nofilter` (les `N` plus forts sans filtre de tendance), `probe` (sonde des données, aucun ordre) |
| `fee_mult` | `1` | multiplie les frais du modèle de courtier |

Avec `mode=probe`, le début par défaut passe au 1er janvier 2016. Le projet Cloud `37609460` documente la simulation. Les traces (sonde, plans, empreintes, graphiques, statistiques, `results.json`, script producteur) sont conservées hors dépôt sous `QC-traces/20214-crypto-momentum-topn/`.

## Exercices de lecture

1. Le point retenu sur la période de développement est l’un des plus mauvais hors échantillon, et le plus mauvais sur la période de développement est le meilleur hors échantillon. Qu’aurait conclu une mesure sans découpage, qui aurait choisi le point de grille sur toute la fenêtre puis testé ce même point sur toute la fenêtre ?
2. Le panier équipondéré exclut les paires disparues avant 2026, comme la candidate. Pourquoi ce biais du survivant pèse-t-il sur la comparaison avec BTC détenu, mais pas sur la comparaison avec le panier ?
3. Avec `L` = 14, la stratégie passe environ autant de jours en liquidités qu’avec `L` = 56, mais elle change de lignes plus souvent. Quelle grandeur, tirée du journal des ordres, mesurerait ce coût, et comment le comparer d’un point de grille à l’autre alors que la valeur du portefeuille diffère ?

## Références

La corrélation hebdomadaire hors échantillon atteint 0,41 avec BTC et 0,70 avec le panier. Le [registre des comparaisons](../../ML-Training-Pipeline/shadow/league_members.json) référence `L14N2` pour le [calcul hebdomadaire](../../ML-Training-Pipeline/scripts/league_correlation.py) des corrélations avec les autres membres de la ligue (`ML-Training-Pipeline/scripts/league_correlation.py`, #20083). Pour isoler une seule décision, comparez [la rotation entre deux actifs](../BTC-ETH-Rotation/README.md) et [la sortie sur changement de tendance](../EMA-Cross-Crypto/README.md).

[Retour aux projets](../README.md)
