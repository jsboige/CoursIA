# Rotation entre bitcoin et ether — choisir quand les deux baissent

En quatre semaines, le bitcoin perd 5 % et l’ether 10 %. Le lundi, la stratégie choisit le bitcoin. Une baisse suffit donc à faire entrer un actif en portefeuille, pourvu que l’autre ait davantage reculé. Cet exemple résume l’intérêt de la force relative et sa limite. Elle désigne un gagnant même quand les deux placements perdent de la valeur.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez de [la décision du lundi](#objectif--comparer-deux-variations), puis [inversez le choix](#mesures--inverser-le-classement) pour voir ce que le classement apporte. Les [paramètres](#exécution-et-paramètres) permettent de séparer la durée du signal de la fréquence des décisions.

## Objectif — comparer deux variations

[main.py](main.py) suit BTCUSD et ETHUSD sur un compte au comptant de 100 000 dollars. Après la phase d’initialisation, il attend les deux barres journalières et compare les taux de variation sur 28 barres. En mode hebdomadaire, le programme reconnaît le lundi à l’horodatage de LEAN, qui correspond ici à la clôture du dimanche en temps universel.

Une égalité laisse la position intacte. Il en va de même si un indicateur manque, si une seule barre arrive ou si le gagnant est déjà détenu. Au premier choix, le portefeuille peut donc rester liquide. Ensuite, **aucun seuil de rendement ne commande une sortie vers le dollar**. Le [croisement de moyennes mobiles](../EMA-Cross-Crypto/README.md) offre un point de comparaison pour étudier une telle sortie : lui passe en liquidités quand son signal se retourne. La question posée ici est inverse. On se demande si la **force relative** entre deux actifs corrélés suffit à battre leur simple détention.

Quand le gagnant change, le programme calcule la quantité à acheter avant de vendre. Pour une valeur de compte de 1 000 dollars et un cours fictif de 100, il demande 9,9 unités. Il vend d’abord la position sortante, puis transmet l’achat arrondi à six décimales. Les 99 % sont une cible au changement de support. Le poids peut ensuite dériver d’une semaine à l’autre.

## Mesures — inverser le classement

Que devient la performance si, aux mêmes dates, on achète systématiquement le plus faible des deux ? Le contrôle `weaker` échange les jours d’exposition à BTC et à ETH observés dans la rotation principale. Sur 2017–2022, l’écart de Sharpe en faveur du plus fort paraît marqué. À partir de 2023, il tombe à +0,06.

Pour juger la règle, le [protocole de comparaison](https://github.com/jsboige/CoursIA/issues/20189) (#20189, sur le modèle commun de la ligue de stratégies, #19821) a été écrit avant le premier backtest. Il retient deux placements plus simples, BTC détenu et un portefeuille ramené chaque lundi à parts égales entre BTC et ETH. Les deux sont reconstruits sans frais à partir des mêmes clôtures. La rotation supporte les frais du modèle de courtage. ETH seul et le choix du plus faible éclairent la lecture sans intervenir dans le verdict.

| Essai | Sharpe | CAGR | Pire baisse |
|---|---|---|---|
| `base` (candidate) | 1,20 | 90,3 % | −84,0 % |
| BTC détenu | 0,97 | 53,2 % | −82,9 % |
| 50/50 rééquilibré le lundi | 1,10 | 71,7 % | −87,5 % |
| ETH détenu (descriptif) | 1,06 | 73,4 % | −93,8 % |

La croissance annuelle composée de 90,3 % de la rotation s’accompagne d’un recul maximal de 84 %. Son Sharpe à taux nul dépasse celui des deux témoins sur l’ensemble de la période. Les deux écarts deviennent pourtant négatifs entre janvier 2023 et juin 2026. Leurs intervalles de confiance sur la période complète contiennent zéro. Le verdict **`NO BEATS`** signifie que les données ne permettent pas d’établir l’avantage de la rotation : l’écart est positif contre les deux références, significatif contre aucune.

La pire baisse a une cause simple. Toujours investie, la stratégie subit chaque krach des cryptomonnaies en entier, quel que soit l’actif détenu.

| Différence de Sharpe | Écart | IC 95 % | p | p corrigée | 2017-2019 | 2020-2022 | 2023 → 2026-06 |
|---|---|---|---|---|---|---|---|
| `base` − BTC détenu | +0,23 | [−0,20 à 0,68] | 0,16 | 0,32 | +0,41 | +0,50 | −0,40 |
| `base` − 50/50 | +0,10 | [−0,17 à 0,35] | 0,25 | 0,32 | +0,16 | +0,16 | −0,10 |

<details>
<summary>Comparer le contrôle inversé, les coûts et les dates</summary>

| Essai | Sharpe | CAGR | Pire baisse |
|---|---|---|---|
| `weaker` | 0,70 | 27,3 % | −93,0 % |

| Différence de Sharpe | Écart | IC 95 % | 2017-2019 | 2020-2022 | 2023 → 2026-06 |
|---|---|---|---|---|---|
| `base` − `weaker` | +0,49 | de −0,026 à 1,04 | +0,77 | +0,54 | +0,06 |

Cet écart est observé sur la fenêtre même de la mesure : il ne vaut pas règle.

Le relevé du 10 octobre 2026 (2026-10-10), fait par `main.py` dans le moteur LEAN de QuantConnect Cloud, indique 3 503 barres pour chaque paire, sans jour manquant, entre le 28 novembre 2016, début de l’initialisation, et le 30 juin 2026. La première décision intervient le 2 janvier 2017. La comparaison couvre 3 466 jours à partir du 3 janvier. Le choix du flux `Market.BITFINEX` repose sur une sonde portant sur quatre places : la règle demandait celle dont l’historique journalier des deux paires en dollars est le plus long. Les frais sont ceux du modèle de courtier Bitfinex de LEAN. Les premières observations disponibles y remontaient au 14 janvier 2013 pour BTCUSD et au 9 mars 2016 pour ETHUSD.

Le Sharpe de comparaison est annualisé sur 365 jours. Le rééchantillonnage circulaire utilise des blocs de 21 jours, 10 000 tirages et la graine 18921. La correction de Holm donne 0,32 dans les deux cas. Faute d’écart significatif, la règle inscrite au départ exclut la grille de paramètres et l’essai à frais doublés. Les statistiques du moteur suivent une convention distincte, avec un Sharpe QC de 2,01 et un PSR de 69,4 %.

Les corrélations hebdomadaires atteignent 0,76 entre la rotation et BTC, 0,88 entre la rotation et ETH et 0,66 entre les deux actifs. Même en changeant de support, le portefeuille reste très lié aux deux marchés. La corrélation avec les autres membres de la ligue se calcule avec `ML-Training-Pipeline/scripts/league_correlation.py` (#20083).

</details>

## Fichiers et chronologie de la mesure

Dans [`on_data`](main.py), le graphique `shadow` enregistre avant la décision la valeur du compte (`e0` à `e4`) et les clôtures de BTC (`b0` à `b4`) et d’ETH (`h0` à `h4`). Les cinq suffixes alternent. Les compteurs de durée lisent la dernière cible mémorisée à ce même instant. On comprend ainsi les deux jours comptés en liquidités jusqu’à la première décision incluse, puis les 1 962 jours attribués à BTC et les 1 505 à ETH.

Le décompte des ordres fournit un contrôle de cohérence interne. Un achat initial suivi de 102 changements à deux ordres chacun donne les 205 ordres rapportés. Cela fait une bascule toutes les cinq semaines environ. Pour vérifier les exécutions, il faudrait encore rapprocher les quantités demandées des transactions effectivement remplies.

## Exécution et paramètres

Depuis la racine du dépôt, après la [configuration de LEAN](../../GETTING-STARTED.md), lancez la simulation de référence.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/BTC-ETH-Rotation"
```

| Paramètre | Défaut | Rôle |
|---|---|---|
| `start` / `end` | `2017-01-01` / `2026-06-30` | dates de la fenêtre |
| `lookback` | `28` | nombre de barres du rendement comparé |
| `review` | `weekly` | revue chaque lundi (`weekly`) ou chaque jour (`daily`) |
| `mode` | `stronger` | `weaker` détient l'actif le plus faible (contrôle) |
| `fee_mult` | `1` | multiplie les frais du modèle de courtier |

Le libellé `base` des tableaux correspond à `mode=stronger`. Commencez par ne modifier que `mode`. À calendrier identique, quel effet une égalité prolongée aurait-elle sur le nombre de bascules ? Essayez ensuite `review=daily` en conservant les 28 barres pour mesurer le coût des décisions supplémentaires.

## Exercices de lecture

1. Le contrôle `weaker` passe exactement les jours BTC de `base` dans ETH, et inversement. Pourquoi est-ce une conséquence directe du code, et que contrôle cette symétrie ?
2. La pire baisse de `base` (−84,0 %) est proche de celle du BTC détenu (−82,9 %). Quelle propriété de la règle l’explique, et quelle jambe faudrait-il ajouter pour la réduire ?
3. L’écart `base` − BTC détenu change de signe sur la dernière sous-période. Que faudrait-il mesurer, et sur quelle fenêtre, pour savoir s’il s’agit d’un changement de régime ou d’un tirage défavorable ?

## Références

La simulation documentée porte le numéro de projet QuantConnect `37602829`. Les traces (plans, empreintes, graphiques, statistiques, positions fermées, `results.json`) se trouvent hors dépôt dans `QC-traces/20189-btc-eth-rotation/`. Le [registre des comparaisons](../../ML-Training-Pipeline/shadow/league_members.json) associe `btc-eth-rotation` au [calcul des corrélations hebdomadaires](../../ML-Training-Pipeline/scripts/league_correlation.py).

[Élargir le classement à onze actifs](../Crypto-Momentum-TopN/README.md) · [Retour aux projets](../README.md)
