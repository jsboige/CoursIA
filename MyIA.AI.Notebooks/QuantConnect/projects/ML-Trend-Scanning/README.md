# ML-Trend-Scanning — À quelle échelle la pente change-t-elle de signe ?

SPY vient de reculer pendant cinq séances et reste en forte hausse sur trois mois. Quelle direction retenir ? Le projet garde les deux lectures, ainsi que trois horizons intermédiaires. Il les fait intervenir deux fois, dans un vote sur la tendance présente et dans une forêt aléatoire qui cherche à prévoir le mouvement à venir.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour suivre un ordre, partez du [calcul des deux signaux](#objectif--faire-voter-cinq-horizons), puis cherchez le poids correspondant dans [la grille d’allocation](#du-score-au-portefeuille). L’expérience sur une droite parfaite permet de vérifier un cas limite sans données de marché.

## Objectif — Faire voter cinq horizons

Sur les 5, 10, 21, 42 et 63 dernières clôtures de SPY, [le programme](main.py) ajuste séparément une droite du prix en fonction du temps. Il divise chaque pente par son erreur standard. À pente égale, une trajectoire qui reste proche de la droite donne en général une statistique t plus grande en valeur absolue.

Pour 60 % du score, chaque fenêtre vote à la hausse au-dessus de 2 et à la baisse sous −2. On retranche les votes baissiers des votes haussiers et l’on divise par le nombre de fenêtres, abstentions comprises. Les 40 % restants proviennent de la moyenne des statistiques t divisée par cinq, puis bornée entre −1 et 1. Les fenêtres partagent leurs dernières observations. Leur accord décrit un même mouvement à plusieurs échelles.

<details>
<summary>Pourquoi une montée parfaitement régulière obtient-elle zéro ?</summary>

Donnez à `_trend_scanning` les 63 prix entiers de 100 à 162. Les cinq droites passent exactement par les observations. L’erreur standard vaut zéro, la division est indéfinie et le code affecte par convention zéro à chaque statistique. `_get_trend_signal` vaut donc zéro.

Ajoutez à chaque prix `0.01 * sin(i)`, avec `i` de 0 à 62 en radians. La pente change à peine, mais les résidus rendent la division possible. Le signal atteint alors +1. Cet écart vient du traitement du cas limite.

</details>

La forêt reçoit les cinq statistiques, quatre rendements passés, trois volatilités et deux distances à des moyennes mobiles. Elle prend la classe `RandomForestClassifier` de `scikit-learn`. Chaque mois, `train_ml` demande 800 barres de SPY. Les variables s’arrêtent au cours d’indice `i − 1`. La réponse dépend du rendement entre `i` et `i + 21`. Elle vaut +1 au-dessus de 2 %, −1 à −2 % ou en dessous, zéro entre ces bornes. La forêt de cent arbres apprend ainsi à relier la forme récente des prix au **rendement sur 21 séances mesuré à partir du premier cours qui suit la dernière observation**.

## Du score au portefeuille

Chaque jour de bourse, trente minutes après l’ouverture, `rebalance` fait la moyenne du signal de tendance et de la classe prédite multipliée par sa probabilité. Si le premier vaut 0,8 et que la forêt annonce une baisse avec une probabilité de 0,6, le résultat vaut 0,1. Le portefeuille garde alors la moitié de son capital en actions.

| Score combiné s, levier par défaut de 1 | Actions SPY | Obligations TLT | Or GLD | Liquidités visées |
|---|---:|---:|---:|---:|
| s > 0,5 | s, plafonné à 80 % | 90 % moins le poids de SPY | 10 % | 0 % |
| 0 < s ≤ 0,5 | 50 % | 30 % | 10 % | 10 % |
| −0,5 < s ≤ 0 | 30 % | 40 % | 20 % | 10 % |
| s ≤ −0,5 | 10 % | 50 % | 30 % | 10 % |

Avant l’entraînement, la contribution de la forêt vaut zéro. Même avec un signal de tendance de +1, le score combiné atteint seulement 0,5. Il faut donc un avis positif de la forêt pour dépasser ce seuil.

## Mesures — Retrouver la période du test

Le [relevé de simulations](../../../../docs/qc/qc-strategies-status.md) rapporte pour 2015–2024 un Sharpe de 0,328, un rendement annualisé de 7,085 %, un recul maximal de 29,4 % et un PSR de 7,84 %. La notice initiale indiquait aussi un Sharpe de 0,292 sans identifiant de simulation. Faute de paramètres comparables, on ne peut attribuer leur écart au choix des fenêtres.

## Fichiers

L’expérience de la section 6, exemple 1 de *Hands-On AI Trading*, se lit ici dans [main.py](main.py). `_trend_scanning` mesure la pente, `_get_features` prépare les entrées de la forêt et `rebalance` en déduit trois poids. Ce dossier ne contient aucun carnet de recherche.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Trend-Scanning"
```

Sur QuantConnect Cloud, copiez `main.py` dans un projet Python, compilez, puis lancez le backtest.

Le programme part de 100 000 sur marge, du 1er janvier 2015 au 31 décembre 2024. Pour étudier l’effet du vote, faites varier `t_stat_threshold` autour de 2 en gardant `max_leverage` à 1. Relevez les jours où le changement de seuil fait franchir une borne du tableau.

[Retrouver les projets](../README.md) · [Distinguer persistance et retour à la moyenne](../ML-Reversion-Trending/README.md)
