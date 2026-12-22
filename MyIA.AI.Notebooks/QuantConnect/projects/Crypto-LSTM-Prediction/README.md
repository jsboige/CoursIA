# Crypto-LSTM-Prediction — Choisir entre deux actifs qui baissent

Demain, BTC perd 2 % et ETH perd 5 %. Le modèle a choisi BTC. Il reçoit un point pour sa prévision et le portefeuille perd de l’argent. C’est la particularité du classement étudié ici. Il demande lequel des deux actifs fera le mieux entre deux clôtures, même les jours où l’on aurait préféré rester en liquidités.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez de [la dernière clôture connue](#objectif--construire-une-prévision-relative) pour situer la cible. Comparez ensuite [les deux modèles du carnet](#mesures--deux-modèles-sur-les-mêmes-fenêtres) puis [les décisions et leurs coûts](#du-classement-aux-ordres). Les tableaux détaillés permettent de suivre une graine d’une période à l’autre.

## Objectif — Construire une prévision relative

Chaque jour, le programme rapproche les cours de BTC et d’ETH sur leurs dates communes. Il construit onze variables par actif à partir des prix, des rendements et de la volatilité. Quatre variables décrivent leur relation, dont le logarithme du rapport des prix et la corrélation des rendements. À la clôture du jour t, le réseau reçoit **soixante jours de vingt-six variables**.

La classe vaut un si le rendement de BTC entre t et t + 1 dépasse strictement celui d’ETH. À égalité, elle vaut zéro. On peut produire une prévision dès la clôture t, mais il faut attendre les deux clôtures suivantes, une par actif, pour la noter. Dans [main.py](main.py), `rank_dataset` exclut donc de l’apprentissage la dernière fenêtre, dont la réponse manque encore. Changer uniquement le dernier cours de BTC peut modifier la dernière réponse connue sans changer aucune des entrées qui ont servi à la prédire.

Deux architectures PyTorch apprennent cette même tâche. Le LSTM conserve une mémoire au fil de la séquence. DLinear sépare chaque série en une tendance lissée sur vingt-cinq points et un résidu. Il moyenne les canaux de chaque composante, applique deux transformations linéaires et additionne leurs sorties. Avec soixante poids et un biais par transformation, on retrouve **122 paramètres**, contre 56 897 pour le LSTM.

## Mesures — Deux modèles sur les mêmes fenêtres

Le [carnet de recherche](research.ipynb) charge 2 610 journées communes via `yfinance` du 9 novembre 2017 au 31 décembre 2024. Après le calcul des variables, il reste 2 560 dates et 2 559 réponses connues. BTC l’emporte dans 53,8 % des cas. C’est un premier repère pour évaluer ce qu’apporte un classement quotidien.

| Résultats du carnet, cinq périodes et quatre graines | DLinear | LSTM |
|---|---:|---:|
| Classement correct, moyenne ± écart-type | 52,8 ± 2,8 % | 51,6 ± 1,7 % |
| Sharpe moyen ± écart-type | 0,676 ± 1,231 | 0,542 ± 1,118 |
| Essais à Sharpe positif | 16 sur 20 | 16 sur 20 |

Le modèle le plus petit obtient la meilleure moyenne. La dispersion entre périodes et graines reste grande devant la différence. Le carnet affiche **`INCONCLUSIVE`** face à la détention de BTC. Pour départager les modèles, il faudrait notamment comparer leurs rendements sur les mêmes dates de test.

<details>
<summary>Lire les coûts et le score z du carnet</summary>

Les graines sont 0, 7, 42 et 99. Dans chaque bloc de test, les cinquante-neuf premières observations servent à former la première séquence complète. La simulation prélève dix points de base à chaque changement d’actif. Elle additionne les rendements nets pour afficher le cumul de la stratégie, alors que le cumul de BTC par période est composé.

Le Sharpe du carnet est annualisé sur 252 jours. Le calcul final compare la moyenne des essais au Sharpe de BTC sur toute la série, soit 0,610. Il divise la différence par la dispersion des essais. Le z de 0,05 pour DLinear et celui de −0,06 pour le LSTM sont donc des écarts descriptifs. Les quatre graines réutilisent les mêmes périodes et ne fournissent pas quatre historiques de marché indépendants.

</details>

## Du classement aux ordres

Avec `fix=on`, le programme ajuste la normalisation sur les données d’apprentissage, entraîne le modèle sur les données disponibles depuis 2017 et reprend l’apprentissage tous les 90 jours avec un historique croissant. Il ne remplace le modèle qu’après un ajustement réussi. Il n’importe aucun modèle d’une autre simulation depuis l’Object Store.

Quand les deux barres journalières arrivent, `OnData` déclenche la décision. Au-dessus de 0,5 de probabilité de surperformance, le choix est BTC. Sinon, c’est ETH. À l’entrée, le programme vise 98 % du capital. Il conserve la position si le choix ne change pas. Pour basculer, il faut vendre puis acheter. Le calcul suppose une exécution au cours de clôture qui vient de servir à la prévision. Un décalage d’exécution changerait le rendement effectivement encaissé.

Les simulations Cloud partent de 100 000 USDT au comptant. Elles mesurent **DLinear seulement**, avec les frais du moteur. Le Sharpe à taux nul y est annualisé sur 365 jours. Le Sharpe QC est celui du rapport du moteur. Les simulations rapportent 1 887 décisions par graine sur la première période et 244 sur la seconde. La règle retenue exige un avantage de Sharpe significatif après correction pour les deux comparaisons, contre BTC et contre le portefeuille partagé à parts égales, pour chaque graine.

**Du 1er janvier 2021 au 1er mars 2026, `NO BEATS`.** À taux nul, les quatre Sharpe vont de 0,448 à 0,533. Détenir BTC donne 0,554 et revenir chaque mois à parts égales donne 0,642. BTC représente déjà 73 à 78 % des décisions de la stratégie.

<details>
<summary>Comparer les quatre graines et les trois témoins sur la première période</summary>

| Portefeuille | Sharpe taux nul | Sharpe QC | Profit net | Recul maximal | Ordres | Frais / an | Décisions BTC / ETH |
|---|---|---|---|---|---|---|---|
| graine 0 | 0,533 | 0,594 | 114,5 % | 81,0 % | 381 | 7,1 % | 1476 / 411 |
| graine 1 | 0,448 | 0,480 | 61,9 % | 83,1 % | 425 | 7,8 % | 1406 / 481 |
| graine 7 | 0,470 | 0,509 | 75,0 % | 81,4 % | 413 | 7,8 % | 1383 / 504 |
| graine 42 | 0,512 | 0,564 | 100,6 % | 80,3 % | 417 | 8,0 % | 1440 / 447 |
| BTC détenu | 0,554 | 0,615 | 131,3 % | 75,8 % | 1 | &lt; 0,1 % | — |
| ETH détenu | 0,630 | 0,789 | 173,7 % | 79,0 % | 1 | < 0,1 % | — |
| 50/50 mensuel | 0,642 | 0,761 | 201,4 % | 75,2 % | 126 | 0,1 % | — |

</details>

**Du 1er mars au 29 octobre 2026, `INCONCLUSIVE`.** Les graines 1, 7 et 42 dépassent le Sharpe de BTC à taux nul, la graine 0 reste en dessous. La corrélation avec BTC atteint 0,98 à 0,99. Pour les trois écarts positifs, les valeurs p bilatérales vont de 0,39 à 0,61 et les valeurs corrigées valent 1. Le résultat ne permet pas de départager ces portefeuilles.

<details>
<summary>Comparer les quatre graines et les trois témoins sur la seconde période</summary>

| Portefeuille | Sharpe taux nul | Sharpe QC | Profit net | Recul maximal | Ordres | Frais / an | Décisions BTC / ETH |
|---|---|---|---|---|---|---|---|
| graine 0 | 0,804 | 0,853 | 17,3 % | 27,7 % | 53 | 7,8 % | 213 / 31 |
| graine 1 | 0,927 | 1,016 | 20,7 % | 27,9 % | 57 | 8,4 % | 214 / 30 |
| graine 7 | 1,016 | 1,153 | 23,7 % | 29,3 % | 53 | 7,8 % | 210 / 34 |
| graine 42 | 0,990 | 1,119 | 23,3 % | 26,2 % | 65 | 9,7 % | 208 / 36 |
| BTC détenu | 0,845 | 0,900 | 18,0 % | 28,1 % | 1 | 0,1 % | — |
| ETH détenu | 0,675 | 0,739 | 15,7 % | 34,5 % | 1 | 0,1 % | — |
| 50/50 mensuel | 0,769 | 0,832 | 17,5 % | 30,6 % | 16 | 0,2 % | — |

</details>

D’une période à l’autre, les frais annuels de la stratégie représentent 7,1 à 9,7 % de l’encours moyen, contre 0,1 à 0,2 % pour le partage mensuel. Les 37 à 49 changements d’actif par an expliquent pourquoi la rotation mérite autant d’attention que l’exactitude. Il manque une simulation identique sans frais pour isoler leur effet sur le classement final.

<details>
<summary>Contrôler le calendrier et les compteurs d’exécution</summary>

Les relevés indiquent 21 entraînements sur la première période et trois sur la seconde. Ils rapportent zéro ordre refusé, zéro journée avec une seule des deux barres et zéro échec d’entraînement. Le programme incrémente `days_btc` ou `days_eth` à chaque décision, même si la position ne change pas.

Les dates effectives de début et de fin sont à vérifier dans les journaux. Les bornes publiées couvrent respectivement 1 886 et 243 dates civiles en comptant les deux extrémités. Les compteurs des tableaux totalisent 1 887 et 244 décisions par graine. Pour expliquer l’écart d’une unité sur chaque période, il faudrait rapprocher le journal horodaté des décisions et celui des barres. Les tableaux conservent les valeurs rapportées.

Le [calcul de significativité](../Paradox46Benchmarks/significance.py) utilise un rééchantillonnage stationnaire et la correction de Holm. Les deux séries de mesures reposent sur une même version du programme, empreinte abrégée `c6aa416e237a`. Le relevé signale une modification du seul texte de documentation entre cette version et celle du dossier.

</details>

## Fichiers

Dans [main.py](main.py), suivez `rank_features`, `rank_dataset`, `rank_fit` puis `RankRebalance`. Le [carnet](research.ipynb) contient les simulations par période et la comparaison des architectures. [Le générateur](_generate_research.py) réécrit le carnet dans le répertoire courant à partir des cellules qu’il contient. Utilisez un répertoire distinct pour préserver les sorties. La [configuration](config.json) conserve une description centrée sur BTC seul.

<details>
<summary>Reconnaître l’expérience historique sur BTC seul</summary>

Le réglage `fix=off` conserve une autre tâche, prévoir une hausse de BTC supérieure à 1 %. La cible binaire y est ajustée par erreur quadratique et la sortie est lue comme un rendement.

Sur un marché ouvert en continu, la recherche d’une prochaine ouverture a interrompu la simulation avant le premier ordre. D’autres obstacles subsistent dans ce chemin. L’entraînement ajoute un quatrième axe aux séquences de onze variables, et la prédiction ajoute le même axe alors que les réseaux attendent une seule série. De plus, sur les 70 barres demandées pour prévoir, le calcul des variables laisse au plus 20 observations pour une séquence qui en exige 60.

Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) attribue le Sharpe de −0,021 du projet `31855350` à un autre programme utilisant un perceptron. Cette valeur ne renseigne ni DLinear ni le LSTM du classement actuel.

</details>

## Exécution

Avec [LEAN et les données journalières BTCUSDT et ETHUSDT](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Crypto-LSTM-Prediction"
```

Prévoyez PyTorch. Commencez par `fix=on`, `mode=strategy`, `model=dlinear` et `seed=0`. Vérifiez les compteurs `invalid_orders`, `missing_bars` et `train_failures`. Conservez les mêmes dates `start_date` et `end_date` pour les témoins `btc`, `eth` et `5050`. L’option `model=lstm` permet de construire une comparaison supplémentaire.

## Références

Pour approfondir la décomposition, voir *Are Transformers Effective for Time Series Forecasting?* (AAAI, 2023) et le [carnet sur les réseaux récurrents](../../Python/QC-Py-22-Deep-Learning-LSTM-Python.ipynb). Le projet s’inscrit dans le parcours d’apprentissage profond de *Hands-On AI Trading*.

[Retrouver les projets](../README.md) · [Comparer un autre modèle de prévision de prix](../DL-LSTM/README.md)
