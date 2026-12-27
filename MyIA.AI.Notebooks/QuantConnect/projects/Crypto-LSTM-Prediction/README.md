# Crypto-LSTM-Prediction — Classement quotidien BTC/ETH par DLinear et LSTM

Ce projet QuantConnect prédit chaque jour lequel de BTC ou d'ETH aura le meilleur rendement entre deux clôtures journalières (classement cross-sectionnel, *Hands-On AI Trading*, ch. 8), puis place 98 % du capital sur l'actif choisi. Deux modèles PyTorch apprennent cette même tâche : DLinear (122 paramètres) et un LSTM (56 897 paramètres). Mesuré sur QC Cloud avec quatre graines, DLinear est NO BEATS face à BTC détenu sur 2021-2026 et INCONCLUSIVE sur mars-octobre 2026 ; le LSTM n'est comparé que dans le carnet de recherche.

**Statut** : phase de recherche, basée sur le livre *Hands-On AI Trading* (détail dans [la section Statut](#statut)).

**Version anglaise préservée** : [README.en.md](README.en.md).

## Choisir entre deux actifs qui baissent

Demain, BTC perd 2 % et ETH perd 5 %. Le modèle a choisi BTC. Il reçoit un point pour sa prévision et le portefeuille perd de l’argent. C’est la particularité du classement étudié ici. Il demande lequel des deux actifs fera le mieux entre deux clôtures, même les jours où l’on aurait préféré rester en liquidités.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez de [la dernière clôture connue](#objectif--construire-une-prévision-relative) pour situer la cible. Comparez ensuite [les deux modèles du carnet](#mesures--deux-modèles-sur-les-mêmes-fenêtres) puis [les décisions et leurs coûts](#mesure-sur-qc-cloud-23563). Les tableaux détaillés permettent de suivre une graine d’une période à l’autre.

## Description

Sélection d'actifs crypto par **ranking cross-sectionnel** (Broad Ch8, *Hands-On AI Trading*) : prédire quel actif surperforme l'autre à J+1 (BTC vs ETH), et non un prix absolu. Deux modèles PyTorch sont comparés : DLinear et LSTM.

### Caractéristiques principales

- **Architecture DLinear** (AAAI 2023) : décomposition ultra-simple + couches linéaires, comparée à un LSTM de référence
  - Bloc SeriesDecomposition (séparation tendance/saisonnalité par moyenne mobile sur 25 points)
  - Pas de mécanisme d'attention — version shared-channel : 122 paramètres exactement (deux `nn.Linear(60, 1)`, calculable depuis la classe du notebook)
  - Sur le classement BTC/ETH, elle obtient 52,8 % de classements corrects dans le carnet, contre 51,6 % pour le LSTM ; sur l'ensemble des 2 559 réponses du carnet, BTC l'emporte dans 53,8 % des cas (voir [les mesures du carnet](#mesures--deux-modèles-sur-les-mêmes-fenêtres))

- **Implémentation PyTorch** : stack Deep Learning complète
  - `TensorDataset` et `DataLoader` de PyTorch pour les lots d'apprentissage
  - Module SeriesDecomposition
  - Modèle DLinear (prévision tendance + saisonnière)

- **Cible** : ranking cross-sectionnel BTC vs ETH (`y = 1` si BTC surperforme ETH à J+1, classification binaire)

## Architecture

```
Input → SeriesDecomposition → [Trend, Seasonal] → DLinear → Prediction
         (Moving Avg)
```

### Composants du modèle DLinear

1. **SeriesDecomposition** : décompose la série temporelle en composantes tendance et saisonnières
2. **Couche linéaire de tendance** : projette les features de tendance
3. **Couche linéaire saisonnière** : projette les features saisonnières
4. **Reconstruction** : combine les prédictions tendance + saisonnière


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

## Le code d'origine ne passait aucun ordre (#23563)

Jusqu'à #23563, `main.py` ne pouvait passer aucun ordre, sur aucune fenêtre. Quatre verrous indépendants l'en empêchaient, et chacun suffisait à lui seul.

1. **La planification lève une erreur d'exécution.** `Rebalance` et `CheckRetrain` sont planifiés avec `TimeRules.AfterMarketOpen`. Un actif crypto est coté en continu et n'a pas d'ouverture. Sur QC Cloud, le backtest s'arrête dès le début du préchauffage (« Unable to locate next market open within two weeks »), sans statistique ni ordre. C'est le verrou qui se déclenche en premier.
2. **L'entraînement lève à la première passe.** Les séquences d'entrée ont la forme (N, 60, 11) ; le code y ajoute un axe et obtient (N, 60, 11, 1), alors que `DLinear` et `SimpleLSTM` sont construits pour une seule série. L'exception est attrapée, et le modèle reste non entraîné.
3. **La séquence d'inférence est toujours trop courte.** `build_sequence` demande 70 barres, mais ne construit des vecteurs qu'à partir de la 50ᵉ : au plus 20 vecteurs, pour 60 exigés.
4. **La prédiction lève aussi**, sur la même forme à quatre axes.

Le code d'origine visait aussi une autre stratégie que celle de ce README et de `research.ipynb` : il ne tradait que BTC, sur une cible binaire de hausse de 1 % entraînée avec une perte quadratique, puis lue comme un rendement.

Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) attribue le Sharpe de −0,021 du projet `31855350` à un autre programme utilisant un perceptron. Cette valeur ne renseigne ni DLinear ni le LSTM du classement actuel.

## Portage du classement BTC/ETH (paramètre `fix`)

Le paramètre `fix` choisit le code exécuté. `fix=off` exécute le code d'origine, inchangé ; il sert de témoin. `fix=on` (par défaut) porte dans `main.py` le design de `research.ipynb`, qui fait foi :

- 26 variables journalières : 11 pour BTC, 11 pour ETH, 4 croisées, calculées comme dans le carnet ;
- une séquence de 60 jours qui s'arrête à la clôture t ; la cible vaut 1 si le rendement de BTC dépasse celui d'ETH de t à t+1 ;
- `RankDLinear` (portage du `DLinear` du carnet : canaux partagés, 122 paramètres) ou `RankLSTM` (portage de son `SimpleLSTM` : deux couches de 64 unités, 56 897 paramètres), choisi par le paramètre `model` ; perte `BCEWithLogitsLoss`, Adam, 20 époques ;
- entraînement initial sur l'historique depuis 2017, puis réentraînement tous les 90 jours en fenêtre croissante ; le modèle n'est remplacé qu'après un entraînement réussi ;
- chaque jour, à l'arrivée des barres journalières de t (00:00 UTC, clôture journalière de Binance) : 98 % en BTC si la probabilité dépasse 0,5, 98 % en ETH sinon. La décision part de `OnData` : l'ordre se remplit à l'instant, au cours de t, et la position encaisse le rendement de t à t+1 que le modèle prédit. Le changement de ligne vend d'abord, puis achète sur des liquidités déjà créditées. Un compteur `invalid_orders` (statistique d'exécution) compte les ordres refusés ; un run sain l'a à 0.

La moyenne et l'écart-type qui normalisent les variables sont calculés sur les seules lignes des séquences d'apprentissage (`rank_fit`). Le calcul suppose une exécution au cours de clôture qui vient de servir à la prévision. Un décalage d'exécution changerait le rendement effectivement encaissé.

Le portage n'utilise pas l'Object Store : ses clés sont partagées entre tous les projets, et un modèle chargé d'un autre run aurait vu le futur.

Le carnet suit le même alignement que le portage : sa séquence s'arrête à la clôture t, sa cible compare les rendements de BTC et d'ETH de t à t+1, et le rendement encaissé sur la fenêtre de test est celui de ce même jour. Ré-exécuté avec cet alignement, il garde son verdict, INCONCLUSIVE : DLinear reste devant LSTM, sans se détacher du buy-and-hold BTC (|z| < 2, un z qui mesure la dispersion entre seeds, sans test de Diebold-Mariano).

## Mesure sur QC Cloud (#23563)

Le protocole est fixé dans #23563 avant toute lecture de résultat. Il reprend la règle de #23012 :

- backtests QC Cloud, compte cash Binance, 100 000 USDT au départ, frais Lean ;
- modèle `dlinear` sur quatre graines (0, 1, 7, 42) ;
- trois références : BTC détenu, ETH détenu et 50/50 rééquilibré chaque mois ;
- la règle retenue exige un avantage de Sharpe significatif après correction pour les deux comparaisons, contre BTC et contre le portefeuille partagé à parts égales, pour chaque graine.

Les deux fenêtres exécutent le même `main.py` (sha256 `c6aa416e237a…`). Après la mesure, #23569 n'a modifié `main.py` que par un mot de docstring (`f8138cfe2ff`, docstring seule) : dans `InitializeLegacy`, « temoin des trois verrous de #23563 » devient « temoin des quatre verrous de #23563 ». Le `main.py` du dossier porte sha256 `86612243…`.

Le Sharpe « taux nul » se calcule sur la valeur du portefeuille relevée chaque jour, annualisé par √365. Le Sharpe QC est celui des statistiques du backtest. Les colonnes profit net, drawdown et ordres sont lues dans les statistiques QC. Les frais sont rapportés à la valeur moyenne du portefeuille, par an. La significativité de l'écart de Sharpe vient de `Paradox46Benchmarks/significance.py` : Ledoit-Wolf, bootstrap stationnaire, puis correction de Holm sur les deux références. Aucun paramètre n'a été réglé après lecture.

**Fenêtre w1 : du 2021-01-01 au 2026-03-01 (1 886 jours civils, 1 887 décisions par graine)**

| Bras | Sharpe taux nul | Sharpe QC | Profit net | Drawdown max | Ordres | Frais / an | Décisions BTC / ETH |
|---|---|---|---|---|---|---|---|
| graine 0 | 0,533 | 0,594 | 114,5 % | 81,0 % | 381 | 7,1 % | 1476 / 411 |
| graine 1 | 0,448 | 0,480 | 61,9 % | 83,1 % | 425 | 7,8 % | 1406 / 481 |
| graine 7 | 0,470 | 0,509 | 75,0 % | 81,4 % | 413 | 7,8 % | 1383 / 504 |
| graine 42 | 0,512 | 0,564 | 100,6 % | 80,3 % | 417 | 8,0 % | 1440 / 447 |
| BTC détenu | 0,554 | 0,615 | 131,3 % | 75,8 % | 1 | < 0,1 % | — |
| ETH détenu | 0,630 | 0,789 | 173,7 % | 79,0 % | 1 | < 0,1 % | — |
| 50/50 mensuel | 0,642 | 0,761 | 201,4 % | 75,2 % | 126 | 0,1 % | — |

**Fenêtre w2 : du 2026-03-01 au 2026-10-29 (243 jours civils, 244 décisions par graine)**

| Bras | Sharpe taux nul | Sharpe QC | Profit net | Drawdown max | Ordres | Frais / an | Décisions BTC / ETH |
|---|---|---|---|---|---|---|---|
| graine 0 | 0,804 | 0,853 | 17,3 % | 27,7 % | 53 | 7,8 % | 213 / 31 |
| graine 1 | 0,927 | 1,016 | 20,7 % | 27,9 % | 57 | 8,4 % | 214 / 30 |
| graine 7 | 1,016 | 1,153 | 23,7 % | 29,3 % | 53 | 7,8 % | 210 / 34 |
| graine 42 | 0,990 | 1,119 | 23,3 % | 26,2 % | 65 | 9,7 % | 208 / 36 |
| BTC détenu | 0,845 | 0,900 | 18,0 % | 28,1 % | 1 | 0,1 % | — |
| ETH détenu | 0,675 | 0,739 | 15,7 % | 34,5 % | 1 | 0,1 % | — |
| 50/50 mensuel | 0,769 | 0,832 | 17,5 % | 30,6 % | 16 | 0,2 % | — |

Sur toutes les graines et les deux fenêtres, les compteurs d'exécution sont propres : 0 ordre refusé, 0 jour avec une seule des deux barres, 0 échec d'entraînement. Le modèle a été entraîné 21 fois sur w1 et 3 fois sur w2.

**Verdict, selon la règle de #23563 : NO BEATS sur w1, INCONCLUSIVE sur w2.**

- **w1.** Les quatre graines ont un Sharpe sous celui de BTC détenu : 0,448 à 0,533, contre 0,554. Le 50/50 mensuel fait mieux que toutes (0,642).
- **w2.** La graine 0 reste sous BTC détenu. Les graines 1, 7 et 42 le dépassent (0,927 à 1,016, contre 0,845), mais aucun écart n'est significatif. Contre BTC détenu, la p-value bilatérale de Ledoit-Wolf va de 0,39 à 0,61, et la p-value de Holm vaut 1 partout. Sur 243 jours civils, des séries corrélées entre 0,98 et 0,99 avec BTC détenu ne se départagent pas.

Deux constats expliquent l'écart avec les références :

- **Le modèle reste surtout en BTC** : 73 à 78 % des décisions sur w1, 85 à 88 % sur w2. Le classement ressemble donc à BTC détenu, avec 37 à 49 changements de ligne par an.
- **Chaque changement coûte deux ordres.** Les frais montent à 7 à 10 % de la valeur moyenne par an, contre 0,1 à 0,2 % pour le 50/50. Sur w1, ils pèsent au moins autant que l'écart de rendement annuel composé avec BTC détenu (1,7 à 7,8 points). La mesure ne dit pas si un écart subsisterait sans frais : ce bras n'a pas été mesuré.

`RankLSTM` (`model=lstm`) n'est pas mesuré sur QC Cloud : le verdict ne porte que sur `RankDLinear`.

<details>
<summary>Contrôler le calendrier et les compteurs d’exécution</summary>

Les relevés indiquent 21 entraînements sur la première période et trois sur la seconde. Ils rapportent zéro ordre refusé, zéro journée avec une seule des deux barres et zéro échec d’entraînement. Le programme incrémente `days_btc` ou `days_eth` à chaque décision, même si la position ne change pas.

Les dates effectives de début et de fin sont à vérifier dans les journaux. Les bornes publiées couvrent respectivement 1 886 et 243 dates civiles en comptant les deux extrémités. Les compteurs des tableaux totalisent 1 887 et 244 décisions par graine. Pour expliquer l’écart d’une unité sur chaque période, il faudrait rapprocher le journal horodaté des décisions et celui des barres. Les tableaux conservent les valeurs rapportées.

Le [calcul de significativité](../Paradox46Benchmarks/significance.py) utilise un rééchantillonnage stationnaire et la correction de Holm. Les deux séries de mesures reposent sur une même version du programme, empreinte abrégée `c6aa416e237a`. Le relevé signale une modification du seul texte de documentation entre cette version et celle du dossier.

</details>

## Fichiers

- `main.py` : algorithme QC avec intégration du modèle PyTorch
- `research.ipynb` : notebook de recherche avec entraînement et évaluation du modèle
- `_generate_research.py` : script qui régénère `research.ipynb` (les cellules sont écrites dans le script, il ne lit pas `main.py`)
- `config.json` : configuration du projet (sa description parle encore d'une prévision de BTCUSDT seul)
- `README.en.md` : version anglaise du README

Dans [main.py](main.py), suivez `rank_features`, `rank_dataset`, `rank_fit` puis `RankRebalance`. Le [carnet](research.ipynb) contient les simulations par période et la comparaison des architectures. [Le générateur](_generate_research.py) réécrit le carnet dans le répertoire courant à partir des cellules qu’il contient. Utilisez un répertoire distinct pour préserver les sorties. La [configuration](config.json) conserve une description centrée sur BTC seul.

## Exécution

Avec [LEAN et les données journalières BTCUSDT et ETHUSDT](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Crypto-LSTM-Prediction"
```

Prévoyez PyTorch. Commencez par `fix=on`, `mode=strategy`, `model=dlinear` et `seed=0`. Vérifiez les compteurs `invalid_orders`, `missing_bars` et `train_failures`. Conservez les mêmes dates `start_date` et `end_date` pour les témoins `btc`, `eth` et `5050`. L’option `model=lstm` permet de construire une comparaison supplémentaire.

## Références

- **Paper** : « Are Transformers Effective for Time Series Forecasting? » (AAAI 2023)
- **Livre** : Hands-On AI Trading (chapitre Deep Learning)
- **Notebook associé** : [QC-Py-22-Deep-Learning-LSTM-Python.ipynb](../../Python/QC-Py-22-Deep-Learning-LSTM-Python.ipynb)

Pour approfondir la décomposition, voir *Are Transformers Effective for Time Series Forecasting?* (AAAI, 2023) et le [carnet sur les réseaux récurrents](../../Python/QC-Py-22-Deep-Learning-LSTM-Python.ipynb). Le projet s’inscrit dans le parcours d’apprentissage profond de *Hands-On AI Trading*.

## Statut

Projet de recherche. Le classement BTC/ETH porté depuis `research.ipynb` est mesuré sur QC Cloud (section « [Mesure sur QC Cloud](#mesure-sur-qc-cloud-23563) ») : NO BEATS face à BTC détenu sur 2021-2026, INCONCLUSIVE sur mars-octobre 2026.

---

**Note** : les marchés crypto sont très volatils. Cette stratégie est à but éducatif.

[Retrouver les projets](../README.md) · [Comparer un autre modèle de prévision de prix](../DL-LSTM/README.md)
