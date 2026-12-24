# LSTM-Forecasting — Peut-on acheter sans prévision ?

Un lundi matin, un fonds obtient une probabilité de hausse de 0,58. Les cinq suivants se situent sous 0,50. Pour le dernier, le modèle n’est pas encore prêt. Le programme peut pourtant lui confier la moitié du portefeuille. Pour comprendre cette décision, il faut suivre à la fois la valeur attribuée à une prévision manquante et la règle qui impose de détenir au moins deux fonds.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez de [la sélection du lundi](#objectif--du-signe-de-demain-aux-poids-du-lundi), puis comparez [les deux portefeuilles](#mesures--un-risque-plus-faible-et-un-rendement-moindre). Pour étudier les portes d’une mémoire récurrente, allez au [carnet sur SPY](#la-mémoire-du-carnet).

## Objectif — Du signe de demain aux poids du lundi

[Le programme LEAN](main.py) suit SPY, QQQ, IWM, EFA, TLT, GLD et IEF. Malgré son nom, le projet n’utilise pas de LSTM, pour long short-term memory, un réseau de neurones récurrent dont des portes décident ce que la mémoire garde du passé. Chaque fonds possède un perceptron multicouche, `MLPClassifier`, de la bibliothèque `scikit-learn`, qui reçoit dix-huit résumés des rendements passés. Ces dix-huit variables jouent le rôle de la mémoire de séquence d’un LSTM. La réponse attendue vaut un si la prochaine séance se termine en hausse, zéro sinon. Le modèle apprend à estimer une probabilité **à une séance**, même si l’on ne revoit le portefeuille que le lundi, trente minutes après l’ouverture.

Dès qu’un modèle est prêt, les sept fonds entrent dans le classement. `_predict_proba` attribue 0,50 à un fonds sans modèle, sans données suffisantes ou dont la prévision a échoué. Le programme retient les probabilités supérieures ou égales à 0,52, dans la limite de quatre. S’il en trouve moins de deux, il complète la sélection en reprenant les meilleurs scores restants. Les fonds retenus se partagent le capital à parts égales, et les fonds non retenus sont vendus.

Dans notre exemple, 0,50 arrive en deuxième position. Les deux fonds reçoivent chacun 50 % du capital. La courbe `MLP P(up)` permet de retrouver leurs scores. Pour interpréter une valeur de 0,50, consultez aussi le journal d’apprentissage et les erreurs de prévision.

<details>
<summary>Reconstruire les dix-huit variables et les exemples d’apprentissage</summary>

L’indicateur de variation sur une séance (`roc` dans le code) est amorcé à partir de 342 jours civils d’historique, soit la fenêtre d’apprentissage de 252 jours, les 60 jours de rendements servant à construire les variables et 30 jours de plus. La fonction `_build_features` utilise six rendements décalés (de 1, 2, 3, 5, 10 et 20 séances), trois volatilités (sur 5, 10 et 20 séances), un indicateur de type RSI sur quatorze séances, ramené entre 0 et 1, trois sommes de rendements (sur 5, 10 et 20 séances), trois autocorrélations (aux décalages 1, 2 et 5) et deux moyennes (sur 5 et 10 séances). Parmi les sommes, celle à vingt séances additionne les rendements journaliers sans les composer.

Au premier arbitrage du mois, `_train_all_models` prend au plus les 252 derniers rendements. Sur une fenêtre complète, il reste 186 exemples après constitution de l’historique et réservation du rendement suivant. Une seule classe présente suffit à faire sauter l’ajustement du fonds.

La chaîne, un `Pipeline` de la bibliothèque `scikit-learn`, standardise les variables avec un `StandardScaler` puis ajuste deux couches cachées de 64 et 32 unités avec activation ReLU. La graine vaut 42, la limite 300 itérations et la fraction de validation interne 15 % pour l’arrêt anticipé. L’exactitude inscrite au journal est recalculée sur les exemples fournis à l’apprentissage.

</details>

## Mesures — Un risque plus faible et un rendement moindre

La simulation Cloud du 5 novembre 2026, menée dans l’espace `ESGF_School` (une organisation QuantConnect), compare le perceptron à la détention de SPY seul, à 100 % du portefeuille, du 1er janvier 2015 au 1er janvier 2026. Les deux portefeuilles partent de 100 000 dollars sur marge avec les mêmes réglages de courtage, ceux du code (`set_brokerage_model`). Avec la graine fixe (`random_state=42`), le code est déterministe.

| Mesure | Stratégie | SPY détenu |
|---|---|---|
| Projet QC | 38971336 | 38971340 |
| Simulation | `4bc59cadd7b457e4bd290a06629e9b08` | `d0b256afefb66651f1b5a26a943bca30` |
| Sharpe (QC, avec taux sans risque) | 0,565 | 0,537 |
| Rendement annualisé | 11,6 % | 13,4 % |
| Recul maximal | 29,9 % | 33,5 % |
| PSR (QC) | 3,2 % | 2,5 % |
| Ordres | 2 110 | 1 |
| Volatilité annualisée (trace) | 11,9 % | 15,7 % |

La stratégie cède 1,8 point de rendement annuel composé à SPY. Elle fluctue aussi moins. Sur les valeurs du portefeuille relevées les jours ouvrés dans la trace « Strategy Equity » des backtests, son bêta par rapport à SPY est de 0,50 et leur corrélation de 0,66. Les frais cumulés représentent 4,2 % du capital initial. L’écart de Sharpe de +0,028 repose sur une seule trajectoire et sa significativité n’a pas été testée. Le verdict rapporté est **`NO BEATS`**.

<details>
<summary>Retrouver la mesure antérieure</summary>

La version 2.1, celle du fichier `main.py`, indiquait un Sharpe de 0,525, un rendement annualisé de 11,3 % et un recul de 32,5 %, sans fenêtre ni mode de mesure. Le projet `29443476` donnait le 16 juin 2026, lors de la [pull request #3135](https://github.com/jsboige/CoursIA/pull/3135), ce même Sharpe et un PSR de 13,4 %. Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) consigne cette période de mesures. Le code de calcul est resté identique entre juin et novembre : le fichier `main.py` ne diffère de celui de juin que par ses textes de documentation, en tête de la classe et de la méthode `_build_features`. Pour le PSR, LEAN soustrait le taux sans risque depuis juillet 2026, ce qui peut expliquer une partie de la baisse de 13,4 % à 3,2 % ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Une révision des prix ajustés pourrait aussi contribuer à l’écart, sans que les données disponibles permettent de l’établir.

</details>

## La mémoire du carnet

Sur SPY de 2015 à 2025, [research.ipynb](research.ipynb) calcule à la main l’état d’une cellule LSTM. Les coefficients des portes sont fixés pour l’expérience. Suivez la part de mémoire conservée, la nouvelle information admise et la partie transmise à la sortie. À chaque séance, le signe de cette sortie détermine si le portefeuille reçoit le rendement suivant.

Avec les coefficients de départ, la simulation simplifiée affiche 4,40 % de rendement annualisé et 0,209 de Sharpe, contre 13,65 % et 0,655 pour SPY conservé. La colonne Sharpe utilise ici le rendement annuel composé diminué de 2 %, divisé par la volatilité annualisée. Changer les coefficients des portes modifie cette expérience sur SPY. Le perceptron du programme reçoit directement ses variables historiques et ne possède aucune de ces portes.

## Fichiers

Retrouvez la règle de repli dans `_rebalance` de [main.py](main.py) et la propagation de la mémoire dans `lstm_cell` du [carnet](research.ipynb). La [correspondance avec le livre](../../BOOK_MAPPING.md) explique pourquoi le numéro d’exemple 7 parfois associé à ce projet prête à confusion : le texte de documentation de `main.py` indique « Hands-On AI Trading, Ch06/Ex07 ». L’exemple 7 du chapitre 6 de *Hands-On AI Trading* traite des divisions d’actions.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/LSTM-Forecasting"
```

Prévoyez les cours des sept fonds. Les réglages sont définis dans le programme. Pour refaire l’expérience des portes, exécutez séparément le carnet avec un accès aux cours de SPY via `yfinance`.

Sur QuantConnect Cloud, plutôt qu’avec la commande `lean`, créez un projet Python, copiez-y `main.py`, compilez, puis lancez le backtest. Le code ne prend aucun paramètre : la fenêtre, du 1er janvier 2015 au 1er janvier 2026, le capital de 100 000 dollars et le courtage, Interactive Brokers avec un compte sur marge, y sont codés dans `initialize`.

[Retrouver les projets](../README.md) · [Étudier un LSTM entraîné sur les prix](../DL-LSTM/README.md) · [Comparer des probabilités à trois classes](../Temporal-CNN-Prediction/README.md)
