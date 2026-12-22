# Temporal-CNN-Prediction — Prévoir la direction de huit ETF avec un perceptron multicouche

Malgré son nom, ce projet LEAN n'utilise pas de convolution : pour chacun de huit ETF, un `MLPClassifier` de scikit-learn, réentraîné chaque mois, classe en hausse, baisse ou stabilité la variation entre le cours `i` et le cours `i + 9`, soit neuf variations, à partir de dix-huit variables calculées sur cinq, dix et vingt séances. Toutes les dix séances, le portefeuille est réparti à parts égales entre les fonds dont la probabilité de hausse dépasse 0,40. Le [carnet](research.ipynb) étudie de son côté un filtre à coefficients fixes sur SPY.

**Classe d'actifs :** Actions US (8 ETF diversifiés : SPY, QQQ, IWM, XLK, XLF, XLV, DIA, EFA)
**Cloud project ID :** aucun (exécution locale)

## Où commence le futur ?

Prenez trois rendements successifs, ceux de lundi, mardi et mercredi. Multipliez-les par 0,5, 0,3 et 0,2, puis additionnez. Le signal est positif. Si l’on examine maintenant le signe du rendement de mardi, que vient-on de mesurer ? Mardi entre déjà dans le calcul et il faut attendre mercredi pour connaître le signal.

Cette petite chronologie permet de comprendre pourquoi deux expériences du [carnet](research.ipynb) donnent des impressions si différentes, et pourquoi une troisième, celle du [programme de marché](main.py), demande encore un autre calendrier.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Lisez d’abord [les deux boucles du carnet](#objectif--placer-la-décision-entre-deux-rendements). Passez ensuite [du filtre fixe au réseau entraîné](#du-filtre-fixe-au-réseau-entraîné) pour retrouver le premier et le dernier prix de la cible.

## Description

Prévision de direction inspirée des CNN temporels, avec un `MLPClassifier` de scikit-learn (128, 64, 32) sur des variables temporelles multi-échelles. Note : malgré le nom, le programme utilise un `MLPClassifier` et aucune couche `Conv1D`. Les variables imitent les motifs temporels d'un CNN aux échelles de 5, 10 et 20 jours. Prévision à trois classes (hausse, baisse, neutre) avec un rééquilibrage toutes les deux semaines, soit dix séances.

## Objectif — Placer la décision entre deux rendements

Sur les 2 766 séances de SPY chargées avec `yfinance` de 2015 à 2025, le carnet applique une fonction `tanh` à la somme pondérée de trois rendements. Elle en conserve le signe. Dans le premier test, lorsque ce signal est positif, le rendement dit « à un jour » est positif dans **67,47 %** des cas.

Pour comprendre ce chiffre, regardez les bornes des tranches. Le signal utilise les rendements d’indices `i`, `i + 1` et `i + 2`. La période évaluée commence à `i + 1`. À un jour, la réponse entière figure donc parmi les entrées. Aux horizons de cinq, dix et vingt jours, les deux premiers rendements évalués sont déjà connus. Ces fréquences ne mesurent pas la capacité à prévoir une variation encore inobservée.

La fonction `backtest_cnn` remet les événements dans l’ordre. Elle utilise les trois rendements **précédant** `i` et applique la position au rendement d’indice `i`. Dans notre exemple, le premier gain que l’on puisse attribuer au signal du mercredi est celui du jeudi.

## Mesures — Ce que devient le filtre sur SPY

| Règle du carnet | Rendement annualisé | Volatilité annualisée | Sharpe du carnet | Recul maximal |
|---|---:|---:|---:|---:|
| Achat si le signal dépasse zéro | 5,59 % | 11,45 % | 0,314 | 19,46 % |
| Seuil porté à 0,05 | −0,28 % | 0,90 % | −2,529 | 2,98 % |
| Seuil de 0,10 ou 0,20 | 0,00 % | 0,00 % | 0,000 | 0,00 % |
| SPY conservé | 13,65 % | 17,79 % | 0,655 | 33,72 % |

Le filtre alterne entre SPY et les liquidités, sans frais de transaction. Relever le seuil réduit les variations du portefeuille jusqu’à les faire disparaître. Le carnet calcule ici le Sharpe en retranchant 2 % au rendement annuel composé puis en divisant par la volatilité annualisée. Quand celle-ci est nulle, il affiche zéro par convention. La série témoin conserve aussi les dates de bord que la boucle du filtre laisse de côté.

## Du filtre fixe au réseau entraîné

Dans LEAN, chaque fonds parmi SPY, QQQ, IWM, XLK, XLF, XLV, DIA et EFA possède son propre perceptron multicouche. Les dix-huit entrées décrivent les rendements sur cinq, dix et vingt séances. Elles comprennent notamment la volatilité, la proportion de hausses, les changements de signe et l’autocorrélation. Les échelles sont choisies à l’avance. Les trois couches cachées de 128, 64 et 32 unités apprennent à combiner ces résumés.

Attention à la différence entre durée et nombre de prix. Pour `_horizon = 10`, la fonction `_build_training_data` compare le cours `i` au cours `i + 9`. **Neuf variations** séparent ces dix prix. Au-dessus de +0,5 %, la classe est la hausse, sous −0,5 %, la baisse, et entre les deux, la stabilité.

<details>
<summary>Vérifier la cible et le repli du portefeuille</summary>

Gardez les prix proches de 100 et placez une hausse ponctuelle de 1 % au neuvième intervalle après `i`. Pour cet exemple, la réponse devient « hausse ». Déplacez le même saut au dixième intervalle en ramenant le neuvième cours à son niveau initial. La réponse redevient « stable » sans changement des entrées.

Le programme attend 284 cours par fonds pour déclencher l’apprentissage mensuel. Avec les réglages par défaut, la boucle construit 253 exemples par historique complet. Le classifieur réserve 10 % des exemples pour son arrêt anticipé. Cette validation interne ne garantit pas une séparation chronologique.

Toutes les dix séances, le programme classe les fonds dont il a obtenu une prévision. Il retient toutes les probabilités de hausse strictement supérieures à 0,40. Si moins de deux passent, il prend les deux meilleurs scores disponibles dans la limite des candidats. Les poids sont égaux. Une probabilité de 0,38 peut ainsi suffire. Sans score exploitable, le programme laisse le portefeuille en place.

</details>

## Paramètres de l'algorithme LEAN

| Paramètre | Valeur |
|--------|-------|
| Modèle | `MLPClassifier` (128, 64, 32), un par fonds, réentraîné chaque mois sur 252 séances, arrêt anticipé sur 10 % des exemples |
| Univers | 8 ETF (SPY, QQQ, IWM, XLK, XLF, XLV, DIA, EFA) |
| Rééquilibrage | toutes les deux semaines (dix séances, `_rebalance_freq`) |
| Cible | dix prix (`_horizon = 10`) : hausse au-dessus de +0,5 %, baisse sous −0,5 %, neutre entre les deux |
| Seuil d'entrée | probabilité de hausse strictement supérieure à 0,40, repli sur les deux meilleurs scores |
| Période et capital | 2015-01-01 → 2026-01-01, 100 000 dollars |

## Fichiers

- `main.py` - Stratégie (v2, `MLPClassifier` sur variables temporelles)
- `research.ipynb` - Filtre à noyau fixe (`tanh` d'une somme pondérée de trois rendements) et ses deux boucles de mesure sur SPY

Comparez le noyau fixe de [research.ipynb](research.ipynb) au `MLPClassifier` de [main.py](main.py). Pour une convolution dont les coefficients sont appris, ouvrez [ML-Temporal-CNN](../ML-Temporal-CNN/README.md). Le [carnet Cloud de l’exemple 14](../../Python/QC-Py-Cloud-07-TemporalCNN-Python.ipynb) attribue au réseau Conv1D du projet `29816576` un Sharpe de 0,734. Ce chiffre ne permet pas d’évaluer le perceptron à huit fonds.

Ce même carnet nomme le projet `29816576` `HandsOn-Ex14-Temporal-CNN` et lui attribue un rendement annualisé de 20,51 %.

## Exécution

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Temporal-CNN-Prediction"`

**QC Cloud :** aucun identifiant de projet n'est enregistré pour ce dossier. Copier les fichiers dans un nouveau projet QC Cloud pour exécuter.

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Temporal-CNN-Prediction"
```

La simulation part de 100 000 dollars sur marge et s’étend du 1er janvier 2015 au 1er janvier 2026. Pour tester la chronologie du carnet, faites commencer la réponse juste après le troisième rendement du signal et comparez les fréquences sur les mêmes dates.

[Retrouver les projets](../README.md) · [Étudier le repli sur deux fonds avec un autre classifieur](../LSTM-Forecasting/README.md)
