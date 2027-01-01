# Python/research/ — notebooks de recherche *companions* du parcours QC-Py

[← parcours QC-Py](../README.md) | [→ hub de recherche standalone](../../research/README.md) | [→ projets](../../projects/)

Ce dossier porte les **notebooks de recherche appariés aux notebooks de cours** du parcours
[QC-Py](../README.md) — catégorie **(b) research companion** de la classification par modalité
d'exécution du [README Python](../README.md). Chaque companion approfondit, sur QuantBook, le
workflow démontré dans le notebook de cours correspondant : on y refait le geste de recherche —
charger l'historique, construire les features, entraîner, évaluer, persister le modèle — avant de
le porter dans un `main.py`.

## Comment lire ce README

- **Vous cherchez le companion d'un chapitre** : la colonne « Companion de » de la table ci-dessous
  donne le notebook de cours que chaque carnet prolonge.
- **Vous voulez voir la chaîne complète** : commencez par `QC-Py-Research-01-Classification-Python.ipynb`, qui va du
  chargement QuantBook à la persistance du modèle dans l'ObjectStore.
- **Vous voulez le volet deep learning** : `QC-Py-Research-02-LSTM-Python.ipynb` reprend la même chaîne avec PyTorch
  et une entrée séquentielle.
- **Vous hésitez entre les deux dossiers « research »** : la section [Ne pas confondre avec le
  hub](#ne-pas-confondre-avec-le-hub-quantconnectresearch) tranche entre les deux emplacements.
- Les nombres d'inventaire vivent dans le bloc `CATALOG-STATUS` et le catalogue généré ; ce README
  ne les recopie pas.

## Parcours principal

| Notebook | Ce qu'on y apprend | Companion de |
|---|---|---|
| [`QC-Py-Research-01-Classification-Python.ipynb`](QC-Py-Research-01-Classification-Python.ipynb) | Charger SPY et QQQ sur QuantBook, construire des features techniques (RSI, EMA, MACD) et une cible de direction, entraîner un `RandomForestClassifier` sous validation temporelle, lire le `classification_report`, puis persister le modèle dans l'ObjectStore pour `main.py` | [QC-Py-19-ML-Supervised-Classification-Python](../QC-Py-19-ML-Supervised-Classification-Python.ipynb) — support de recherche du projet [`projects/ML-Classification/`](../../projects/ML-Classification/README.md) |
| [`QC-Py-Research-02-LSTM-Python.ipynb`](QC-Py-Research-02-LSTM-Python.ipynb) | Normaliser des séries de prix, découper des séquences temporelles, définir et entraîner un LSTM PyTorch, suivre la perte, comparer prédictions et réalisé, sauvegarder le modèle dans l'ObjectStore pour l'intégration dans `main.py` | [QC-Py-22-Deep-Learning-LSTM-Python](../QC-Py-22-Deep-Learning-LSTM-Python.ipynb) — support de recherche du projet [`projects/DL-LSTM/`](../../projects/DL-LSTM/README.md) |

**Exécution** : notebooks QuantBook — exécution via QuantConnect Cloud (voir
[GETTING-STARTED](../../GETTING-STARTED.md)), pas d'exécution locale fictive. Le premier carnet fixe
sa fenêtre (du 2024-06-05 au 2026-06-10, fin exclue) : une ré-exécution retrouve les mêmes séances.
Le second demande un **nombre de barres** : ses dates, ses prix et ses métriques changent à chaque
ré-exécution, seule la structure est stable — pour figer un résultat, passer des bornes explicites à
`qb.history(...)`.

Les dernières cellules écrivent dans l'ObjectStore sous les clés `classification_model`,
`classification_config` et `lstm_spy_model` : vérifier qu'elles ne remplacent pas une expérience
précédente.

## Ce que disent les sorties enregistrées

### 01 — Une forêt qui perd contre « toujours hausse »

Le carnet calcule quinze variables sur les 504 séances de SPY, entraîne la forêt sur les 338
premières lignes utilisables et la teste sur les 146 suivantes.

| Sur les 146 jours de test | Prédit baisse | Prédit hausse |
|---|---|---|
| **Baisse ou stable** (66 jours) | 20 | 46 |
| **Hausse** (80 jours) | 33 | 47 |

La forêt a raison 67 fois, soit **45,89 %**. Répondre « hausse » tous les jours donnait 80 bonnes
réponses, soit **54,79 %**, et cette règle se choisissait dès l'apprentissage, où les hausses étaient
déjà majoritaires. La ligne du haut montre où se perd l'écart : sur 66 jours sans hausse, la forêt en
annonce 46 à la hausse.

Un détail du code à corriger soi-même : le rendement du lendemain de la dernière séance est inconnu,
mais la comparaison `> 0` le range parmi les baisses, et le nettoyage garde cette ligne. Écarter les
rendements futurs manquants **avant** de construire la cible, puis recalculer les deux scores.

### 02 — Un LSTM qui suit les cours avec retard

Sur 756 séances, chaque exemple donne au réseau soixante clôtures pour prédire la suivante : 696
exemples, dont 556 pour l'apprentissage et 140 pour le test.

![Sur les trente dernières prédictions, la courbe rouge du LSTM reste sous les cours pendant la hausse et passe au-dessus lors du décrochage final.](assets/readme/previsions.png)

Le test donne une RMSE de **10,14 dollars** et une MAPE de **1,21 %**. Ces deux nombres ne disent pas
encore si le réseau sert à quelque chose : il reste à calculer les mêmes erreurs pour la prévision la
plus simple, reporter le dernier cours connu.

Autre point à dater : `MinMaxScaler` prend son minimum et son maximum sur toute la série, test
compris. Un sommet futur change donc l'échelle des exemples passés. Reprendre l'expérience en ajustant
la transformation sur l'apprentissage seul, et observer ce que devient un nouveau sommet pendant le
test.

[Provenance de la figure](assets/readme/MANIFEST.md)

### Du carnet au projet — ce qui ne se transmet pas encore

Les deux projets relisent ces modèles, mais pas à l'identique :

- **Classification** : le carnet calcule `volatility_20d` sur vingt rendements. La boucle de
  [`main.py`](../../projects/ML-Classification/main.py) en construit dix-neuf au plus et exige ensuite
  vingt valeurs : la variable y vaut toujours zéro. Le backtest du projet couvre 2018 à 2024, alors
  que la forêt est entraînée sur des séances de juillet 2024 à novembre 2025 : il juge donc en grande
  partie un modèle venu du futur.
- **LSTM** : le carnet sauvegarde un réseau à un seul sens, suivi d'une couche `fc` à 50 entrées.
  [`main.py`](../../projects/DL-LSTM/main.py) construit un réseau bidirectionnel suivi de `fc1` (100
  entrées) et `fc2`. La clé de stockage est la même, les poids ne peuvent pas être repris.

Avant toute simulation, calculer les variables des deux côtés pour une même date et les comparer, puis
entraîner sur les seules données disponibles à la date simulée.

## Ne pas confondre avec le hub `QuantConnect/research/`

Le dépôt porte **deux** emplacements « research » au sein de la série QC :

- **[`QuantConnect/research/`](../../research/README.md)** — le **hub de recherche autonome**
  (notebooks `research_*.ipynb`, données locales yfinance/sklearn, hors QC Cloud) ;
- **`QuantConnect/Python/research/`** (ce dossier) — les **2 companions pédagogiques** du
  parcours QC-Py ci-dessus, qui suivent leurs notebooks de cours.

Les deux ont des rôles distincts : recherche de stratégie standalone d'un côté, approfondissement
d'un chapitre de cours de l'autre. Voir le [README hub](../../README.md) pour la vue d'ensemble
de la série.

## Approfondissements

| Fil | Où continuer | Ce qu'on y apprend |
|---|---|---|
| Du carnet au projet | [`projects/ML-Classification/`](../../projects/ML-Classification/README.md), [`projects/DL-LSTM/`](../../projects/DL-LSTM/README.md) | comment un modèle persisté sur QuantBook devient un algorithme qui passe des ordres — ré-entraînement, période d'échauffement, décision |
| La même question hors QuantBook | [`QuantConnect/research/`](../../research/README.md) | la recherche sur données locales (yfinance, tick), avec coûts de transaction et verdicts mesurés — l'autre façon de faire de la recherche |
| La théorie des deux chapitres | [QC-Py-19](../QC-Py-19-ML-Supervised-Classification-Python.ipynb), [QC-Py-22](../QC-Py-22-Deep-Learning-LSTM-Python.ipynb) | le cours que ces carnets appliquent plutôt qu'ils ne le répètent |
| L'API de recherche elle-même | [GETTING-STARTED](../../GETTING-STARTED.md) | lancer l'environnement Research, et ce qui ne s'y exécute pas |
