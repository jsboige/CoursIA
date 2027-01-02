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
premières lignes utilisables et la teste sur les 145 suivantes.

| Sur les 145 jours de test | Prédit baisse | Prédit hausse |
|---|---|---|
| **Baisse ou stable** (65 jours) | 20 | 45 |
| **Hausse** (80 jours) | 33 | 47 |

La forêt a raison 67 fois, soit **46,21 %**. Répondre « hausse » tous les jours donnait 80 bonnes
réponses, soit **55,17 %**, et cette règle se choisissait dès l'apprentissage, où les hausses étaient
déjà majoritaires. La ligne du haut montre où se perd l'écart : sur 65 jours sans hausse, la forêt en
annonce 45 à la hausse.

Regardez le sort de la dernière séance. Le rendement du lendemain y est inconnu, et la comparaison
`> 0` seule la rangerait parmi les baisses. Le carnet lui laisse une cible vide avec
`.where(df['next_day_return'].notna())`, puis l'écarte. Retirez cette condition pour voir apparaître une
146ᵉ ligne de test, une baisse qui n'a pas eu lieu.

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

### Du carnet au projet — ce que les contrôles vérifient

Les deux projets relisent les modèles que ces carnets enregistrent. Un modèle absent ou illisible arrête
l'algorithme avec un message qui nomme le carnet à exécuter.

| Projet | Ce que le contrôle compare, sans QuantConnect | Résultat |
|---|---|---|
| [ML-Classification](../../projects/ML-Classification/README.md) | Les quinze variables de `main.py` et celles du carnet à la même date, sur 260 clôtures ([`check_feature_parity.py`](../../projects/ML-Classification/check_feature_parity.py)) | Écart relatif d'au plus 4,068 × 10⁻¹⁶, sur les deux volatilités seulement |
| [DL-LSTM](../../projects/DL-LSTM/README.md) | La prévision du carnet et celle de `main.py` sur les mêmes soixante clôtures ([`check_prediction_parity.py`](../../projects/DL-LSTM/check_prediction_parity.py)) | Même prévision au chiffre près ; l'ancien réseau bidirectionnel est refusé |

Les deux backtests Cloud commencent le 10 juin 2026, après les données des deux carnets. Sur 142 séances,
la forêt donne un Sharpe de −0,446 et le LSTM de 0,707. Aucun n'est comparé à SPY conservé sur la même
période, et une fenêtre aussi courte ne départage pas deux modèles.

### Ce que ces contrôles ne disent pas

- **Le modèle du backtest LSTM ne sort pas du carnet.** Un algorithme Cloud a rejoué sa procédure avec les
  mêmes réglages. Les cours des deux sources n'ont pas été comparés ligne à ligne, et la fenêtre apprise
  est déduite des bornes de normalisation. Le détail figure dans
  [DL-LSTM](../../projects/DL-LSTM/README.md), sous « Borne temporelle de l'apprentissage ».
- **Le fichier du modèle ne porte pas sa date.** Il contient les poids, les dimensions du réseau et les
  bornes de normalisation, mais pas la dernière séance apprise.
- **Un ancien enregistrement ne se relit plus.** Les projets n'acceptent désormais que des formats sans objet
  Python arbitraire, du JSON pour la forêt et `weights_only=True` pour le LSTM. Exécutez de nouveau le
  carnet pour régénérer `classification_model` ou `lstm_spy_model`.
- **Les carnets placés dans les projets sont d'autres expériences.** `projects/DL-LSTM/quantbook.ipynb` et
  `projects/ML-Classification/quantbook.ipynb` apprennent sur 2015 à 2026. Leurs résultats ne décrivent pas
  les modèles de cette page. Le second enregistre pourtant sous la même clé `classification_model` :
  vérifiez lequel des deux carnets a écrit en dernier.

Avant d'évaluer un modèle enregistré, commencez la simulation après sa dernière cible connue.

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
