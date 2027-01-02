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
[GETTING-STARTED](../../GETTING-STARTED.md)), pas d'exécution locale fictive. Les fenêtres
d'historique y sont demandées en **nombre de barres** : les dates, les prix et les métriques
changent à chaque ré-exécution, seule la structure est stable — pour figer un résultat, passer des
bornes explicites à `qb.history(...)`.

## Ce qui ne se transmet pas encore

Les deux projets `main.py` lisent désormais ce que leurs carnets compagnons écrivent, et des contrôles joints le vérifient sans QuantConnect :

- **ML-Classification** — `projects/ML-Classification/check_feature_parity.py` recalcule les quinze variables du carnet (RSI, EMA, MACD, rendements, ratios, volatilités) avec les formules de `QC-Py-Research-01` et les compare à `compute_features` de `main.py`. Sur une même fenêtre de 260 clôtures, l'écart relatif maximal mesuré vaut **4,068 × 10⁻¹⁶** et ne porte que sur les deux volatilités (`volatility_10d` 4,068 × 10⁻¹⁶, `volatility_20d` 1,863 × 10⁻¹⁶) — écart-type en roulement de pandas contre celui de NumPy, les treize autres variables tombant à 0,000 × 10⁰ ; contre un historique de 520 clôtures, l'écart d'amorçage de l'EMA 50 vaut **2,513 × 10⁻⁷** (seuil 5 × 10⁻⁵). Le projet s'arrête avec un message explicite si `classification_model` manque ou est illisible. Backtest Cloud du 2026-06-10 au 2027-01-01 (projet `CoursIA-ML-Classification-36433`, 142 séances) : Sharpe −0,446, rendement annualisé −4,154 %, recul 12,800 %.
- **DL-LSTM** — `projects/DL-LSTM/check_prediction_parity.py` charge un checkpoint au format de `QC-Py-Research-02` (LSTM unidirectionnel, `fc`) et retrouve, sur une même fenêtre de soixante clôtures, la prévision du carnet au chiffre près ; un modèle absent, corrompu ou d'une autre architecture (l'ancien réseau bidirectionnel) arrête l'algorithme avec un message clair. Backtest Cloud du 2026-06-10 au 2027-01-01 (projet `CoursIA-DL-LSTM-36433`, 142 séances) : Sharpe 0,707, rendement annualisé 14,001 %, recul 3,900 %.

Ce qui n'est pas encore transmis, et que ces contrôles ne couvrent pas :

- **Les carnets eux-mêmes n'ont pas été ré-exécutés sur QuantConnect Cloud.** Le modèle `lstm_spy_model` consommé par `main.py` a été régénéré par un algorithme d'entraînement Cloud qui rejoue la procédure de `QC-Py-Research-02` (mêmes réglages, graine 42 fixée ; **même fenêtre, valeurs non comparées** : une sonde Cloud qui rejoue la demande relative de 756 barres du trainer lit 2023-06-05 → 2026-06-09, mêmes date de début, date de fin et nombre de barres que les données du carnet compagnon — observé de part et d'autre —, mais les clôtures ne sont pas comparées ligne à ligne entre le fournisseur de LEAN et yfinance), pas par une ré-exécution du carnet. Le carnet `QC-Py-Research-01` garde par ailleurs sa cellule de cible dont la dernière ligne vaut NaN (le rendement futur n'existe pas pour le dernier cours) : non corrigée tant que le carnet n'est pas ré-exécuté. Depuis le correctif de chargement sûr, les deux projets `main.py` chargent leurs clés sans désérialisation d'objet arbitraire (`weights_only=True` pour le checkpoint LSTM, JSON pour le modèle de classification) : les clés `lstm_spy_model` et `classification_model` doivent donc être **régénérées** — carnet ré-exécuté, ou trainer Cloud écrivant le format sûr — avant que les algorithmes ne les chargent ; les artefacts en place portent encore l'ancien format.
- **Les carnets locaux des projets ne sont pas les producteurs des artefacts.** `projects/DL-LSTM/quantbook.ipynb` entraîne un LSTM bidirectionnel sur 2015–2026 et enregistre sous `lstm_spy_research_validation_model` ; `projects/ML-Classification/quantbook.ipynb` s'entraîne sur 2015–2026 avec un découpage 80/20. Leurs chiffres (1 916 / 276 / 554 dates cibles, erreur absolue moyenne 9,94 $ contre 3,63 $, Sharpe 1,691, verdict `INCONCLUSIVE`) décrivent ces expériences-là, pas le modèle chargé par `main.py`. Un réseau bidirectionnel déposé sous `lstm_spy_model` fait échouer le chargement, par construction.
- **La provenance du checkpoint n'est pas datée.** Le format écrit par `QC-Py-Research-02` contient les poids, `hidden_size`, `num_layers`, `seq_length` et les bornes de normalisation, mais pas la date de dernière barre d'apprentissage ni la fenêtre d'entraînement. Les dates des sorties de carnets, elles, glissent à chaque ré-exécution puisque l'historique est demandé en nombre de barres.
- **Les backtests restent des démonstrations courtes.** Cent quarante-deux séances, postérieures aux apprentissages (la dernière barre d'apprentissage **lue par la sonde** — qui rejoue la demande du trainer — est le 2026-06-09 ; l'identité de ce rejeu avec le run qui a écrit le checkpoint est **inférée**, l'indice étant l'égalité des bornes de normalisation du checkpoint avec les extrêmes de cette fenêtre, le run du trainer lui-même n'ayant pas été observé ; voir `projects/DL-LSTM/README.md`, « Borne temporelle de l'apprentissage »), sans comparaison à un achat-conservation de SPY dans les README.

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
