# Kit 01 — ML RandomForest Sector Rotation

Stratégie de rotation sectorielle sur 9 ETF américains (XLK, XLF, XLV, XLE, XLY, XLP, XLI, XLU, XLRE), pilotée par une forêt aléatoire de classification. C'est la première marche du kit de transition : le ML appliqué, avec une mesure honnête de ce que le modèle extrait vraiment.

Le contexte du kit, les trois stratégies comparées et les protocoles de mesure sont dans le [README du kit](../README.md).

## Fichiers

| Fichier | Rôle |
|---|---|
| `main.py` | Stratégie QC Cloud (`MlRandomForestAlgorithm`) |
| `QCPartner-01-Research-ML-RandomForest-Python.ipynb` | Carnet de recherche QuantBook : exploration des features, validation croisée, calibrage |
| `config.json` | Identifiant local du projet QC Cloud (`local-id`) |

## La stratégie

| Paramètre | Valeur |
|---|---|
| Univers | 9 ETF sectoriels (XLK..XLRE) |
| Features | 14 indicateurs techniques par secteur |
| Modèle | `RandomForestClassifier`, 200 arbres, profondeur 6 |
| Entraînement | Fenêtre glissante de 4 ans, ré-entraînement mensuel |
| Cible | Rendement à 20 séances positif ; les 20 dernières séances de chaque fenêtre, dont le rendement est inconnu, sont écartées (#22429) |
| Filtre baissier | SPY < SMA200 : au plus 2 positions |
| Positions max | 4 (2 en marché baissier), allocation 95 % |

`main.py` accepte deux paramètres optionnels :

| Paramètre | Défaut | Rôle |
|---|---|---|
| `label_mode` | `forward` | `forward` écarte de l'entraînement les séances dont le rendement à 20 séances est inconnu ; `legacy` rétablit les anciennes étiquettes |
| `rf_seed` | `42` | Graine de la forêt aléatoire |

## Exécution

- **Backtest QC Cloud** : créer un projet, y uploader `main.py`, compiler et lancer le backtest du 2015-01-01 au 2024-12-31.
- **Carnet de recherche** : ouvrir le projet dans QC Lab, créer un notebook dans le projet, y copier le contenu du carnet et l'exécuter cellule par cellule (il utilise `QuantBook`).

## Résultats de référence

Backtest de référence (étiquettes corrigées, graine 42) : Sharpe 0.387, CAGR 9.92 %, MaxDD 46.6 %. Sur les graines 0, 1, 7, 42 et 99 : Sharpe 0.334 à 0.453, CAGR 8.86 % à 11.52 %, MaxDD 46.5 % à 46.6 %. La comparaison des modes d'étiquetage et la lecture (la graine pèse plus que le correctif) sont dans le [README du kit](../README.md), section « 01 — ML RandomForest Sector Rotation ».

## Concepts enseignés

- Classification supervisée appliquée à la rotation sectorielle
- Fenêtre glissante et ré-entraînement mensuel
- Filtre de régime baissier (SMA200 sur SPY)
- Mesure honnête d'un edge : validation croisée, écart entre graines, effet des étiquettes
