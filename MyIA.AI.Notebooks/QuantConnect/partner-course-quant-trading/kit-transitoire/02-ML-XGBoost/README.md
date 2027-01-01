# Kit 02 — ML XGBoost Sector Rotation

Stratégie de rotation sectorielle sur 9 ETF américains (XLK, XLF, XLV, XLE, XLY, XLP, XLI, XLU, XLRE), pilotée par un modèle de Gradient Boosting en régression. Deuxième marche du kit de transition : le même univers que le kit 01, un modèle différent, et la même exigence de mesure.

Le contexte du kit, les trois stratégies comparées et les protocoles de mesure sont dans le [README du kit](../README.md).

## Fichiers

| Fichier | Rôle |
|---|---|
| `main.py` | Stratégie QC Cloud (`MlXgboostAlgorithm`) |
| `QCPartner-01-Research-ML-XGBoost-Python.ipynb` | Carnet de recherche QuantBook : exploration des features, validation croisée, calibrage |
| `QCPartner-01-Research-ML-XGBoost-Python_en.ipynb` | Jumeau anglais du carnet de recherche |
| `config.json` | Identifiant local du projet QC Cloud (`local-id`) |

## La stratégie

| Paramètre | Valeur |
|---|---|
| Univers | 9 ETF sectoriels (XLK..XLRE) |
| Features | 20 indicateurs techniques par secteur |
| Modèle | `GradientBoostingRegressor`, 100 arbres, profondeur 4, taux d'apprentissage 0.05 |
| Entraînement | Fenêtre glissante de 3 ans, ré-entraînement bi-hebdomadaire |
| Cible | Rendement à 20 séances ; les secteurs aux rendements prédits les plus hauts sont retenus |
| Filtre baissier | SPY < SMA200 : au plus 2 positions |
| Positions max | 4, allocation 95 %, seuil de prédiction 0.01 |

## Exécution

- **Backtest QC Cloud** : créer un projet, y uploader `main.py`, compiler et lancer le backtest du 2015-01-01 au 2024-12-31.
- **Carnet de recherche** : ouvrir le projet dans QC Lab, créer un notebook dans le projet, y copier le contenu du carnet et l'exécuter cellule par cellule (il utilise `QuantBook`).

## Résultats de référence

Backtest de référence (graine 42, mesure du 2026-10-25) : Sharpe 0.66, CAGR 16.21 %, MaxDD 24.7 %, 837 ordres. Le même code avec les constantes antérieures (5 positions, 90 %, seuil 0.005) rend Sharpe 0.532, CAGR 12.81 %, MaxDD 36.0 % ; les chiffres publiés auparavant pour ces deux versions ne sont pas reproduits. Détail dans le [README du kit](../README.md), section « 02 — ML XGBoost Sector Rotation ».

## Concepts enseignés

- Régression supervisée sur rendement futur (Gradient Boosting)
- Fenêtre glissante et ré-entraînement bi-hebdomadaire
- Filtre de régime baissier (SMA200 sur SPY)
- Constantes de code et chiffres publiés : rejouer un run pour confronter un chiffre à son code
