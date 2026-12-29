# Kit 03 — Framework Composite (alpha models)

Stratégie de rotation sectorielle sur 9 ETF américains bâtie sur l'architecture Framework de QuantConnect : deux alpha models qui se partagent le portefeuille, un modèle de construction de portefeuille et un coupe-circuit de drawdown. Troisième marche du kit de transition : sans ML, ce sont les règles expertes et la composition des modèles qui portent la stratégie.

Le contexte du kit, les trois stratégies comparées et les protocoles de mesure sont dans le [README du kit](../README.md).

## Fichiers

| Fichier | Rôle |
|---|---|
| `main.py` | Stratégie QC Cloud (`FrameworkCompositeAlgorithm` et ses modèles) |
| `QCPartner-01-Research-Framework-Composite-Python.ipynb` | Carnet de recherche QuantBook : univers, allocation entre les deux alpha models, ce que chaque couche apporte |
| `config.json` | Identifiant local du projet QC Cloud (`local-id`) |

## L'architecture

| Pièce | Rôle |
|---|---|
| `SectorMomentumAlpha` | Alpha 1 : longs sur les secteurs au-dessus de leur SMA200 et de momentum positif (lookback 126 séances, SMA 200) |
| `DefensiveAlpha` | Alpha 2 : rotation vers les actifs refuges (TLT, GLD, XLU) quand SPY passe sous son SMA200 |
| `MultiStrategyPCM` | Construction de portefeuille : 70 % momentum / 30 % défensif, rééquilibrage hebdomadaire |
| `MaxDrawdownCircuitBreaker` | Gestion du risque : liquidation si le drawdown dépasse 15 % |

`XLU` appartient aux deux tranches (secteur et actif défensif) : le mode `base` ne lui laisse que la part défensive, le mode `intent` additionne les deux poids. L'écart a été mesuré sur QC Cloud (#20188) et se lit dans le [README du kit](../README.md), section « Le partage de `XLU` entre les deux tranches — mesuré ».

`main.py` accepte deux paramètres optionnels, sans effet par défaut :

| Paramètre | Défaut | Rôle |
|---|---|---|
| `pcm_mode` | `base` | `base` garde le comportement d'origine ; `intent` additionne les deux tranches sur `XLU` |
| `trace` | `0` | `1` trace chaque séance la valeur du portefeuille et la clôture de SPY dans un graphique `shadow` ; aucun ordre ne change |

## Exécution

- **Backtest QC Cloud** : créer un projet, y uploader `main.py`, compiler et lancer le backtest du 2015-01-01 au 2024-12-31.
- **Carnet de recherche** : ouvrir le projet dans QC Lab, créer un notebook dans le projet, y copier le contenu du carnet et l'exécuter cellule par cellule (il utilise `QuantBook`).

## Résultats de référence

Meilleur backtest publié : Sharpe 0.376, CAGR 7.60 %, MaxDD 20.6 %, taux de réussite 80 %. Le run `base` de la mesure #20188 reproduit cette ligne (Sharpe QC 0.377, CAGR 7.59 %, MaxDD 20.6 %, 2149 ordres) ; le mode `intent` rend Sharpe QC 0.366, CAGR 7.43 % et une pire baisse de 21.9 %.

## Concepts enseignés

- Architecture Framework : `AlphaModel`, `PortfolioConstructionModel`, `RiskManagementModel`
- Composition de deux alpha models par pondération
- Actifs défensifs et régime de marché (SPY < SMA200)
- Coupe-circuit de drawdown et sémantique du modèle de base de Lean (le dernier insight actif l'emporte)
