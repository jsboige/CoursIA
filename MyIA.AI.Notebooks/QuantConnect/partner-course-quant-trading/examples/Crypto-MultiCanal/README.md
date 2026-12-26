# Détecteur Hiérarchique Multi-Canaux (ID: 22298373)

Stratégie de détection de canaux de prix à plusieurs échelles temporelles pour BTCUSDT.
C'est le projet le plus avancé du portfolio, issu d'un travail itératif sur plusieurs mois.

## Architecture

```
Prix BTCUSDT (Hourly)
    |
    v
ZigZag (seuil 5%)
    |
    v
Pivots (Hauts -1 / Bas +1)
    |
    +---> Macro (500j lookback) --> Résistance + Support
    |         |
    |         v (filtre temporel: 2e pivot macro le plus récent)
    |
    +---> Meso (150j lookback) --> Résistance + Support
    |         |
    |         v (filtre temporel: 2e pivot meso le plus récent)
    |
    +---> Micro (50j lookback) --> Résistance + Support
    |
    v
Signaux: Breakout (cassure) ou Bounce (rebond)
    |
    v
Gestion SL/TP avec OCO (One-Cancels-Other)
```

## Algorithme de détection des canaux

Pour chaque échelle (Macro/Meso/Micro), les lignes de résistance et support sont trouvées par :

1. **Énumération** de toutes les paires de pivots de même type (hauts pour résistance, bas pour support)
2. **Validation stricte** : tous les autres pivots doivent être du bon côté de la ligne
3. **Scoring WSSE** (Weighted Sum of Squared Errors) : les pivots récents ont plus de poids
4. **Sélection** : la ligne avec le WSSE le plus faible est retenue

Les canaux sont hiérarchiques : Meso utilise les pivots après le 2e pivot Macro le plus récent, et Micro après le 2e pivot Meso le plus récent.

## Paramètres GA (optimisés par algorithme génétique)

```python
strategy_params = {
    'trade_level': 'meso',              # Niveau de trading
    'signal_type': 'both',              # Type de signal (MODIFIE: breakout + bounce)
    'trend_filter_level': 'macro',      # Filtre de tendance (MODIFIE: active sur macro)
    'risk_per_trade_pct': 0.0199,       # Risque par trade (~2%)
    'min_channel_width_pct': 0.0062,    # Largeur minimum du canal
    'bounce_sl_type': 'pct_entry',      # SL bounce en % de l'entrée
    'bounce_sl_value': 0.0105,          # SL bounce = 1.05%
    'bounce_tp_value': 2.1194,          # TP bounce = ~2.1x le risque
    'bounce_entry_offset': 0.0015,      # Offset d'entrée bounce = 0.15%
    'breakout_sl_type': 'pct_level',    # SL en % du niveau casse
    'breakout_sl_value': 0.0120,        # SL = 1.2% sous le niveau
    'breakout_tp_type': 'rr_ratio',     # TP en ratio Risk/Reward
    'breakout_tp_value': 2.9670,        # TP = ~3x le risque
}
```

## Paramètres des canaux

```python
channel_params = {
    "wp_macro_res": 2.0,   # Poids temporel WSSE (macro résistance)
    "rpf_macro_res": 1.0,  # Fraction de pivots récents pour WSSE
    "wp_meso_res": 2.0,
    "rpf_meso_res": 1.0,
    "wp_micro_res": 2.0,
    "rpf_micro_res": 1.0,
    "wp_micro_sup": 4.0,   # Micro support: poids plus fort sur les récents
    "rpf_micro_sup": 0.30, # Micro support: seulement 30% des pivots les plus récents
}
```

## Fichiers

| Fichier | Description |
|---------|-------------|
| `main.py` | Algorithme complet : helpers, ZigZag, canaux, entrées/sorties, OCO |
| `fix_ipynb_quotes.py` | Utilitaire de nettoyage pour le notebook de recherche |
| `QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb` | Notebook de recherche et visualisation (cloud QC) |
| `QCPartner-01-Research-Archive-Python.ipynb` | Version archivée du notebook research |
| `QCPartner-01-Research-Archive-Python_en.ipynb` | Jumeau anglais du carnet archivé |

### État d'archive des carnets `QCPartner-01-Research-Archive-Python`

Les deux carnets `QCPartner-01-Research-Archive-Python*.ipynb` sont des **archives d'expérimentation by-design**, arbitrées par ai-01 le 2026-06-20 (issue #3164) : leurs erreurs d'exécution résiduelles — `NameError`/`KeyError` en cascade sur des variables renommées au fil du prototypage QC Cloud — sont un état commis délibérément, consigné dans `scripts/notebook_tools/regression_allowlist.json`. Le livrable exécutable du dossier est `QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb` (exécuté de bout en bout sans erreur via le cloud QC). Les carnets archivés restent dans le dossier : l'entrée d'allowlist qui porte l'arbitrage est indexée par chemin.

> Mise à jour 2026-12-21 : les deux carnets archivés portent désormais le nom canon `QCPartner-01-Research-Archive-Python*.ipynb` (canon de la série 4/4 des compagnons QCPartner/QCProjet). Leur **contenu est inchangé** (renommage pur) ; l'entrée d'allowlist qui porte l'arbitrage a suivi le chemin et continue d'indexer le carnet archivé par son chemin courant.

> Mise à jour 2026-12-26 : le notebook de recherche `research.ipynb` porte désormais le nom canon `QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb`, avec son jumeau anglais `QCPartner-02-Research-Canaux-Multi-Echelles-Python_en.ipynb`. Leur **contenu est inchangé** (renommage pur).

## Concepts pédagogiques

- **Détection de pivots** : ZigZag avec seuil de retracement configurable
- **Canaux de prix** : Régression linéaire stricte (pas de violation)
- **Multi-échelles** : Hiérarchie Macro > Meso > Micro avec filtrage temporel
- **Gestion du risque** : Position sizing basé sur le risque par trade
- **OCO Orders** : Stop Loss + Take Profit avec annulation croisée
- **Optimisation paramétrique** : Paramètres trouvés par algorithme génétique

## Versions précédentes

- **C# v1** : `Exemple-CSharp-BTC-MACD-ADX-Daily-1` (ID 19898232) - base originale MACD+ADX
- **C# v2** : `BTC-MultiCanal-ZigZag-Hour-1` (ID 22275116) - seuils adaptatifs par percentiles
- **C# v2bis** : `BTC-MACD-ADX-Hour-1` (ID 20423659) - itération horaire intermédiaire
- **Python (actuel)** : Version la plus avancée avec GA et multi-canaux complets

## Configuration Backtest

- **Dates** : 2020-08-09 au 2025-04-01
- **Capital** : 10,000 USDT
- **Broker** : Binance Cash
- **Resolution** : Hourly
- **Recalcul** : Daily (00:05 UTC)
- **Warmup** : 510 jours (lookback macro + marge)

## Changelog

### 2026-02-15 - Améliorations prioritaires

**Modifications appliquées dans `main.py`:**

1. **Default TP robuste** (lignes 223-230)
   - Ajout d'un Take Profit par défaut = 2x la distance du stop-loss
   - Évite les trades sans TP si le calcul RR échoue
   - Préserve la directionnalité (long/short)

2. **Activation du trend filter** (ligne 25)
   - `trend_filter_level`: 'none' → 'macro'
   - Filtre les entrées contre-tendance sur l'échelle macro
   - Améliore la qualité des signaux

3. **Activation des signaux bounce** (ligne 25)
   - `signal_type`: 'breakout' → 'both'
   - Active les signaux de rebond en plus des cassures
   - Augmente les opportunités de trading

**Statut compilation:** BuildSuccess (warnings linter non-bloquants)

**Prochaines étapes:**
- Lancer un backtest via l'interface web QC
- Analyser les métriques (Sharpe, Drawdown, Win Rate)
- Comparer avec les backtests précédents
