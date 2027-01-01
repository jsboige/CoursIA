# Détecteur Hiérarchique Multi-Canaux (ID: 22298373)

Stratégie de détection de canaux de prix à plusieurs échelles temporelles pour BTCUSDT.
C'est le projet le plus avancé du portfolio, issu d'un travail itératif sur plusieurs mois.

[↑ Cours de trading quantitatif](../../README.md) · [Carnet de recherche](QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb)

Deux sommets suffisent pour tracer une droite. Un troisième peut suffire à la disqualifier. Sur un graphique de BTCUSDT, comment choisir entre les nombreuses droites que l'on pourrait appeler « résistance » ? Ce projet teste d'abord leur validité géométrique, puis départage celles qui restent. Le passage de cette figure à un ordre simulé pose une autre question : à quelle date les sommets étaient-ils déjà connus ?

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

## Une droite se discute avant de se calculer

Trois sommets consécutifs de hauteurs 100, 105 et 102, à intervalles réguliers : la droite passant par les deux extrémités vaut 101 au milieu. Le sommet à 105 la traverse. Si la résistance doit surplomber tous les sommets, cette candidate est éliminée avant même de calculer son score. Pour un support, inversez le raisonnement et travaillez sur les creux.

La validation stricte est donc le premier filtre, et le score WSSE n'intervient qu'ensuite, pour départager des droites également valides.

Le test se fait hors ligne, dans ce dossier, avec les deux fonctions de `channel_helpers.py` :

```python
from channel_helpers import get_line_params_time, check_point_position

pente, origine = get_line_params_time(0, 100, 2, 102)
print(pente + origine)
print(check_point_position(1, 105, pente, origine, False))
```

Le premier affichage vaut `101.0`, le second `False` : le sommet à 105 n'est pas sous la droite. Remplacez 105 par 101 pour tester le cas limite, où le sommet se trouve sur la droite.

## Les pivots, et leur date

Le détecteur ZigZag suit les clôtures horaires et retient les retournements selon un seuil de 5 %. Il ajoute aussi le dernier extrême encore provisoire, qui peut se déplacer lorsque les cours suivants arrivent. Pour étudier un signal ancien, reconstruisez donc les pivots avec les seules observations disponibles à cet instant.

## Décisions de lecture

| Décision | Comment la vérifier |
|---|---|
| Admettre une droite | Relier deux pivots de même nature dans la période retenue. Même aux échelles intermédiaire et fine, tester la résistance contre tous les sommets disponibles et le support contre tous les creux. |
| Choisir entre deux droites valides | Comparer la moyenne pondérée des carrés des écarts. La fraction de pivots récents (`rpf`) et leur poids (`wp`) interviennent dans le score. |
| Changer d'échelle | Repérer le deuxième pivot le plus récent parmi ceux qui définissent le grand canal. Sa date borne la recherche du canal intermédiaire. La même règle conduit ensuite au canal fin. |
| Interpréter le contact | Le programme cherche d'abord un rebond. En l'absence de signal, il examine la cassure, sous réserve du filtre de tendance. |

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
    'bounce_tp_type': 'rr_ratio',       # TP bounce en ratio Risk/Reward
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
| `channel_helpers.py` | Calculs géométriques : `classic_chart_zigzag` extrait les pivots, `find_best_channel_line_strict_weighted` teste les paires de pivots et classe les droites admissibles |
| `channel_mixin.py` | Construction des canaux : `RecalculateChannels` délimite les échelles, `CheckTrend` examine la tendance |
| `config.json` | Paramètres du projet QuantConnect ; le `cash` qui y figure (100 000) n'est pas celui qu'applique le code (voir « Configuration Backtest ») |
| `fix_ipynb_quotes.py` | Utilitaire de nettoyage pour le notebook de recherche : il répare les guillemets non échappés d'un carnet et écrit le résultat dans un autre fichier ; il n'intervient pas dans la simulation |
| `QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb` | Notebook de recherche et visualisation (cloud QC) |
| `QCPartner-02-Research-Canaux-Multi-Echelles-Python_en.ipynb` | Jumeau anglais du carnet de recherche |
| `QCPartner-01-Research-Archive-Python.ipynb` | Version archivée du notebook research |
| `QCPartner-01-Research-Archive-Python_en.ipynb` | Jumeau anglais du carnet archivé |

### État d'archive des carnets `QCPartner-01-Research-Archive-Python`

Les deux carnets `QCPartner-01-Research-Archive-Python*.ipynb` sont des **archives d'expérimentation by-design**, arbitrées par ai-01 le 2026-06-20 (issue #3164) : leurs erreurs d'exécution résiduelles — `NameError`/`KeyError` en cascade sur des variables renommées au fil du prototypage QC Cloud — sont un état commis délibérément, consigné dans `scripts/notebook_tools/regression_allowlist.json`. Le livrable exécutable du dossier est `QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb` (exécuté de bout en bout sans erreur via le cloud QC). Les carnets archivés restent dans le dossier : l'entrée d'allowlist qui porte l'arbitrage est indexée par chemin. Concrètement, le carnet archivé commence par un historique vide — la requête d'historique renvoie un tableau sans ligne — et la cellule de référence qui suit échoue sur `KeyError: 'close'` : il ne fournit donc aucune simulation de référence.

> Mise à jour 2026-12-21 : les deux carnets archivés portent désormais le nom canon `QCPartner-01-Research-Archive-Python*.ipynb` (canon de la série 4/4 des compagnons QCPartner/QCProjet). Leur **contenu est inchangé** (renommage pur) ; l'entrée d'allowlist qui porte l'arbitrage a suivi le chemin et continue d'indexer le carnet archivé par son chemin courant.

> Mise à jour 2026-12-26 : le notebook de recherche porte désormais le nom canon `QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb`, avec son jumeau anglais `QCPartner-02-Research-Canaux-Multi-Echelles-Python_en.ipynb`. Leur **contenu est inchangé** (renommage pur).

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
- **Capital effectif** : `Initialize` appelle `SetCash(10000)` ; le paramètre `cash` du fichier `config.json` vaut 100 000, mais c'est la valeur appelée dans le code qui s'applique

## Résultats — Deux expériences à relire

Le [carnet de recherche](QCPartner-02-Research-Canaux-Multi-Echelles-Python.ipynb) et sa [version anglaise](QCPartner-02-Research-Canaux-Multi-Echelles-Python_en.ipynb) conservent les mêmes sorties. Dans les deux expériences ci-dessous, le capital de départ est de 10 000 USDT.

| Expérience du carnet | Période observée | Valeur finale affichée |
|---|---|---:|
| Achat puis conservation | Du 1er janvier 2022 au 21 avril 2025 | 18 478,67 USDT |
| Nouvelle simulation du réglage issu de la recherche génétique | Du 1er janvier 2024 au 21 avril 2025 | 18 523,23 USDT |

Avant de comparer ces montants, alignez les dates et réservez une période que la recherche de paramètres n'a jamais vue. La seconde expérience porte sur le réglage retenu par l'algorithme génétique : canal fin, cassures, filtre de tendance sur le grand canal. Elle rapporte 41 entrées, 45 % de transactions gagnantes, un recul maximal de 12,1 % et 0,01 USDT de frais. L'algorithme de `main.py` intervient, lui, à l'échelle intermédiaire et autorise aussi les rebonds : ce n'est pas le même réglage que celui rejoué par le carnet.

Une vérification comptable reste ouverte. La variation de valeur est de 8 523,23 USDT, tandis que le gain net affiché est de 7 973,89 USDT. Les 549,34 USDT d'écart demandent de rapprocher les opérations clôturées, les positions encore ouvertes et le détail des frais.

## Exécution — Deux expériences à séparer

La vérification géométrique se fait hors ligne, en Python avec NumPy et pandas depuis ce dossier (voir « Une droite se discute avant de se calculer »).

Pour étudier les ordres, réunissez les trois modules de la stratégie dans un projet Python LEAN disposant de l'historique horaire de BTCUSDT. Lancez une simulation du 9 août 2020 au 1er avril 2025 en prévoyant les 510 jours de préchauffage. Relevez le montant et la devise du compte au démarrage : ils valent 10 000 USDT, et non les 100 000 que porte le fichier de configuration.

À la première entrée exécutée, suivez l'ordre de protection et l'ordre de prise de bénéfice. Lorsque l'un s'exécute, le programme demande l'annulation de l'autre. Vérifiez le retour du moteur, notamment pour un signal vendeur : le compte est un compte au comptant, donc un tel signal ne garantit pas la possibilité d'ouvrir une position short.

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

## Voir aussi

- [Le cours de trading quantitatif](../../README.md) — le dossier qui présente les autres niveaux d'exercice.
- [Momentum sectoriel](../Sector-Momentum/README.md) — un autre exemple de sélection et de pondération, sur les composantes de SPY.
