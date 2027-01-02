# Panier Anti-Biais - 26 Symboles OHLCV Journalier

Dataset diversifié multi-actifs pour l'entraînement ML (Epic #1409 / #4921),
utilisé par les notebooks de recherche du pipeline ML-Training-Pipeline
(L1 tsmom, L2 dual momentum, ...).

## Politique anti-biais

Symboles **interdits** dans le training set : AAPL, MSFT, GOOG, AMZN, NVDA, TSLA, META.
Objectif : éviter le sur-apprentissage aux FAANG/Mag7 et forcer la
diversification sectorielle / asset-class.

Cette règle a une limite : `SPY` ou `XLK` détiennent toujours ces titres, et les
26 symboles ont été choisis en connaissant déjà leur histoire. Elle écarte les
actions individuelles ; elle ne supprime ni la concentration des indices, ni le
biais de sélection.

## Couverture (7 classes d'actifs, 26 symboles)

| Classe | Symboles | Count |
|--------|----------|-------|
| us_equity_broad | SPY, RSP, IWM | 3 |
| us_equity_sectors | XLF, XLK, XLV, XLY, XLP, XLI, XLU, XLB, XLRE, XLC | 10 |
| volatility | VIX (demandé à yfinance sous `^VIX`) | 1 |
| us_bonds | TLT, IEF, SHY | 3 |
| commodities | GLD, USO, DBA | 3 |
| international | EFA, EEM | 2 |
| crypto | BTC-USD, ETH-USD, LTC-USD, XRP-USD | 4 |

Plage : 2015-01-01 -> aujourd'hui (CSV filename encode les bornes effectives).
`VIX` est un indice, pas un titre : sa variation n'est pas le rendement d'une
position que l'on peut prendre, et le chargeur l'exclut des symboles négociables.

Crypto : BTC/LTC cote depuis 2015, ETH/XRP depuis fin 2017.
XLRE : cote depuis octobre 2015, XLC depuis juin 2018.

## Format

CSV, colonnes : `Date,Open,High,Low,Close,Volume`

- Date : AAAA-MM-JJ (journalier)
- Prix : float, USD
- Volume : int, volume échangé journalier

Fichiers additionnels :
- `panier_close_all.csv` : matrice panel (rows=dates, cols=symboles), closes only, NaN pour dates de cotation manquantes.
- `panier_report.json` : rapport de validation (rows par symbole, nan_close, group).
  L'état `ok` dit seulement qu'un fichier a été trouvé et lu ; `nan_close = -1` signale une colonne `Close` absente.

**26 symboles, mais 25 colonnes dans la matrice.** Le fichier de l'indice s'appelle
`^VIX_<début>_<fin>.csv`. Le rapport et le chargeur individuel le reconnaissent ; la
construction de `panier_close_all.csv` cherche `VIX_*.csv` et ne le trouve pas. C'est
pourquoi les carnets affichent « 25 symbols ». Pour lire l'indice :
`load_panier_closes(group="volatility", auto_fetch=False)`, car une lecture par groupe
part des fichiers individuels.

## Construction / rebuild

Depuis la racine du dépôt. La date de fin (`--end`) est exclue ; sans elle, le
panier va jusqu'à aujourd'hui et les résultats des carnets changent.

```bash
# Carnets QCResearch-06, 07, 24 à 26 et QCPipeline-04 et 05 (données jusqu'au 2026-05-03)
python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01 --end 2026-05-04

# Carnets QCResearch-21 et 22 (données jusqu'au 2026-05-05)
python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01 --end 2026-05-06
```

Cache yfinance : `MyIA.AI.Notebooks/QuantConnect/datasets/yfinance_cache/` (Parquet, MD5-cache-key).
Les CSVs sont gitignored (cf `.gitignore` ligne 94 `datasets/`) - ce README
est forcé-tracké pour la reproductibilité fresh-clone.

Deux précautions quand plusieurs périodes cohabitent :

- `--skip-download` et `--validate-only` ne téléchargent rien, mais **réécrivent**
  `panier_report.json` et `panier_close_all.csv`.
- Si un symbole a plusieurs CSV, le premier trouvé est retenu, sans avertissement.
  Donner un dossier à chaque période avec `--output-dir`, puis le passer au chargeur
  avec `panier_dir`.

## Utilisation dans les notebooks

Le module [`panier_loader.py`](../../ML-Training-Pipeline/scripts/panier_loader.py)
charge ce dataset avec `auto_fetch=False` (pas d'appel réseau) :

```python
from panier_loader import load_panier_closes, PANIER_GROUPS

closes = load_panier_closes(auto_fetch=False, calendar="trading")
```

Exemples d'usage :
[QCPipeline-04, tendance temporelle](../../ML-Training-Pipeline/QCPipeline-04-L1-TSMOM-Python.ipynb),
où chaque actif est comparé à son propre passé, et
[QCPipeline-05, double momentum](../../ML-Training-Pipeline/QCPipeline-05-L2-Dual-Momentum-Python.ipynb),
où les actifs sont aussi classés entre eux : un cours manquant y change le rang de tous les autres.

### Choisir le calendrier avant de calculer un rendement

Le bitcoin cote le dimanche, un fonds obligataire non. Le paramètre `calendar` dit ce
que l'on fait de ces jours-là :

| `calendar` | Lignes gardées | Conséquence |
|---|---|---|
| `"union"` (par défaut) | tous les jours où au moins un actif cote | les fonds ont un trou chaque week-end ; depuis pandas 3, `pct_change` ne comble plus les trous, et une fenêtre glissante qui en contient un rend `NaN` |
| `"trading"` | les jours où `SPY` cote | le dernier cours connu est reporté ; le mouvement de la crypto pendant le week-end entre dans le rendement du lundi |

L'écart se mesure dans QCPipeline-04, sur les mêmes fichiers et la même stratégie :

| Calendrier | Lignes | Actifs investis au moins un jour |
|---|---:|---:|
| `union` | 4 141 | 4 sur 25 |
| `trading` | 2 849 | 25 sur 25 |

Avec l'union des dates, les 21 fonds n'ont jamais de position, et aucune erreur ne le
signale. Avant de comparer deux résultats, noter ensemble les symboles, les bornes de
dates et le calendrier.

Les bornes ne se lisent pas de la même façon partout : `--end` est **exclue** au
téléchargement, `end` est **incluse** dans `load_panier_closes`. Et sans `group`, la
matrice existante est lue en priorité, même avec `auto_fetch=True` : la supprimer pour
forcer une reconstruction.
