# Panier Crypto - 10 Coins OHLCV Journalier

[↑ QuantConnect](../../../README.md) · [Panier multi-actifs](../../panier/README.md) · [English version](README.en.md)

Dataset anti-biais de l'étape 3a pour l'entraînement ML multi-actifs (étape 3).

## Source

yfinance (Yahoo Finance), téléchargé le 2026-05-06.

## Couverture

| Symbole | Début | Fin | Lignes | Note |
|---------|-------|-----|--------|------|
| BTC-USD | 2018-01-01 | 2026-04-30 | 3042 | Plage complète |
| ETH-USD | 2018-01-01 | 2026-04-30 | 3042 | Plage complète |
| LTC-USD | 2018-01-01 | 2026-04-30 | 3042 | Plage complète |
| XRP-USD | 2018-01-01 | 2026-04-30 | 3042 | Plage complète |
| ADA-USD | 2018-01-01 | 2026-04-30 | 3042 | Plage complète |
| LINK-USD | 2018-01-01 | 2026-04-30 | 3042 | Plage complète |
| SOL-USD | 2020-04-10 | 2026-04-30 | 2212 | Cotation 2020 |
| MATIC-USD | 2019-04-28 | 2025-03-24 | 2158 | Delisted/rebrandé en POL |
| AVAX-USD | 2020-07-13 | 2026-04-30 | 2049 | Cotation 2020, **69 jours absents** (15/07 au 21/09/2020) |
| DOT-USD | 2020-08-20 | 2026-04-30 | 2080 | Cotation 2020 |

Les lignes excluent l'en-tête. Dans chaque fichier, les dates sont ordonnées et uniques ; AVAX est le seul dont la série s'interrompt en cours de route.

## Format

CSV, colonnes : `Date,Open,High,Low,Close,Volume`

- Date : AAAA-MM-JJ (journalier)
- Prix : float, USD
- Volume : int, volume échangé journalier

## Conception anti-biais

6 coins avec une couverture complète 2018+ (BTC, ETH, LTC, XRP, ADA, LINK) empêchent le modèle de surajuster la distribution de rendement d'un seul actif. 4 coins avec un historique plus court testent la généralisation à des actifs plus récents. MATIC teste la gestion des actifs delisted/rebrandés.

Ce découpage a une limite : les 6 historiques complets sont choisis en sachant déjà lesquels vont jusqu'au bout. Pour mesurer une vraie généralisation, fixer la date d'apprentissage, la durée d'historique exigée et la règle d'entrée avant de regarder la période suivante.

L'arrêt du fichier MATIC ne dit pas à lui seul ce qu'est devenu le placement. Le traiter comme une perte totale ou le raccorder à POL sont deux hypothèses différentes : écrire celle que l'on retient.

## Aligner les calendriers avant de calculer un rendement

Dans le fichier AVAX, le 14 juillet 2020 est suivi du 22 septembre. Un rendement calculé d'une ligne à la suivante y mélangerait une variation d'un jour et une variation de soixante-dix jours. Le bloc suivant, à lancer depuis ce dossier avec `pandas`, affiche les jours absents et empêche un rendement de traverser une lacune.

```python
from pathlib import Path
import pandas as pd

cours = {}
for fichier in sorted(Path(".").glob("*-USD_2018-01-01_2026-05-01.csv")):
    serie = pd.read_csv(fichier, index_col="Date", parse_dates=["Date"])["Close"]
    complet = pd.date_range(serie.index[0], serie.index[-1], freq="D")
    lacunes = complet.difference(serie.index)
    if len(lacunes):
        print(fichier.stem, len(lacunes), lacunes[0].date(), lacunes[-1].date())
    cours[fichier.name.split("_")[0]] = serie

prix = pd.DataFrame(cours).sort_index().asfreq("D")
communs = prix.dropna()
rendements = prix.pct_change(fill_method=None).dropna()
for table in (communs, rendements):
    print(len(table), table.index.min().date(), table.index.max().date())
```

| Ce que l'on compare | Première date | Dernière date | Observations |
|---|---|---|---|
| Les 10 clôtures le même jour | 2020-09-22 | 2025-03-24 | 1645 |
| Les 10 rendements quotidiens | 2020-09-23 | 2025-03-24 | 1644 |

DOT, dernier arrivé, commence pourtant le 20 août : c'est la lacune d'AVAX qui repousse la première date commune, et la fin de MATIC qui fixe la dernière.

Le [chargeur du panier multi-actifs](../../../ML-Training-Pipeline/scripts/panier_loader.py) ne lit pas ce dossier : il lit `datasets/panier`, dont le groupe crypto contient BTC, ETH, LTC et XRP.

## Régénération

La commande écrit dans un dossier voisin, pour comparer la nouvelle collecte aux fichiers du dépôt au lieu de les remplacer.

```bash
conda activate base
python -c "
import yfinance as yf, pandas as pd, os
os.makedirs('../crypto_panier_comparaison')
COINS = ['BTC-USD','ETH-USD','LTC-USD','XRP-USD','ADA-USD',
         'DOT-USD','SOL-USD','AVAX-USD','MATIC-USD','LINK-USD']
for t in COINS:
    df = yf.download(t, start='2018-01-01', end='2026-05-01', auto_adjust=True, progress=False)
    if isinstance(df.columns, pd.MultiIndex): df.columns = df.columns.get_level_values(0)
    df = df[['Open','High','Low','Close','Volume']]
    df.index.name = 'Date'
    df.to_csv(f'../crypto_panier_comparaison/{t}_2018-01-01_2026-05-01.csv')
"
```

Noter la date de collecte et la version de `yfinance`, puis comparer les dates et les valeurs aux mêmes dates : deux fichiers de même longueur peuvent différer par une correction de cours. `os.makedirs` s'arrête si le dossier existe déjà.
