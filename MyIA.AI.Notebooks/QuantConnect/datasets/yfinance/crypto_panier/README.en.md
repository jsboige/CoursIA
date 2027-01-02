# Crypto Panier - 10 Coins Daily OHLCV

[↑ QuantConnect](../../../README.md) · [Multi-asset basket](../../panier/README.md) · [Version française](README.md)

Stage 3a anti-bias dataset for multi-asset ML training (Stage 3).

## Source

yfinance (Yahoo Finance), downloaded 2026-05-06.

## Coverage

| Symbol | Start | End | Rows | Note |
|--------|-------|-----|------|------|
| BTC-USD | 2018-01-01 | 2026-04-30 | 3042 | Full range |
| ETH-USD | 2018-01-01 | 2026-04-30 | 3042 | Full range |
| LTC-USD | 2018-01-01 | 2026-04-30 | 3042 | Full range |
| XRP-USD | 2018-01-01 | 2026-04-30 | 3042 | Full range |
| ADA-USD | 2018-01-01 | 2026-04-30 | 3042 | Full range |
| LINK-USD | 2018-01-01 | 2026-04-30 | 3042 | Full range |
| SOL-USD | 2020-04-10 | 2026-04-30 | 2212 | Listings 2020 |
| MATIC-USD | 2019-04-28 | 2025-03-24 | 2158 | Delisted/rebranded to POL |
| AVAX-USD | 2020-07-13 | 2026-04-30 | 2049 | Listings 2020, **69 missing days** (2020-07-15 to 2020-09-21) |
| DOT-USD | 2020-08-20 | 2026-04-30 | 2080 | Listings 2020 |

Row counts exclude the header. Dates are sorted and unique in every file; AVAX is the only series with an interruption inside its range.

## Format

CSV, columns: `Date,Open,High,Low,Close,Volume`

- Date: YYYY-MM-DD (daily)
- Prices: float, USD
- Volume: int, daily traded volume

## Anti-bias design

6 coins with full 2018+ coverage (BTC, ETH, LTC, XRP, ADA, LINK) prevent the model from overfitting to a single asset's return distribution. 4 coins with shorter histories test generalization to newer assets. MATIC tests handling of delisted/rebranded assets.

This split has a limit: the 6 full histories are chosen knowing which ones reach the end. To measure real generalization, set the training date, the required history length and the entry rule before looking at the next period.

The end of the MATIC file does not say on its own what became of the position. Booking a total loss and chaining it to POL are two different assumptions: state the one you make.

## Align the calendars before computing a return

In the AVAX file, 14 July 2020 is followed by 22 September. A return computed from one row to the next would mix a one-day move with a seventy-day move. The block below, run from this folder with `pandas`, prints the missing days and keeps returns from crossing a gap.

```python
from pathlib import Path
import pandas as pd

closes = {}
for path in sorted(Path(".").glob("*-USD_2018-01-01_2026-05-01.csv")):
    series = pd.read_csv(path, index_col="Date", parse_dates=["Date"])["Close"]
    full = pd.date_range(series.index[0], series.index[-1], freq="D")
    gaps = full.difference(series.index)
    if len(gaps):
        print(path.stem, len(gaps), gaps[0].date(), gaps[-1].date())
    closes[path.name.split("_")[0]] = series

prices = pd.DataFrame(closes).sort_index().asfreq("D")
common = prices.dropna()
returns = prices.pct_change(fill_method=None).dropna()
for table in (common, returns):
    print(len(table), table.index.min().date(), table.index.max().date())
```

| What is compared | First date | Last date | Observations |
|---|---|---|---|
| All 10 closes on the same day | 2020-09-22 | 2025-03-24 | 1645 |
| All 10 daily returns | 2020-09-23 | 2025-03-24 | 1644 |

DOT, the last to be listed, starts on 20 August: the AVAX gap is what delays the first common date, and the end of MATIC sets the last one.

The [multi-asset basket loader](../../../ML-Training-Pipeline/scripts/panier_loader.py) does not read this folder: it reads `datasets/panier`, whose crypto group holds BTC, ETH, LTC and XRP.

## Regeneration

The command writes to a sibling folder, so that a new download can be compared with the repository files instead of replacing them.

```bash
conda activate base
python -c "
import yfinance as yf, pandas as pd, os
os.makedirs('../crypto_panier_comparison')
COINS = ['BTC-USD','ETH-USD','LTC-USD','XRP-USD','ADA-USD',
         'DOT-USD','SOL-USD','AVAX-USD','MATIC-USD','LINK-USD']
for t in COINS:
    df = yf.download(t, start='2018-01-01', end='2026-05-01', auto_adjust=True, progress=False)
    if isinstance(df.columns, pd.MultiIndex): df.columns = df.columns.get_level_values(0)
    df = df[['Open','High','Low','Close','Volume']]
    df.index.name = 'Date'
    df.to_csv(f'../crypto_panier_comparison/{t}_2018-01-01_2026-05-01.csv')
"
```

Record the download date and the `yfinance` version, then compare dates, and values on the same dates: two files of equal length can differ by a price correction. `os.makedirs` stops if the folder already exists.
