"""Non-regression de `L1b_tsmom_cf` sur un panier mixte actions + cryptos.

Les actions cotent 5 jours par semaine, les cryptos 7. Sur l'union des dates,
`pct_change` ne recopie plus le dernier cours connu (pandas 3) : le rendement du
vendredi au lundi des actions disparait.
"""

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))

from L1b_tsmom_cf import (  # noqa: E402
    CONFIGS,
    precompute,
    run_buyhold_baseline,
    run_config,
)

EQUITIES = ["SPY", "TLT", "XLF"]
CRYPTOS = ["BTC-USD", "ETH-USD"]


def _ohlc(index: pd.DatetimeIndex, seed: int) -> pd.DataFrame:
    rng = np.random.default_rng(seed)
    close = 100.0 * np.exp(np.cumsum(rng.normal(0.0, 0.01, len(index))))
    open_ = np.concatenate([[100.0], close[:-1]])
    return pd.DataFrame(
        {"Open": open_, "High": np.maximum(open_, close) * 1.005,
         "Low": np.minimum(open_, close) * 0.995, "Close": close},
        index=index)


@pytest.fixture(scope="module")
def panier() -> dict:
    weekdays = pd.bdate_range("2015-01-01", periods=800)
    every_day = pd.date_range(weekdays[0], weekdays[-1], freq="D")
    out = {s: _ohlc(weekdays, i) for i, s in enumerate(EQUITIES)}
    out.update({s: _ohlc(every_day, 10 + i) for i, s in enumerate(CRYPTOS)})
    return out


def test_equities_keep_their_monday_returns(panier):
    daily = precompute(panier)["daily"]
    for sym in EQUITIES:
        own = panier[sym]["Close"].pct_change().dropna()
        monday = own[own.index.dayofweek == 0]
        assert len(monday) > 100
        pd.testing.assert_series_equal(
            daily[sym].reindex(monday.index), monday,
            check_names=False, check_freq=False)


def test_crypto_weekend_move_lands_on_monday(panier):
    daily = precompute(panier)["daily"]
    assert not (daily.index.dayofweek >= 5).any()
    close = panier["BTC-USD"]["Close"]
    monday = daily.index[daily.index.dayofweek == 0][10]
    friday = monday - pd.Timedelta(days=3)
    assert daily.loc[monday, "BTC-USD"] == pytest.approx(
        close[monday] / close[friday] - 1.0)


def test_baseline_covers_the_same_dates_as_the_model(panier):
    pre = precompute(panier)
    seeds = [0, 1, 7, 42]
    baseline = run_buyhold_baseline(pre, seeds)["seeds"]
    for config in CONFIGS.values():
        model = run_config(pre, config, seeds)["seeds"]
        assert [s["n_oos"] for s in model] == [s["n_oos"] for s in baseline]
