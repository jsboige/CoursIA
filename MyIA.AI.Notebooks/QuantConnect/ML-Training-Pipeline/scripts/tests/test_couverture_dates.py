"""L1, L1b et L2 jugent toutes les dates apres la chauffe, reference comprise.

Ces strategies n'entrainent rien : des fenetres de test separees par des trous
rendraient le verdict dependant des annees tirees.
"""

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))

import L1_tsmom  # noqa: E402
import L1b_tsmom_cf  # noqa: E402
import L2_dual_momentum  # noqa: E402
import panier_loader  # noqa: E402

SYMBOLS = ["SPY", "TLT", "XLF", "GLD", "EEM", "SHY", "VIX"]
N_DAYS = 1300
SEEDS = [0, 1, 7, 42]
# au plus n_splits - 1 jours de reste, plus le dernier jour (pas de lendemain)
LOST = 5


@pytest.fixture(scope="module")
def closes() -> pd.DataFrame:
    rng = np.random.default_rng(0)
    index = pd.bdate_range("2015-01-01", periods=N_DAYS)
    prices = 100.0 * np.exp(np.cumsum(
        rng.normal(0.0002, 0.01, (N_DAYS, len(SYMBOLS))), axis=0))
    return pd.DataFrame(prices, index=index, columns=SYMBOLS)


@pytest.fixture
def folds_seen(monkeypatch):
    """Enregistre les fenetres que chaque module demande."""
    seen = []

    def record(*args, **kwargs):
        folds = panier_loader.contiguous_test_folds(*args, **kwargs)
        seen.append(folds)
        return folds

    for module in (L1_tsmom, L1b_tsmom_cf, L2_dual_momentum):
        monkeypatch.setattr(module, "contiguous_test_folds", record)
    return seen


def _rows(folds: list) -> np.ndarray:
    rows = np.concatenate(folds)
    assert len(folds) == 5
    assert (np.diff(rows) == 1).all(), "les fenetres ne se suivent pas"
    return rows


@pytest.mark.parametrize("warmup", [0, 252])
@pytest.mark.parametrize("n_rows", [1000, 1001, 1002, 1003, 1004])
def test_folds_are_contiguous_and_reach_the_last_row(n_rows, warmup):
    rows = _rows(panier_loader.contiguous_test_folds(n_rows, warmup))
    assert rows[-1] == n_rows - 1
    assert warmup <= rows[0] <= warmup + 4


def test_l1_judges_every_date_and_baseline_matches(closes, folds_seen):
    strategy = L1_tsmom.run_tsmom_single_lookback(closes, 252, SEEDS)["seeds"]
    baseline = L1_tsmom.run_buyhold_baseline(closes, SEEDS)["seeds"]
    for s, b in zip(strategy, baseline):
        assert s["n_oos"] == b["n_oos"]
        assert s["n_oos"] >= N_DAYS - 252 - s["view_offset"] - LOST
    for model, ref in zip(folds_seen[:4], folds_seen[4:]):
        np.testing.assert_array_equal(_rows(model), _rows(ref))


def test_l2_judges_every_date_and_baseline_matches(closes, folds_seen):
    runs = [
        L2_dual_momentum.run_cross_sectional(closes, 252, 3, [0]),
        L2_dual_momentum.run_dual_momentum(closes, 252, 3, "SHY", [0]),
        L2_dual_momentum.run_outlier_selection(closes, 252, seeds=[0]),
    ]
    baseline = L2_dual_momentum.run_buyhold_baseline(closes, [0])["seeds"][0]
    for run in runs:
        assert run["seeds"][0]["n_oos"] == baseline["n_oos"]
    assert baseline["n_oos"] >= N_DAYS - 252 - LOST
    for folds in folds_seen:
        np.testing.assert_array_equal(_rows(folds), _rows(folds_seen[-1]))


def test_l1b_judges_every_date_and_baseline_matches(closes, folds_seen):
    panier = {
        s: pd.DataFrame({"Open": closes[s], "High": closes[s] * 1.005,
                         "Low": closes[s] * 0.995, "Close": closes[s]})
        for s in SYMBOLS
    }
    pre = L1b_tsmom_cf.precompute(panier)
    baseline = L1b_tsmom_cf.run_buyhold_baseline(pre, SEEDS)["seeds"]
    model = L1b_tsmom_cf.run_config(
        pre, L1b_tsmom_cf.CONFIGS["D_tstat_yz_cf"], SEEDS)["seeds"]
    for m, b in zip(model, baseline):
        assert m["n_oos"] == b["n_oos"]
        # meme premiere date que L1 et L2 : la ligne 252, au decalage pres
        assert m["n_oos"] >= N_DAYS - 252 - m["origin_offset"] - LOST
    for ref, strat in zip(folds_seen[:4], folds_seen[4:]):
        np.testing.assert_array_equal(_rows(ref), _rows(strat))


def test_vix_is_never_traded(closes):
    assert "VIX" not in panier_loader.get_tradable_symbols()
    assert "VIX" in panier_loader.get_panier_symbols()
    for module in (L1_tsmom, L1b_tsmom_cf, L2_dual_momentum):
        assert module.ALL_SYMBOLS == panier_loader.get_tradable_symbols()
    result = L1_tsmom.run_tsmom_single_lookback(closes, 63, [0])
    assert "VIX" not in result["symbols"]
    pre = L1b_tsmom_cf.precompute({
        s: pd.DataFrame({k: closes[s] for k in ("Open", "High", "Low", "Close")})
        for s in SYMBOLS
    })
    assert "VIX" not in pre["close"].columns
