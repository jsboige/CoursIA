"""Tests de replay_panier_baselines.py : fenêtres, critères, test de groupe, verdicts."""

from __future__ import annotations

import json

import numpy as np
import pandas as pd
import pytest

import replay_panier_baselines as replay


@pytest.fixture
def prices() -> pd.DataFrame:
    rng = np.random.default_rng(3)
    close = 100 * np.exp(np.cumsum(rng.normal(0.0002, 0.01, 700)))
    return pd.DataFrame(
        {
            "Close": close,
            "High": close * 1.01,
            "Low": close * 0.99,
            "Open": close,
            "Volume": rng.integers(1_000, 5_000, 700).astype(float),
        },
        index=pd.bdate_range("2020-01-01", periods=700, name="Date"),
    )


# ---------------------------------------------------------------- fenêtres et données


@pytest.mark.parametrize("n_rows", [1779, 2457, 2650, 2899, 3942])
def test_legacy_loses_the_last_window(n_rows):
    old, new = replay.legacy_windows(n_rows), replay.current_windows(n_rows)
    assert (len(old), len(new)) == (4, 5)
    assert new[-1][1][-1] >= n_rows - 5
    assert old[-1][1][-1] < new[-1][1][0]


def test_windows_keep_the_gap():
    for train, test in replay.legacy_windows(2650) + replay.current_windows(2650):
        assert test[0] - train[-1] == replay.GAP + 1


def test_vix_keeps_no_volume_indicator():
    assert not set(replay.VOLUME_INDICATORS) & set(replay.indicators_for("VIX"))
    assert set(replay.VOLUME_INDICATORS) <= set(replay.indicators_for("SPY"))


def test_features_do_not_read_the_future(prices):
    assert replay.causality_gap(prices, "SPY") < 1e-9


def test_causality_control_catches_a_leak(prices, monkeypatch):
    honest = replay.build_features

    def leaky(raw, symbol):
        frame = honest(raw, symbol)
        frame["leak"] = raw["Close"].mean()
        return frame

    monkeypatch.setattr(replay, "build_features", leaky)
    assert replay.causality_gap(prices, "SPY") > 1e-4


def test_target_is_next_day_rise(prices):
    x, y = replay.build_dataset(prices, "SPY")
    day = x.index[10]
    pos = prices.index.get_loc(day)
    rise = prices["Close"].iloc[pos + 1] / prices["Close"].iloc[pos] - 1
    assert y[10] == int(rise > 0.001)
    assert y[-1] == 0  # le lendemain du dernier jour n'existe pas


# -------------------------------------------------------------------------- critères


def test_hindsight_score_uses_the_test_majority():
    y = np.array([0, 0, 0, 0, 1, 1, 1, 0])
    windows = [(np.arange(4), np.arange(4, 8))]
    score = replay.hindsight_score(y, windows, [np.array([1, 1, 0, 0])])
    assert score["accuracy"] == 0.75
    assert score["majority"] == 0.75
    assert score["gain"] == 0.0


def test_majority_reference_only_reads_the_training_window():
    y = np.array([0, 0, 0, 1, 1, 1, 1, 1])
    ref = replay.majority_reference(y, [(np.arange(4), np.arange(4, 8))])
    assert ref[0].tolist() == [0, 0, 0, 0]


def test_paired_test_sign_and_detectable_gap():
    rng = np.random.default_rng(0)
    ref = rng.integers(0, 2, 2000).astype(float)
    better = np.where(rng.random(2000) < 0.2, 0.0, ref)
    stats = replay.paired_test(better, ref)
    assert stats["gain"] > 0 and stats["p_value"] < 0.05
    assert stats["min_detectable"] == pytest.approx(2.8016 * stats["std_error"], rel=1e-3)


@pytest.mark.parametrize(
    ("gain", "seeds", "p", "expected"),
    [
        (0.03, [0.02, 0.04], 0.01, "BEATS"),
        (0.03, [0.02, -0.01], 0.01, "INDECIS"),
        (0.03, [0.02, 0.04], 0.20, "INDECIS"),
        (-0.03, [-0.02, -0.04], 0.01, "PERD"),
        (-0.03, [-0.02, 0.01], 0.01, "INDECIS"),
    ],
)
def test_verdict(gain, seeds, p, expected):
    assert replay.verdict(gain, seeds, p) == expected


def make_cell(symbol: str, model: str, start: str, skill: float) -> dict:
    """Cellule synthétique : `skill` est la part des jours où le modèle connaît la réponse."""
    rng = np.random.default_rng(len(symbol) + len(model))
    n = 1000
    y = rng.integers(0, 2, n)
    windows = replay.current_windows(n)
    preds = {}
    for seed in replay.SEEDS:
        guess = rng.integers(0, 2, n)
        known = rng.random(n) < skill
        guess[known] = y[known]
        preds[seed] = [guess[t] for _, t in windows]
    score = replay.hindsight_score(y, windows, preds[0])
    return {
        "symbol": symbol, "model": model, "n_rows": n, "n_features": 3,
        "dates": pd.date_range(start, periods=n), "y": y,
        "windows_old": replay.legacy_windows(n), "windows_new": windows,
        "arm_a": score, "arm_b": score, "preds_c": preds,
        "arm_d": {s: score for s in replay.SHIFTS},
    }


def test_last_day_is_not_scored():
    cell = make_cell("BTC-USD", "rf", "2020-01-01", 0.0)
    assert cell["windows_new"][-1][1][-1] == cell["n_rows"] - 1
    stats, dated = replay.judge_cell(cell)
    assert stats["n_days"] == sum(len(t) for _, t in cell["windows_new"]) - 1
    assert cell["dates"][-1] not in dated.index


def test_group_test_averages_the_assets_scored_that_day():
    days = pd.date_range("2024-01-01", periods=30)
    first = pd.DataFrame({"model": 0.0, "reference": 1.0}, index=days)
    second = pd.DataFrame({"model": 1.0, "reference": 1.0}, index=days[10:])
    stats = replay.group_test([first, second])
    assert stats["n_days"] == 30
    assert stats["days_with_all"] == 20
    assert stats["gain"] == pytest.approx((10 * 1.0 + 20 * 0.5) / 30)


def test_assemble_finds_planted_skill_and_nothing_else():
    cells = [
        make_cell("BTC-USD", "rf", "2020-01-01", 0.5),
        make_cell("SPY", "rf", "2020-01-01", 0.0),
    ]
    report = replay.assemble(cells, {("SPY", "rf"): (0.5, 0.01)})
    found = {r["symbol"]: r["arm_c"]["verdict"] for r in report["cells"]}
    assert found == {"BTC-USD": "BEATS", "SPY": "INDECIS"}
    assert report["crypto_group"]["rf"]["p_holm"] < 0.05
    json.dumps(replay.rounded(report))


# ------------------------------------------------------------------- tableau publié


def test_published_table_counts():
    """18 positives sur 50 : le compte annoncé est celui du tableau sans VIX."""
    table = replay.read_published(replay.RESULTS_DIR / "published_2026-05-06.csv")
    without_vix = {k: v for k, v in table.items() if k[0] != "VIX"}
    assert (len(table), len(without_vix)) == (52, 50)
    assert sum(gain > 0 for _, gain in without_vix.values()) == 18
