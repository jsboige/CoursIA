"""Network-free tests of the M20 harness (pre-registration #30577, issue #29376)."""

from __future__ import annotations

import numpy as np
import pandas as pd
import pytest

pytest.importorskip("torch")

import m20_canary_forecast as m20  # noqa: E402

POCKETS = m20.POCKETS_M20


def _closes(start: str, end: str, seed: int = 0) -> dict[str, pd.Series]:
    """Synthetic daily closes, one random walk per pocket on business days."""
    rng = np.random.default_rng(seed)
    days = pd.bdate_range(start, end)
    out = {}
    for i, p in enumerate(POCKETS):
        steps = rng.normal(2e-4 * (i + 1), 1e-2, len(days))
        out[p] = pd.Series(100.0 * np.exp(np.cumsum(steps)), index=days)
    return out


def test_common_closes_intersects_calendars_in_pocket_order() -> None:
    closes = _closes("2026-01-05", "2026-01-30")
    closes[POCKETS[2]] = closes[POCKETS[2]].drop(pd.Timestamp("2026-01-14"))
    frame = m20.common_closes(closes)
    assert list(frame.columns) == list(POCKETS)
    assert pd.Timestamp("2026-01-14") not in frame.index
    assert len(frame) == len(pd.bdate_range("2026-01-05", "2026-01-30")) - 1


def test_common_closes_refuses_a_missing_pocket() -> None:
    closes = _closes("2026-01-05", "2026-01-30")
    del closes[POCKETS[0]]
    with pytest.raises(ValueError, match="missing closes"):
        m20.common_closes(closes)


def test_month_ends_stop_before_the_running_month() -> None:
    index = pd.bdate_range("2026-10-01", "2026-12-04")
    anchors = m20.month_end_sessions(index, pd.Timestamp("2026-12-06"))
    assert list(anchors) == [pd.Timestamp("2026-10-30"), pd.Timestamp("2026-11-30")]


def test_fold_blocks_are_contiguous_and_cover_every_origin() -> None:
    blocks = m20.fold_blocks(22, 5)
    assert [len(b) for b in blocks] == [5, 5, 4, 4, 4]
    assert np.array_equal(np.concatenate(blocks), np.arange(22))
    with pytest.raises(ValueError):
        m20.fold_blocks(4, 5)


def test_baselines_and_targets_follow_their_definitions() -> None:
    prices = m20.common_closes(_closes("2024-01-01", "2026-12-04"))
    anchors = m20.month_end_sessions(prices.index, pd.Timestamp("2026-12-06"))
    origins = anchors[12:-1]
    base = m20.baseline_forecasts(prices, anchors, origins)
    targets = m20.monthly_targets(prices, anchors, origins)
    k = 15
    date = anchors[k]
    at = prices.loc[anchors].to_numpy()

    def r(h: int) -> np.ndarray:
        return at[k] / at[k - h] - 1.0

    expected_mom = (12 * r(1) + 4 * r(3) + 2 * r(6) + r(12)) / 48.0
    assert np.allclose(base["momentum_13612w"].loc[date].to_numpy(), expected_mom)
    assert np.allclose(base["persistence"].loc[date].to_numpy(), r(1))
    assert np.allclose(targets.loc[date].to_numpy(), at[k + 1] / at[k] - 1.0)


def test_training_targets_end_before_the_cutoff_and_the_placebo_is_stale() -> None:
    prices = np.cumprod(np.full(300, 1.001)) * 100.0
    prices[::7] *= 1.01
    cutoff = 250
    x, y, pos = m20.training_samples(prices, cutoff)
    assert pos.max() + m20.TRAIN_HORIZON <= cutoff
    assert np.allclose(y, prices[pos + m20.TRAIN_HORIZON] / prices[pos] - 1.0)
    returns = np.r_[np.nan, prices[1:] / prices[:-1] - 1.0]
    assert np.allclose(x[-1], returns[pos[-1] - m20.SEQ_LEN + 1:pos[-1] + 1])
    xp, _, posp = m20.training_samples(prices, cutoff, lag=m20.PLACEBO_LAG)
    assert posp.min() == m20.SEQ_LEN + m20.PLACEBO_LAG
    assert np.allclose(xp[-1][-1], returns[posp[-1] - m20.PLACEBO_LAG])


def test_fit_refuses_a_fold_too_short_for_its_validation_tail() -> None:
    x = np.zeros((12, m20.SEQ_LEN))
    y = np.zeros(12)
    with pytest.raises(ValueError, match="training origins"):
        m20.fit_dlinear(x, y, np.arange(12), seed=0, epochs=1)


def _pocket_series(seed: int = 3) -> tuple[pd.Series, pd.DatetimeIndex, list[np.ndarray]]:
    prices = m20.common_closes(_closes("2024-01-01", "2026-12-04", seed))
    anchors = m20.month_end_sessions(prices.index, pd.Timestamp("2026-12-06"))
    origins = anchors[12:-1]
    return prices[POCKETS[0]], origins, m20.fold_blocks(len(origins))


def test_forecasts_ignore_prices_after_their_origin() -> None:
    series, origins, blocks = _pocket_series()
    fc, _ = m20.forecast_pocket(series, origins, blocks, seed=0, epochs=3)
    last = origins[blocks[0][-1]]
    shocked = series.copy()
    shocked[shocked.index > last] *= 1.5
    fc_shocked, _ = m20.forecast_pocket(shocked, origins, blocks, seed=0, epochs=3)
    first_block = origins[blocks[0]]
    assert np.allclose(fc.loc[first_block], fc_shocked.loc[first_block])
    assert not np.allclose(fc.loc[origins[blocks[-1]]], fc_shocked.loc[origins[blocks[-1]]])


def test_forecasts_are_reproducible_per_seed() -> None:
    series, origins, blocks = _pocket_series()
    a, best_a = m20.forecast_pocket(series, origins, blocks, seed=7, epochs=3)
    b, best_b = m20.forecast_pocket(series, origins, blocks, seed=7, epochs=3)
    c, _ = m20.forecast_pocket(series, origins, blocks, seed=42, epochs=3)
    assert np.array_equal(a.to_numpy(), b.to_numpy()) and best_a == best_b
    assert not np.array_equal(a.to_numpy(), c.to_numpy())
    assert a.notna().all() and all(1 <= e <= 3 for e in best_a)


def _rows(model_noise: float, base_noise: float) -> list[dict]:
    rng = np.random.default_rng(11)
    dates = pd.date_range("2023-01-31", periods=40, freq="ME")
    targets = pd.Series(rng.normal(0.0, 0.04, 40), index=dates)
    baseline = targets + rng.normal(0.0, base_noise, 40)
    rows = []
    for seed in m20.SEEDS:
        noise = np.random.default_rng(seed).normal(0.0, model_noise, 40)
        rows.append(m20.compare(targets + noise, baseline, targets))
    return rows


def test_a_planted_edge_is_beats_and_its_mirror_is_no_beats() -> None:
    win = m20.aggregate_seeds(_rows(model_noise=0.005, base_noise=0.05))
    assert win["verdict"] == "BEATS" and win["centred"]["verdict"] == "BEATS"
    assert win["family_state"] == "BEATS"
    lose = m20.aggregate_seeds(_rows(model_noise=0.05, base_noise=0.005))
    assert lose["verdict"] == "NO BEATS"


def test_equal_skill_is_inconclusive() -> None:
    agg = m20.aggregate_seeds(_rows(model_noise=3e-2, base_noise=3e-2))
    assert agg["verdict"] == "INCONCLUSIVE"


def test_compare_refuses_forecasts_of_different_targets() -> None:
    dates = pd.date_range("2023-01-31", periods=12, freq="ME")
    t = pd.Series(np.linspace(-0.02, 0.02, 12), index=dates)
    with pytest.raises(ValueError, match="shared-target"):
        m20.joined_pair_errors(t, t, t, t + 0.01)


@pytest.mark.parametrize("edges, verdict, p_attr, p_value", [
    ([1.0] * 6, "BEATS", "p_greater", 1 / 64),
    ([1.0] * 5 + [-1.0], "INCONCLUSIVE", "p_greater", 7 / 64),
    ([-1.0] * 6, "NO BEATS", "p_less", 1 / 64),
])
def test_cluster_sign_test(edges, verdict, p_attr, p_value) -> None:
    out = m20.cluster_sign_test(edges)
    assert out["verdict"] == verdict
    assert out[p_attr] == pytest.approx(p_value)


def test_a_placebo_that_beats_a_baseline_voids_the_experiment() -> None:
    cluster = {b: {"verdict": "BEATS"} for b in m20.BASELINES}
    quiet = {p: {b: {"verdict": "INCONCLUSIVE"} for b in m20.BASELINES} for p in POCKETS}
    assert m20.experiment_verdict(quiet, cluster) == "BEATS"
    leaky = {p: dict(v) for p, v in quiet.items()}
    leaky[POCKETS[4]] = {"momentum_13612w": {"verdict": "INCONCLUSIVE"},
                         "persistence": {"verdict": "BEATS"}}
    assert m20.experiment_verdict(leaky, cluster) == "VOIDE_FUITE"
    mixed = {"momentum_13612w": {"verdict": "BEATS"}, "persistence": {"verdict": "NO BEATS"}}
    assert m20.experiment_verdict(quiet, mixed) == "NO BEATS"


def test_run_m20_end_to_end_on_synthetic_closes() -> None:
    out = m20.run_m20(_closes("2024-01-01", "2026-12-04"), "2026-12-06", epochs=1)
    assert out["first_origin"] == "2025-01-31"
    assert out["last_origin"] == "2026-10-30"
    assert out["n_origins"] == 22 and sum(out["fold_sizes"]) == 22
    allowed = {"BEATS", "NO BEATS", "INCONCLUSIVE"}
    for p in POCKETS:
        for b in m20.BASELINES:
            assert out["per_pocket"][p][b]["verdict"] in allowed
            assert out["per_pocket"][p][b]["n_seeds"] == len(m20.SEEDS)
            assert out["placebo"][p][b]["verdict"] in allowed
    assert out["verdict"] in allowed | {"VOIDE_FUITE"}
    slim = m20._json_ready(out)
    assert set(slim["forecasts"]) == set(POCKETS)


def test_run_m20_refuses_a_history_too_short_for_the_folds() -> None:
    with pytest.raises(ValueError, match="month-ends"):
        m20.run_m20(_closes("2025-06-02", "2026-12-04"), "2026-12-06", epochs=1)
