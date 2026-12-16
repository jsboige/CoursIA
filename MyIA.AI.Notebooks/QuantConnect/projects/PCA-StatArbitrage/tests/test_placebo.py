"""Invariants du témoin à rotation cible constante."""

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from placebo import permute_weight_labels  # noqa: E402


@pytest.mark.parametrize("seed", range(5))
def test_preserve_rotation_et_decouple_signal(seed: int) -> None:
    weights = pd.DataFrame(
        [[0.5, -0.5, 0, 0], [0, 0.5, -0.5, 0], [0, 0, 0.5, -0.5]],
        index=pd.date_range("2024-01-01", periods=3),
        columns=list("ABCD"),
    )
    placebo = permute_weight_labels(weights, seed=seed)
    pd.testing.assert_frame_equal(placebo, permute_weight_labels(weights, seed=seed))
    pd.testing.assert_index_equal(placebo.index, weights.index)
    pd.testing.assert_index_equal(placebo.columns, weights.columns)
    np.testing.assert_array_equal(np.sort(placebo, axis=1), np.sort(weights, axis=1))
    np.testing.assert_array_equal(
        placebo.diff().abs().sum(axis=1), weights.diff().abs().sum(axis=1)
    )
    assert all(not placebo[ticker].equals(weights[ticker]) for ticker in weights)

    # Le rendement suivant est construit pour favoriser exactement les titres
    # longs et pénaliser les courts : seul le signal non remappé capte tout.
    next_returns = weights * 0.02
    assert ((placebo * next_returns).sum(axis=1) < (weights * next_returns).sum(axis=1)).all()


@pytest.mark.parametrize(
    "weights",
    [
        pd.DataFrame([[0, 1]]),
        pd.DataFrame([[0], [1]]),
        pd.DataFrame([[0, 1], [1, 0]], index=[1, 0]),
        pd.DataFrame([[0, 1], [1, 0]], index=[0, 0]),
        pd.DataFrame([[0, 1], [1, 0]], columns=["A", "A"]),
        pd.DataFrame([[0, 1], [1, np.nan]]),
        pd.DataFrame([[0, 1], [1, np.inf]]),
    ],
)
def test_refuse_panels_ambigus(weights: pd.DataFrame) -> None:
    with pytest.raises(ValueError):
        permute_weight_labels(weights, seed=0)
