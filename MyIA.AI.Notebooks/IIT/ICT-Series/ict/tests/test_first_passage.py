"""Témoins de premier passage, d'occupation et de maintien."""

import numpy as np
import pytest

from ict.first_passage import measure_returns


def test_entry_then_exit_and_no_entry() -> None:
    trajectories = [[[0.8], [0.0], [1.0]], [[0.8], [0.7], [0.6]]]
    result = measure_returns(trajectories, [0.0], 0.1)
    np.testing.assert_array_equal(result.first_hit, [1, -1])
    np.testing.assert_allclose(result.first_passage, [0.0, 0.5, 0.5])
    np.testing.assert_allclose(result.occupancy, [0.0, 0.5, 0.0])
    assert np.all(np.diff(result.first_passage) >= 0)


def test_initial_convention_and_closed_boundary() -> None:
    trajectories = [[[0.1], [1.0], [0.0]], [[0.2], [0.1], [0.2]]]
    included = measure_returns(trajectories, [0.0], 0.1)
    excluded = measure_returns(trajectories, [0.0], 0.1, include_initial=False)
    np.testing.assert_array_equal(included.first_hit, [0, 1])
    np.testing.assert_array_equal(excluded.first_hit, [2, 1])
    np.testing.assert_allclose(excluded.first_passage, [0.0, 0.5, 1.0])
    np.testing.assert_array_equal(included.occupancy, excluded.occupancy)


def test_single_instant_without_initial_entry() -> None:
    result = measure_returns([[[0.0]]], [0.0], 0.0, include_initial=False)
    np.testing.assert_array_equal(result.first_hit, [-1])
    np.testing.assert_array_equal(result.first_passage, [0.0])
    np.testing.assert_array_equal(result.occupancy, [1.0])


@pytest.mark.parametrize(
    "trajectories, anchor, radius",
    [([], [0.0], 1.0), ([[[0.0]]], [0.0, 1.0], 1.0),
     ([[[float('nan')]]], [0.0], 1.0), ([[[0.0]]], [float('inf')], 1.0),
     ([[[0.0]]], [0.0], -1.0), ([[[0.0]]], [0.0], float('nan'))],
)
def test_invalid_inputs(trajectories: object, anchor: object, radius: float) -> None:
    with pytest.raises(ValueError):
        measure_returns(trajectories, anchor, radius)


def test_non_boolean_initial_option_rejected() -> None:
    with pytest.raises(TypeError):
        measure_returns([[[0.0]]], [0.0], 0.0, include_initial=1)


def test_maintained_drops_a_trajectory_at_its_first_exit() -> None:
    trajectories = [
        [[1.0], [0.0], [1.0], [0.0]],
        [[1.0], [1.0], [0.0], [0.0]],
        [[1.0], [1.0], [1.0], [1.0]],
    ]
    result = measure_returns(trajectories, [0.0], 0.1, include_initial=False)
    np.testing.assert_allclose(result.first_passage, [0, 1 / 3, 2 / 3, 2 / 3])
    np.testing.assert_allclose(result.occupancy, [0, 1 / 3, 1 / 3, 2 / 3])
    np.testing.assert_allclose(result.maintained, [0, 1 / 3, 1 / 3, 1 / 3])
    assert np.all(result.maintained <= result.occupancy)
    assert np.all(result.occupancy <= result.first_passage)


@pytest.mark.parametrize(
    "include_initial, expected",
    [(False, [0.0, 0.0, 1.0]), (True, [1.0, 0.0, 0.0])],
)
def test_maintained_follows_the_initial_convention(
    include_initial: bool, expected: list
) -> None:
    result = measure_returns(
        [[[0.0], [1.0], [0.0]]], [0.0], 0.1, include_initial=include_initial
    )
    np.testing.assert_array_equal(result.maintained, expected)
