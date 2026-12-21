"""Témoins exacts de la perte d'ordre par un histogramme."""

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ordered_trajectories import histogram_law, kl_bits, trajectory_law


def test_memory_distinguishes_same_histogram_paths():
    law = trajectory_law(2, initial=0.8, after_zero=0.2, after_one=0.7)
    assert law[(0, 1)] == pytest.approx(0.04)
    assert law[(1, 0)] == pytest.approx(0.24)
    assert sum((0, 1)) == sum((1, 0))
    assert histogram_law(law)[1] == pytest.approx(0.28)
    assert sum(law.values()) == pytest.approx(1)


def test_iid_control_is_invariant_under_reordering():
    law = trajectory_law(3, initial=0.4, after_zero=0.4, after_one=0.4)
    assert law[(0, 1, 0)] == pytest.approx(law[(1, 0, 0)])
    assert law[(1, 0, 0)] == pytest.approx(law[(0, 0, 1)])
    assert kl_bits(law, law) == pytest.approx(0)


def test_projection_loses_information_for_nontrivial_pair():
    p = trajectory_law(2, 0.8, 0.2, 0.7)
    q = trajectory_law(2, 0.2, 0.3, 0.8)
    ordered = kl_bits(p, q)
    projected = kl_bits(histogram_law(p), histogram_law(q))
    assert ordered > projected > 0


def test_existing_ict_bench_erases_order():
    ict_root = Path(__file__).resolve().parents[2] / "IIT" / "ICT-Series"
    sys.path.insert(0, str(ict_root))
    from ict.free_coordinates import EvolutiveGame, simulate_trajectory

    class FixedChoices:
        def __init__(self, choices):
            self.choices = iter(choices)

        def choice(self, size, p):
            assert size == 2
            return next(self.choices)

    game = EvolutiveGame(("agent",), frozenset(), frozenset({"0", "1"}))
    forward = simulate_trajectory(game, 2, FixedChoices([0, 1]))
    reverse = simulate_trajectory(game, 2, FixedChoices([1, 0]))
    assert forward == reverse == {"0": 1, "1": 1}
    law = trajectory_law(2, 0.8, 0.2, 0.7)
    assert law[(0, 1)] != law[(1, 0)]


def test_support_and_input_validation():
    assert kl_bits({(0,): 1.0}, {(1,): 1.0}) == float("inf")
    assert kl_bits({(0,): 1.0, (1,): 0.0}, {(0,): 1.0}) == 0
    with pytest.raises(ValueError):
        trajectory_law(0, 0.5, 0.5, 0.5)
    with pytest.raises(ValueError):
        trajectory_law(1, float("nan"), 0.5, 0.5)
    with pytest.raises(ValueError):
        kl_bits({0: 0.9}, {0: 1.0})
