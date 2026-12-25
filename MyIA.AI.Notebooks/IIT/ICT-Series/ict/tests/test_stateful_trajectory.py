"""Temoins exacts de trajectoires ordonnees avec memoire (#34582)."""
from __future__ import annotations

import math

import pytest

from ict import free_coordinates as fc


def game() -> fc.EvolutiveGame:
    return fc.EvolutiveGame(
        agents=("agent",), lexicon=frozenset(), actions=frozenset({"a", "b"}),
    )


def test_ordre_et_controle_sans_memoire():
    independent = fc.ordered_trajectory_distribution(game(), 3)
    memory = fc.ordered_trajectory_distribution(game(), 3, memory_bonus=math.log(3), temperature=1)
    assert sum(memory.values()) == pytest.approx(1)
    assert independent[("a", "a", "b")] == pytest.approx(independent[("a", "b", "a")])
    assert memory[("a", "a", "b")] == pytest.approx(3 / 32)
    assert memory[("a", "b", "a")] == pytest.approx(1 / 32)


def test_kl_ordonne_et_histogramme_avec_controle_negatif():
    memory = fc.ordered_trajectory_distribution(game(), 3, math.log(3), 1)
    independent = fc.ordered_trajectory_distribution(game(), 3, 0, 1)
    ordered, histograms = fc.trajectory_divergences(memory, independent)
    # La paire aab/aba a le meme histogramme mais des rapports de vraisemblance distincts.
    assert ordered > histograms > 0
    assert fc.trajectory_divergences(independent, independent) == pytest.approx((0, 0))
    expected = 0.75 * math.log2(1.5) + 0.25 * math.log2(0.5)
    assert ordered == pytest.approx(2 * expected)


def test_zero_support_et_validation():
    p = {("a", "b"): 1.0}
    q = {("b", "a"): 1.0}
    assert fc.trajectory_divergences(p, q) == (float("inf"), 0.0)
    with pytest.raises(ValueError):
        fc.trajectory_divergences(p, {("a",): 1.0})
    with pytest.raises(ValueError):
        fc.trajectory_divergences(p, {("a", "b"): 0.5})
    with pytest.raises(ValueError):
        fc.ordered_trajectory_distribution(game(), 21)
    with pytest.raises(ValueError):
        fc.ordered_trajectory_distribution(game(), 1, temperature=0)


def test_memoire_individuelle_deux_agents():
    two = fc.EvolutiveGame(agents=("x", "y"), lexicon=frozenset(), actions=game().actions)
    law = fc.ordered_trajectory_distribution(two, 2, math.log(3), 1)
    # x repete a, y repete b, bien que leurs coups alternent.
    assert law[("a", "b", "a", "b")] == pytest.approx(9 / 64)
    assert law[("a", "b", "b", "a")] == pytest.approx(1 / 64)
