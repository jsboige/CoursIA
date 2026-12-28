"""Loi des actions sous quotient : classes puis representants (#32078)."""
from __future__ import annotations

import numpy as np
import pytest

from ict import free_coordinates as fc


def _jeu(multiplicite_x: int, multiplicite_y: int) -> tuple[fc.EvolutiveGame, dict[str, str]]:
    actions_x = tuple(f"x{i}" for i in range(1, multiplicite_x + 1))
    actions_y = tuple(f"y{i}" for i in range(1, multiplicite_y + 1))
    actions = actions_x + actions_y
    equivalence = {a: "x" for a in actions_x} | {a: "y" for a in actions_y}
    return fc.EvolutiveGame(
        agents=("agent",),
        lexicon=frozenset(),
        actions=frozenset(actions),
        payoffs={
            ("agent", action): 1.0 if action in actions_x else 0.5
            for action in actions
        },
    ), equivalence


def _sample(game, equivalence, seed: int) -> dict[str, int]:
    rng = np.random.default_rng(seed)
    return fc.simulate_trajectory(
        game, horizon=10_000, rng=rng, temperature=0.5, equivalence=equivalence,
    )


def _power(game_do, game_skip, equivalence=None, seed=29) -> float:
    return fc.performative_power(
        game_do, game_skip, horizon=40, n_sim=150,
        rng=np.random.default_rng(seed), equivalence=equivalence,
    )


def test_loi_de_classe_et_uniformite_intra_classe_ne_dependent_pas_des_multiplicites():
    """P(x)=softmax(1,.5) aux deux multiplicites, puis partage uniforme."""
    one_x_three_y, eq_a = _jeu(1, 3)
    three_x_one_y, eq_b = _jeu(3, 1)
    expected_x = 1.0 / (1.0 + np.exp(-1.0))  # temperature .5

    for seed, (game, equivalence) in enumerate(
        ((one_x_three_y, eq_a), (three_x_one_y, eq_b)), start=10,
    ):
        counts = _sample(game, equivalence, seed)
        total = sum(counts.values())
        assert total == 10_000
        class_counts = {
            name: sum(count for action, count in counts.items()
                      if equivalence[action] == name)
            for name in ("x", "y")
        }
        assert class_counts["x"] / total == pytest.approx(expected_x, abs=0.02)
        for name in ("x", "y"):
            members = [a for a in game.actions if equivalence[a] == name]
            shares = [counts[a] / class_counts[name] for a in members]
            assert shares == pytest.approx([1 / len(members)] * len(members), abs=0.05)


def test_pouvoir_performatif_distingue_copies_remplacement_et_extension():
    base, eq_base = _jeu(1, 1)
    copy, eq_copy = _jeu(3, 1)
    # Une classe conserve sa masse quand deux représentants la rejoignent.
    p_copy_raw = _power(copy, base)
    p_copy_quotient = _power(copy, base, eq_copy)
    assert p_copy_raw > 0.01
    assert p_copy_quotient < 0.01

    # Le même quotient doit identifier les noms des deux bras.
    replacement = fc.EvolutiveGame(
        agents=base.agents, lexicon=base.lexicon,
        actions=frozenset({"x2", "y1"}),
        payoffs={("agent", "x2"): 1.0, ("agent", "y1"): 0.5},
    )
    replacement_equivalence = {**eq_base, "x2": "x"}
    assert _power(replacement, base) > 0.01
    assert _power(replacement, base, replacement_equivalence) < 0.01

    # Une option nouvelle sans équivalent reste visible après le quotient.
    extension = fc.EvolutiveGame(
        agents=base.agents, lexicon=base.lexicon,
        actions=frozenset({"x1", "y1", "z1"}),
        payoffs={("agent", "x1"): 1.0, ("agent", "y1"): 0.5,
                 ("agent", "z1"): 0.2},
    )
    assert _power(extension, base) > 0.01
    assert _power(extension, base, eq_base) > 0.01
