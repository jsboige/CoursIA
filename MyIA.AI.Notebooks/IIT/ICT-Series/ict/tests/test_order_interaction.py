"""Tests de ``ict.order_interaction`` : les deux énoncés de la loi V, séparés."""

from __future__ import annotations

from itertools import combinations, product

import numpy as np
import pytest

from ict.order_interaction import (
    CoalitionGame,
    game_from_values,
    is_in_core,
    marginal_vectors,
    mobius_coefficients,
    order_verdict,
    pair_interaction,
    pair_interactions,
    sequential_allocation,
)


def two_players(a: float, b: float, ab: float) -> CoalitionGame:
    return game_from_values(2, {(0,): a, (1,): b, (0, 1): ab})


def by_size(n: int, values: dict[int, float]) -> CoalitionGame:
    """Jeu symétrique : la valeur ne dépend que de la taille de la coalition."""
    return CoalitionGame(n, lambda s: values[len(s)] if s else 0.0)


def random_game(n: int, rng: np.random.Generator) -> CoalitionGame:
    keys = [c for size in range(1, n + 1) for c in combinations(range(n), size)]
    return game_from_values(n, {c: float(rng.integers(0, 8)) for c in keys})


def from_mobius(n: int, m: dict[tuple[int, ...], float]) -> CoalitionGame:
    return CoalitionGame(n, lambda s: float(sum(x for t, x in m.items() if set(t) <= set(s))))


TREASURE = game_from_values(
    3, {(0,): 0, (1,): 0, (2,): 0, (0, 1): 4, (1, 2): 4, (0, 2): 0, (0, 1, 2): 12}
)


# --- les trois signes, à deux joueurs -------------------------------------


def test_m_nul_les_gains_commutent():
    game = two_players(1, 1, 2)
    verdict = order_verdict(game)
    assert verdict.regime == "additif" and verdict.gains_commute
    assert set(marginal_vectors(game).values()) == {(1.0, 1.0)}
    assert verdict.core_nonempty


def test_m_negatif_le_second_est_retrograde():
    game = two_players(1, 1, 1.5)
    verdict = order_verdict(game)
    assert pair_interaction(game, 0, 1) == -0.5
    assert marginal_vectors(game) == {(0, 1): (1.0, 0.5), (1, 0): (0.5, 1.0)}
    assert verdict.regime == "second perdant" and not verdict.core_nonempty


def test_m_positif_les_gains_ne_commutent_pas_sans_retrogradation():
    """Le cas demandé par A18 : ordre sensible, cœur non vide, personne de réduit."""
    game = two_players(1, 1, 3)
    verdict = order_verdict(game)
    assert marginal_vectors(game) == {(0, 1): (1.0, 2.0), (1, 0): (2.0, 1.0)}
    assert not verdict.gains_commute
    assert verdict.second_loses == () and verdict.regime == "second gagnant"
    assert verdict.core_nonempty
    assert all(is_in_core(game, np.array(v))[0] for v in marginal_vectors(game).values())


def test_deux_joueurs_retrogradation_equivaut_a_coeur_vide():
    """Exhaustif sur toutes les valeurs de 0 à 5."""
    regimes = set()
    for a, b, ab in product(range(6), repeat=3):
        verdict = order_verdict(two_players(a, b, ab))
        regimes.add(verdict.regime)
        assert bool(verdict.second_loses) == (not verdict.core_nonempty)
    assert regimes == {"additif", "second gagnant", "second perdant"}


# --- le lemme d'échange et les équivalences, à n joueurs ------------------


@pytest.mark.parametrize("n", [2, 3, 4, 5])
def test_lemme_d_echange(n):
    """Entrer second plutôt que premier change les DEUX gains de Delta_ij v(S)."""
    rng = np.random.default_rng(n)
    for _ in range(10):
        game = random_game(n, rng)
        for (i, j, base), delta in pair_interactions(game).items():
            rest = [k for k in range(n) if k not in base and k not in (i, j)]
            first_i = sequential_allocation(game, [*base, i, j, *rest])
            first_j = sequential_allocation(game, [*base, j, i, *rest])
            assert first_j[i] - first_i[i] == pytest.approx(delta)
            assert first_i[j] - first_j[j] == pytest.approx(delta)
            assert first_i[i] + first_i[j] == pytest.approx(first_j[i] + first_j[j])


@pytest.mark.parametrize("n", [2, 3, 4])
def test_delta_est_une_somme_de_coefficients_de_mobius(n):
    rng = np.random.default_rng(100 + n)
    for _ in range(10):
        game = random_game(n, rng)
        m = mobius_coefficients(game)
        for (i, j, base), delta in pair_interactions(game).items():
            total = sum(x for t, x in m.items() if {i, j} <= t and t - {i, j} <= base)
            assert total == pytest.approx(delta)


@pytest.mark.parametrize("n", [2, 3, 4])
def test_quatre_formes_du_jeu_additif(n):
    """Deltas nuls, vecteurs marginaux égaux, Möbius nul dès l'ordre 2, v additive."""
    rng = np.random.default_rng(200 + n)
    base = [float(x) for x in rng.integers(0, 9, size=n)]
    additive = CoalitionGame(n, lambda s: float(sum(base[k] for k in s)))
    seen = set()
    for game in [additive, *(random_game(n, rng) for _ in range(15))]:
        commute = order_verdict(game).gains_commute
        singles = [game.value({k}) for k in range(n)]
        seen.add(commute)
        assert commute == (len(set(marginal_vectors(game).values())) == 1)
        assert commute == all(
            abs(x) < 1e-9 for t, x in mobius_coefficients(game).items() if len(t) >= 2
        )
        assert commute == all(
            game.value(c) == sum(singles[k] for k in c) for c in game.all_coalitions()
        )
    assert seen == {True, False}


@pytest.mark.parametrize("n", [3, 4])
def test_aucune_retrogradation_equivaut_a_convexe(n):
    """Même verdict que ``is_convex`` de l'organe natif, dans les deux sens."""
    rng = np.random.default_rng(300 + n)
    pairs_up = [c for size in range(1, n + 1) for c in combinations(range(n), size)]
    seen = set()
    for _ in range(20):
        convex = from_mobius(n, {c: float(rng.integers(0, 5)) for c in pairs_up})
        for game in (convex, random_game(n, rng)):
            never_loses = not order_verdict(game).second_loses
            seen.add(never_loses)
            assert never_loses == game.is_convex()
    assert seen == {True, False}


# --- ce que deux joueurs cachaient ----------------------------------------


@pytest.mark.parametrize("n", [3, 4])
def test_retrogradation_seule_vide_le_coeur(n):
    """Le second ne gagne jamais et le jeu n'est pas additif : la somme des v(i) dépasse v(N)."""
    game = by_size(n, {k: 1.0 + 0.5 * (k - 1) for k in range(1, n + 1)})
    verdict = order_verdict(game)
    assert verdict.regime == "second perdant" and not verdict.core_nonempty


def test_retrogradation_avec_coeur_non_vide_a_trois_joueurs():
    """Le troisième entrant est réduit, et le partage égal reste stable."""
    game = by_size(3, {1: 0.0, 2: 1.0, 3: 1.5})
    verdict = order_verdict(game)
    assert pair_interaction(game, 0, 1, {2}) == -0.5
    assert verdict.second_loses and verdict.core_nonempty
    assert is_in_core(game, np.array([0.5, 0.5, 0.5]))[0]


def test_coeur_vide_ou_le_second_gagne_a_trois_joueurs():
    """Majorité à trois : le cœur est vide alors que le second entrant y gagne parfois."""
    verdict = order_verdict(by_size(3, {1: 0.0, 2: 1.0, 3: 1.0}))
    assert verdict.regime == "mixte" and not verdict.core_nonempty


def test_jeu_du_tresor_non_commutatif_sans_reduction():
    """Le témoin « non construit » d'A17 atteste l'ordre, pas la réduction."""
    verdict = order_verdict(TREASURE)
    assert not verdict.gains_commute
    assert verdict.second_loses == () and verdict.core_nonempty
    assert min(pair_interactions(TREASURE).values()) == 0.0
    assert TREASURE.is_convex()


def test_assemblee_2024_le_bloc_superflu_ne_touche_rien():
    """Témoin aux poids non choisis : dès qu'un bloc suffit, le suivant touche 0."""
    from cooperative_games.french_politics import create_voting_game_assembly

    game, _ = create_voting_game_assembly()
    verdict = order_verdict(game)
    assert game.n_players == 5 and verdict.regime == "mixte"
    assert not verdict.core_nonempty
    for (i, j, base), delta in verdict.second_loses:
        assert delta == -1.0
        assert game.marginal_contribution(i, set(base)) == 1.0
        assert game.marginal_contribution(i, set(base) | {j}) == 0.0


# --- garde-fous -----------------------------------------------------------


def test_nombre_de_contextes():
    for n in (1, 2, 3, 4):
        game = by_size(n, {k: float(k) for k in range(1, n + 1)})
        expected = n * (n - 1) // 2 * 2 ** (n - 2) if n >= 2 else 0
        assert order_verdict(game).contexts == expected


def test_valeur_manquante_refusee():
    with pytest.raises(ValueError, match="manquantes"):
        game_from_values(2, {(0,): 1, (0, 1): 2})
    with pytest.raises(ValueError, match="inconnues"):
        game_from_values(1, {(0,): 1, (3,): 2})


def test_arguments_invalides_refuses():
    game = two_players(1, 1, 3)
    with pytest.raises(ValueError):
        pair_interaction(game, 0, 0)
    with pytest.raises(ValueError):
        pair_interaction(TREASURE, 0, 1, {1})
    with pytest.raises(ValueError):
        sequential_allocation(game, [0, 0])


def test_meme_classe_que_le_package_natif():
    """Un jeu natif passe dans l'organe sans conversion."""
    import cooperative_games

    assert cooperative_games.CoalitionGame is CoalitionGame
    native = cooperative_games.random_tu_game(4, seed=1)
    assert len(marginal_vectors(native)) == 24
    assert order_verdict(native).contexts == 24
