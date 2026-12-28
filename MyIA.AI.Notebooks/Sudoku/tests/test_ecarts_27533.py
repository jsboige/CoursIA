"""Regles ecartees de la fermeture #27533, et grilles que les regles ne resolvent pas.

Chaque test porte une ligne de ``FRONTIERE-INFERENCE.md`` : le sashimi est joue,
la paire et le triple verrouilles aussi, le turbot est subsume, les poissons
simples d'ordre 5 et plus sont redondants, ceux a ailerons ne le sont pas en
general, et le bloc des grilles restantes est la mesure courante.
"""
from __future__ import annotations

import itertools
import random
import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(_SUDOKU))
sys.path.insert(0, str(_SUDOKU / "scripts"))

from frontier_report import PAGE, forced_solve, render, residual, splice  # noqa: E402
from inference_trace import _peers, InferenceSolver  # noqa: E402

# Regles a un seul chiffre de RULE_ORDER, poissons a ailerons d'ordre 4 en moins.
_SINGLE_DIGIT = ("_hidden_single", "_pointing_pair", "_locked_claiming", "_x_wing",
                 "_swordfish", "_jellyfish", "_finned_x_wing", "_finned_swordfish",
                 "_skyscraper", "_two_string_kite", "_empty_rectangle", "_x_chain",
                 "_simple_coloring")


def _blank() -> InferenceSolver:
    """Solveur sans valeur placee ni candidat, pour poser un motif a la main."""
    solver = InferenceSolver("." * 81)
    solver.cands = [[set() for _ in range(9)] for _ in range(9)]
    return solver


def _pattern(cells, value: int = 7) -> InferenceSolver:
    solver = _blank()
    for r, c in cells:
        solver.cands[r][c].add(value)
    return solver


def _random_pattern(seed: int) -> InferenceSolver:
    """Une solution d'un chiffre (un par ligne, colonne et bloc) plus du bruit."""
    rng = random.Random(seed)
    while True:
        cols = rng.sample(range(9), 9)
        if len({(r // 3, c // 3) for r, c in enumerate(cols)}) == 9:
            break
    cells = set(enumerate(cols))
    density = rng.choice((0.08, 0.12, 0.18, 0.25, 0.3, 0.4))
    cells |= {(r, c) for r in range(9) for c in range(9) if rng.random() < density}
    return _pattern(sorted(cells))


def _fixed_point(solver: InferenceSolver, names) -> InferenceSolver:
    while any(getattr(solver, name)() is not None for name in names):
        pass
    return solver


# -- sashimi --------------------------------------------------------------


def test_sashimi_x_wing_is_played_by_finned_x_wing():
    # Lignes 1 et 5 sur les colonnes 2 et 5 : la ligne 5 n'a qu'une position dans
    # les couvertures (colonne 2), l'autre est un aileron (colonne 4).
    solver = _pattern([(0, 1), (0, 4), (4, 1), (4, 3), (3, 4), (5, 4), (8, 4)])
    step = solver._finned_x_wing()
    assert step is not None
    assert sorted(step.eliminations) == [(3, 4, 7), (5, 4, 7)]
    assert 7 in solver.cands[8][4]  # hors du bloc de l'aileron : intact


def test_sashimi_swordfish_is_played_by_finned_swordfish():
    # Lignes 1, 5 et 9 sur les colonnes 2, 5 et 8 : la ligne 9 n'a qu'une position
    # dans les couvertures (colonne 2), l'autre est un aileron (colonne 7).
    solver = _pattern([(0, 1), (0, 4), (4, 4), (4, 7), (8, 1), (8, 6),
                       (6, 7), (7, 7), (2, 1), (2, 4)])
    step = solver._finned_swordfish()
    assert step is not None
    assert sorted(step.eliminations) == [(6, 7, 7), (7, 7, 7)]


# -- paire et triple verrouilles -------------------------------------------


def test_locked_pair_is_naked_pair_in_line_then_box():
    solver = _blank()
    solver.cands[0][0] = {1, 2}
    solver.cands[0][1] = {1, 2}
    solver.cands[0][5] = {1, 2, 3}  # meme ligne
    solver.cands[1][1] = {1, 2, 4}  # meme bloc
    solver.solve(max_steps=2, rules=("naked_pair",))
    assert solver.cands[0][5] == {3}
    assert solver.cands[1][1] == {4}


def test_locked_triple_is_naked_triple_in_line_then_box():
    solver = _blank()
    solver.cands[0][0] = {1, 2}
    solver.cands[0][1] = {2, 3}
    solver.cands[0][2] = {1, 3}
    solver.cands[0][6] = {1, 9}  # meme ligne
    solver.cands[2][2] = {3, 9}  # meme bloc
    solver.solve(max_steps=2, rules=("naked_triple",))
    assert solver.cands[0][6] == {9}
    assert solver.cands[2][2] == {9}


# -- turbot ----------------------------------------------------------------


def _turbot_targets(solver: InferenceSolver, v: int = 7):
    """Eliminations d'une chaine fort-faible-fort, calculees sans le solveur."""
    holds = {(r, c) for r in range(9) for c in range(9) if v in solver.cands[r][c]}
    links = []
    for _, unit in solver._all_units():
        spots = [cell for cell in unit if cell in holds]
        if len(spots) == 2:
            links.append(tuple(spots))
    targets = set()
    for first, second in itertools.permutations(links, 2):
        for a, b in (first, first[::-1]):
            for c, d in (second, second[::-1]):
                if len({a, b, c, d}) == 4 and c in _peers(*b):
                    seen = set(_peers(*a)) & set(_peers(*d)) & holds
                    targets |= seen - {a, b, c, d}
    return targets


def test_turbot_leaves_nothing_after_the_chain_rules():
    chains = ("_hidden_single", "_pointing_pair", "_locked_claiming", "_skyscraper",
              "_two_string_kite", "_empty_rectangle", "_x_chain")
    raw = 0
    for seed in range(300):
        solver = _random_pattern(seed)
        raw += len(_turbot_targets(solver))
        _fixed_point(solver, chains)
        assert not _turbot_targets(solver), f"turbot manque, graine {seed}"
    assert raw > 0  # temoin : les motifs tires portent bien des turbots


# -- poissons d'ordre eleve -------------------------------------------------


def test_basic_fish_of_order_five_and_more_is_redundant():
    lower = ("_hidden_single", "_x_wing", "_swordfish", "_jellyfish")
    raw = 0
    for seed in range(400):
        raw += _random_pattern(seed)._fish(5, "fish5") is not None
        solver = _fixed_point(_random_pattern(seed), lower)
        for order in (5, 6, 7):
            assert solver._fish(order, f"fish{order}") is None, (seed, order)
    assert raw > 0  # temoin : sans les ordres inferieurs, l'ordre 5 eliminerait


def test_finned_fish_of_order_six_can_exceed_the_lower_orders():
    # Positions du 7 par ligne. La ligne 6 a tous ses candidats dans les couvertures
    # du poisson d'ordre 6 : un aileron est force, et le complement d'ordre 3 a une
    # couverture vide que les ordres inferieurs n'essaient pas.
    rows = ([0, 2, 4, 7, 8], [4, 5, 6, 8], [1, 4, 5], [2, 3, 5], [0, 3, 4, 5, 6, 8],
            [1, 4, 5, 6, 8], [4, 6, 8], [0, 2, 7], [1, 3, 5, 6, 8])
    cells = [(r, c) for r, cols in enumerate(rows) for c in cols]
    for name in _SINGLE_DIGIT:
        assert getattr(_pattern(cells), name)() is None, name
    for order in (4, 5):
        assert _pattern(cells)._finned_fish(order, f"fish{order}") is None, order
    step = _pattern(cells)._finned_fish(6, "fish6")
    assert step is not None
    assert list(step.eliminations) == [(5, 1, 7)]


# -- grilles restantes et forcage --------------------------------------------


@pytest.fixture(scope="module")
def left_grids():
    return residual()


def test_residual_block_of_the_page_is_current(left_grids):
    page = PAGE.read_text(encoding="utf-8")
    assert splice(page, render(*left_grids)) == page, (
        "relancer python scripts/frontier_report.py --write")


def test_forcing_closes_a_remaining_grid_and_not_another(left_grids):
    left, _ = left_grids
    grids = {puzzle for _, puzzle in left}
    closed = ("00050000720006000000090020078000600004000080550942000630000090007004"
              "0050906010704")
    stuck = ("10000709003002000800960050000530090001008000260000400030000001004000"
             "0007007000300")
    assert {closed, stuck} <= grids
    assert forced_solve(closed).solved
    assert not forced_solve(stuck, common=True).solved


def test_splice_refuses_a_page_without_markers():
    with pytest.raises(ValueError):
        splice("# page sans marqueurs\n", "bloc")
