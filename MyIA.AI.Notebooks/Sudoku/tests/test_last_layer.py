"""Tests de Sudoku/scripts/last_layer.py (chantier 2 de #26242).

Invariants de definition, jamais de valeurs attendues du balayage :

  1. A 9 liens, ``AicBoundedSolver`` reproduit ``InferenceSolver`` a la
     trace pres (controle negatif : la borne de reference est celle du
     programme).
  2. La borne mord : a 15 liens, des chaines plus longues qu'a 9 liens
     apparaissent sur les grilles residuelles.
  3. Les maillons groupes debloquent : a 9 liens, ``GroupedAicSolver``
     resout une grille residuelle que la borne seule laisse bloquee.
  4. L'emboitement ajoute des grilles : a 9 liens, profondeur 2,
     ``measure_nested`` resout une grille que le groupement seul
     laisse bloquee (grille finale validee par l'organe).
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from inference_trace import InferenceSolver  # noqa: E402
from frontier_report import residual  # noqa: E402
from last_layer import AicBoundedSolver, GroupedAicSolver, measure_nested  # noqa: E402


def _chain_lengths(solver) -> list:
    trace = solver.solve()
    lengths = []
    for step in trace.steps:
        if step.rule == "aic":
            lengths.append(len(ast.literal_eval(step.premises.split("chaine ", 1)[1])))
    return lengths


def test_bound_nine_reproduces_origin():
    left, _total = residual()
    _corpus, puzzle = left[0]
    origin = InferenceSolver(puzzle)
    bounded = AicBoundedSolver(puzzle, aic_max_links=9)
    origin_trace = origin.solve()
    bounded_trace = bounded.solve()
    assert [s.to_dict() for s in origin_trace.steps] == [
        s.to_dict() for s in bounded_trace.steps]
    assert not bounded.is_solved()


def test_bound_fifteen_reaches_longer_chains():
    left, _total = residual()
    at_nine = max((_chain_lengths(AicBoundedSolver(puzzle, aic_max_links=9))
                   for _corpus, puzzle in left[:5]), default=[])
    at_fifteen = max((_chain_lengths(AicBoundedSolver(puzzle, aic_max_links=15))
                      for _corpus, puzzle in left[:5]), default=[])
    assert max(at_fifteen) > max(at_nine)


def test_grouped_nodes_unlock_a_residual_grid_at_nine_links():
    left, _total = residual()
    _corpus, puzzle = left[7]
    bounded = AicBoundedSolver(puzzle, aic_max_links=9)
    bounded.solve()
    assert not bounded.is_solved()
    grouped = GroupedAicSolver(puzzle, aic_max_links=9)
    grouped.solve()
    assert grouped.is_solved()


def test_nested_depth_two_unlocks_a_grouped_stalled_grid():
    left, _total = residual()
    _corpus, puzzle = left[16]
    grouped = GroupedAicSolver(puzzle, aic_max_links=9)
    grouped.solve()
    assert not grouped.is_solved()
    solved, _steps, _aic_steps, _seconds = measure_nested(puzzle, 9, depth=2)
    assert solved
