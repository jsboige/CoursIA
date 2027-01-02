# -*- coding: utf-8 -*-
"""Tests du chantier 5 (#26242) : sante des regles sous multiplicite."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from multi_solutions import (  # noqa: E402
    UNIQUE_RULES,
    deadly_rectangle_grids,
    enumerate_solutions,
    single_rule_faults,
    propagation_gap,
)


def test_hidden_rectangle_fautive_sur_rectangle_mortel():
    puzzle, _rect = deadly_rectangle_grids()[0]
    solutions = enumerate_solutions(puzzle, cap=64)
    assert len(solutions) == 2
    assert "hidden_rectangle" in single_rule_faults(puzzle, solutions)


def test_regles_sans_unicite_saines_sur_rectangle_mortel():
    puzzle, _rect = deadly_rectangle_grids()[0]
    solutions = enumerate_solutions(puzzle, cap=64)
    faults = single_rule_faults(puzzle, solutions)
    assert not (set(faults) - set(UNIQUE_RULES))


def test_propagation_sans_unicite_saine_mais_incomplete():
    puzzle, _rect = deadly_rectangle_grids()[0]
    solutions = enumerate_solutions(puzzle, cap=64)
    safe_rules = tuple(
        r for r in __import__("inference_trace").InferenceSolver.RULE_ORDER
        if r not in UNIQUE_RULES)
    gap = propagation_gap(puzzle, solutions, rules=safe_rules)
    assert gap["faults"] == 0
    assert gap["residual_cells"] > 0
