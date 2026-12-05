"""Tests pour Sudoku/scripts/recipe_budget_curve.py (#26242 etape 2).

La courbe est une **mesure** : ses valeurs de pilote ne se fixent pas par un test.
Les tests portent sur ce qui fait qu'une courbe veut dire quelque chose :

  1. Un budget retient exactement les regles dont la recette coute au plus k, et
     les garde dans l'ordre de ``InferenceSolver.RULE_ORDER`` -- le budget
     choisit un sous-ensemble, il ne reordonne pas la politique de balayage.
  2. La mesure est fail-closed : une regle sans recette scoree leve, au lieu de
     disparaitre du sous-ensemble et de deplacer la courbe en silence.
  3. Les budgets sont emboites : k2 > k1 implique un sous-ensemble au moins
     aussi grand, donc une couverture monotone (la courbe ne redescend pas).
  4. Le corpus est celui de l'Epic : 186 grilles distinctes sur 187 lignes, la
     deduplication etant celle de ``rule_class_coverage`` (cle du solveur).
  5. La mesure de bout en bout rend une trace acceptee par l'oracle exact pour
     la grille facile du pilote.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import recipe_budget_curve as rbc  # noqa: E402
import recipe_language  # noqa: E402
from inference_trace import InferenceSolver  # noqa: E402


def test_budget_keeps_solver_order() -> None:
    scores = recipe_language.scores()
    rules = rbc.rules_for_budget(5, scores)
    assert rules == [r for r in InferenceSolver.RULE_ORDER if scores[r] <= 5]
    assert all(scores[r] <= 5 for r in rules)
    assert set(rules) < set(InferenceSolver.RULE_ORDER)


def test_budget_is_fail_closed_on_unscored_rule() -> None:
    scores = recipe_language.scores()
    first = InferenceSolver.RULE_ORDER[0]
    incomplete = {k: v for k, v in scores.items() if k != first}
    with pytest.raises(ValueError):
        rbc.rules_for_budget(17, incomplete)


def test_budgets_are_nested() -> None:
    scores = recipe_language.scores()
    small = set(rbc.rules_for_budget(5, scores))
    large = set(rbc.rules_for_budget(7, scores))
    assert small < large


def test_corpus_is_the_186_distinct_grids() -> None:
    puzzles, origin, n_lines = rbc.distinct_puzzles(_SUDOKU / "Puzzles")
    assert n_lines == 187
    assert len(puzzles) == 186
    assert len(set(puzzles)) == 186
    assert set(origin) == set(puzzles)


def test_curve_is_monotone_and_end_to_end() -> None:
    result = rbc.run(_SUDOKU / "Puzzles", budgets=[3, 4], limit=4)
    solved = [point["resolues"] for point in result["points"]]
    assert solved == sorted(solved)
    assert result["points"][0]["gain"] is None
    assert all(point["traces_refusees"] == 0 for point in result["points"])
    table = rbc.render_markdown(result)
    assert "| Budget k |" in table
