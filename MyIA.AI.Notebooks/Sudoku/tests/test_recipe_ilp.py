"""Tests for the bounded native Popper adapter (#30417, tranche 4 residue)."""
from __future__ import annotations

import json
import sys
import types
from pathlib import Path

import pytest

SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_ilp as ilp                                      # noqa: E402
import recipe_kernel as rk                                    # noqa: E402
import recipe_search as rs                                    # noqa: E402
from dlx_certificates import solve_certificate                # noqa: E402


def _solution_grid() -> list[int]:
    """A valid completed Sudoku using the standard shifted-band pattern."""
    return [((row * 3 + row // 3 + col) % 9) + 1
            for row in range(9) for col in range(9)]


def _one_blank_puzzle() -> tuple[str, list[int]]:
    solution = _solution_grid()
    puzzle = solution.copy()
    puzzle[0] = 0
    return "".join(str(value) for value in puzzle), solution


def _blanked_puzzle(cells: tuple[int, ...]) -> tuple[str, list[int]]:
    solution = _solution_grid()
    puzzle = solution.copy()
    for cell in cells:
        puzzle[cell] = 0
    return "".join(str(value) for value in puzzle), solution


def _multi_blank_puzzle() -> tuple[str, list[int]]:
    """A uniquely solvable grid with varied candidate counts for Popper."""
    return _blanked_puzzle((0, 1, 3, 4, 9, 10, 12, 13))


def _second_multi_blank_puzzle() -> tuple[str, list[int]]:
    return _blanked_puzzle((2, 3, 5, 6, 11, 12, 14, 15))


def _held_out_puzzle() -> tuple[str, list[int]]:
    return _blanked_puzzle((36, 37, 39, 40, 45, 46, 48, 49))


def test_training_examples_encode_dsl_spots_and_oracle_labels() -> None:
    """A sole blank yields exactly the three corresponding hidden-single labels."""
    puzzle, solution = _one_blank_puzzle()
    background, positives, negatives = ilp.hidden_single_examples(
        [puzzle], {puzzle: solution})

    assert set(positives) == {
        "pos(place(g0,u0,v1)).",
        "pos(place(g0,u9,v1)).",
        "pos(place(g0,u18,v1)).",
    }
    assert len(negatives) == 27 * 9 - len(positives)
    assert "spots_one(g0,u0,v1)." in background
    assert "spots_one(g0,u1,v1)." not in background


def test_training_examples_require_exact_solutions() -> None:
    """Missing and contradictory oracle information must not become labels."""
    puzzle, solution = _one_blank_puzzle()
    with pytest.raises(ValueError, match="solution exacte absente"):
        ilp.hidden_single_examples([puzzle], {})

    wrong = solution.copy()
    wrong[0] = 2
    with pytest.raises(ValueError, match="solution invalide"):
        ilp.hidden_single_examples([puzzle], {puzzle: wrong})


def test_training_examples_require_solution_to_match_clues() -> None:
    """A valid completed Sudoku still must solve the supplied puzzle."""
    puzzle, solution = _one_blank_puzzle()
    alternate = [value % 9 + 1 for value in solution]

    with pytest.raises(ValueError, match="solution incompatible avec les indices"):
        ilp.hidden_single_examples([puzzle], {puzzle: alternate})


def test_task_files_declare_a_bounded_popper_problem(tmp_path: Path) -> None:
    """The task exposes only the intended target and primitive DSL fact."""
    puzzle, solution = _one_blank_puzzle()
    count = ilp.build_task([puzzle], {puzzle: solution}, tmp_path)

    assert count == 27 * 9
    assert (tmp_path / "bk.pl").read_text(encoding="utf-8").startswith(
        "spots_one(g0,u0,v1).")
    assert "pos(place(g0,u0,v1))." in (tmp_path / "exs.pl").read_text(encoding="utf-8")
    assert "neg(place(g0,u0,v2))." in (tmp_path / "exs.pl").read_text(encoding="utf-8")
    assert "spots_zero(g0,u0,v2)." in (tmp_path / "bk.pl").read_text(encoding="utf-8")
    assert (tmp_path / "bias.pl").read_text(encoding="utf-8") == (
        "max_vars(3).\nmax_body(1).\nmax_clauses(1).\n"
        "head_pred(place,3).\n"
        "body_pred(spots_zero,3).\n"
        "body_pred(spots_one,3).\n"
        "body_pred(spots_many,3).\n")


def test_popper_clause_translates_to_the_existing_recipe_semantics() -> None:
    """The strict translation is exactly the DSL hidden-single rule."""
    recipe = ilp.parse_hidden_single(
        "place(V0,V1,V2):-spots_one(V0,V1,V2).")

    assert recipe.describe() == "U(u) V(v) SPOTS[1,1](u,v) PLACE"
    recipe.validate()
    with pytest.raises(ValueError, match="hors du sous-langage"):
        ilp.parse_hidden_single("place(A,B,C):-spots_many(A,B,C).")
    with pytest.raises(ValueError, match="hors du sous-langage"):
        ilp.parse_hidden_single("place(g0,u0,v1):-spots_one(g0,u0,v1).")
    with pytest.raises(ValueError, match="hors du sous-langage"):
        ilp.parse_hidden_single("place(A,B,C):-spots_one(a,b,c).")
    with pytest.raises(ValueError, match="hors du sous-langage"):
        ilp.parse_hidden_single("place(A,A,C):-spots_one(A,A,C).")


def test_popper_runner_serializes_only_primitive_stats(
        monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
        tmp_path: Path) -> None:
    """The native runner extracts JSON-safe fields, not Popper's Stats object."""
    class FakeStats:
        total_programs = 23
        durations = {"learn": 1.25}
        logger = object()

    package = types.ModuleType("popper")
    package.__path__ = []
    util = types.ModuleType("popper.util")
    util.Settings = lambda **kwargs: kwargs
    util.format_prog = lambda program: program
    loop = types.ModuleType("popper.loop")
    loop.learn_solution = lambda settings: (
        "place(V0,V1,V2):-spots_one(V0,V1,V2).",
        (1, 2, 3, 4, 5),
        FakeStats(),
    )
    monkeypatch.setitem(sys.modules, "popper", package)
    monkeypatch.setitem(sys.modules, "popper.util", util)
    monkeypatch.setitem(sys.modules, "popper.loop", loop)
    monkeypatch.setattr(sys, "argv", ["runner", str(tmp_path)])

    exec(ilp._POPPER_RUNNER, {"__name__": "__main__"})

    payload = json.loads(capsys.readouterr().out)
    assert payload["score"] == [1, 2, 3, 4, 5]
    assert payload["stats"] == {"total_programs": 23, "durations": {"learn": 1.25}}


def test_comparison_reports_shared_oracle_and_coverage() -> None:
    """The learned recipe and reference set use one corpus and solver bound."""
    puzzle, solution = _one_blank_puzzle()
    recipe = ilp.parse_hidden_single(
        "place(V0,V1,V2):-spots_one(V0,V1,V2).")

    report = ilp.compare_recipe(recipe, [puzzle], {puzzle: solution}, max_steps=10)

    assert report["screen_status"] == "sound_useful"
    assert report["corpus_size"] == 1
    assert report["max_steps"] == 10
    assert report["coverage"] == 1
    assert report["reference_coverage"] == 0


@pytest.mark.skipif(sys.platform == "win32",
                    reason="Popper SL-06 requires Linux (see #30417)")
def test_native_popper_learns_a_recipe_checked_by_the_exact_screen() -> None:
    """Native Popper output must pass the shared Sudoku oracle and coverage."""

    training = [_multi_blank_puzzle(), _second_multi_blank_puzzle()]
    held_out, expected_held_out_solution = _held_out_puzzle()

    def exact_solution(puzzle: str, expected: list[int]) -> list[int]:
        certificate = solve_certificate(puzzle, find_all=True, limit=2)
        assert certificate is not None and certificate.solutions_found == 1
        oracle = [0] * 81
        for cell, value in certificate.placements:
            oracle[cell] = value + 1
        assert oracle == expected
        return oracle

    training_solutions = {
        puzzle: exact_solution(puzzle, expected)
        for puzzle, expected in training
    }
    held_out_solution = exact_solution(held_out, expected_held_out_solution)
    learned = ilp.learn_hidden_single(
        [puzzle for puzzle, _expected in training], training_solutions, timeout=120)

    report = ilp.compare_recipe(
        learned.recipe, [held_out], {held_out: held_out_solution},
        reference_recipes=rs.enumerate_recipes(max_length=3), max_steps=10)
    assert learned.training_examples == 2 * 27 * 9
    assert learned.score is not None
    assert learned.score[1] == learned.score[3] == 0
    assert learned.recipe.describe() == "U(u) V(v) SPOTS[1,1](u,v) PLACE"
    assert report["screen_status"] == "sound_useful"
    assert report["placements"] == 8
    assert report["coverage"] == report["reference_coverage"] == 1
