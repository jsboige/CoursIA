"""Popper ILP adapter for the Sudoku recipe DSL (#30417, tranche 4 residue).

This is a bounded interoperability experiment, not a second recipe evaluator.
Popper learns one declared hidden-single grammar:

    PLACE(spot, U, V) <- SPOTS[1, 1](U, V)

Its Prolog background facts expose three candidate-count classes (zero, one,
or multiple spots) generated from the same ``State`` candidates as
``recipe_kernel``. Popper must select the class that predicts a legal hidden
single; positive labels are checked against exact Sudoku solutions from
``dlx_certificates``. The learned clause is translated back to a ``Recipe``
and passed to ``recipe_search.screen`` unchanged. The screen remains
the sole soundness oracle for the recipe.

The adapter intentionally rejects any Popper program outside this mapping. It
does not claim that Popper searches the full recipe grammar or that its search
budget equals one screen per distinct recipe.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Mapping, Sequence

import recipe_kernel as rk
import recipe_search as rs

__all__ = [
    "ILPResult",
    "build_task",
    "compare_recipe",
    "hidden_single_examples",
    "learn_hidden_single",
    "parse_hidden_single",
]

_POPPER_RUNNER = r"""
import json, sys, warnings
warnings.filterwarnings("ignore")
from popper.util import Settings, format_prog
from popper.loop import learn_solution
settings = Settings(kbpath=sys.argv[1], quiet=True)
program, score, stats = learn_solution(settings)
print(json.dumps({
    "program": format_prog(program) if program else None,
    "score": score,
    "stats": {
        "total_programs": stats.total_programs,
        "durations": stats.durations,
    },
}))
"""


@dataclass(frozen=True)
class ILPResult:
    """Learned DSL rule and Popper's raw search evidence.

    Popper v4.4.0 orders its score as true positives, false negatives,
    true negatives, false positives, and program size.
    """

    recipe: rk.Recipe
    program: str
    score: tuple[int, ...] | None
    stats: Mapping[str, object]
    training_examples: int


def _atom(value: str) -> str:
    """Validate an identifier used in generated Prolog facts."""
    if not re.fullmatch(r"[a-z][a-z0-9_]*", value):
        raise ValueError(f"identifiant Prolog invalide : {value!r}")
    return value


def _validate_solution(state: rk.State, solution: Sequence[int], grid: str) -> None:
    """Reject an oracle result that is malformed, inconsistent, or incomplete."""
    if (len(solution) != 81
            or any(type(value) is not int or value not in rk.ALL_DIGITS
                   for value in solution)):
        raise ValueError(f"solution invalide pour la grille {grid}")
    if any(clue and solution[cell] != clue
           for cell, clue in enumerate(state.values)):
        raise ValueError(f"solution incompatible avec les indices de {grid}")
    expected = frozenset(rk.ALL_DIGITS)
    if any(frozenset(solution[cell] for cell in unit) != expected
           for unit in rk.UNITS):
        raise ValueError(f"solution invalide pour la grille {grid}")


def _spot_counts(state: rk.State) -> tuple[tuple[int, ...], ...]:
    return tuple(
        tuple(len(rk._spots(state, unit, value)) for value in rk.ALL_DIGITS)
        for unit in range(27)
    )


def hidden_single_examples(
    puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
) -> tuple[list[str], list[str], list[str]]:
    """Return categorical spot-count BK and oracle-checked target examples.

    Each (grid, unit, value) gets exactly one of three background predicates:
    zero, one, or multiple candidate positions. A positive target is a unique
    candidate checked against the exact solution; every other pair is negative.
    The learner chooses among the three predicates. A contradictory oracle or
    malformed solution fails closed.
    """
    if not puzzles:
        raise ValueError("au moins une grille d'entrainement est requise")
    missing = [puzzle for puzzle in puzzles if puzzle not in solutions]
    if missing:
        raise ValueError(f"solution exacte absente pour {len(missing)} grille(s)")

    background: list[str] = []
    positives: list[str] = []
    negatives: list[str] = []
    for grid_index, puzzle in enumerate(puzzles):
        grid = _atom(f"g{grid_index}")
        solution = solutions[puzzle]
        state = rk.State.from_puzzle(puzzle)
        _validate_solution(state, solution, grid)
        counts = _spot_counts(state)
        for unit in range(27):
            for value in rk.ALL_DIGITS:
                value_atom = f"v{value}"
                unit_atom = f"u{unit}"
                count = counts[unit][value - 1]
                predicate = (
                    "spots_zero" if count == 0
                    else "spots_one" if count == 1
                    else "spots_many"
                )
                background.append(
                    f"{predicate}({grid},{unit_atom},{value_atom}).")
                if count == 1:
                    cell = next(cell for cell in rk.UNITS[unit]
                                if state.cands[cell] & (1 << (value - 1)))
                    if solution[cell] != value:
                        raise ValueError(
                            f"l'oracle contredit le candidat unique {grid}/{unit_atom}/{value_atom}")
                    positives.append(f"pos(place({grid},{unit_atom},{value_atom})).")
                else:
                    negatives.append(f"neg(place({grid},{unit_atom},{value_atom})).")
    if not positives or not negatives:
        raise ValueError("exemples Popper positifs et negatifs tous deux requis")
    return background, positives, negatives


def build_task(
    puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]], directory: Path,
) -> int:
    """Write a self-contained Popper task; return its total example count."""
    background, positives, negatives = hidden_single_examples(puzzles, solutions)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "bk.pl").write_text("\n".join(background) + "\n", encoding="utf-8")
    (directory / "exs.pl").write_text(
        "\n".join(positives + negatives) + "\n", encoding="utf-8")
    (directory / "bias.pl").write_text(
        "max_vars(3).\nmax_body(1).\nmax_clauses(1).\n"
        "head_pred(place,3).\n"
        "body_pred(spots_zero,3).\n"
        "body_pred(spots_one,3).\n"
        "body_pred(spots_many,3).\n",
        encoding="utf-8",
    )
    return len(positives) + len(negatives)


def parse_hidden_single(program: str) -> rk.Recipe:
    """Translate only Popper's exact learned ``spots_one`` rule to the DSL."""
    clause = re.sub(r"\s+", "", program).rstrip(".")
    match = re.fullmatch(
        r"place\(([A-Z][A-Za-z0-9_]*),([A-Z][A-Za-z0-9_]*),"
        r"([A-Z][A-Za-z0-9_]*)\):-spots_one\(\1,\2,\3\)",
        clause,
    )
    if not match or len(set(match.groups())) != 3:
        raise ValueError(f"programme Popper hors du sous-langage hidden-single : {program!r}")
    unit, value = "u", "v"
    recipe = rk.Recipe(
        "popper_hidden_single",
        (rk.Binder("U", (unit,)), rk.Binder("V", (value,)),
         rk.Atom("SPOTS", (unit, value), 1, 1)),
        rk.Conclusion("PLACE", ("spot", unit, value)),
        source="Popper ILP, clause spots_one/3 traduite vers SPOTS[1,1]",
    )
    recipe.validate()
    return recipe


def compare_recipe(
    recipe: rk.Recipe, puzzles: Sequence[str],
    solutions: Mapping[str, Sequence[int]],
    reference_recipes: Sequence[rk.Recipe] = (), *, max_steps: int = 200,
) -> dict[str, object]:
    """Measure one learned recipe against a reference set on the same corpus.

    ``recipe_search.screen`` checks soundness against exact solutions, while
    ``recipe_search.coverage`` measures solved grids with the same recipe solver
    used by the enumeration and evolutionary tracks. ``reference_recipes`` may
    be either track's learned/useful recipe set; the returned pair uses the same
    corpus and step bound.
    """
    entries = rs.screen([recipe], puzzles, solutions, max_steps=max_steps)
    entry = entries[0]
    reference = list(reference_recipes)
    learned_coverage, reference_coverage = rs.coverage(
        [[recipe], reference], puzzles, max_steps=max_steps)
    return {
        "program": recipe.describe(),
        "screen_status": entry.status,
        "screen_grids": entry.grids,
        "placements": entry.placements,
        "eliminations": entry.eliminations,
        "coverage": learned_coverage,
        "reference_coverage": reference_coverage,
        "corpus_size": len(puzzles),
        "max_steps": max_steps,
    }


def learn_hidden_single(
    puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]], *,
    python_executable: str = sys.executable, timeout: int = 300,
) -> ILPResult:
    """Run native Popper and translate its learned clause into one DSL recipe.

    ``popper_ilp``, ``clingo`` and SWI-Prolog must already be installed in the
    selected Python environment, matching the native SL-06 execution path.
    """
    with tempfile.TemporaryDirectory(prefix="sudoku_recipe_popper_") as temp:
        task = Path(temp)
        example_count = build_task(puzzles, solutions, task)
        process = subprocess.run(
            [python_executable, "-c", _POPPER_RUNNER, str(task)],
            check=False, capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=timeout,
        )
        if process.returncode:
            detail = process.stderr[-2000:] or process.stdout[-2000:]
            raise RuntimeError(
                f"Popper a echoue (code {process.returncode}) : {detail}"
            )
        try:
            payload = process.stdout.strip().splitlines()[-1]
            result = json.loads(payload)
        except (IndexError, ValueError) as error:
            raise RuntimeError("Popper n'a pas rendu son resultat JSON") from error
        learned = result.get("program")
        if not learned:
            raise RuntimeError("Popper n'a appris aucune clause")
        recipe = parse_hidden_single(learned)
        score = result.get("score")
        return ILPResult(
            recipe=recipe,
            program=learned,
            score=tuple(score) if score is not None else None,
            stats=result.get("stats") or {},
            training_examples=example_count,
        )
