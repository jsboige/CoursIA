#!/usr/bin/env python3
"""Tests pour scripts/sudoku/core/clue_layout.py — l'effet de la disposition
des indices a nombre d'indices constant.

Couvre :
- `unit_counts` : la repartition des indices sur les lignes, les colonnes et
  les cadres (les neuf cadres, pas trois) ;
- `disposition_measures` : entropies, ecarts, unites vides, part des coins —
  et le fait que `corner_share` compte des **cases**, pas la somme des
  valeurs posees ;
- `sample_positions` : les invariants des trois regimes (nombre exact
  d'indices, cases distinctes, dans le tableau), la reproductibilite a graine
  fixee, et la **separabilite** des regimes : le regime disperse occupe toutes
  les lignes, le regime concentre n'en occupe qu'une partie ;
- `place_clues` : les valeurs posees viennent de la solution ;
- `measure_regime` / `measure_effect` : la mesure principale est definie pour
  **chaque** placement (aucune population ecartee), la propagation seule
  implique l'unicite — sur un echantillon qui contient aussi des placements
  que la propagation seule ne resout pas —, l'ecart apparie garde chaque
  grille, et le meme germe redonne le meme resultat ;
- `format_report` / `format_sweep` : chaque colonne dit sa population ;
- `corpus_disposition` : le comptage des grilles a unite vide (saute si les
  corpus de la serie sont absents du checkout).

Import direct par chemin (sys.path.insert sur core/) pour contourner le
core/__init__.py qui force-importe torch : ces tests restent numpy-only et
hermetiques.
"""

import sys
from pathlib import Path

import numpy as np
import pytest

HERE = Path(__file__).resolve().parent
CORE_DIR = HERE.parent / "core"
sys.path.insert(0, str(CORE_DIR))

import clue_layout  # noqa: E402  (numpy-only, __init__.py torch chain bypassed)

np = pytest.importorskip("numpy")

# Grille complete resolue (solution canonique de reference).
SOLVED = np.array(
    [
        5, 3, 4, 6, 7, 8, 9, 1, 2,
        6, 7, 2, 1, 9, 5, 3, 4, 8,
        1, 9, 8, 3, 4, 2, 5, 6, 7,
        8, 5, 9, 7, 6, 1, 4, 2, 3,
        4, 2, 6, 8, 5, 3, 7, 9, 1,
        7, 1, 3, 9, 2, 4, 8, 5, 6,
        9, 6, 1, 5, 3, 7, 2, 8, 4,
        2, 8, 7, 4, 1, 9, 6, 3, 5,
        3, 4, 5, 2, 8, 6, 1, 7, 9,
    ],
    dtype=np.int64,
)


def _puzzle(n_clues: int, regime: str, seed: int = 7) -> np.ndarray:
    """Fabrique une grille a `n_clues` indices dans le regime demande."""
    rng = np.random.RandomState(seed)
    positions = clue_layout.sample_positions(rng, n_clues, regime)
    return clue_layout.place_clues(SOLVED, positions)


# --------------------------------------------------------------------------
# Mesure de la disposition
# --------------------------------------------------------------------------


def test_unit_counts_sums_to_the_number_of_clues():
    puzzle = _puzzle(30, "aleatoire")
    counts = clue_layout.unit_counts(puzzle)
    assert set(counts) == {"rows", "cols", "stacks"}
    for family, values in counts.items():
        assert len(values) == 9, family
        assert sum(values) == 30, family


def test_unit_counts_separates_the_nine_stacks():
    puzzle = _puzzle(30, "aleatoire")
    stacks = clue_layout.unit_counts(puzzle)["stacks"]
    # Les neuf cadres se distinguent : sans la separation par cadre, les
    # trois bandes se confondraient en trois valeurs au lieu de neuf.
    assert len(set(stacks)) > 1


def test_disposition_measures_counts_cases_and_not_values():
    puzzle = _puzzle(30, "aleatoire")
    measures = clue_layout.disposition_measures(puzzle)
    assert measures["clues"] == 30
    # La part des coins compte des cases : elle reste dans [0, 1].
    assert 0.0 <= measures["corner_share"] <= 1.0


def test_disposition_measures_on_a_full_grid():
    measures = clue_layout.disposition_measures(SOLVED)
    assert measures["clues"] == 81
    assert measures["entropy_rows"] == pytest.approx(1.0)
    assert measures["entropy_cols"] == pytest.approx(1.0)
    assert measures["entropy_stacks"] == pytest.approx(1.0)
    assert measures["row_spread"] == 0
    assert measures["empty_rows"] == 0


def test_entropy_is_zero_when_all_clues_share_one_unit():
    grid = np.zeros(81, dtype=np.int64)
    grid[[0, 1, 2]] = SOLVED[[0, 1, 2]]
    measures = clue_layout.disposition_measures(grid)
    assert measures["entropy_rows"] == pytest.approx(0.0)
    assert measures["single_rows"] == 0
    assert measures["empty_rows"] == 8


def test_a_row_with_a_single_clue_is_counted_as_single():
    grid = np.zeros(81, dtype=np.int64)
    grid[[0, 9, 18]] = SOLVED[[0, 9, 18]]
    measures = clue_layout.disposition_measures(grid)
    assert measures["single_rows"] == 3
    assert measures["empty_rows"] == 6


# --------------------------------------------------------------------------
# Echantillonnage
# --------------------------------------------------------------------------


@pytest.mark.parametrize("regime", clue_layout.REGIMES)
@pytest.mark.parametrize("n_clues", [20, 40, 60])
def test_sample_positions_invariants(regime: str, n_clues: int):
    rng = np.random.RandomState(3)
    positions = clue_layout.sample_positions(rng, n_clues, regime)
    assert len(positions) == n_clues
    assert len(set(positions)) == n_clues
    assert all(0 <= cell < 81 for cell in positions)


def test_sample_positions_rejects_unknown_regime():
    rng = np.random.RandomState(3)
    with pytest.raises(ValueError):
        clue_layout.sample_positions(rng, 30, "ailleurs")


def test_sample_positions_rejects_an_impossible_number_of_clues():
    rng = np.random.RandomState(3)
    with pytest.raises(ValueError):
        clue_layout.sample_positions(rng, 82, "aleatoire")


def test_sample_positions_is_reproducible_for_a_given_seed():
    first = clue_layout.sample_positions(np.random.RandomState(11), 35, "concentre")
    second = clue_layout.sample_positions(np.random.RandomState(11), 35, "concentre")
    assert first == second


def test_disperse_and_concentrated_are_separable():
    """Le regime disperse occupe toutes les lignes et toutes les colonnes,
    le concentre laisse des unites vides : sans cette separation, la
    comparaison ne mesurerait aucune difference de disposition."""
    disperse = _puzzle(40, "disperse", seed=5)
    concentre = _puzzle(40, "concentre", seed=5)
    measures_disperse = clue_layout.disposition_measures(disperse)
    measures_concentre = clue_layout.disposition_measures(concentre)
    assert measures_disperse["empty_rows"] == 0
    assert measures_disperse["empty_cols"] == 0
    # L'orientation de la region concentree est tiree au sort : la
    # concentration se lit sur les lignes ou sur les colonnes.
    assert measures_concentre["empty_rows"] + measures_concentre["empty_cols"] > 0
    assert measures_disperse["entropy_rows"] > measures_concentre["entropy_rows"]
    assert measures_disperse["entropy_cols"] > measures_concentre["entropy_cols"]
    # Sur les vingt-sept unites reunies, la concentration se voit toujours.
    assert measures_disperse["entropy_units"] > measures_concentre["entropy_units"]


def test_concentrated_region_orientation_varies():
    """La concentration est randomisee : sans cela, le regime mesurerait la
    position d'un coin privilegie et non la concentration elle-meme."""
    orientations = set()
    for seed in range(8):
        rng = np.random.RandomState(seed)
        positions = clue_layout.sample_positions(rng, 20, "concentre")
        orientations.add(tuple(sorted({divmod(cell, 9)[0] for cell in positions})))
    assert len(orientations) > 1


def test_rotate_is_the_identity_after_four_turns():
    cells = list(range(81))
    assert sorted(clue_layout._rotate(cells, 4)) == cells


def test_rotate_preserves_the_number_of_cells():
    cells = [0, 1, 9, 40, 80]
    rotated = clue_layout._rotate(cells, 1)
    assert len(rotated) == len(cells)
    assert len(set(rotated)) == len(cells)
    assert all(0 <= cell < 81 for cell in rotated)


# --------------------------------------------------------------------------
# Pose des valeurs
# --------------------------------------------------------------------------


def test_place_clues_keeps_the_solution_values():
    positions = [0, 4, 20, 80]
    puzzle = clue_layout.place_clues(SOLVED, positions)
    for cell in positions:
        assert puzzle[cell] == SOLVED[cell]
    assert int((puzzle != 0).sum()) == len(positions)


# --------------------------------------------------------------------------
# Mesure de l'effet
# --------------------------------------------------------------------------


def test_measure_regime_measures_every_placement():
    rng = np.random.RandomState(4)
    record = clue_layout.measure_regime(SOLVED, 40, "disperse", 5, rng)
    assert record["sampled"] == 5
    assert record["unique"] <= record["sampled"]
    assert record["propagation_only"] <= record["unique"]
    assert len(record["decisions"]) == record["solvable"]
    assert record["stats"]["n"] == len(record["decisions"])


def test_measure_regime_reports_the_disposition_it_produced():
    rng = np.random.RandomState(4)
    record = clue_layout.measure_regime(SOLVED, 40, "concentre", 5, rng)
    assert record["disposition"]["entropy_rows"] < 1.0
    assert record["disposition"]["empty_rows"] > 0.0


def test_measure_effect_is_reproducible_for_a_given_seed():
    first = clue_layout.measure_effect(n_grids=1, n_clues=40, n_samples=3, seed=13)
    second = clue_layout.measure_effect(n_grids=1, n_clues=40, n_samples=3, seed=13)
    assert first == second


def test_measure_effect_publishes_the_retention_of_each_regime():
    payload = clue_layout.measure_effect(n_grids=1, n_clues=40, n_samples=4, seed=13)
    for regime in clue_layout.REGIMES:
        record = payload["per_regime"][regime]
        assert record["sampled"] == 4
        assert 0.0 <= record["retention"] <= 1.0
        assert 0.0 <= record["propagation_rate"] <= 1.0


def test_format_report_renders_the_three_regimes():
    payload = clue_layout.measure_effect(n_grids=1, n_clues=40, n_samples=2, seed=13)
    report = clue_layout.format_report(payload)
    for regime in clue_layout.REGIMES:
        assert regime in report


def test_propagation_alone_implies_a_unique_solution():
    """La propagation seule ne remplit que des cases forcees : une grille
    qu'elle resout n'admet qu'une solution. L'implication est verifiee sur un
    echantillon melangeant les trois regimes et plusieurs nombres d'indices,
    et qui contient les deux cas : des placements resolus par la seule
    propagation, et des placements resolus par la recherche."""
    resolus_par_propagation = 0
    resolus_par_recherche = 0
    for regime in clue_layout.REGIMES:
        for n_clues in (25, 30, 40, 50):
            for seed in range(4):
                puzzle = _puzzle(n_clues, regime, seed=seed)
                effort = int(clue_layout.search_effort(puzzle))
                if effort < 0:
                    continue
                if effort == 0:
                    resolus_par_propagation += 1
                    assert clue_layout.count_solutions(puzzle, 2) == 1
                else:
                    resolus_par_recherche += 1
    assert resolus_par_propagation > 0
    assert resolus_par_recherche > 0


def test_paired_difference_keeps_every_grid():
    """L'ecart apparie porte sur chaque grille complete : aucune n'est ecartee,
    meme la ou un regime ne resout rien par la seule propagation."""
    payload = clue_layout.measure_effect(n_grids=3, n_clues=30, n_samples=3, seed=13)
    assert payload["paired_propagation_difference"]["n"] == 3
    assert len(payload["grids"]) == 3


def test_format_report_names_the_population_of_each_column():
    payload = clue_layout.measure_effect(n_grids=1, n_clues=40, n_samples=2, seed=13)
    report = clue_layout.format_report(payload)
    assert "resolus" in report
    assert "placements resolus" in report
    assert "sans ecarter de grille" in report
    # Les taux portent sur les tires, l'effort sur les resolus : le pied le dit.
    for regime in clue_layout.REGIMES:
        record = payload["per_regime"][regime]
        assert record["propagation_rate"] == pytest.approx(
            record["propagation_only"] / record["sampled"]
        )
        assert record["stats"]["n"] == record["solvable"]


def test_format_sweep_names_the_population_of_each_column():
    sweep = clue_layout.measure_sweep([40, 45], n_grids=1, n_samples=2, seed=13)
    report = clue_layout.format_sweep(sweep)
    assert "tirages resolus" in report


def test_corpus_disposition_counts_the_grids_with_an_empty_unit():
    """La description des corpus compte les unites vides : la phrase qui dit
    qu'un corpus n'en a aucune se lit sur ce comptage, pas sur son entropie.
    Le comptage est recalcule ici directement sur les grilles, sans passer
    par `disposition_measures`."""
    if not any((clue_layout.PUZZLE_DIR / name).exists() for name in clue_layout.CORPUS_FILES):
        pytest.skip("corpus de la serie absent de ce checkout")
    out = clue_layout.corpus_disposition()
    assert out
    for name, record in out.items():
        puzzles = clue_layout.load_corpus(clue_layout.PUZZLE_DIR / name)
        with_empty = 0
        maximum = 0
        for puzzle in puzzles:
            empty = np.asarray(puzzle, dtype=np.int64).reshape(9, 9) == 0
            units = int(empty.all(axis=1).sum() + empty.all(axis=0).sum())
            with_empty += units > 0
            maximum = max(maximum, units)
        assert record["grids"] == len(puzzles)
        assert record["grids_with_empty_units"] == with_empty
        assert record["max_empty_units"] == maximum
    # Les corpus de la serie ne sont pas exempts d'unites vides : la page
    # publie ce comptage, et il n'est pas nul.
    assert any(record["grids_with_empty_units"] > 0 for record in out.values())
