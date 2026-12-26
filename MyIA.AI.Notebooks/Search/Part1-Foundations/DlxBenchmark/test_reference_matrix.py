"""Contrôle indépendant des deux matrices partagées avec Search-08."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_comparison import DLXLIB_README_MATRIX, KNUTH_MATRIX, witness_matrix  # noqa: E402


def _rows(matrix):
    return [tuple(map(int, row.split())) for row in matrix]


def _exact_covers(rows):
    """Énumérer tous les sous-ensembles de lignes, sans utiliser les solveurs."""
    return {
        frozenset(indices)
        for size in range(1, len(rows) + 1)
        for indices in combinations(range(len(rows)), size)
        if all(sum(rows[i][column] for i in indices) == 1 for column in range(len(rows[0])))
    }


def test_knuth_paper_matrix_exact_cover() -> None:
    """Matrice (3) de cs/0011047 : lignes 1, 4 et 5, et elles seules."""
    rows = _rows(KNUTH_MATRIX)
    assert rows == [
        (0, 0, 1, 0, 1, 1, 0),
        (1, 0, 0, 1, 0, 0, 1),
        (0, 1, 1, 0, 0, 1, 0),
        (1, 0, 0, 1, 0, 0, 0),
        (0, 1, 0, 0, 0, 0, 1),
        (0, 0, 0, 1, 1, 0, 1),
    ]
    assert _exact_covers(rows) == {frozenset({0, 3, 4})}


def test_dlxlib_readme_matrix_exact_covers() -> None:
    rows = _rows(DLXLIB_README_MATRIX)
    assert rows == [
        (1, 0, 0, 0),
        (0, 1, 1, 0),
        (1, 0, 0, 1),
        (0, 0, 1, 1),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
    ]
    assert _exact_covers(rows) == {frozenset({0, 3, 4}), frozenset({1, 2}), frozenset({2, 4, 5})}


def test_witness_matrix_matches_independent_enumeration() -> None:
    """Le témoin du banc rend les mêmes couvertures que l'énumération du test."""
    for matrix in (KNUTH_MATRIX, DLXLIB_README_MATRIX):
        witness = witness_matrix(matrix)
        covers = {frozenset(cover) for cover in witness["brute_force_covers"]}
        assert covers == _exact_covers(_rows(matrix))
        assert witness["brute_force_count"] == len(covers)
