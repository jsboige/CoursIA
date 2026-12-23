"""Contrôle indépendant de l'instance partagée avec Search-08."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_comparison import KNUTH_MATRIX  # noqa: E402


def test_reference_matrix_exact_covers() -> None:
    """Énumérer tous les sous-ensembles de lignes, sans utiliser les solveurs."""
    rows = [tuple(map(int, row.split())) for row in KNUTH_MATRIX]
    assert rows == [
        (1, 0, 0, 0),
        (0, 1, 1, 0),
        (1, 0, 0, 1),
        (0, 0, 1, 1),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
    ]
    covers = {
        frozenset(indices)
        for size in range(len(rows) + 1)
        for indices in combinations(range(len(rows)), size)
        if all(sum(rows[i][column] for i in indices) == 1 for column in range(4))
    }
    assert covers == {frozenset({0, 3, 4}), frozenset({1, 2}), frozenset({2, 4, 5})}
