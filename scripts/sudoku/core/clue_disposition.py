#!/usr/bin/env python3
"""Mesure de la disposition des indices d'une grille de Sudoku.

Ce module porte la **mesure** de la disposition : la repartition des indices
sur les lignes, les colonnes et les cadres, les entropies de ces repartitions,
les comptes d'unites vides et la part des indices portes par les cadres de
coin. `clue_layout.py` s'en sert pour la mesure d'effort et pour la
description des corpus.

Il est separe de `clue_layout.py` pour une raison de taille : le cliquet de
taille des scripts (#26364) refuse un script **neuf** de plus de 800 lignes,
et le module qui mesure et echantillonne les placements les atteignait. Aucun
calcul n'est change : les fonctions sont extraites telles quelles et
reimportees.

Usage :

    python scripts/sudoku/core/clue_disposition.py   # module importe, sans sortie
"""

from __future__ import annotations

import math
from typing import Any, Sequence

import numpy as np

#: Les quatre cadres de coin, qui portent la concentration.
_CORNER_STACKS: tuple[int, ...] = (0, 2, 6, 8)


def unit_counts(puzzle: Sequence[int] | np.ndarray) -> dict[str, list[int]]:
    """Repartit les indices sur les lignes, les colonnes et les cadres.

    Les compteurs sont des **nombres d'indices**, pas des sommes de
    valeurs : une ligne qui porte les indices 7 et 2 compte pour deux
    indices, pas pour neuf.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        Trois listes de neuf compteurs : `rows`, `cols`, `stacks`.
    """
    grid = np.asarray(puzzle, dtype=np.int64).reshape(9, 9)
    filled = (grid != 0).astype(np.int64)
    return {
        "rows": [int(v) for v in filled.sum(axis=1)],
        "cols": [int(v) for v in filled.sum(axis=0)],
        "stacks": [int(v) for v in filled.reshape(3, 3, 9).sum(axis=2).reshape(-1)],
    }


def _entropy(counts: Sequence[int]) -> float:
    """Entropie de Shannon normalisee d'une repartition de compteurs.

    L'entropie vaut 0 quand tous les indices sont dans une seule unite, et 1
    quand ils sont repartis egalement sur toutes les unites. La normalisation
    utilise le logarithme de la taille de l'echantillon : `log2(9)` pour les
    lignes, les colonnes et les cadres, `log2(27)` pour les trois familles
    reunies.

    Args:
        counts: compteurs positifs ou nuls.

    Returns:
        L'entropie normalisee, dans `[0, 1]`.
    """
    total = sum(counts)
    if total == 0:
        return 0.0
    n_units = len(counts)
    entropy = 0.0
    for value in counts:
        if value <= 0:
            continue
        p = value / total
        entropy -= p * math.log2(p)
    return entropy / math.log2(n_units)


def disposition_measures(puzzle: Sequence[int] | np.ndarray) -> dict[str, Any]:
    """Mesure la disposition des indices d'une grille.

    Ce que la mesure ajoute au compte des indices : comment ils sont
    repartis. Une unite **vide** (aucun indice) et une unite a **un seul**
    indice ne sont pas la meme chose ; l'**ecart** entre l'unite la plus
    chargee et la moins chargee non plus ; l'**entropie** de la repartition
    non plus.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        Un dictionnaire de mesures : `clues`, les trois repartitions, les
        ecarts, les comptes d'unites vides et a un seul indice, les entropies
        par famille et sur les vingt-sept unites, et la part des indices
        portes par les quatre cadres de coin.
    """
    grid = np.asarray(puzzle, dtype=np.int64).reshape(9, 9)
    counts = unit_counts(puzzle)
    rows, cols, stacks = counts["rows"], counts["cols"], counts["stacks"]
    all_units = rows + cols + stacks
    corner = sum(
        int((grid[(s // 3) * 3 : (s // 3) * 3 + 3, (s % 3) * 3 : (s % 3) * 3 + 3] != 0).sum())
        for s in _CORNER_STACKS
    )
    clues = int((grid != 0).sum())
    return {
        "clues": clues,
        "rows": rows,
        "cols": cols,
        "stacks": stacks,
        "row_spread": max(rows) - min(rows),
        "col_spread": max(cols) - min(cols),
        "stack_spread": max(stacks) - min(stacks),
        "empty_rows": sum(1 for v in rows if v == 0),
        "empty_cols": sum(1 for v in cols if v == 0),
        "empty_stacks": sum(1 for v in stacks if v == 0),
        "single_rows": sum(1 for v in rows if v == 1),
        "single_cols": sum(1 for v in cols if v == 1),
        "single_stacks": sum(1 for v in stacks if v == 1),
        "entropy_rows": _entropy(rows),
        "entropy_cols": _entropy(cols),
        "entropy_stacks": _entropy(stacks),
        "entropy_units": _entropy(all_units),
        "corner_share": (corner / clues) if clues else 0.0,
    }

