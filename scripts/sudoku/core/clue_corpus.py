#!/usr/bin/env python3
"""Description de la disposition des indices dans les corpus de la serie.

Cette description **confond** le nombre d'indices et leur placement : c'est
exactement pourquoi l'experience controlee de `clue_layout.py` suit. Elle est
publiee pour le meme motif que le protocole scelle de l'EPIC : montrer ce que
la donnee ne dit pas.

Elle est separee de `clue_layout.py` pour une raison de taille : le cliquet
de taille des scripts (#26364) refuse un script **neuf** de plus de 800
lignes, et le module qui mesure et echantillonne les placements les
atteignait. Aucun calcul n'est change : la fonction est extraite telle quelle
et reimportee.

Usage :

    python scripts/sudoku/core/clue_corpus.py   # module importe, sans sortie
"""

from __future__ import annotations

import statistics
from typing import Any

try:  # import comme membre du paquet `scripts.sudoku.core`
    from .clue_disposition import disposition_measures
except ImportError:  # import par chemin de fichier (tests) : meme contournement
    from clue_disposition import disposition_measures  # type: ignore[no-redef]

try:
    from .corpus import CORPUS_FILES, PUZZLE_DIR, load_corpus, search_effort
except ImportError:
    from corpus import (  # type: ignore[no-redef]
        CORPUS_FILES,
        PUZZLE_DIR,
        load_corpus,
        search_effort,
    )


def corpus_disposition() -> dict[str, Any]:
    """Decrit la disposition des indices dans les corpus de la serie.

    Cette description **confonde** le nombre d'indices et leur placement :
    c'est exactement pourquoi l'experience controlee (`measure_effect`) suit.
    Elle est publiee pour le meme motif que le protocole scelle de l'EPIC :
    montrer ce que la donnee ne dit pas.

    Returns:
        Un dictionnaire par fichier de corpus : nombre de grilles, entropie
        mediane des lignes et des colonnes, ecart median des cadres, part
        mediane des indices portes par les cadres de coin, mediane des
        decisions de recherche, nombre median d'indices, et comptage des
        **unites vides** (lignes ou colonnes sans aucun indice) : nombre de
        grilles qui en portent au moins une, et nombre maximal d'unites
        vides sur une grille du corpus.
    """
    out: dict[str, Any] = {}
    names = list(CORPUS_FILES) + [
        "Sudoku_gen_facile.txt",
        "Sudoku_gen_moyen.txt",
        "Sudoku_gen_difficile.txt",
    ]
    for name in names:
        path = PUZZLE_DIR / name
        if not path.exists():
            continue
        puzzles = load_corpus(path)
        measures = [disposition_measures(puzzle) for puzzle in puzzles]
        efforts = [int(search_effort(puzzle)) for puzzle in puzzles]
        efforts = [e for e in efforts if e >= 0]
        # Unites vides : lignes et colonnes, confondues, comme dans l'experience.
        empty_units = [m["empty_rows"] + m["empty_cols"] for m in measures]
        out[name] = {
            "grids": len(puzzles),
            "median_entropy_rows": float(statistics.median(m["entropy_rows"] for m in measures)),
            "median_entropy_cols": float(statistics.median(m["entropy_cols"] for m in measures)),
            "median_stack_spread": float(statistics.median(m["stack_spread"] for m in measures)),
            "median_corner_share": float(statistics.median(m["corner_share"] for m in measures)),
            "median_decisions": float(statistics.median(efforts)) if efforts else None,
            "median_clues": float(statistics.median(m["clues"] for m in measures)),
            "grids_with_empty_units": sum(1 for n in empty_units if n > 0),
            "max_empty_units": max(empty_units) if empty_units else 0,
        }
    return out

