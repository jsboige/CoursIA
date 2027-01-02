#!/usr/bin/env python3
"""Disposition des indices d'une grille de Sudoku : mesure et echantillonnage.

Le corpus de la serie mesure le **nombre** d'indices (`scripts/sudoku/core/
corpus.py` : `audit_puzzle` rend le nombre d'indices, les decisions de
recherche et le fait que la propagation seule suffise). Ce module ajoute la
dimension manquante : **ou** sont poses ces indices.

Trois regimes d'echantillonnage sont proposes, a **nombre d'indices constant** :

- `disperse` : les indices sont repartis aussi equitablement que possible
  sur les lignes, les colonnes et les cadres (quota par ligne, choix des
  colonnes les moins chargees, preference pour le cadre le moins charge) ;
- `concentre` : les indices sont tires dans la region la plus resserree qui
  en contienne assez (le coin, puis la bande, puis les lignes hautes) ;
- `aleatoire` : tirage uniforme, sans contrainte de repartition.

Ce qui est mesure ensuite est l'effort de recherche, par l'**organe canonique**
de la serie : `corpus.search_effort` et `corpus.count_solutions`. Ce module
n'ecrit ni solveur ni mesure de difficulte : il prepare des grilles et lit les
deux organs.

**Organe, pas second solveur.** La propagation, la recherche MRV et le
denombrement des solutions viennent de `solvers.py` via `corpus.py`, l'organe
canonique de la serie (`solve_sudoku`, `is_valid_puzzle`) ; ce module les
invoque, il n'ecrit pas de moteur de resolution concurrent.

Usage :

    python scripts/sudoku/core/clue_layout.py                 # rapport lisible
    python scripts/sudoku/core/clue_layout.py --json          # sortie machine
    python scripts/sudoku/core/clue_layout.py --clues 30 --samples 40 --seed 42
    python scripts/sudoku/core/clue_layout.py --sweep --grids 6 --samples 25 --seed 42
"""

from __future__ import annotations

import argparse
import json
import math
import statistics
from typing import Any, Iterable, Sequence

import numpy as np

try:  # import comme membre du paquet `scripts.sudoku.core`
    from .corpus import CORPUS_FILES, PUZZLE_DIR, count_solutions, load_corpus, search_effort
except ImportError:  # import par chemin de fichier (tests) : la chaine
    # `core/__init__.py` force-importe torch, on la contourne comme le fait
    # deja `scripts/sudoku/tests/test_core_corpus.py`.
    from corpus import (  # type: ignore[no-redef]
        CORPUS_FILES,
        PUZZLE_DIR,
        count_solutions,
        load_corpus,
        search_effort,
    )

#: Les trois regimes d'echantillonnage compares.
REGIMES: tuple[str, ...] = ("disperse", "concentre", "aleatoire")

#: Les quatre cadres de coin, qui portent la concentration.
_CORNER_STACKS: tuple[int, ...] = (0, 2, 6, 8)


# ---------------------------------------------------------------------------
# Mesure de la disposition
# ---------------------------------------------------------------------------


def _stack_of(cell: int) -> int:
    """Numero du cadre (0 a 8) d'une case, en numerotation ligne majeure."""
    return (cell // 9 // 3) * 3 + (cell % 9) // 3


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


# ---------------------------------------------------------------------------
# Echantillonnage des placements
# ---------------------------------------------------------------------------


def _balanced_positions(rng: np.random.RandomState, n_clues: int) -> list[int]:
    """Placement reparti aussi equitablement que possible.

    Chaque ligne recoit un quota d'indices (le quotient de la division par
    neuf, le reste distribue sur des lignes tirees au sort) ; a l'interieur
    d'une ligne, on choisit les colonnes les moins chargees, en preferring
    les cases dont le cadre est le moins charge.

    Args:
        rng: generateur numpy.
        n_clues: nombre d'indices a poser.

    Returns:
        La liste des cases choisies, sans doublon.
    """
    quota, remainder = divmod(n_clues, 9)
    rows = list(range(9))
    rng.shuffle(rows)
    per_row = {row: quota for row in range(9)}
    for row in rows[:remainder]:
        per_row[row] += 1
    col_counts = [0] * 9
    stack_counts = [0] * 9
    chosen: list[int] = []
    order = list(range(9))
    rng.shuffle(order)
    for row in order:
        for _ in range(per_row[row]):
            candidates = [col for col in range(9) if (row * 9 + col) not in chosen]
            best = min(
                (col_counts[col], stack_counts[_stack_of(row * 9 + col)], col)
                for col in candidates
            )
            pool = [
                col
                for col in candidates
                if (
                    col_counts[col],
                    stack_counts[_stack_of(row * 9 + col)],
                )
                == best[:2]
            ]
            col = int(pool[rng.randint(len(pool))])
            chosen.append(row * 9 + col)
            col_counts[col] += 1
            stack_counts[_stack_of(row * 9 + col)] += 1
    return sorted(chosen)


def _rotate(cells: Sequence[int], turns: int) -> list[int]:
    """Tourne un ensemble de cases d'un quart de tour, dans le tableau.

    Args:
        cells: numeros de cases, en numerotation ligne majeure.
        turns: nombre de quarts de tour (modulo quatre).

    Returns:
        Les numeros de cases apres rotation.
    """
    turned: list[int] = []
    for cell in cells:
        row, col = divmod(int(cell), 9)
        for _ in range(turns % 4):
            row, col = col, 8 - row
        turned.append(row * 9 + col)
    return turned


def _concentrated_positions(rng: np.random.RandomState, n_clues: int) -> list[int]:
    """Placement resserre dans la region la plus petite qui suffise.

    Les regions sont des bandes de lignes emboitees — trois, cinq, sept
    lignes — puis le coin (neuf cases), puis le tableau entier. On tire dans
    la premiere region qui contient assez de cases, ce qui garantit qu'une
    concentration reste possible a tout nombre d'indices : sans la bande de
    sept lignes, un tirage de cinquante indices deborderait la region et
    deviendrait un tirage uniforme, c'est-a-dire l'absence de manipulation.

    L'orientation de la region est **tiree au sort** a chaque placement : le
    regime mesure ainsi la concentration elle-meme, et non la position
    privilegiee d'un coin du tableau.

    Args:
        rng: generateur numpy.
        n_clues: nombre d'indices a poser.

    Returns:
        La liste des cases choisies, sans doublon.
    """
    regions = [
        [r * 9 + c for r in range(3) for c in range(3)],
        [r * 9 + c for r in range(3) for c in range(9)],
        [r * 9 + c for r in range(5) for c in range(9)],
        [r * 9 + c for r in range(7) for c in range(9)],
        list(range(81)),
    ]
    region = next(cells for cells in regions if len(cells) >= n_clues)
    region = _rotate(region, int(rng.randint(4)))
    picked = rng.choice(len(region), n_clues, replace=False)
    return sorted(region[int(i)] for i in picked)


def _random_positions(rng: np.random.RandomState, n_clues: int) -> list[int]:
    """Placement uniforme, sans contrainte de repartition.

    Args:
        rng: generateur numpy.
        n_clues: nombre d'indices a poser.

    Returns:
        La liste des cases choisies, sans doublon.
    """
    picked = rng.choice(81, n_clues, replace=False)
    return sorted(int(i) for i in picked)


def sample_positions(
    rng: np.random.RandomState, n_clues: int, regime: str
) -> list[int]:
    """Tire un placement d'indices dans le regime demande.

    Args:
        rng: generateur numpy.
        n_clues: nombre d'indices a poser.
        regime: `disperse`, `concentre` ou `aleatoire`.

    Returns:
        La liste des cases choisies, sans doublon.

    Raises:
        ValueError: si le regime est inconnu ou si le nombre d'indices ne
            tient pas dans le tableau.
    """
    if regime not in REGIMES:
        raise ValueError(f"regime inconnu : {regime!r} (attendu : {', '.join(REGIMES)})")
    if not 0 < n_clues <= 81:
        raise ValueError(f"le nombre d'indices doit etre entre 1 et 81, reçu {n_clues}")
    if regime == "disperse":
        return _balanced_positions(rng, n_clues)
    if regime == "concentre":
        return _concentrated_positions(rng, n_clues)
    return _random_positions(rng, n_clues)


def place_clues(
    solution: Sequence[int] | np.ndarray, positions: Iterable[int]
) -> np.ndarray:
    """Pose les valeurs d'une solution sur les cases choisies.

    Args:
        solution: grille complete de 81 valeurs.
        positions: cases qui recoivent un indice.

    Returns:
        La grille de 81 entiers, nulle partout ailleurs.
    """
    grid = np.zeros(81, dtype=np.int64)
    solution = np.asarray(solution, dtype=np.int64).reshape(-1)
    for cell in positions:
        grid[int(cell)] = solution[int(cell)]
    return grid


# ---------------------------------------------------------------------------
# Mesure de l'effet
# ---------------------------------------------------------------------------


def measure_regime(
    solution: Sequence[int] | np.ndarray,
    n_clues: int,
    regime: str,
    n_samples: int,
    rng: np.random.RandomState,
) -> dict[str, Any]:
    """Mesure un regime sur une solution fixee.

    Pour chaque placement tire, l'effort de recherche est lu dans l'organe
    canonique, et l'unicite comptee a part. Les deux mesures sont **definies
    pour chaque placement** : aucune population n'est ecartee, aucun
    conditionnement n'est applique. Le taux de retention (part des
    placements uniques) est publie explicitement, parce qu'il differe d'un
    regime a l'autre : une comparaison d'effort sur les seules grilles
    uniques comparerait deux populations differentes.

    Args:
        solution: grille complete de 81 valeurs.
        n_clues: nombre d'indices a poser, identique dans tous les regimes.
        regime: `disperse`, `concentre` ou `aleatoire`.
        n_samples: nombre de placements tires.
        rng: generateur numpy.

    Returns:
        Un dictionnaire : `regime`, `clues`, `sampled`, `solvable`, `unique`,
        `decisions` (l'effort de chaque placement resolvable), `propagation_only`
        (les placements resolus par la seule propagation), `stats` et la
        synthese de disposition `disposition`.
    """
    decisions: list[int] = []
    unique = 0
    solvable = 0
    placements: list[dict[str, Any]] = []
    for _ in range(n_samples):
        positions = sample_positions(rng, n_clues, regime)
        puzzle = place_clues(solution, positions)
        placements.append(disposition_measures(puzzle))
        effort = search_effort(puzzle)
        if effort < 0:
            continue
        solvable += 1
        decisions.append(int(effort))
        if count_solutions(puzzle, 2) == 1:
            unique += 1
    return {
        "regime": regime,
        "clues": n_clues,
        "sampled": n_samples,
        "solvable": solvable,
        "unique": unique,
        "decisions": decisions,
        "propagation_only": sum(1 for d in decisions if d == 0),
        "stats": _stats(decisions),
        "disposition": _disposition_summary(placements),
    }


def _disposition_summary(placements: Sequence[dict[str, Any]]) -> dict[str, float]:
    """Moyenne des mesures de disposition sur un ensemble de placements.

    Args:
        placements: les mesures produites par `disposition_measures`.

    Returns:
        Un dictionnaire de moyennes : entropie des lignes et des colonnes,
        ecart des cadres, part des indices portes par les cadres de coin,
        et nombre moyen de lignes vides.
    """
    if not placements:
        return {
            "entropy_rows": 0.0,
            "entropy_cols": 0.0,
            "entropy_units": 0.0,
            "stack_spread": 0.0,
            "corner_share": 0.0,
            "empty_rows": 0.0,
            "empty_cols": 0.0,
            "empty_units": 0.0,
        }
    empty_rows = float(statistics.fmean(p["empty_rows"] for p in placements))
    empty_cols = float(statistics.fmean(p["empty_cols"] for p in placements))
    return {
        "entropy_rows": float(statistics.fmean(p["entropy_rows"] for p in placements)),
        "entropy_cols": float(statistics.fmean(p["entropy_cols"] for p in placements)),
        "entropy_units": float(statistics.fmean(p["entropy_units"] for p in placements)),
        "stack_spread": float(statistics.fmean(p["stack_spread"] for p in placements)),
        "corner_share": float(statistics.fmean(p["corner_share"] for p in placements)),
        "empty_rows": empty_rows,
        "empty_cols": empty_cols,
        "empty_units": empty_rows + empty_cols,
    }


def _stats(values: Sequence[int]) -> dict[str, float]:
    """Statistiques descriptives d'une liste d'entiers.

    Args:
        values: les valeurs mesurees.

    Returns:
        Un dictionnaire : `n`, `min`, `median`, `mean`, `max`, `p25`, `p75`.
        Les quartiles sont interpoles, la mediane est la valeur centrale.
    """
    if not values:
        return {"n": 0, "min": 0, "median": 0.0, "mean": 0.0, "max": 0, "p25": 0.0, "p75": 0.0}
    ordered = sorted(values)
    return {
        "n": len(ordered),
        "min": ordered[0],
        "median": float(statistics.median(ordered)),
        "mean": float(statistics.fmean(ordered)),
        "max": ordered[-1],
        "p25": float(_quantile(ordered, 0.25)),
        "p75": float(_quantile(ordered, 0.75)),
    }


def _quantile(ordered: Sequence[int], q: float) -> float:
    """Quantile lineaire d'une serie deja triee.

    Args:
        ordered: les valeurs, triees.
        q: le quantile demande, dans `[0, 1]`.

    Returns:
        La valeur du quantile, interpolee.
    """
    if not ordered:
        return 0.0
    position = q * (len(ordered) - 1)
    low = math.floor(position)
    high = math.ceil(position)
    if low == high:
        return float(ordered[low])
    return float(ordered[low] + (ordered[high] - ordered[low]) * (position - low))


def measure_effect(
    n_grids: int = 4,
    n_clues: int = 30,
    n_samples: int = 30,
    seed: int = 42,
) -> dict[str, Any]:
    """Mesure l'effet de la disposition a nombre d'indices constant.

    Pour chaque grille complete tiree, chaque regime est echantillonne sur le
    meme nombre d'indices ; l'effort de recherche est lu dans l'organe
    canonique. Les grilles generates le sont par `generation.py`, avec la
    meme graine.

    Args:
        n_grids: nombre de grilles completes tirees.
        n_clues: nombre d'indices pose dans chaque grille.
        n_samples: nombre de placements tires par regime et par grille.
        seed: graine du generateur numpy.

    Returns:
        Un dictionnaire : `seed`, `clues`, `samples`, `grids` (mesures par
        grille et par regime), `per_regime` (statistiques regroupees sur tous
        les tirages de toutes les grilles) et `paired_propagation_difference`
        (statistiques de l'ecart de taux de propagation entre les regimes
        `disperse` et `concentre`, en points). L'appariement est **par grille
        complete** : les deux regimes y sont echantillonnes a partir de la
        meme solution, chaque grille fournit une valeur et aucune n'est
        ecartee — le taux de propagation etant defini pour tout tirage, il
        n'existe pas de regime qui echoue sur une grille.
    """
    try:
        from .generation import generate_complete_grid
    except ImportError:  # import par chemin de fichier (tests)
        from generation import generate_complete_grid  # type: ignore[no-redef]

    rng = np.random.RandomState(seed)
    grids: list[dict[str, Any]] = []
    for index in range(n_grids):
        solution = generate_complete_grid(rng).reshape(-1)
        entry: dict[str, Any] = {"grid": index, "regimes": {}}
        for regime in REGIMES:
            entry["regimes"][regime] = measure_regime(
                solution, n_clues, regime, n_samples, rng
            )
        grids.append(entry)

    per_regime: dict[str, Any] = {}
    for regime in REGIMES:
        decisions: list[int] = []
        sampled = 0
        solvable = 0
        unique = 0
        dispositions: list[dict[str, float]] = []
        for entry in grids:
            record = entry["regimes"][regime]
            decisions.extend(record["decisions"])
            sampled += record["sampled"]
            solvable += record["solvable"]
            unique += record["unique"]
            dispositions.append(record["disposition"])
        propagation_only = sum(1 for d in decisions if d == 0)
        per_regime[regime] = {
            "sampled": sampled,
            "solvable": solvable,
            "unique": unique,
            "retention": (unique / sampled) if sampled else 0.0,
            "propagation_only": propagation_only,
            "propagation_rate": (propagation_only / sampled) if sampled else 0.0,
            "stats": _stats(decisions),
            "disposition": {
                key: float(statistics.fmean(d[key] for d in dispositions))
                for key in dispositions[0]
            },
        }

    paired: list[float] = []
    for entry in grids:
        rates = {}
        for regime in REGIMES:
            record = entry["regimes"][regime]
            rates[regime] = (
                record["propagation_only"] / record["sampled"] if record["sampled"] else 0.0
            )
        paired.append((rates["disperse"] - rates["concentre"]) * 100)

    return {
        "seed": seed,
        "clues": n_clues,
        "samples": n_samples,
        "grids": grids,
        "per_regime": per_regime,
        "paired_propagation_difference": _stats(paired),
    }


def measure_sweep(
    clue_counts: Sequence[int],
    n_grids: int = 4,
    n_samples: int = 20,
    seed: int = 42,
) -> dict[str, Any]:
    """Mesure l'effet de la disposition a plusieurs nombres d'indices.

    Le nombre d'indices est la seule variable qui change entre deux points
    de la courbe : a l'interieur d'un point, la disposition est la seule
    variable qui change.

    Args:
        clue_counts: les nombres d'indices a mesurer.
        n_grids: nombre de grilles completes tirees par point.
        n_samples: nombre de placements tires par regime, par grille et par
            point.
        seed: graine du generateur numpy.

    Returns:
        Un dictionnaire : `seed`, `grids`, `samples`, `points` (un point par
        nombre d'indices).
    """
    points: list[dict[str, Any]] = []
    for n_clues in clue_counts:
        payload = measure_effect(
            n_grids=n_grids, n_clues=n_clues, n_samples=n_samples, seed=seed
        )
        points.append(payload)
    return {
        "seed": seed,
        "grids": n_grids,
        "samples": n_samples,
        "points": points,
    }


def format_sweep(payload: dict[str, Any]) -> str:
    """Met un balayage de nombres d'indices en forme lisible.

    Args:
        payload: le dictionnaire rendu par `measure_sweep`.

    Returns:
        Un rapport en texte : une ligne par nombre d'indices et par regime,
        avec le taux de propagation, le taux de retention et l'effort median.
        Comme `format_report`, ce rapport melange deux populations et le dit
        en pied de tableau : les deux taux portent sur les placements tires,
        l'effort median sur les seuls placements resolus.
    """
    lines: list[str] = []
    lines.append(
        f"graine {payload['seed']} | {payload['grids']} grilles | "
        f"{payload['samples']} tirages par regime, par grille et par point"
    )
    lines.append("")
    lines.append(
        f"{'indices':>8}{'regime':>12}{'propagation':>13}{'retenues':>11}"
        f"{'mediane':>9}{'H unites':>11}{'unites vides':>14}"
    )
    for point in payload["points"]:
        for regime in REGIMES:
            record = point["per_regime"][regime]
            disposition = record["disposition"]
            lines.append(
                f"{point['clues']:>8}{regime:>12}{record['propagation_rate'] * 100:>12.1f}%"
                f"{record['retention'] * 100:>10.1f}%{record['stats']['median']:>9.1f}"
                f"{disposition['entropy_units']:>11.3f}{disposition['empty_units']:>14.1f}"
            )
    lines.append("populations : propagation et retenues, parts des tirages ; "
                 "mediane, effort des tirages resolus")
    return "\n".join(lines)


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


def format_report(payload: dict[str, Any]) -> str:
    """Met le resultat en forme lisible.

    Args:
        payload: le dictionnaire rendu par `measure_effect`.

    Returns:
        Un rapport en texte. Les colonnes portent sur deux populations, et
        le rapport le dit en pied : `retenues` et `propagation` sont des parts
        des placements **tires** ; `mediane` et `p75` resument l'effort des
        seuls placements **resolus** (l'effort d'un placement non resolvable
        n'est pas defini).
    """
    lines: list[str] = []
    lines.append(
        f"graine {payload['seed']} | {payload['clues']} indices | "
        f"{payload['samples']} tirages par regime et par grille"
    )
    lines.append("")
    lines.append(
        f"{'regime':<12}{'tires':>8}{'resolus':>9}{'uniques':>9}{'retenues':>11}"
        f"{'propagation':>13}{'mediane':>10}{'p75':>8}"
    )
    for regime in REGIMES:
        record = payload["per_regime"][regime]
        stats = record["stats"]
        lines.append(
            f"{regime:<12}{record['sampled']:>8}{record['solvable']:>9}{record['unique']:>9}"
            f"{record['retention'] * 100:>10.1f}%"
            f"{record['propagation_rate'] * 100:>12.1f}%{stats['median']:>10.1f}"
            f"{stats['p75']:>8.1f}"
        )
    lines.append("populations : retenues et propagation, parts des placements tires ; "
                 "mediane et p75, effort des placements resolus")
    lines.append("")
    lines.append("disposition mesuree (moyenne des placements tires)")
    lines.append(
        f"{'regime':<12}{'H lignes':>10}{'H colonnes':>12}{'H unites':>11}"
        f"{'part coins':>13}{'unites vides':>14}"
    )
    for regime in REGIMES:
        disposition = payload["per_regime"][regime]["disposition"]
        lines.append(
            f"{regime:<12}{disposition['entropy_rows']:>10.3f}"
            f"{disposition['entropy_cols']:>12.3f}{disposition['entropy_units']:>11.3f}"
            f"{disposition['corner_share']:>13.2f}{disposition['empty_units']:>14.1f}"
        )
    paired = payload["paired_propagation_difference"]
    lines.append("")
    lines.append(
        "ecart de taux de propagation (disperse - concentre), en points, une valeur par "
        f"grille complete, sans ecarter de grille : mediane {paired['median']:.1f}, "
        f"min {paired['min']:.1f}, max {paired['max']:.1f}, n = {paired['n']}"
    )
    return "\n".join(lines)


def main(argv: Iterable[str] | None = None) -> int:
    """Point d'entree en ligne de commande.

    Args:
        argv: les arguments, par defaut ceux de la ligne de commande.

    Returns:
        0 si la mesure a abouti, 1 sinon.
    """
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clues", type=int, default=30, help="nombre d'indices poses")
    parser.add_argument("--grids", type=int, default=4, help="nombre de grilles completes tirees")
    parser.add_argument("--samples", type=int, default=30, help="tirages par regime et par grille")
    parser.add_argument("--seed", type=int, default=42, help="graine du generateur")
    parser.add_argument("--corpus", action="store_true", help="decrire aussi les corpus de la serie")
    parser.add_argument(
        "--sweep",
        action="store_true",
        help="mesurer plusieurs nombres d'indices",
    )
    parser.add_argument(
        "--sweep-clues",
        default="30,35,40,45,50,55,60",
        help="nombres d'indices du balayage, separes par des virgules",
    )
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.sweep:
        clue_counts = [int(part) for part in args.sweep_clues.split(",") if part.strip()]
        sweep = measure_sweep(
            clue_counts,
            n_grids=args.grids,
            n_samples=args.samples,
            seed=args.seed,
        )
        if args.corpus:
            sweep["corpus"] = corpus_disposition()
        if args.json:
            print(json.dumps(sweep, ensure_ascii=False, indent=2, sort_keys=True))
        else:
            print(format_sweep(sweep))
        return 0

    payload = measure_effect(
        n_grids=args.grids, n_clues=args.clues, n_samples=args.samples, seed=args.seed
    )
    if args.corpus:
        payload["corpus"] = corpus_disposition()
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(format_report(payload))
        if args.corpus:
            print()
            print("disposition dans les corpus de la serie (descriptive, confondee)")
            for name, record in sorted(payload["corpus"].items()):
                print(
                    f"  {name:<28} indices (mediane) {record['median_clues']:.0f} | "
                    f"entropie lignes {record['median_entropy_rows']:.3f} | "
                    f"ecart cadres {record['median_stack_spread']:.0f} | "
                    f"part des coins {record['median_corner_share']:.2f} | "
                    f"decisions (mediane) {record['median_decisions']} | "
                    f"grilles a unite vide {record['grids_with_empty_units']}/"
                    f"{record['grids']} (max {record['max_empty_units']})"
                )
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
