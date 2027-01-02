# -*- coding: utf-8 -*-
"""Chantier 5 (#26242) : les regles quand une grille a plusieurs solutions.

Mesure, contre l'oracle exact (enumeration des solutions), quelles regles
d'``inference_trace`` restent saines quand l'hypothese de solution unique
tombe. Deux fautes possibles pour un pas de regle :

- **placement fautif** : la regle pose ``v`` en ``(r, c)`` alors que ``v``
  n'est pas la valeur de ``(r, c)`` dans *toutes* les solutions ;
- **elimination fautive** : la regle retire ``v`` de ``(r, c)`` alors que
  ``v`` figure en ``(r, c)`` dans *au moins une* solution.

Un pas sain ne commet ni l'une ni l'autre. Le test isole chaque regle
sur l'etat initial (``init_candidates``), puis rejoue la propagation
complete et compare l'etat final a l'ensemble exact des valeurs possibles.

Usage : ``python multi_solutions.py [--seed 20270102] [--grids 40]``
"""

from __future__ import annotations

import argparse
import itertools
import random
import sys
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from inference_trace import (  # noqa: E402
    InferenceSolver,
    _deadly_rectangles,
    _peers,
    grid_to_string,
    init_candidates,
    parse_grid,
)

Cell = Tuple[int, int]

# Une grille complete de reference (solution valide, verifiee par le solveur).
SOLUTION = (
    "534678912"
    "672195348"
    "198342567"
    "859761423"
    "426853791"
    "713924856"
    "961537284"
    "287419635"
    "345286179"
)

UNIQUE_RULES = ("unique_rectangle", "hidden_rectangle", "avoidable_rectangle",
                "bug_plus_one")


def enumerate_solutions(puzzle: str, cap: int = 64) -> List[str]:
    """Toutes les solutions (au plus ``cap``), par retour en arriere MRV."""
    grid = parse_grid(puzzle)
    cands = init_candidates(grid)
    found: List[str] = []

    def propagate(r: int, c: int, v: int):
        grid[r][c] = v
        removed: List[Tuple[Cell, int]] = []
        for pr, pc in _peers(r, c):
            if grid[pr][pc] == 0 and v in cands[pr][pc]:
                cands[pr][pc].discard(v)
                removed.append(((pr, pc), v))
        return removed

    def undo(r: int, c: int, removed):
        grid[r][c] = 0
        for cell, v in removed:
            cands[cell[0]][cell[1]].add(v)

    def search() -> None:
        if len(found) >= cap:
            return
        best: Optional[Cell] = None
        for r in range(9):
            for c in range(9):
                if grid[r][c] == 0 and (best is None
                                        or len(cands[r][c]) < len(cands[best[0]][best[1]])):
                    best = (r, c)
        if best is None:
            found.append(grid_to_string(grid))
            return
        if not cands[best[0]][best[1]]:
            return
        for v in sorted(cands[best[0]][best[1]]):
            removed = propagate(best[0], best[1], v)
            if all(cands[pr][pc] for pr in range(9) for pc in range(9)
                   if grid[pr][pc] == 0):
                search()
            undo(best[0], best[1], removed)
            if len(found) >= cap:
                return

    search()
    return found


def exact_possible(puzzle: str, solutions: List[str]) -> Dict[Cell, Set[int]]:
    """Valeur(s) prises par chaque case dans au moins une solution."""
    possible: Dict[Cell, Set[int]] = {}
    for sol in solutions:
        for r in range(9):
            for c in range(9):
                possible.setdefault((r, c), set()).add(int(sol[r * 9 + c]))
    return possible


def common_values(solutions: List[str]) -> Dict[Cell, Set[int]]:
    """Valeur(s) communes a toutes les solutions (intersection)."""
    common: Dict[Cell, Set[int]] = {}
    for sol in solutions:
        for r in range(9):
            for c in range(9):
                v = {int(sol[r * 9 + c])}
                common[(r, c)] = v if (r, c) not in common else common[(r, c)] & v
    return common


def deadly_rectangle_grids(solution: str = SOLUTION) -> List[Tuple[str, Tuple[Cell, ...]]]:
    """Grilles a deux solutions obtenues en effacant les 4 coins d'un
    rectangle mortel (echange a <-> b entre les deux solutions)."""
    grids: List[Tuple[str, Tuple[Cell, ...]]] = []
    for rect in _deadly_rectangles():
        vals = [int(solution[r * 9 + c]) for r, c in rect]
        if len(set(vals)) != 2 or vals[0] != vals[3] or vals[1] != vals[2]:
            continue
        chars = list(solution)
        for r, c in rect:
            chars[r * 9 + c] = "0"
        grids.append(("".join(chars), rect))
    return grids


def deletion_grids(seed: int = 20270102, count: int = 40) -> List[str]:
    """Grilles a plusieurs solutions par effacement aleatoire de cases."""
    rng = random.Random(seed)
    grids: List[str] = []
    seen: Set[str] = set()
    while len(grids) < count:
        k = rng.randint(5, 14)
        chars = list(SOLUTION)
        for idx in rng.sample(range(81), k):
            chars[idx] = "0"
        puzzle = "".join(chars)
        if puzzle in seen:
            continue
        seen.add(puzzle)
        if len(enumerate_solutions(puzzle, cap=2)) >= 2:
            grids.append(puzzle)
    return grids


def step_faults(step, possible: Dict[Cell, Set[int]],
                common: Dict[Cell, Set[int]]) -> List[str]:
    """Fautes d'un pas de regle contre l'oracle exact."""
    faults: List[str] = []
    for (r, c, v) in step.placements:
        if v not in common.get((r, c), set()):
            faults.append(f"placement ({r},{c})={v} absent d'une solution")
    for (r, c, v) in step.eliminations:
        if v in possible.get((r, c), set()):
            faults.append(f"elimination ({r},{c}) sans {v} presente dans une solution")
    return faults


def single_rule_faults(puzzle: str, solutions: List[str]) -> Dict[str, List[str]]:
    """Chaque regle, seule, sur l'etat initial : fautes constatees."""
    possible = exact_possible(puzzle, solutions)
    common = common_values(solutions)
    faults: Dict[str, List[str]] = {}
    for rule in InferenceSolver.RULE_ORDER:
        solver = InferenceSolver(puzzle)
        step = getattr(solver, "_" + rule)()
        if step is not None:
            found = step_faults(step, possible, common)
            if found:
                faults[rule] = found
    return faults


def propagation_gap(puzzle: str, solutions: List[str],
                    rules: Optional[Tuple[str, ...]] = None) -> Dict[str, int]:
    """Frontiere apres propagation complete : cases ou le solveur garde
    des candidats que l'oracle exact exclut (incertitude residuelle),
    et fautes commises au cours de la trace."""
    possible = exact_possible(puzzle, solutions)
    common = common_values(solutions)
    solver = InferenceSolver(puzzle)
    trace = solver.solve(rules=rules)
    faults = 0
    for step in trace.steps:
        faults += len(step_faults(step, possible, common))
    # Incertitude residuelle : cases non resolues apres propagation
    # (qu'elles gardent ou non des candidats au-dela de l'oracle exact).
    residual = sum(1 for r in range(9) for c in range(9)
                   if solver.grid[r][c] == 0)
    return {"steps": len(trace.steps), "faults": faults, "residual_cells": residual}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20270102)
    ap.add_argument("--grids", type=int, default=40)
    args = ap.parse_args()

    corpus: List[Tuple[str, str]] = []
    for puzzle, rect in deadly_rectangle_grids():
        corpus.append((f"rectangle mortel {rect}", puzzle))
    for i, puzzle in enumerate(deletion_grids(args.seed, args.grids)):
        corpus.append((f"effacement aleatoire #{i}", puzzle))

    print(f"Corpus : {len(corpus)} grilles a plusieurs solutions")
    per_rule: Dict[str, List[str]] = {}
    gaps: List[Dict[str, int]] = []
    gaps_safe: List[Dict[str, int]] = []
    safe_rules = tuple(r for r in InferenceSolver.RULE_ORDER
                       if r not in UNIQUE_RULES)
    for name, puzzle in corpus:
        solutions = enumerate_solutions(puzzle, cap=64)
        assert 2 <= len(solutions) < 64, name  # oracle complet, sinon rejet
        for rule, faults in single_rule_faults(puzzle, solutions).items():
            per_rule.setdefault(rule, []).append(f"{name} : {faults[0]}")
        gaps.append(propagation_gap(puzzle, solutions))
        gaps_safe.append(propagation_gap(puzzle, solutions, rules=safe_rules))

    print("\nRegles fautives (test isole, etat initial) :")
    if not per_rule:
        print("  aucune")
    for rule in InferenceSolver.RULE_ORDER:
        if rule in per_rule:
            print(f"  {rule} : {len(per_rule[rule])} grille(s), ex. {per_rule[rule][0]}")
    print("\nRegles saines sur tout le corpus (test isole) :")
    print("  " + ", ".join(r for r in InferenceSolver.RULE_ORDER if r not in per_rule))
    print("\nFrontiere (propagation complete, toutes regles) :")
    print(f"  fautes totales : {sum(g['faults'] for g in gaps)} "
          f"sur {sum(g['steps'] for g in gaps)} pas")
    print(f"  cases a incertitude residuelle : {sum(g['residual_cells'] for g in gaps)} "
          f"sur {len(gaps)} grilles")
    print("\nControle (sans les 4 regles d'unicite) :")
    print(f"  fautes totales : {sum(g['faults'] for g in gaps_safe)} "
          f"sur {sum(g['steps'] for g in gaps_safe)} pas")
    print(f"  cases a incertitude residuelle : {sum(g['residual_cells'] for g in gaps_safe)} "
          f"sur {len(gaps_safe)} grilles")


if __name__ == "__main__":
    main()
