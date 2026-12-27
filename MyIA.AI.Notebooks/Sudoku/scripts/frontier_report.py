"""frontier_report -- ce que les regles nommees ne resolvent pas encore (#27533).

Deux mesures sur les six corpus du pilote (``rule_class_coverage.CORPUS_PILOTE``) :

  1. le residu : les grilles distinctes que ``InferenceSolver`` ne resout pas avec
     toutes les regles de ``RULE_ORDER``. La mesure passe par
     ``inference_trace.measure_coverage``, qui controle chaque trace par l'oracle ;
     une trace refusee arrete le script ;
  2. le forcage a un niveau sur ce residu : une hypothese sur un candidat, propagee
     par les seuls singletons, qui aboutit a une contradiction (le candidat est
     elimine) ou, a defaut, des consequences communes a toutes les alternatives
     d'une case ou d'une valeur dans une unite. Les regles nommees sont rejouees
     apres chaque pas.

Le forcage n'est pas une regle et n'entre pas dans ``RULE_ORDER`` : il essaie une
valeur puis revient en arriere, ce que la frontiere « sans gomme » de l'Epic #26242
exclut de l'inference pure. Il sert a mesurer de combien les grilles restantes
depassent cette frontiere. Chaque elimination qu'il fait est controlee contre la
solution de l'oracle exact (``dlx_certificates``).

Usage :

    python scripts/frontier_report.py            # imprime le bloc mesure
    python scripts/frontier_report.py --write    # le recopie dans FRONTIERE-INFERENCE.md
    python scripts/frontier_report.py --check    # sortie 1 si la page a vieilli
"""
from __future__ import annotations

import argparse
import copy
import sys
from pathlib import Path
from typing import Dict, Iterator, List, NamedTuple, Optional, Sequence, Tuple

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import dlx_certificates as dlx  # noqa: E402
from inference_trace import InferenceSolver, measure_coverage  # noqa: E402
from recipe_budget_curve import distinct_puzzles  # noqa: E402

PAGE = _SUDOKU / "FRONTIERE-INFERENCE.md"
BEGIN = "<!-- residu:debut -->"
END = "<!-- residu:fin -->"

Candidate = Tuple[int, int, int]


def _contradiction(solver: InferenceSolver) -> bool:
    """Case vide sans candidat, valeur en double ou valeur sans place."""
    for r in range(9):
        for c in range(9):
            if solver.grid[r][c] == 0 and not solver.cands[r][c]:
                return True
    for _, unit in solver._all_units():
        placed = [solver.grid[r][c] for r, c in unit if solver.grid[r][c]]
        if len(placed) != len(set(placed)):
            return True
        for v in range(1, 10):
            if v not in placed and not any(
                    solver.grid[r][c] == 0 and v in solver.cands[r][c]
                    for r, c in unit):
                return True
    return False


def propagate_singles(solver: InferenceSolver) -> bool:
    """Singletons jusqu'au point fixe ; False des que l'etat est contradictoire."""
    while not _contradiction(solver):
        if solver._naked_single() is None and solver._hidden_single() is None:
            return True
    return False


def _alternatives(solver: InferenceSolver) -> Iterator[List[Candidate]]:
    """Ensembles d'alternatives exhaustifs : exactement une de chaque est vraie.

    Les candidats d'une case vide, puis les places d'une valeur dans une unite.
    """
    for r in range(9):
        for c in range(9):
            if solver.grid[r][c] == 0:
                yield [(r, c, v) for v in sorted(solver.cands[r][c])]
    for _, unit in solver._all_units():
        for v in range(1, 10):
            spots = [(r, c, v) for r, c in unit
                     if solver.grid[r][c] == 0 and v in solver.cands[r][c]]
            if len(spots) >= 2:
                yield spots


def _still_possible(solver: InferenceSolver, cand: Candidate) -> bool:
    r, c, v = cand
    return solver.grid[r][c] == v or (
        solver.grid[r][c] == 0 and v in solver.cands[r][c])


def forcing_step(solver: InferenceSolver, common: bool = False
                 ) -> Optional[Tuple[str, List[Candidate]]]:
    """Un pas de forcage : elimine au moins un candidat, ou rend None.

    Rend ``("refutation", [candidat])`` quand une hypothese aboutit a une
    contradiction. Avec ``common``, et seulement si aucune hypothese ne se refute,
    rend ``("commune", candidats)`` : les candidats impossibles dans toutes les
    branches d'un meme ensemble d'alternatives. Les cases a moins de candidats
    sont essayees d'abord.
    """
    branches: Dict[Candidate, InferenceSolver] = {}
    unsolved = sorted((len(solver.cands[r][c]), r, c)
                      for r in range(9) for c in range(9) if solver.grid[r][c] == 0)
    for _, r, c in unsolved:
        for v in sorted(solver.cands[r][c]):
            branch = copy.deepcopy(solver)
            branch._place(r, c, v)
            if not propagate_singles(branch):
                solver.cands[r][c].discard(v)
                return "refutation", [(r, c, v)]
            branches[(r, c, v)] = branch
    if not common:
        return None
    for alternative in _alternatives(solver):
        survivors = [branches[cand] for cand in alternative]
        gone = [(r, c, v) for r in range(9) for c in range(9)
                if solver.grid[r][c] == 0 for v in sorted(solver.cands[r][c])
                if not any(_still_possible(b, (r, c, v)) for b in survivors)]
        if gone:
            for r, c, v in gone:
                solver.cands[r][c].discard(v)
            return "commune", gone
    return None


def _solution(puzzle: str) -> List[int]:
    """La solution unique de la grille, rendue par l'oracle exact."""
    cert = dlx.solve_certificate(puzzle, find_all=True, limit=2)
    if cert is None or cert.solutions_found != 1:
        raise ValueError(f"grille sans solution unique : {puzzle}")
    solution = [0] * 81
    for cell, value in cert.placements:
        solution[cell] = value + 1
    return solution


class Forcing(NamedTuple):
    solved: bool
    refutations: int
    communes: int


def forced_solve(puzzle: str, common: bool = False) -> Forcing:
    """Alterne les regles nommees et le forcage a un niveau jusqu'a l'arret."""
    solution = _solution(puzzle)
    solver = InferenceSolver(puzzle)
    solver.solve()
    counts = {"refutation": 0, "commune": 0}
    while not solver.is_solved():
        step = forcing_step(solver, common)
        if step is None:
            break
        kind, eliminated = step
        wrong = [(r, c, v) for r, c, v in eliminated if solution[r * 9 + c] == v]
        if wrong:
            raise RuntimeError(f"elimination fausse par forcage {wrong} : {puzzle}")
        counts[kind] += 1
        solver.solve()
    if solver.is_solved():
        final = [solver.grid[r][c] for r in range(9) for c in range(9)]
        if final != solution:
            raise RuntimeError(f"solution differente de l'oracle : {puzzle}")
    return Forcing(solver.is_solved(), counts["refutation"], counts["commune"])


def residual(corpus_dir: Path = _SUDOKU / "Puzzles"
             ) -> Tuple[List[Tuple[str, str]], int]:
    """Grilles distinctes que les regles ne resolvent pas, avec leur corpus."""
    puzzles, origin, _ = distinct_puzzles(corpus_dir)
    rows = measure_coverage(puzzles)
    refused = [row.puzzle for row in rows if not row.trace_accepted]
    if refused:
        raise RuntimeError(f"trace refusee par l'oracle : {refused}")
    left = [(origin[row.puzzle], row.puzzle) for row in rows
            if not row.solved_by_inference]
    return left, len(puzzles)


def render(left: Sequence[Tuple[str, str]], total: int) -> str:
    """Bloc markdown publie entre les marqueurs de la page."""
    table: List[str] = []
    closed = 0
    for corpus, puzzle in left:
        outcome = forced_solve(puzzle)
        label = "oui, par réfutation"
        if not outcome.solved:
            outcome = forced_solve(puzzle, common=True)
            label = ("oui, avec les conséquences communes" if outcome.solved
                     else "non")
        closed += outcome.solved
        name = corpus.removeprefix("Sudoku_").removesuffix(".txt")
        table.append(f"| {name} | `{puzzle}` | {label} | {outcome.refutations} |")
    head = [
        f"Grilles distinctes des corpus du pilote : {total}. Résolues par les "
        f"règles nommées : {total - len(left)}. Restantes : {len(left)}, dont "
        f"{closed} que le forçage à un niveau résout et {len(left) - closed} qu'il "
        "ne résout pas.",
        "",
        "| Corpus | Grille | Forçage à un niveau | Réfutations |",
        "|---|---|---|---:|",
    ]
    return "\n".join(head + table)


def splice(page: str, block: str) -> str:
    """Remplace le contenu entre les marqueurs ; leve s'ils manquent."""
    head, begin, rest = page.partition(BEGIN)
    _, end, tail = rest.partition(END)
    if not begin or not end:
        raise ValueError(f"marqueurs {BEGIN} et {END} absents de la page")
    return f"{head}{BEGIN}\n{block}\n{END}{tail}"


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Grilles que les regles nommees ne resolvent pas, et leur "
                    "forcage a un niveau (#27533).")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--write", action="store_true",
                        help="recopie la mesure dans FRONTIERE-INFERENCE.md")
    action.add_argument("--check", action="store_true",
                        help="sortie 1 si la page differe de la mesure")
    parser.add_argument("--corpus-dir", type=Path, default=_SUDOKU / "Puzzles",
                        help="dossier des six corpus (defaut : Sudoku/Puzzles)")
    args = parser.parse_args(argv)

    block = render(*residual(args.corpus_dir))
    if not args.write and not args.check:
        sys.stdout.reconfigure(encoding="utf-8")
        print(block)
        return 0
    current = PAGE.read_text(encoding="utf-8")
    updated = splice(current, block)
    if args.check:
        if updated != current:
            print(f"{PAGE.name} differe de la mesure : relancer avec --write")
            return 1
        print(f"{PAGE.name} a jour")
        return 0
    PAGE.write_text(updated, encoding="utf-8", newline="\n")
    print(f"{PAGE.name} ecrit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
