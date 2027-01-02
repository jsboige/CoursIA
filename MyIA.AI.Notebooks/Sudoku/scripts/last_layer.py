"""Chantier 2 de #26242 : le dernier etage des 34 grilles bloquées.

Premier essai du programme : la regle ``aic`` de ``inference_trace`` borne
son parcours a neuf liens et ne promet pas d'exhaustivite. Ce script
rejoue les 34 grilles que les regles nommees ne resolvent pas (organe
``frontier_report.residual``) avec la borne allongee a 11, 13 et 15
liens, puis rend une table : combien tombent, en combien de temps.

``AicBoundedSolver`` ne touche pas a ``inference_trace.py`` (fichier du
chantier 1) : il surcharge ``_aic`` avec la meme construction de graphes
forts/faibles, la seule difference etant la borne de parcours. A 9 liens
il reproduit exactement ``InferenceSolver._aic`` (controle negatif du
present script : les 34 grilles restent bloquees).

Seuils de la question, poses avant les mesures dans le commentaire
8307563710 de #26242 : intuition confirmee si des chaines plus longues
resolvent au moins 30 des 34 grilles. Aucune recette sans chaine n'est
mesuree ici : c'est le chantier 4.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Dict, List, NamedTuple, Optional, Sequence, Set, Tuple

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from inference_trace import InferenceSolver, Step, _peers, grid_to_string  # noqa: E402
from frontier_report import residual  # noqa: E402

DEFAULT_MAX_LINKS = 9
SWEEP = (9, 11, 13, 15)


class AicBoundedSolver(InferenceSolver):
    """``InferenceSolver`` dont la borne de parcours AIC est parametrable."""

    def __init__(self, puzzle: str, aic_max_links: int = DEFAULT_MAX_LINKS):
        super().__init__(puzzle)
        self.aic_max_links = aic_max_links

    def _aic(self) -> Optional[Step]:
        """Chaine alternant liens forts et faibles entre candidats individuels.

        Meme construction que ``InferenceSolver._aic`` ; seule la borne de
        parcours change : ``aic_max_links`` liens au lieu de 9. A 9, le
        parcours et le verdict sont identiques a l'original.
        """
        Node = Tuple[int, int, int]
        nodes: Set[Node] = {(r, c, v) for r in range(9) for c in range(9)
                            if not self.grid[r][c] for v in self.cands[r][c]}
        strong: Dict[Node, Set[Node]] = {node: set() for node in nodes}
        weak: Dict[Node, Set[Node]] = {node: set() for node in nodes}

        def connect(graph: Dict[Node, Set[Node]], a: Node, b: Node) -> None:
            graph[a].add(b)
            graph[b].add(a)

        def incompatible(a: Node, b: Node) -> bool:
            return (a[:2] == b[:2] and a[2] != b[2]) or (
                a[2] == b[2] and a[:2] != b[:2]
                and b[:2] in _peers(*a[:2]))

        for node in nodes:
            r, c, value = node
            weak[node].update((r, c, v) for v in self.cands[r][c] if v != value)
            weak[node].update((pr, pc, value) for pr, pc in _peers(r, c)
                              if (pr, pc, value) in nodes)
        for r in range(9):
            for c in range(9):
                values = sorted(self.cands[r][c]) if not self.grid[r][c] else []
                if len(values) == 2:
                    connect(strong, (r, c, values[0]), (r, c, values[1]))
        for _, unit in self._all_units():
            for value in range(1, 10):
                positions = [(r, c, value) for r, c in unit
                             if (r, c, value) in nodes]
                if len(positions) == 2:
                    connect(strong, positions[0], positions[1])

        max_nodes = self.aic_max_links + 1
        for start in sorted(nodes):
            queue = [(start, True, [start])]
            visited = {(start, True)}
            for current, want_strong, path in queue:
                if len(path) > max_nodes:
                    continue
                for neighbor in sorted(strong[current] if want_strong else weak[current]):
                    state = (neighbor, not want_strong)
                    if neighbor in path or state in visited:
                        continue
                    new_path = path + [neighbor]
                    visited.add(state)
                    if want_strong and len(new_path) >= 4:
                        for target in sorted(nodes - set(new_path)):
                            if incompatible(target, start) and incompatible(target, neighbor):
                                r, c, value = target
                                self.cands[r][c].remove(value)
                                return Step(0, "aic", f"chaine {new_path}",
                                            eliminations=[target],
                                            grid_after=grid_to_string(self.grid))
                    queue.append((neighbor, not want_strong, new_path))
        return None


class GroupedAicSolver(AicBoundedSolver):
    """``AicBoundedSolver`` dont un maillon peut etre un groupe.

    Deux generalisations des liens forts, a borne de parcours egale :

    * **maillon-groupe de cases** : la clique forte d'une cellule vaut
      pour tout nombre de candidats, pas seulement pour les cellules a
      deux candidats (la regle ``aic`` d'origine ne relie que les
      cellules bivaleurs) ;
    * **ensemble presque verrouille** : la clique forte d'une valeur
      dans une unite vaut aussi pour trois positions, pas seulement
      deux (un ensemble de trois cases qui confine une valeur est
      « presque verrouille » : la regle ``aic`` d'origine n'en relie
      que les paires).
    """

    def _aic(self) -> Optional[Step]:  # noqa: C901 - copie de la construction
        Node = Tuple[int, int, int]
        nodes: Set[Node] = {(r, c, v) for r in range(9) for c in range(9)
                            if not self.grid[r][c] for v in self.cands[r][c]}
        strong: Dict[Node, Set[Node]] = {node: set() for node in nodes}
        weak: Dict[Node, Set[Node]] = {node: set() for node in nodes}

        def connect(graph: Dict[Node, Set[Node]], a: Node, b: Node) -> None:
            graph[a].add(b)
            graph[b].add(a)

        def clique(graph: Dict[Node, Set[Node]], members: Sequence[Node]) -> None:
            for i, a in enumerate(members):
                for b in members[i + 1:]:
                    connect(graph, a, b)

        def incompatible(a: Node, b: Node) -> bool:
            return (a[:2] == b[:2] and a[2] != b[2]) or (
                a[2] == b[2] and a[:2] != b[:2]
                and b[:2] in _peers(*a[:2]))

        for node in nodes:
            r, c, value = node
            weak[node].update((r, c, v) for v in self.cands[r][c] if v != value)
            weak[node].update((pr, pc, value) for pr, pc in _peers(r, c)
                              if (pr, pc, value) in nodes)
        for r in range(9):
            for c in range(9):
                if self.grid[r][c]:
                    continue
                values = sorted(self.cands[r][c])
                if len(values) >= 2:
                    clique(strong, [(r, c, v) for v in values])
        for _, unit in self._all_units():
            for value in range(1, 10):
                positions = [(r, c, value) for r, c in unit
                             if (r, c, value) in nodes]
                if len(positions) in (2, 3):
                    clique(strong, positions)

        max_nodes = self.aic_max_links + 1
        for start in sorted(nodes):
            queue = [(start, True, [start])]
            visited = {(start, True)}
            for current, want_strong, path in queue:
                if len(path) > max_nodes:
                    continue
                for neighbor in sorted(strong[current] if want_strong else weak[current]):
                    state = (neighbor, not want_strong)
                    if neighbor in path or state in visited:
                        continue
                    new_path = path + [neighbor]
                    visited.add(state)
                    if want_strong and len(new_path) >= 4:
                        for target in sorted(nodes - set(new_path)):
                            if incompatible(target, start) and incompatible(target, neighbor):
                                r, c, value = target
                                self.cands[r][c].remove(value)
                                return Step(0, "aic", f"chaine groupee {new_path}",
                                            eliminations=[target],
                                            grid_after=grid_to_string(self.grid))
                    queue.append((neighbor, not want_strong, new_path))
        return None


class NestedGroupedSolver(GroupedAicSolver):
    """``GroupedAicSolver`` enrichi de liens forts derives de chaines.

    ``extra_strong`` porte des paires de candidats ``frozenset`` reliees
    comme un lien fort, alors qu'aucune regle locale ne les relie. Le
    pilote ``measure_nested`` les alimente avec les extremites des
    chaines groupees trouvees au tour precedent : une chaine dont un
    maillon est lui-meme une chaine (emboitement).
    """

    def __init__(self, puzzle: str, aic_max_links: int = DEFAULT_MAX_LINKS,
                 extra_strong: Optional[Sequence[frozenset]] = None):
        super().__init__(puzzle, aic_max_links=aic_max_links)
        self.extra_strong = {frozenset(pair) for pair in (extra_strong or [])}

    def _aic(self) -> Optional[Step]:  # noqa: C901
        # Rejouer la construction groupee, puis surcharger les liens forts
        # derives avant le parcours : on duplique la tete de la version
        # groupee pour ne pas modifier sa signature.
        return _grouped_aic_with_extra(self, self.extra_strong)


def _grouped_aic_with_extra(solver: NestedGroupedSolver,
                            extra_strong: Set[frozenset]) -> Optional[Step]:
    Node = Tuple[int, int, int]
    nodes: Set[Node] = {(r, c, v) for r in range(9) for c in range(9)
                        if not solver.grid[r][c] for v in solver.cands[r][c]}
    strong: Dict[Node, Set[Node]] = {node: set() for node in nodes}
    weak: Dict[Node, Set[Node]] = {node: set() for node in nodes}

    def connect(graph: Dict[Node, Set[Node]], a: Node, b: Node) -> None:
        graph[a].add(b)
        graph[b].add(a)

    def clique(graph: Dict[Node, Set[Node]], members: Sequence[Node]) -> None:
        for i, a in enumerate(members):
            for b in members[i + 1:]:
                connect(graph, a, b)

    def incompatible(a: Node, b: Node) -> bool:
        return (a[:2] == b[:2] and a[2] != b[2]) or (
            a[2] == b[2] and a[:2] != b[:2]
            and b[:2] in _peers(*a[:2]))

    for node in nodes:
        r, c, value = node
        weak[node].update((r, c, v) for v in solver.cands[r][c] if v != value)
        weak[node].update((pr, pc, value) for pr, pc in _peers(r, c)
                          if (pr, pc, value) in nodes)
    for r in range(9):
        for c in range(9):
            if solver.grid[r][c]:
                continue
            values = sorted(solver.cands[r][c])
            if len(values) >= 2:
                clique(strong, [(r, c, v) for v in values])
    for _, unit in solver._all_units():
        for value in range(1, 10):
            positions = [(r, c, value) for r, c in unit
                         if (r, c, value) in nodes]
            if len(positions) in (2, 3):
                clique(strong, positions)
    for pair in extra_strong:
        if len(pair) == 2 and pair <= nodes:
            a, b = sorted(pair)
            connect(strong, a, b)

    max_nodes = solver.aic_max_links + 1
    for start in sorted(nodes):
        queue = [(start, True, [start])]
        visited = {(start, True)}
        for current, want_strong, path in queue:
            if len(path) > max_nodes:
                continue
            for neighbor in sorted(strong[current] if want_strong else weak[current]):
                state = (neighbor, not want_strong)
                if neighbor in path or state in visited:
                    continue
                new_path = path + [neighbor]
                visited.add(state)
                if want_strong and len(new_path) >= 4:
                    for target in sorted(nodes - set(new_path)):
                        if incompatible(target, start) and incompatible(target, neighbor):
                            r, c, value = target
                            solver.cands[r][c].remove(value)
                            return Step(0, "aic", f"chaine emboitee {new_path}",
                                        eliminations=[target],
                                        grid_after=grid_to_string(solver.grid))
                queue.append((neighbor, not want_strong, new_path))
    return None


def _chain_endpoints(trace_steps: Sequence[Step]) -> Set[frozenset]:
    """Extremites des chaines aic d'une trace (premises = repr de la chaine)."""
    import ast

    endpoints: Set[frozenset] = set()
    for step in trace_steps:
        if step.rule != "aic" or "chaine" not in step.premises:
            continue
        import re

        match = re.search(r"(\[.*\])\s*$", step.premises)
        if match is None:
            continue
        try:
            chain = ast.literal_eval(match.group(1))
        except (ValueError, SyntaxError):
            continue
        if len(chain) >= 2:
            endpoints.add(frozenset((chain[0], chain[-1])))
    return endpoints


def _grid_is_valid(puzzle: str, solved: str) -> bool:
    """Grille complete, unites 1-9, indices respectes."""
    if len(solved) != 81 or sorted(solved) != sorted([str(d) for d in range(1, 10)] * 9):
        return False
    for given, value in zip(puzzle, solved):
        if given != "0" and given != value:
            return False
    cells = [[int(solved[r * 9 + c]) for c in range(9)] for r in range(9)]
    units = list(cells)
    units += [[cells[r][c] for r in range(9)] for c in range(9)]
    units += [[cells[r][c] for r in range(br, br + 3) for c in range(bc, bc + 3)]
              for br in (0, 3, 6) for bc in (0, 3, 6)]
    return all(sorted(unit) == list(range(1, 10)) for unit in units)


def measure_nested(puzzle: str, max_links: int, depth: int) -> Tuple[bool, int, int, float]:
    """Emboite jusqu'a ``depth`` niveaux de chaines groupees.

    Chaque tour rejoue la grille d'origine avec les liens forts derives
    des extremites des chaines du tour precedent. Une solution compte
    seulement si la grille finale est valide (indices respectes,
    unites 1-9) : un lien derive mal fonde ne doit pas « resoudre ».
    """
    import time as _time

    started = _time.perf_counter()
    derived: Set[frozenset] = set()
    solver = GroupedAicSolver(puzzle, aic_max_links=max_links)
    trace = solver.solve()
    if solver.is_solved():
        return _grid_is_valid(puzzle, grid_to_string(solver.grid)), len(trace.steps), \
            sum(1 for s in trace.steps if s.rule == "aic"), _time.perf_counter() - started
    for _round in range(depth):
        new_derived = _chain_endpoints(trace.steps) - derived
        if not new_derived:
            break
        derived |= new_derived
        solver = NestedGroupedSolver(puzzle, aic_max_links=max_links,
                                     extra_strong=derived)
        trace = solver.solve()
        if solver.is_solved():
            return _grid_is_valid(puzzle, grid_to_string(solver.grid)), \
                len(trace.steps), \
                sum(1 for s in trace.steps if s.rule == "aic"), \
                _time.perf_counter() - started
    return False, len(trace.steps), \
        sum(1 for s in trace.steps if s.rule == "aic"), _time.perf_counter() - started


def measure_grouped(puzzle: str, max_links: int) -> Tuple[bool, int, int, float]:
    """Rejoue une grille avec les maillons groupes ; meme contrat que ``measure``."""
    solver = GroupedAicSolver(puzzle, aic_max_links=max_links)
    started = time.perf_counter()
    trace = solver.solve()
    seconds = time.perf_counter() - started
    aic_steps = sum(1 for step in trace.steps if step.rule == "aic")
    return solver.is_solved(), len(trace.steps), aic_steps, seconds


class Measurement(NamedTuple):
    corpus: str
    puzzle: str
    max_links: int
    solved: bool
    steps: int
    aic_steps: int
    seconds: float


def measure(puzzle: str, max_links: int) -> Tuple[bool, int, int, float]:
    """Rejoue une grille avec la borne AIC donnee ; rend (resolue, etapes, aic, temps)."""
    solver = AicBoundedSolver(puzzle, aic_max_links=max_links)
    started = time.perf_counter()
    trace = solver.solve()
    seconds = time.perf_counter() - started
    aic_steps = sum(1 for step in trace.steps if step.rule == "aic")
    return solver.is_solved(), len(trace.steps), aic_steps, seconds


def sweep(corpus_dir: Path, max_links: Sequence[int] = SWEEP) -> List[Measurement]:
    """Balaye les grilles residuelles pour chaque borne, dans l'ordre du balayage."""
    left, _total = residual(corpus_dir)
    results: List[Measurement] = []
    for corpus, puzzle in left:
        for links in max_links:
            solved, steps, aic_steps, seconds = measure(puzzle, links)
            results.append(Measurement(corpus, puzzle, links, solved, steps,
                                       aic_steps, seconds))
    return results


def sweep_nested(corpus_dir: Path, max_links: Sequence[int] = SWEEP,
                 depth: int = 2) -> List[Measurement]:
    """Balaye les grilles residuelles avec ``depth`` niveaux d'emboitement."""
    left, _total = residual(corpus_dir)
    results: List[Measurement] = []
    for corpus, puzzle in left:
        for links in max_links:
            solved, steps, aic_steps, seconds = measure_nested(puzzle, links, depth)
            results.append(Measurement(corpus, puzzle, links, solved, steps,
                                       aic_steps, seconds))
    return results


def sweep_grouped(corpus_dir: Path, max_links: Sequence[int] = SWEEP) -> List[Measurement]:
    """Balaye les grilles residuelles avec les maillons groupes."""
    left, _total = residual(corpus_dir)
    results: List[Measurement] = []
    for corpus, puzzle in left:
        for links in max_links:
            solved, steps, aic_steps, seconds = measure_grouped(puzzle, links)
            results.append(Measurement(corpus, puzzle, links, solved, steps,
                                       aic_steps, seconds))
    return results


def render_table(results: Sequence[Measurement]) -> str:
    """Table markdown : une ligne par grille, une colonne par borne."""
    by_puzzle: Dict[Tuple[str, str], Dict[int, Measurement]] = {}
    for row in results:
        by_puzzle.setdefault((row.corpus, row.puzzle), {})[row.max_links] = row
    links = sorted({row.max_links for row in results})
    head = ["| Corpus | Grille | " + " | ".join(f"{n} liens" for n in links) + " | Temps total |"]
    head.append("|---|---|" + "---:|" * len(links) + "---:|")
    lines = head
    for (corpus, puzzle), per_link in sorted(by_puzzle.items()):
        cells = []
        for n in links:
            row = per_link[n]
            cells.append("oui" if row.solved else "non")
        total = sum(per_link[n].seconds for n in links)
        lines.append(f"| {corpus} | `{puzzle}` | " + " | ".join(cells)
                     + f" | {total:.1f} s |")
    solved = {n: sum(1 for row in results if row.max_links == n and row.solved)
              for n in links}
    lines.append("")
    lines.append("Résolus par borne : " + ", ".join(
        f"{n} liens : {solved[n]}/{len(by_puzzle)}" for n in links) + ".")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Allonge la borne AIC (9, 11, 13, 15 liens) sur les "
                    "grilles residuelles de #26242, chantier 2.")
    parser.add_argument("--corpus-dir", type=Path, default=_SUDOKU / "Puzzles",
                        help="dossier des corpus (defaut : Sudoku/Puzzles)")
    parser.add_argument("--json", action="store_true",
                        help="sortie JSON au lieu de la table markdown")
    parser.add_argument("--write", type=Path, default=None,
                        help="ecrit la table dans ce fichier markdown")
    parser.add_argument("--grouped", action="store_true",
                        help="maillons groupes / presque verrouilles "
                             "(GroupedAicSolver) au lieu de la borne seule")
    parser.add_argument("--nested", action="store_true",
                        help="emboitement de chaines groupees (NestedGroupedSolver)")
    parser.add_argument("--nested-depth", type=int, default=2,
                        help="nombre de niveaux d'emboitement (--nested)")
    args = parser.parse_args(argv)
    if args.nested:
        results = sweep_nested(args.corpus_dir, depth=args.nested_depth)
    elif args.grouped:
        results = sweep_grouped(args.corpus_dir)
    else:
        results = sweep(args.corpus_dir)
    if args.json:
        print(json.dumps([row._asdict() for row in results], indent=1,
                         ensure_ascii=False))
    else:
        table = render_table(results)
        print(table)
        if args.write is not None:
            args.write.write_text(table + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
