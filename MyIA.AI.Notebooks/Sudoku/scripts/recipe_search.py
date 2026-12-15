"""Enumeration canonique des recettes du langage de #26242 (tranche 2 de #30417).

Le noyau ``recipe_kernel`` execute, applique et scelle une recette ; ce module
les **fabrique**. Trois etapes, chacune separable et mesurable seule :

1. ``enumerate_recipes`` engendre, dans une grammaire **declaree**, les recettes
   bien formees jusqu'a une longueur de motif donnee, une seule par classe
   d'isomorphisme (renommage des variables, ordre des predicats et des
   liants). Le decompte rendu est exact **sur cette grammaire** ; il ne dit
   rien de l'espace de toutes les recettes imaginables, et la grammaire est
   bornee expres -- les bornes sont dans ``Grammar`` pour que le chiffre
   publie soit reproductible et son perimetre lisible.
2. ``screen`` confronte chaque recette a l'oracle exact, sur les grilles ou
   elle s'applique, et rend son verdict : aucune liaison, sonore sans
   changement, sonore et utile, ou non sonore.
3. ``coverage`` mesure combien de grilles chaque jeu de recettes resout, ce
   qui donne le plancher de la courbe resolues/grilles contre le cout, la
   reference a laquelle se comparera l'evolution a budget egal (etape 3).

Un accelerateur accompagne ces trois etapes : ``eager_match`` filtre chaque
predicat des que ses variables sont liees, la ou le noyau attend la fin du
motif. Il rend **les memes liaisons dans le meme ordre** (c'est un test, pas
une hypothese), et ``solve_eager`` / ``audit_eager`` en derivent sans changer
un verdict ; sans lui, l'ecran de soundness sur quelques milliers de recettes
n'est pas mesurable.

Pourquoi une grammaire bornee : l'appariement d'un motif essaie jusqu'a
``27**u`` liaisons par grille et par recette (``u`` = liants d'unite), et le
cout croit avec le nombre de predicats. Une enumeration sans borne n'est pas
mesurable ; la borne est donc declaree, et la mesure dit ce qu'elle couvre.
"""
from __future__ import annotations

import hashlib
import itertools
from dataclasses import dataclass
from typing import Iterable, Iterator, Mapping, Sequence

import recipe_kernel as rk

__all__ = [
    "GRAMMAR",
    "CanonicalKey",
    "Grammar",
    "ScreenEntry",
    "audit_eager",
    "canonical_key",
    "coverage",
    "count_by_length",
    "eager_match",
    "enumerate_recipes",
    "recipe_length",
    "screen",
    "solve_eager",
]

#: Ordre canonique des liants d'unite : le symbole tranche entre deux unites.
UNIT_BINDERS_SORTED = ("B", "C", "L", "U")

#: Rang de chaque symbole de liant dans l'ordre canonique du motif
#: (unite, puis XS, puis VS, puis X, puis V).
_BINDER_RANK = {"B": 0, "C": 0, "L": 0, "U": 0, "XS": 1, "VS": 2, "X": 3, "V": 4}


@dataclass(frozen=True)
class Grammar:
    """Bornes declarees de l'espace de recettes enumere.

    Attributes
    ----------
    unit_symbols:
        Symboles de liant d'unite autorises. ``U`` couvre n'importe quelle
        unite ; ``L``, ``C`` et ``B`` la restreignent aux lignes, aux colonnes
        et aux blocs -- c'est ce qui permet de retrouver les transcriptions
        publiees, qui nomment le type de ligne.
    unit_binders_max:
        Nombre maximal de liants d'unite par motif (le cout d'appariement
        croit en ``27**u``).
    cell_binders_max, value_binders_max:
        Bornes des liants de case (``X``) et de valeur (``V``).
    binders_max, atoms_max:
        Bornes du nombre de liants et de predicats d'un motif.
    motif_max:
        Longueur maximale du motif, conclusion exclue (``score = longueur + 1``).
    card_bounds, spots_bounds:
        Bornes ``(lo, hi)`` essayees pour les deux predicats quantifies.
    """

    unit_symbols: tuple[str, ...] = UNIT_BINDERS_SORTED
    unit_binders_max: int = 2
    cell_binders_max: int = 2
    value_binders_max: int = 1
    binders_max: int = 3
    atoms_max: int = 3
    motif_max: int = 6
    card_bounds: tuple[tuple[int, int], ...] = ((1, 1), (2, 2), (2, 3), (3, 3), (2, 9))
    spots_bounds: tuple[tuple[int, int], ...] = ((1, 1), (2, 2), (2, 3), (3, 3), (2, 9))


#: Grammaire de reference des mesures de #30417.
GRAMMAR = Grammar()


# --------------------------------------------------------------------------- #
# 1. Cle canonique : une recette, une seule chaine par classe d'isomorphisme
# --------------------------------------------------------------------------- #

CanonicalKey = str


def recipe_length(recipe: rk.Recipe) -> int:
    """Longueur du motif ; le score de #26242 vaut ``longueur + 1``."""
    return len(recipe.motif)


def _atom_text(atom: rk.Atom, names: Mapping[str, str]) -> str:
    args = ",".join(names[arg] for arg in atom.args)
    bounds = f"[{atom.lo},{atom.hi}]" if atom.lo is not None else ""
    return f"{atom.pred}{bounds}({args})"


def _canonical_atom_args(atom: rk.Atom, names: Mapping[str, str]) -> list[str]:
    """Ordonne seulement les arguments interchangeables d'un predicat."""
    args = [names[arg] for arg in atom.args]
    if atom.pred in {"CARD", "SPOTS", "EQ", "SEES", "NOSEES"}:
        return sorted(args)
    if atom.pred == "EQ_ALIGNED":
        return sorted(args[:2]) + args[2:]
    return args


def canonical_key(recipe: rk.Recipe) -> CanonicalKey:
    """Identite d'une recette : renommage des variables et ordre canoniques.

    Les variables sont renommees ``v1, v2, ...`` dans l'ordre ou les **liants**
    les introduisent, les liants etant d'abord tries par rang puis par nom (la
    dependance ``XS -> unite`` est preservee : les unites ont le rang 0). Les
    predicats sont ensuite tries, leurs arguments symetriques remis en ordre.
    Deux recettes qui ne different que par le nom des variables, l'ordre des
    predicats ou l'ordre des arguments d'un predicat conjonctif ont donc la
    meme cle -- c'est l'isomorphisme que l'enumeration doit confondre.
    """
    binders = [term for term in recipe.motif if isinstance(term, rk.Binder)]
    atoms = [term for term in recipe.motif if isinstance(term, rk.Atom)]
    ordered = sorted(binders, key=lambda b: (_BINDER_RANK[b.symbol], b.symbol, b.names))
    names: dict[str, str] = {}
    binder_parts: list[str] = []
    for binder in ordered:
        for name in binder.names:
            names[name] = f"v{len(names) + 1}"
        unit = f"<{names[binder.unit]}>" if binder.unit else ""
        bound = ",".join(names[name] for name in binder.names)
        binder_parts.append(f"{binder.symbol}{unit}({bound})")
    atom_parts: list[str] = []
    for atom in atoms:
        bounds = f"[{atom.lo},{atom.hi}]" if atom.lo is not None else ""
        args = _canonical_atom_args(atom, names)
        atom_parts.append(f"{atom.pred}{bounds}({','.join(args)})")
    atom_parts.sort()

    conclusion = recipe.conclusion
    target = tuple(names.get(part, part) for part in conclusion.target)
    if conclusion.kind == "ELIM_U" and conclusion.target[0] == "aligned":
        target = ("aligned",) + tuple(sorted(target[1:]))
    value = tuple(names.get(part, part) for part in conclusion.value)
    exclude = tuple(names.get(part, part) for part in conclusion.exclude)
    if exclude[0] == "cells":
        exclude = ("cells",) + tuple(sorted(exclude[1:]))
    return (
        " ".join(binder_parts)
        + " | "
        + " ".join(atom_parts)
        + " => "
        + " ".join((conclusion.kind, ",".join(target), ",".join(value), ",".join(exclude)))
    )


# --------------------------------------------------------------------------- #
# 2. Grammaire : liants, predicats et conclusions engendres
# --------------------------------------------------------------------------- #

def _binder_patterns(grammar: Grammar) -> Iterator[tuple[rk.Binder, ...]]:
    """Suites canoniques de liants, dans l'ordre (unite, XS, VS, X, V).

    Un motif porte au plus un liant de valeurs -- ``V`` (une valeur) ou
    ``VS`` (deux valeurs, qui jouent le meme role dans les predicats) -- et
    ``XS`` n'existe que rattache a une unite deja liee.
    """
    for n_unit in range(grammar.unit_binders_max + 1):
        for symbols in itertools.combinations_with_replacement(
                grammar.unit_symbols, n_unit):
            units = tuple(
                rk.Binder(symbol, (f"u{index + 1}",))
                for index, symbol in enumerate(symbols)
            )
            xs_options: tuple[tuple[rk.Binder, ...], ...] = (
                ((),) + tuple(
                    (rk.Binder("XS", ("a1", "a2"), unit=unit.names[0]),)
                    for unit in units
                )
                if units else ((),)
            )
            for xs_extra in xs_options:
                for values in ((), (rk.Binder("V", ("v",)),),
                               (rk.Binder("VS", ("w1", "w2")),)):
                    for n_cell in range(grammar.cell_binders_max + 1):
                        cells = tuple(
                            rk.Binder("X", (f"x{index + 1}",))
                            for index in range(n_cell)
                        )
                        pattern = units + xs_extra + values + cells
                        if not 1 <= len(pattern) <= grammar.binders_max:
                            continue
                        if values and grammar.value_binders_max < 1:
                            continue
                        yield pattern


def _atom_candidates(pattern: Sequence[rk.Binder], grammar: Grammar) -> list[rk.Atom]:
    """Predicats constructibles sur les variables d'un motif de liants."""
    units = [name for binder in pattern if binder.symbol in grammar.unit_symbols
             for name in binder.names]
    cells = [name for binder in pattern if binder.symbol in {"X", "XS"}
             for name in binder.names]
    values = [name for binder in pattern if binder.symbol in {"V", "VS"}
              for name in binder.names]

    found: list[rk.Atom] = []
    for value in values:
        for unit in units:
            for lo, hi in grammar.spots_bounds:
                found.append(rk.Atom("SPOTS", (unit, value), lo, hi))
            found.append(rk.Atom("ONLY", (unit, value)))
        for index, first in enumerate(units):
            for second in units[index + 1:]:
                for lo, hi in grammar.spots_bounds:
                    found.append(rk.Atom("SPOTS", (first, second, value), lo, hi))
                found.append(rk.Atom("EQ_ALIGNED", (first, second, value)))
        for outer in units:
            for inner in units:
                if outer != inner:
                    found.append(rk.Atom("IN", (outer, value, inner)))
    for cell in cells:
        for lo, hi in grammar.card_bounds:
            found.append(rk.Atom("CARD", (cell,), lo, hi))
    for index, first in enumerate(cells):
        for second in cells[index + 1:]:
            for lo, hi in grammar.card_bounds:
                found.append(rk.Atom("CARD", (first, second), lo, hi))
            found.append(rk.Atom("EQ", (first, second)))
            found.append(rk.Atom("SEES", (first, second)))
            found.append(rk.Atom("SEES", (second, first)))
            found.append(rk.Atom("NOSEES", (first, second)))
            found.append(rk.Atom("NOSEES", (second, first)))

    identity = {name: name for name in units + cells + values}
    unique: dict[str, rk.Atom] = {}
    for atom in found:
        unique.setdefault(_atom_text(atom, identity), atom)
    return [unique[key] for key in sorted(unique)]


def _conclusions(pattern: Sequence[rk.Binder], grammar: Grammar) -> list[rk.Conclusion]:
    """Conclusions constructibles sur les variables d'un motif de liants."""
    units = [name for binder in pattern if binder.symbol in grammar.unit_symbols
             for name in binder.names]
    singles = [name for binder in pattern if binder.symbol == "X" for name in binder.names]
    pairs = [binder.names for binder in pattern if binder.symbol == "XS"]
    values = [name for binder in pattern if binder.symbol in {"V", "VS"}
              for name in binder.names]

    found: list[rk.Conclusion] = []
    for cell in singles:
        found.append(rk.Conclusion("PLACE", ("sole", cell)))
    for unit in units:
        for value in values:
            found.append(rk.Conclusion("PLACE", ("spot", unit, value)))
    for cell in singles:
        for value in values:
            found.append(rk.Conclusion("PLACE", ("cell", cell), ("value", value)))
            found.append(rk.Conclusion("ELIM", ("cell", cell), ("value", value)))
    for unit in units:
        for value in values:
            found.append(rk.Conclusion("ELIM_U", ("unit", unit), ("value", value)))
            for other in units:
                if other != unit:
                    found.append(rk.Conclusion(
                        "ELIM_U", ("unit", unit), ("value", value), ("unit", other)))
        for pair in pairs:
            found.append(rk.Conclusion(
                "ELIM_U", ("unit", unit), ("cands", pair[0]), ("cells", *pair)))
    for index, first in enumerate(units):
        for second in units[index + 1:]:
            for value in values:
                found.append(rk.Conclusion(
                    "ELIM_U", ("aligned", first, second), ("value", value)))
    return found


def _name_for(key: CanonicalKey) -> str:
    return "r" + hashlib.sha1(key.encode("utf-8")).hexdigest()[:10]


def enumerate_recipes(max_length: int | None = None,
                      grammar: Grammar = GRAMMAR) -> list[rk.Recipe]:
    """Toutes les recettes bien formees de la grammaire, une par isomorphisme.

    Les recettes sont rendues dans l'ordre de generation (liants, puis nombre
    de predicats, puis predicats en ordre lexicographique, puis conclusion),
    ce qui rend deux appels identiques. ``max_length`` reduit la longueur de
    motif ; il ne peut pas l'augmenter au-dela de ``grammar.motif_max``.
    """
    ceiling = grammar.motif_max if max_length is None else min(max_length, grammar.motif_max)
    recipes: dict[CanonicalKey, rk.Recipe] = {}
    for pattern in _binder_patterns(grammar):
        candidates = _atom_candidates(pattern, grammar)
        for n_atoms in range(1, grammar.atoms_max + 1):
            if len(pattern) + n_atoms > ceiling:
                continue
            for atoms in itertools.combinations(candidates, n_atoms):
                motif = tuple(pattern) + atoms
                for conclusion in _conclusions(pattern, grammar):
                    recipe = rk.Recipe("", motif, conclusion)
                    try:
                        recipe.validate()
                    except rk.RecipeError:
                        continue
                    key = canonical_key(recipe)
                    if key in recipes:
                        continue
                    recipes[key] = rk.Recipe(_name_for(key), motif, conclusion)
    return list(recipes.values())


def count_by_length(recipes: Iterable[rk.Recipe]) -> dict[int, int]:
    """Nombre de recettes par longueur de motif, longueurs croissantes."""
    counts: dict[int, int] = {}
    for recipe in recipes:
        counts[len(recipe.motif)] = counts.get(len(recipe.motif), 0) + 1
    return {length: counts[length] for length in sorted(counts)}


# --------------------------------------------------------------------------- #
# 3. Appariement eager : memes liaisons, filtrees plus tot
# --------------------------------------------------------------------------- #

def eager_match(recipe: rk.Recipe, state: rk.State) -> Iterator[rk.Binding]:
    """Meme suite de liaisons que ``recipe_kernel.match``, en filtrant plus tot.

    Le noyau evalue un predicat quand la lecture du motif l'atteint, donc
    apres **tous** les liants : un motif a deux unites essaie ``27**2``
    liaisons avant le premier test. Ici, chaque predicat est evalue des que
    ses variables sont liees -- l'ensemble des liaisons rendues et leur ordre
    sont ceux du noyau (un test vrai plus tot n'ecarte que des liaisons
    qui echouaient de toute facon) ; seule la taille de l'arbre explore
    change. Les domaines et les evaluateurs sont ceux du noyau (``_domain``,
    ``_holds``) : la parite avec ``match`` est un test, pas une hypothese.
    """
    recipe.validate()
    terms = recipe.motif
    atoms = [(index, term) for index, term in enumerate(terms)
             if isinstance(term, rk.Atom)]
    binding: rk.Binding = {}
    checked: set[int] = set()

    def walk(index: int) -> Iterator[rk.Binding]:
        if index == len(terms):
            yield dict(binding)
            return
        term = terms[index]
        if isinstance(term, rk.Atom):
            already = index in checked
            if already or rk._holds(term, binding, state):
                if not already:
                    checked.add(index)
                yield from walk(index + 1)
                if not already:
                    checked.discard(index)
            return
        for values in rk._domain(term, binding, state):
            for name, value in zip(term.names, values):
                binding[name] = value
            fresh: list[int] = []
            held = True
            for atom_index, atom in atoms:
                if atom_index < index or atom_index in checked:
                    continue
                if not all(arg in binding for arg in atom.args):
                    continue
                fresh.append(atom_index)
                if not rk._holds(atom, binding, state):
                    held = False
                    break
            if held:
                checked.update(fresh)
                yield from walk(index + 1)
                checked.difference_update(fresh)
        for name in term.names:
            binding.pop(name, None)

    yield from walk(0)


def _first_progress(recipe: rk.Recipe, state: rk.State) -> rk.Inference | None:
    """Premiere liaison dont la conclusion change l'etat, comme le noyau."""
    for binding in eager_match(recipe, state):
        inference = rk.apply_recipe(recipe, state, binding)
        if inference.changed:
            return inference
    return None


def solve_eager(state: rk.State, recipes: Sequence[rk.Recipe],
                max_steps: int = 200) -> rk.SolveResult:
    """``recipe_kernel.solve`` avec l'appariement eager (meme boucle)."""
    steps: list[rk.Inference] = []
    while not state.is_solved() and len(steps) < max_steps:
        for recipe in recipes:
            inference = _first_progress(recipe, state)
            if inference is not None:
                steps.append(inference)
                break
        else:
            return rk.SolveResult(False, True, steps, state)
    return rk.SolveResult(state.is_solved(), not state.is_solved(), steps, state)


def audit_eager(recipe: rk.Recipe, puzzles: Iterable[str],
                solutions: Mapping[str, Sequence[int]],
                max_steps: int = 200) -> list[rk.AuditVerdict]:
    """``recipe_kernel.audit_recipe`` avec l'appariement eager (meme verdict)."""
    verdicts: list[rk.AuditVerdict] = []
    for puzzle in puzzles:
        solution = solutions[puzzle]
        state = rk.State.from_puzzle(puzzle)
        steps = eliminations = placements = 0
        status = "NO_MATCH"
        detail = ""
        while steps < max_steps:
            applied = _first_progress(recipe, state)
            if applied is None:
                break
            steps += 1
            faulty = [
                (cell, value) for cell, value in applied.eliminations
                if solution[cell] == value
            ] + [
                (cell, value) for cell, value in applied.placements
                if solution[cell] != value
            ]
            eliminations += len(applied.eliminations)
            placements += len(applied.placements)
            status = "SOUND"
            if faulty:
                status = "UNSOUND"
                detail = f"etape {steps}: {faulty[:3]}"
                break
        verdicts.append(rk.AuditVerdict(
            recipe=recipe.name, grid=puzzle, status=status, steps=steps,
            eliminations=eliminations, placements=placements, detail=detail,
        ))
    return verdicts


# --------------------------------------------------------------------------- #
# 4. Ecran de soundness et couverture
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class ScreenEntry:
    """Verdict d'une recette confrontee a l'oracle sur un echantillon.

    Attributes
    ----------
    recipe:
        La recette auditee.
    status:
        ``no_match`` (aucune liaison sur l'echantillon), ``sound_idle``
        (liaisons, mais aucun changement), ``sound_useful`` (au moins une
        elimination ou un placement, aucun ``UNSOUND``) ou ``unsound`` (au
        moins un ``UNSOUND`` -- la recette est fausse et ne doit pas entrer
        dans un jeu).
    grids, eliminations, placements:
        Comptes cumules sur l'echantillon.
    """

    recipe: rk.Recipe
    status: str
    grids: int = 0
    eliminations: int = 0
    placements: int = 0

    @property
    def usable(self) -> bool:
        return self.status == "sound_useful"


def _solution_table(sample: Sequence[str], solutions: Mapping[str, Sequence[int]]
                    ) -> dict[str, Sequence[int]]:
    """Sous-table des solutions de l'echantillon ; une absente est une erreur."""
    missing = [puzzle for puzzle in sample if puzzle not in solutions]
    if missing:
        raise rk.RecipeError(f"solution absente pour {len(missing)} grille(s)")
    return {puzzle: solutions[puzzle] for puzzle in sample}


def screen(recipes: Iterable[rk.Recipe], puzzles: Sequence[str],
           solutions: Mapping[str, Sequence[int]], *,
           sample_rate: int = 1, grids_per_recipe: int | None = None,
           max_steps: int = 60, fire_first: bool = True) -> list[ScreenEntry]:
    """Verdict de soundness de chaque recette, contre l'oracle exact.

    L'echantillon est ``puzzles[::sample_rate]``, borne a ``grids_per_recipe``
    grilles par recette. ``fire_first`` ecarte une recette des qu'aucune
    grille de l'echantillon ne la fait reagir : l'appariement seul est
    beaucoup moins couteux qu'un audit complet, et une recette qui ne mord
    nulle part n'a pas de verdict de soundness a rendre (``no_match``, et le
    module le dit plutot que de l'appeler sonore).
    """
    sample = list(puzzles[::sample_rate])
    if grids_per_recipe is not None:
        sample = sample[:grids_per_recipe]
    entry_solutions = _solution_table(sample, solutions)
    states = [rk.State.from_puzzle(puzzle) for puzzle in sample] if fire_first else []

    entries: list[ScreenEntry] = []
    for recipe in recipes:
        if fire_first and not any(next(eager_match(recipe, state), None) for state in states):
            entries.append(ScreenEntry(recipe, "no_match"))
            continue
        verdicts = audit_eager(recipe, sample, entry_solutions, max_steps=max_steps)
        unsound = sum(1 for verdict in verdicts if verdict.status == "UNSOUND")
        if unsound:
            entries.append(ScreenEntry(
                recipe, "unsound", grids=len(verdicts),
                eliminations=sum(verdict.eliminations for verdict in verdicts),
                placements=sum(verdict.placements for verdict in verdicts)))
            continue
        eliminations = sum(verdict.eliminations for verdict in verdicts)
        placements = sum(verdict.placements for verdict in verdicts)
        status = "sound_useful" if (eliminations or placements) else "sound_idle"
        entries.append(ScreenEntry(recipe, status, grids=len(verdicts),
                                   eliminations=eliminations, placements=placements))
    return entries


def coverage(recipe_sets: Sequence[Sequence[rk.Recipe]], puzzles: Sequence[str],
             max_steps: int = 200) -> list[int]:
    """Grilles resolues par chaque jeu de recettes, dans l'ordre fourni.

    Un jeu se compose d'un ``RecipeSet`` (qui valide chaque recette) et d'un
    ``solve`` par grille : ``solved`` est le resultat, ``stalled`` aussi -- une
    grille non resolue n'est pas une erreur. Les jeux sont mesures dans
    l'ordre donne, ce qui permet de tracer la couverture contre un seuil de
    cout croissant.
    """
    counts: list[int] = []
    for recipes in recipe_sets:
        recipe_set = rk.RecipeSet(recipes)
        solved = 0
        for puzzle in puzzles:
            if solve_eager(rk.State.from_puzzle(puzzle), recipe_set,
                           max_steps=max_steps).solved:
                solved += 1
        counts.append(solved)
    return counts
