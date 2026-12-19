"""Evolution MGS des recettes, a budget d'evaluations egal (#30417, tranche 3).

Le plan de #30417 (section 5, point 3) demande « evolution MGS sur la meme
fonction objectif, a budget d'evaluations egal ». Ce module porte cette
evolution : un algorithme genetique qui fabrique des recettes dans la grammaire
declaree de la tranche 2 (``recipe_search``), les evalue avec **le meme** ecran
de soundness (``recipe_search.screen``, oracle exact ``dlx_certificates``), et
se compare au plancher de l'enumeration canonique consomme a plafond egal (le
meme plafond de budget des deux cotes ; l'evolution converge plus tot, ce qui
est mesure et rapporte par graine dans le body de la PR).

Choix du moteur, tranche par l'issue (gateway vs portage)
---------------------------------------------------------
Le **gateway** TSP (``Search/Part4-Metaheuristics/mgs_tsp_core.py`` et son
driver) ne peut pas etre invoque : son contrat valide des corps JSON de villes
(coordonnees x/y) et son fitness est la longueur d'un tour sur des permutations.
Le genotype ici est une recette structuree (liants, predicats, conclusion) dont
la fitness est un verdict d'ecran contre l'oracle exact -- aucune surface
d'evaluation commune. Aucun binding Python de MetaGeneticSharp n'existe (c'est
declare dans le docstring de ``mgs_tsp_core`` lui-meme).

Le **portage** est donc retenu : les memes operateurs que le coeur Python du
carnet MGS-07 (lui-meme portage des primitives MetaGeneticSharp enseignees en
MGS-20/21), memes probabilites par defaut (croisement 0.75, mutation 0.1), meme
structure (selection elitiste par appariement adjacent, reinsertion elitiste par
fitness, modele insulaire avec migration statique en anneau). Ce qui change est
la **representation** du genome -- exactement la question que MGS-21 pose.

Les cinq questions de ``organ-first-implementation``, par ecrit :

1. *Quelle serie possede la semantique metaheuristique ?* -- ``Search/Part4-
   Metaheuristics`` : le sous-module ``MetaGeneticSharp`` et son portage Python
   ``mgs_tsp_core.py``.
2. *Peut-on invoquer son module reel ?* -- Non : contrat TSP borne aux
   permutations a fitness euclidienne (ci-dessus), et pas de binding Python du
   sous-module C#.
3. *Que faut-il exporter de la serie source ?* -- Rien pour cette tranche : les
   operateurs sont portes structurellement (meme ordre de tirages, memes
   constantes). Si la serie Search exporte un jour un moteur agnostique au
   genotype, ce module deviendra son consommateur ; c'est un suivi, pas un
   geste d'ici.
4. *Quel temoin negatif le moteur reel fournit-il ?* -- Aucun disponible en
   Python pour ce genotype. Le temoin du portage est la reproductibilite seeded
   **interne** (deux runs, meme graine, meme resultat) -- la meme portee de
   parite que ``mgs_tsp_core`` declare (pas de parite bit-a-bit cross-langage
   avec le RNG FastRandom de GeneticSharp).
5. *Quelle serie verifie independamment le resultat ?* -- La serie Sudoku :
   l'oracle exact (``dlx_certificates.solve_certificate``) et l'ecran de la
   tranche 2. L'evolution ne juge jamais la correction d'une recette ; seul
   l'ecran le fait, exactement comme dans l'enumeration.

Le genotype
-----------
Un individu est un ``Genotype`` a longueur fixe : un indice de motif de liants
(table ``PATTERNS``), un tuple d'indices de predicats (table ``ATOMS`` par
motif, ``-1`` = absent, indices distincts) et un indice de conclusion (table
``CONCLUSIONS`` par motif). Les tables sont construites **depuis** la grammaire
declaree (``recipe_search._binder_patterns`` / ``_atom_candidates`` /
``_conclusions``, consommees telles quelles -- la grammaire n'est pas
reecrite). Le decodage rend une ``rk.Recipe`` valide ou ``None`` : un motif hors
longueur, des indices en double ou hors table, une conclusion hors table ou une
recette que ``validate`` refuse sont des individus invalides (rang -1, ils
crevent naturellement).

Le budget, et sa symetrie avec l'enumeration
--------------------------------------------
**Une evaluation = un screen d'une recette distincte** sur l'echantillon declare
(memes parametres que le plancher : ``sample_rate``, ``grids_per_recipe``,
``max_steps``, ``fire_first``). Le cache par cle canonique ne facture qu'une
fois chaque recette ; l'enumeration canonique ecreme egalement chaque recette
une seule fois (ses cles sont uniques), donc les deux recherches depensent le
budget de la meme facon : un nombre egal de recettes confrontees a l'oracle.

La mesure de couverture (``recipe_search.coverage``, grilles resolues sur le
corpus) est l'outil de comparaison, pas du budget : elle est declaree separes
des evaluations ``k``, identique pour les deux recherches, et mesuree sur le jeu
de recettes utiles accumule (rang ``sound_useful``) a la fin du budget.

La courbe budget/ couverture (tranche 4)
---------------------------------------
``budget_curve`` relance les deux recherches pour chaque plafond ``k`` declare,
avec la meme graine et les memes parametres a chaque point. L'axe horizontal est
le plafond demande ; le compte reel de recettes distinctes evaluees reste affiche
separement car une evolution peut s'arreter avant son plafond. La couverture est
celle du jeu de recettes ``sound_useful`` cumule par chaque run, sur le meme
corpus et par le meme solveur. Un point n'est donc ni le meilleur individuel ni
une estimation lisse : il publie le resultat observe de chaque recherche seedee.

Ce que le module ne fait pas (declare)
--------------------------------------
- Il ne juge pas la correction : tout verdict de soundness vient de l'ecran de
  la tranche 2, contre l'oracle exact.
- Il ne fait pas de parite cross-langage avec MetaGeneticSharp (see plus haut).
- La piste AlexNot est suivie dans #30948, mais ne demontre pas la confrontation
  a un moteur ILP de SL-06 sur ce langage et ce meme oracle ; cette comparaison
  reste a faire. Les moteurs de SL-06 sont presentes sur des taches Prolog distinctes.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Mapping, Sequence

import recipe_kernel as rk
import recipe_search as rs

__all__ = [
    "ALLOWED_ALGORITHMS",
    "DEFAULT_CROSSOVER_PROB",
    "DEFAULT_MUTATION_PROB",
    "DEFAULT_SEED",
    "INVALID_FITNESS",
    "Evaluator",
    "Fitness",
    "GeneTables",
    "Genotype",
    "build_tables",
    "budget_curve",
    "compare",
    "crossover",
    "decode",
    "evolve",
    "mutate",
    "random_genotype",
    "reference_enumeration",
]

#: Algorithmes servis, meme enumeration que le coeur TSP (panmictique ou iles).
ALLOWED_ALGORITHMS = ("ga", "islands")

#: Probabilites par defaut, meme valeur que ``mgs_tsp_core`` (cf.
#: MetaGeneticAlgorithm.cs) : le portage garde les constantes du moteur.
DEFAULT_CROSSOVER_PROB = 0.75
DEFAULT_MUTATION_PROB = 0.1

#: Graine par defaut, meme valeur que le contrat TSP.
DEFAULT_SEED = 42

#: Marqueur « pas de predicat a ce slot » du genotype a longueur fixe.
_ABSENT = -1

#: Rang de chaque verdict d'ecran, du pire au meilleur ; un individu introuvable
#: (decodage refuse) passe sous ``unsound``.
_RANK_BY_STATUS: Mapping[str, int] = {
    "sound_useful": 3,
    "sound_idle": 2,
    "no_match": 1,
    "unsound": 0,
}
_INVALID_RANK = -1


# --------------------------------------------------------------------------- #
# 1. Tables de genes : la grammaire declaree, indexee
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class GeneTables:
    """Tables indexees de la grammaire : motifs, predicats, conclusions.

    Attributes
    ----------
    patterns:
        Sequences de liants, dans l'ordre de generation de ``recipe_search``.
    atoms:
        Par motif, les predicats constructibles ( meme ordre ).
    conclusions:
        Par motif, les conclusions constructibles ( meme ordre ).
    usable:
        Indices des motifs dont les tables ``atoms`` et ``conclusions`` sont
        toutes deux non vides : seuls ces motifs peuvent former un individu.
    """

    patterns: tuple[tuple[rk.Binder, ...], ...]
    atoms: tuple[tuple[rk.Atom, ...], ...]
    conclusions: tuple[tuple[rk.Conclusion, ...], ...]
    usable: tuple[int, ...]


def build_tables(grammar: rs.Grammar = rs.GRAMMAR) -> GeneTables:
    """Indexe la grammaire declaree ; meme ordre que ``enumerate_recipes``.

    Les trois generateurs de ``recipe_search`` sont consumes tels quels : la
    grammaire de la tranche 2 est la source, ce module ne la reecrit pas.
    """
    patterns = tuple(rs._binder_patterns(grammar))
    atoms = tuple(tuple(rs._atom_candidates(pattern, grammar)) for pattern in patterns)
    conclusions = tuple(
        tuple(rs._conclusions(pattern, grammar)) for pattern in patterns
    )
    usable = tuple(
        index for index in range(len(patterns))
        if atoms[index] and conclusions[index]
    )
    return GeneTables(patterns, atoms, conclusions, usable)


# --------------------------------------------------------------------------- #
# 2. Genotype : encodage a longueur fixe, decodage vers une recette
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class Genotype:
    """Individu : (motif, predicats, conclusion), indices dans les tables.

    ``atoms`` a exactement ``grammar.atoms_max`` slots ; ``-1`` = slot absent.
    Les indices distincts sont une condition de validite (un predicat en double
    n'est pas une combination, comme dans l'enumeration).
    """

    pattern: int
    atoms: tuple[int, ...]
    conclusion: int


def random_genotype(rng: random.Random, tables: GeneTables,
                    grammar: rs.Grammar = rs.GRAMMAR) -> Genotype:
    """Individu initial : motif usable, predicats tires sans repetition."""
    if not tables.usable:
        raise ValueError("grammaire sans motif usable (tables vides)")
    pattern = rng.choice(tables.usable)
    table = tables.atoms[pattern]
    n_atoms = rng.randint(1, min(grammar.atoms_max, len(table)))
    atoms: list[int] = [-1] * grammar.atoms_max
    for slot, index in enumerate(rng.sample(range(len(table)), n_atoms)):
        atoms[slot] = index
    return Genotype(pattern, tuple(atoms),
                    rng.randrange(len(tables.conclusions[pattern])))


def decode(genotype: Genotype, tables: GeneTables,
           grammar: rs.Grammar = rs.GRAMMAR) -> rk.Recipe | None:
    """Le genotype en recette valide, ou ``None`` s'il est mal forme.

    Refus : motif ou conclusion hors table, slots de predicats en double ou
    hors table, motif vide, longueur au-dela de ``grammar.motif_max``, et toute
    recette que ``Recipe.validate`` refuse. Le nom rend est celui de
    l'enumeration canonique (``_name_for`` de la cle) : deux recettes
    isomorphes portent le meme nom dans les deux recherches.
    """
    pattern = genotype.pattern
    if not 0 <= pattern < len(tables.patterns):
        return None
    atom_table = tables.atoms[pattern]
    indices = [index for index in genotype.atoms if index != _ABSENT]
    if not indices or len(set(indices)) != len(indices):
        return None
    if any(not 0 <= index < len(atom_table) for index in indices):
        return None
    if len(indices) > grammar.atoms_max:
        return None
    conclusion_table = tables.conclusions[pattern]
    if not 0 <= genotype.conclusion < len(conclusion_table):
        return None
    motif = tables.patterns[pattern] + tuple(atom_table[index] for index in indices)
    if len(motif) > grammar.motif_max:
        return None
    recipe = rk.Recipe("", motif, conclusion_table[genotype.conclusion])
    try:
        recipe.validate()
    except rk.RecipeError:
        return None
    key = rs.canonical_key(recipe)
    return rk.Recipe(rs._name_for(key), motif, conclusion_table[genotype.conclusion])


def _repair(genotype: Genotype, tables: GeneTables, rng: random.Random) -> Genotype:
    """Remet un genotype dans les bornes apres croisement ou mutation.

    Un indice hors de la table du motif (le motif a pu changer) est retire ;
    une conclusion hors table est retiree. Un motif sans table de predicats ou
    de conclusions (motif unusable de la grammaire) est remplace par un motif
    usable tire au hasard. Les doublons ne sont pas repairs ici : le decodage
    les refuse, et l'evolution ecreme les individus invalides.
    """
    pattern = genotype.pattern
    if not 0 <= pattern < len(tables.patterns):
        pattern = rng.choice(tables.usable)
    if not tables.atoms[pattern] or not tables.conclusions[pattern]:
        pattern = rng.choice(tables.usable)
    atom_table = tables.atoms[pattern]
    atoms: list[int] = []
    for value in genotype.atoms:
        if value == _ABSENT:
            atoms.append(_ABSENT)
        elif 0 <= value < len(atom_table):
            atoms.append(value)
        else:
            atoms.append(rng.randrange(len(atom_table)))
    conclusion = genotype.conclusion
    if not 0 <= conclusion < len(tables.conclusions[pattern]):
        conclusion = rng.randrange(len(tables.conclusions[pattern]))
    return Genotype(pattern, tuple(atoms), conclusion)


def crossover(left: Genotype, right: Genotype, rng: random.Random,
              tables: GeneTables) -> Genotype:
    """Croisement uniformaire slot a slot, puis remise dans les bornes.

    Meme probabilite de tirage par slot que le croisement d'un genome a genes
    alignes ; le motif est herite de l'un ou l'autre parent, les predicats et
    la conclusion melanges.
    """
    genotype = Genotype(
        pattern=left.pattern if rng.random() < 0.5 else right.pattern,
        atoms=tuple(
            left.atoms[slot] if rng.random() < 0.5 else right.atoms[slot]
            for slot in range(len(left.atoms))
        ),
        conclusion=left.conclusion if rng.random() < 0.5 else right.conclusion,
    )
    return _repair(genotype, tables, rng)


def mutate(genotype: Genotype, tables: GeneTables, rng: random.Random,
           grammar: rs.Grammar = rs.GRAMMAR) -> Genotype:
    """Mutation d'un slot : motif, un predicat (ou son absence) ou conclusion.

    Le type de mutation est tire ; le resultat est remis dans les bornes.
    """
    choice = rng.random()
    if choice < 0.25:
        genotype = Genotype(rng.choice(tables.usable),
                            genotype.atoms, genotype.conclusion)
    elif choice < 0.90:
        slot = rng.randrange(len(genotype.atoms))
        atoms = list(genotype.atoms)
        if rng.random() < 0.25:
            atoms[slot] = _ABSENT
        else:
            atoms[slot] = rng.randrange(len(tables.atoms[genotype.pattern]))
        genotype = Genotype(genotype.pattern, tuple(atoms), genotype.conclusion)
    else:
        genotype = Genotype(
            genotype.pattern, genotype.atoms,
            rng.randrange(len(tables.conclusions[genotype.pattern])),
        )
    return _repair(genotype, tables, rng)


# --------------------------------------------------------------------------- #
# 3. Fitness : l'ecran de soundness comme fonction objectif
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class Fitness:
    """Verdict d'ecran d'une recette, ordonne du pire au meilleur.

    Attributes
    ----------
    rank:
        ``-1`` invalide (decodage refuse), ``0`` ``unsound``, ``1`` ``no_match``,
        ``2`` ``sound_idle``, ``3`` ``sound_useful``.
    grids, eliminations, placements:
        Comptes cumules de l'ecran sur l'echantillon.
    """

    rank: int
    grids: int = 0
    eliminations: int = 0
    placements: int = 0

    @property
    def sort_key(self) -> tuple[int, int, int]:
        """Ordre de l'evolution : rang, puis grilles touchees, puis effet."""
        return (self.rank, self.grids, self.eliminations + self.placements)


INVALID_FITNESS = Fitness(_INVALID_RANK)


class Evaluator:
    """L'ecran de soundness (tranche 2) comme fonction objectif, a budget.

    Une evaluation = un ``screen`` d'une recette **distincte** (cle canonique).
    Le cache ne facture qu'une fois chaque recette, symetriquement a
    l'enumeration canonique dont les cles sont uniques.
    """

    def __init__(self, puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
                 budget: int, *, tables: GeneTables,
                 grammar: rs.Grammar = rs.GRAMMAR, sample_rate: int = 1,
                 grids_per_recipe: int | None = None, max_steps: int = 60,
                 fire_first: bool = True) -> None:
        if budget < 0:
            raise ValueError("budget negatif")
        self.tables = tables
        self.grammar = grammar
        sample = list(puzzles[::sample_rate])
        if grids_per_recipe is not None:
            sample = sample[:grids_per_recipe]
        self.sample = sample
        missing = [puzzle for puzzle in sample if puzzle not in solutions]
        if missing:
            raise rk.RecipeError(
                f"solution absente pour {len(missing)} grille(s) de l'echantillon")
        self.solutions = {puzzle: solutions[puzzle] for puzzle in sample}
        self.budget = budget
        self.evaluations = 0
        self.max_steps = max_steps
        self.fire_first = fire_first
        self._cache: dict[str, tuple[Fitness, rk.Recipe]] = {}

    @property
    def remaining(self) -> int:
        """Evaluations encore autorisees par le budget."""
        return self.budget - self.evaluations

    def screened(self) -> dict[str, tuple[Fitness, rk.Recipe]]:
        """Copie du cache : cle -> (fitness, recette), ordre d'insertion."""
        return dict(self._cache)

    def useful(self) -> list[rk.Recipe]:
        """Les recettes ``sound_useful`` ecranteees, ordre de decouverte."""
        return [recipe for fitness, recipe in self._cache.values()
                if fitness.rank == _RANK_BY_STATUS["sound_useful"]]

    def fitness_of_recipe(self, recipe: rk.Recipe) -> Fitness:
        """Ecreme une recette distincte ; leve si le budget est epuise."""
        key = rs.canonical_key(recipe)
        cached = self._cache.get(key)
        if cached is not None:
            return cached[0]
        if self.remaining <= 0:
            raise ValueError("budget d'evaluations epuise")
        entries = rs.screen([recipe], self.sample, self.solutions,
                            max_steps=self.max_steps, fire_first=self.fire_first)
        entry = entries[0]
        self.evaluations += 1
        fitness = Fitness(_RANK_BY_STATUS[entry.status], entry.grids,
                          entry.eliminations, entry.placements)
        self._cache[key] = (fitness, recipe)
        return fitness

    def fitness(self, genotype: Genotype) -> Fitness:
        """Fitness d'un genotype ; ``INVALID_FITNESS`` si le decodage refuse."""
        recipe = decode(genotype, self.tables, self.grammar)
        if recipe is None:
            return INVALID_FITNESS
        return self.fitness_of_recipe(recipe)


# --------------------------------------------------------------------------- #
# 4. Operateurs d'une generation (meme structure que le coeur TSP)
# --------------------------------------------------------------------------- #

def _generation(population: list[tuple[Genotype, Fitness]],
                evaluator: Evaluator, rng: random.Random, tables: GeneTables,
                grammar: rs.Grammar, crossover_prob: float,
                mutation_prob: float) -> list[tuple[Genotype, Fitness]]:
    """Une generation : selection elitiste -> croisement -> mutation -> reinsertion.

    Meme structure que ``mgs_tsp_core._evolve_island`` : tri par fitness pour
    apparier les meilleurs adjacentement, croisement par paires avec test de
    probabilite, mutation par index, reinsertion elitiste par fitness sur
    parents + progéniture. La fitness ici est un maximum (rang d'ecran), la
    longueur d'un tour un minimum : l'ordre de tri est inverse, le reste est
    le meme.
    """
    size = len(population)
    if size == 0:
        return []
    ordered = sorted(population, key=lambda item: item[1].sort_key, reverse=True)
    parents = [genotype for genotype, _ in ordered]

    offspring: list[Genotype] = []
    index = 0
    while index + 1 < len(parents):
        if rng.random() <= crossover_prob:
            offspring.append(crossover(parents[index], parents[index + 1], rng, tables))
            offspring.append(crossover(parents[index + 1], parents[index], rng, tables))
        else:
            offspring.append(parents[index])
            offspring.append(parents[index + 1])
        index += 2
    if len(parents) % 2 == 1:
        offspring.append(parents[-1])

    for slot in range(len(offspring)):
        if rng.random() <= mutation_prob:
            offspring[slot] = mutate(offspring[slot], tables, rng, grammar)

    evaluated: list[tuple[Genotype, Fitness]] = []
    for genotype in offspring:
        if evaluator.remaining <= 0:
            break
        evaluated.append((genotype, evaluator.fitness(genotype)))

    combined = list(population) + evaluated
    return sorted(combined, key=lambda item: item[1].sort_key, reverse=True)[:size]


def _migrate_islands(islands: list[list[tuple[Genotype, Fitness]]],
                     evaluator: Evaluator) -> list[list[tuple[Genotype, Fitness]]]:
    """Migration statique en anneau : le meilleur de chaque ile remplace le pire
    de l'ile suivante -- meme geste que ``mgs_tsp_core._migrate_static``, ou la
    distance est remplacee par le rang d'ecran."""
    count = len(islands)
    emigrants: list[Genotype | None] = []
    for island in islands:
        if not island:
            emigrants.append(None)
            continue
        best = max(island, key=lambda item: item[1].sort_key)
        emigrants.append(best[0])
    moved = [[(genotype, fitness) for genotype, fitness in island]
             for island in islands]
    for index in range(count):
        emigrant = emigrants[index]
        if emigrant is None:
            continue
        target = (index + 1) % count
        if not moved[target]:
            continue
        worst = min(range(len(moved[target])),
                    key=lambda slot: moved[target][slot][1].sort_key)
        moved[target][worst] = (emigrant, evaluator.fitness(emigrant))
    return moved


def _history_point(population: list[tuple[Genotype, Fitness]],
                   evaluator: Evaluator) -> dict[str, object]:
    """Point d'historique : meilleur individu et compte d'utiles accumules."""
    best = max(population, key=lambda item: item[1].sort_key) if population else None
    useful = sum(1 for fitness, _ in evaluator.screened().values()
                 if fitness.rank == _RANK_BY_STATUS["sound_useful"])
    return {
        "rank": None if best is None else best[1].rank,
        "grids": None if best is None else best[1].grids,
        "useful": useful,
    }


# --------------------------------------------------------------------------- #
# 5. Evolution
# --------------------------------------------------------------------------- #

def evolve(*, puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
           budget: int, algorithm: str = "ga", seed: int = DEFAULT_SEED,
           population: int = 24, generations: int = 12, island_nb: int = 4,
           migration_period: int = 5, tables: GeneTables | None = None,
           grammar: rs.Grammar = rs.GRAMMAR, sample_rate: int = 1,
           grids_per_recipe: int | None = None, max_steps: int = 60,
           fire_first: bool = True,
           crossover_prob: float = DEFAULT_CROSSOVER_PROB,
           mutation_prob: float = DEFAULT_MUTATION_PROB) -> dict[str, object]:
    """Evolue des recettes a budget d'evaluations egal ; rend le resultat mesure.

    Le budget borne le nombre de recettes distinctes ecranteees, initiales et
    progéniture confondues. Quand il est epuise, la recherche s'arrete : les
    individus non evalues sont ecartes, pas devines.
    """
    if algorithm not in ALLOWED_ALGORITHMS:
        raise ValueError("algorithme inconnu : " + repr(algorithm)
                         + " (attendus : " + ", ".join(ALLOWED_ALGORITHMS) + ")")
    if population < 2:
        raise ValueError("population de 2 au moins")
    if algorithm == "islands" and population % island_nb != 0:
        raise ValueError(
            f"population ({population}) doit etre divisible par island_nb ({island_nb})")
    if tables is None:
        tables = build_tables(grammar)
    evaluator = Evaluator(puzzles, solutions, budget, tables=tables, grammar=grammar,
                          sample_rate=sample_rate, grids_per_recipe=grids_per_recipe,
                          max_steps=max_steps, fire_first=fire_first)
    rng = random.Random(seed)

    def initial(size: int) -> list[tuple[Genotype, Fitness]]:
        filled: list[tuple[Genotype, Fitness]] = []
        for _ in range(size):
            if evaluator.remaining <= 0:
                break
            genotype = random_genotype(rng, tables, grammar)
            filled.append((genotype, evaluator.fitness(genotype)))
        return filled

    history: list[dict[str, object]] = []
    if algorithm == "ga":
        current = initial(population)
        for _ in range(generations):
            if evaluator.remaining <= 0 or not current:
                break
            current = _generation(current, evaluator, rng, tables, grammar,
                                  crossover_prob, mutation_prob)
            history.append(_history_point(current, evaluator))
        final = current
    else:
        island_size = population // island_nb
        islands = [initial(island_size) for _ in range(island_nb)]
        for generation in range(1, generations + 1):
            if evaluator.remaining <= 0:
                break
            if migration_period > 0 and generation % migration_period == 0:
                islands = _migrate_islands(islands, evaluator)
            for index in range(island_nb):
                if evaluator.remaining <= 0:
                    break
                islands[index] = _generation(islands[index], evaluator, rng, tables,
                                             grammar, crossover_prob, mutation_prob)
            final = [item for island in islands for item in island]
            history.append(_history_point(final, evaluator))
        final = [item for island in islands for item in island]

    best = max(final, key=lambda item: item[1].sort_key) if final else None
    best_recipe = None if best is None else decode(best[0], tables, grammar)
    useful_recipes = evaluator.useful()
    return {
        "algorithm": algorithm,
        "seed": seed,
        "budget": budget,
        "evaluations": evaluator.evaluations,
        "population_size": len(final),
        "best": None if best is None else {
            "name": "" if best_recipe is None else best_recipe.name,
            "describe": "" if best_recipe is None else best_recipe.describe(),
            "rank": best[1].rank,
            "grids": best[1].grids,
            "eliminations": best[1].eliminations,
            "placements": best[1].placements,
        },
        "history": history,
        "useful_recipes": useful_recipes,
        "useful_keys": sorted(rs.canonical_key(recipe) for recipe in useful_recipes),
        "useful_count": len(useful_recipes),
    }


# --------------------------------------------------------------------------- #
# 6. Plancher : l'enumeration canonique, a budget egal
# --------------------------------------------------------------------------- #

def reference_enumeration(*, puzzles: Sequence[str],
                          solutions: Mapping[str, Sequence[int]], budget: int,
                          tables: GeneTables | None = None,
                          grammar: rs.Grammar = rs.GRAMMAR,
                          max_length: int | None = None, sample_rate: int = 1,
                          grids_per_recipe: int | None = None,
                          max_steps: int = 60, fire_first: bool = True
                          ) -> dict[str, object]:
    """Le plancher : les premieres recettes de l'enumeration, ecranteees jusqu'au budget.

    L'ordre est celui de generation de ``enumerate_recipes`` (longueur
    croissante, puis liants, puis predicats) : c'est le meme corpus de recettes
    que la tranche 2 publie, consomme dans le meme ordre, jusqu'a ce que le
    budget soit epuise.
    """
    if tables is None:
        tables = build_tables(grammar)
    evaluator = Evaluator(puzzles, solutions, budget, tables=tables, grammar=grammar,
                          sample_rate=sample_rate, grids_per_recipe=grids_per_recipe,
                          max_steps=max_steps, fire_first=fire_first)
    if max_length is None and budget > 0:
        recipes: list[rk.Recipe] = []
        for length in range(1, grammar.motif_max + 1):
            recipes = rs.enumerate_recipes(max_length=length, grammar=grammar)
            if len(recipes) >= budget:
                break
    elif max_length is None:
        recipes = []
    else:
        recipes = rs.enumerate_recipes(max_length=max_length, grammar=grammar)
    for recipe in recipes:
        if evaluator.remaining <= 0:
            break
        evaluator.fitness_of_recipe(recipe)
    useful_recipes = evaluator.useful()
    return {
        "budget": budget,
        "evaluations": evaluator.evaluations,
        "enumerated": len(recipes),
        "screened_keys": list(evaluator.screened()),
        "useful_recipes": useful_recipes,
        "useful_keys": sorted(rs.canonical_key(recipe) for recipe in useful_recipes),
        "useful_count": len(useful_recipes),
    }


# --------------------------------------------------------------------------- #
# 7. Comparaison a budget egal
# --------------------------------------------------------------------------- #

def compare(*, puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
            budget: int, tables: GeneTables | None = None,
            grammar: rs.Grammar = rs.GRAMMAR, algorithm: str = "ga",
            seed: int = DEFAULT_SEED, population: int = 24, generations: int = 12,
            island_nb: int = 4, migration_period: int = 5,
            reference_max_length: int | None = None, sample_rate: int = 1,
            grids_per_recipe: int | None = None, max_steps: int = 60,
            fire_first: bool = True, coverage_max_steps: int = 200) -> dict[str, object]:
    """Deux recherches, un budget : le plancher et l'evolution, meme echantillon.

    Les deux depensent ``budget`` evaluations (recettes distinctes ecranteees).
    La couverture -- grilles resolues sur le corpus par le jeu de recettes
    utiles accumule -- est l'outil de comparaison, mesure apres coup pour les
    deux cotés avec ``recipe_search.coverage`` (meme fonction, meme ordre de
    jeu : decouverte pour l'evolution, longueur croissante pour le plancher).
    """
    if tables is None:
        tables = build_tables(grammar)
    reference = reference_enumeration(
        puzzles=puzzles, solutions=solutions, budget=budget, tables=tables,
        grammar=grammar, max_length=reference_max_length, sample_rate=sample_rate,
        grids_per_recipe=grids_per_recipe, max_steps=max_steps, fire_first=fire_first)
    evolution = evolve(
        puzzles=puzzles, solutions=solutions, budget=budget, algorithm=algorithm,
        seed=seed, population=population, generations=generations,
        island_nb=island_nb, migration_period=migration_period, tables=tables,
        grammar=grammar, sample_rate=sample_rate, grids_per_recipe=grids_per_recipe,
        max_steps=max_steps, fire_first=fire_first)
    reference_set = reference["useful_recipes"]
    evolution_set = evolution["useful_recipes"]
    assert isinstance(reference_set, list) and isinstance(evolution_set, list)
    reference_solved = (
        rs.coverage([reference_set], puzzles, max_steps=coverage_max_steps)[0]
        if reference_set else 0)
    evolution_solved = (
        rs.coverage([evolution_set], puzzles, max_steps=coverage_max_steps)[0]
        if evolution_set else 0)
    return {
        "budget": budget,
        "grids": len(puzzles),
        "algorithm": algorithm,
        "seed": seed,
        "reference": {
            "evaluations": reference["evaluations"],
            "enumerated": reference["enumerated"],
            "useful_count": reference["useful_count"],
            "solved": reference_solved,
        },
        "evolution": {
            "evaluations": evolution["evaluations"],
            "useful_count": evolution["useful_count"],
            "solved": evolution_solved,
        },
        "gap": int(evolution_solved) - int(reference_solved),
    }


def budget_curve(*, puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
                 budgets: Sequence[int], tables: GeneTables | None = None,
                 grammar: rs.Grammar = rs.GRAMMAR, algorithm: str = "ga",
                 seed: int = DEFAULT_SEED, population: int = 24,
                 generations: int = 12, island_nb: int = 4,
                 migration_period: int = 5,
                 reference_max_length: int | None = None,
                 sample_rate: int = 1,
                 grids_per_recipe: int | None = None, max_steps: int = 60,
                 fire_first: bool = True,
                 coverage_max_steps: int = 200) -> dict[str, object]:
    """Mesure les deux recherches pour chaque plafond ``k`` declare.

    Chaque point est un run frais, reinitialise avec la meme graine et les memes
    parametres. ``budget`` est le plafond de recettes distinctes a ecranter ; les
    comptes reels sont conserves par cote car l'evolution peut s'arreter avant.
    Les points sont tries et dedupliques afin de fournir un axe ``k`` ordonne.
    """
    if not budgets:
        raise ValueError("la courbe exige au moins un budget")
    if any(not isinstance(budget, int) or isinstance(budget, bool) or budget < 0
           for budget in budgets):
        raise ValueError("les budgets doivent etre des entiers positifs ou nuls")

    points: list[dict[str, int]] = []
    for budget in sorted(set(budgets)):
        result = compare(
            puzzles=puzzles, solutions=solutions, budget=budget, tables=tables,
            grammar=grammar, algorithm=algorithm, seed=seed,
            population=population, generations=generations,
            island_nb=island_nb, migration_period=migration_period,
            reference_max_length=reference_max_length,
            sample_rate=sample_rate, grids_per_recipe=grids_per_recipe,
            max_steps=max_steps, fire_first=fire_first,
            coverage_max_steps=coverage_max_steps)
        reference = result["reference"]
        evolution = result["evolution"]
        assert isinstance(reference, dict) and isinstance(evolution, dict)
        points.append({
            "budget": budget,
            "reference_evaluations": int(reference["evaluations"]),
            "reference_solved": int(reference["solved"]),
            "reference_useful": int(reference["useful_count"]),
            "evolution_evaluations": int(evolution["evaluations"]),
            "evolution_solved": int(evolution["solved"]),
            "evolution_useful": int(evolution["useful_count"]),
            "gap": int(result["gap"]),
        })
    return {
        "grids": len(puzzles),
        "algorithm": algorithm,
        "seed": seed,
        "points": points,
    }


# --------------------------------------------------------------------------- #
# 8. Ligne de commande : mesure sur le corpus pilote
# --------------------------------------------------------------------------- #

def _load_corpus(corpus_dir: Path, limit: int | None
                 ) -> tuple[list[str], dict[str, list[int]]]:
    """Grilles distinctes du pilote + solutions uniques par l'oracle exact.

    La deduplication vient de ``recipe_budget_curve.distinct_puzzles`` (organe
    de la serie), la certification de ``dlx_certificates.solve_certificate``
    (oracle) : rien n'est reecrit ici.
    """
    sudoku_root = Path(__file__).resolve().parents[1]
    for extra in (str(sudoku_root), str(sudoku_root / "scripts")):
        if extra not in sys.path:
            sys.path.insert(0, extra)
    import recipe_budget_curve
    from dlx_certificates import solve_certificate

    puzzles, _origin, _lines = recipe_budget_curve.distinct_puzzles(corpus_dir,
                                                                    limit=limit)
    solutions: dict[str, list[int]] = {}
    for puzzle in puzzles:
        certificate = solve_certificate(puzzle, find_all=True, limit=2)
        if certificate is None or certificate.solutions_found != 1:
            raise ValueError(f"grille non certifiee unique : {puzzle[:24]}...")
        solution = [0] * 81
        for cell, value in certificate.placements:
            solution[cell] = value + 1
        solutions[puzzle] = solution
    return puzzles, solutions


def _render_markdown(result: dict[str, object]) -> str:
    """Rend un point de comparaison ou une courbe de budgets en tableau."""
    points = result.get("points")
    if isinstance(points, list):
        grids = result["grids"]
        lines = [
            f"Courbe : {len(points)} plafonds, {grids} grilles",
            f"Algorithme : {result['algorithm']} (graine {result['seed']})",
            "Chaque point est un run frais ; k est un plafond, les evaluations "
            "reelles sont affichees separement.",
            "",
            "| k | Enumeration evals | Grilles resolues | Evolution evals | "
            "Grilles resolues | Ecart evolution - enumeration |",
            "|---:|---:|---:|---:|---:|---:|",
        ]
        for point in points:
            assert isinstance(point, dict)
            lines.append(
                f"| {point['budget']} | {point['reference_evaluations']} | "
                f"{point['reference_solved']} / {grids} | "
                f"{point['evolution_evaluations']} | "
                f"{point['evolution_solved']} / {grids} | {point['gap']:+d} |"
            )
        return "\n".join(lines) + "\n"

    reference = result["reference"]
    evolution = result["evolution"]
    assert isinstance(reference, dict) and isinstance(evolution, dict)
    grids = result["grids"]
    lines = [
        f"Budget : {result['budget']} evaluations (recettes distinctes ecranteees)",
        f"Grilles du corpus : {grids}",
        f"Algorithme : {result['algorithm']} (graine {result['seed']})",
        "",
        "| Recherche | Evaluations | Recettes utiles | Grilles resolues |",
        "|---|---:|---:|---:|",
        f"| Enumeration canonique (plancher) | {reference['evaluations']} | "
        f"{reference['useful_count']} | {reference['solved']} / {grids} |",
        f"| Evolution MGS | {evolution['evaluations']} | "
        f"{evolution['useful_count']} | {evolution['solved']} / {grids} |",
        "",
        f"Ecart evolution - plancher : {result['gap']:+d}",
        "",
    ]
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    """Compare le plancher et l'evolution a budget egal sur le corpus pilote."""
    parser = argparse.ArgumentParser(
        description="Evolution MGS des recettes a budget d'evaluations egal "
                    "(#30417, courbe de la tranche 4) : comparaison au plancher "
                    "de l'enumeration canonique.")
    parser.add_argument("--corpus-dir", type=Path,
                        default=Path(__file__).resolve().parents[1] / "Puzzles",
                        help="dossier des six corpus du pilote")
    parser.add_argument("--limit", type=int, default=None,
                        help="borne le nombre de grilles distinctes (diagnostic)")
    budget_args = parser.add_mutually_exclusive_group()
    budget_args.add_argument("--budget", type=int, default=400,
                        help="evaluations (recettes distinctes ecranteees) par recherche")
    budget_args.add_argument(
        "--budgets", type=str, default=None,
        help="courbe de plafonds separes par des virgules, ex. 25,50,100,200,400")
    parser.add_argument("--algorithm", choices=ALLOWED_ALGORITHMS, default="ga")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--population", type=int, default=24)
    parser.add_argument("--generations", type=int, default=12)
    parser.add_argument("--island-nb", type=int, default=4)
    parser.add_argument("--migration-period", type=int, default=5)
    parser.add_argument("--reference-max-length", type=int, default=None,
                        help="longueur de motif max du plancher (defaut : la grammaire)")
    parser.add_argument("--sample-rate", type=int, default=1)
    parser.add_argument("--grids-per-recipe", type=int, default=None,
                        help="borne les grilles ecranteees par recette (cout)")
    parser.add_argument("--max-steps", type=int, default=60)
    parser.add_argument("--json", type=Path, default=None)
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args(argv)

    puzzles, solutions = _load_corpus(args.corpus_dir, args.limit)
    options = {
        "algorithm": args.algorithm,
        "seed": args.seed,
        "population": args.population,
        "generations": args.generations,
        "island_nb": args.island_nb,
        "migration_period": args.migration_period,
        "reference_max_length": args.reference_max_length,
        "sample_rate": args.sample_rate,
        "grids_per_recipe": args.grids_per_recipe,
        "max_steps": args.max_steps,
    }
    if args.budgets is None:
        result = compare(
            puzzles=puzzles, solutions=solutions, budget=args.budget, **options)
    else:
        try:
            budgets = [int(value.strip()) for value in args.budgets.split(",")]
        except ValueError:
            parser.error("--budgets attend des entiers separes par des virgules")
        result = budget_curve(
            puzzles=puzzles, solutions=solutions, budgets=budgets, **options)
    if args.json is not None:
        args.json.write_text(json.dumps(result, indent=1, ensure_ascii=False),
                             encoding="utf-8")
    if args.markdown or "points" in result:
        print(_render_markdown(result))
    else:
        reference = result["reference"]
        evolution = result["evolution"]
        print(f"plancher : {reference['evaluations']} evals, "
              f"{reference['useful_count']} utiles, {reference['solved']}/{result['grids']}")
        print(f"evolution : {evolution['evaluations']} evals, "
              f"{evolution['useful_count']} utiles, {evolution['solved']}/{result['grids']}")
        print(f"ecart : {result['gap']:+d}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())