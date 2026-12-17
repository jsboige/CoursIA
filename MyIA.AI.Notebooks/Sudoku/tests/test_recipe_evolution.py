"""Scellement de l'evolution MGS des recettes (#30417, tranche 3).

Meme discipline que ``test_recipe_kernel.py`` et ``test_recipe_search.py`` :
les proprietes de l'outil de recherche sont verifiees **avant** toute mesure, et
la fitness n'est jamais un verdict de plus -- elle est l'ecran de soundness de
la tranche 2, contre l'oracle exact.

Ce que ces tests prouvent, dans l'ordre :

1. les tables de genes indexent la grammaire declaree sans la reecrire
   (determinisme, motifs unusables identifies) ;
2. le genotype decode en recette valide ou est refuse explicitement -- jamais
   interprete par voisinage ;
3. la fitness ordonne les verdicts de l'ecran (invalide < unsound < no_match <
   idle < utile), sur les memes quatre recettes que le test voisin de la
   tranche 2 ;
4. le budget ne facture qu'une evaluation par recette **distincte** (cache par
   cle canonique), symetriquement a l'enumeration ;
5. croisement et mutation rendent toujours des genotypes de forme valide (ou
   explicitement invalides au decodage), jamais des plantages ;
6. l'evolution est reproductible a graine egale, respecte son budget, ne place
   dans le jeu utile que des recettes ``sound_useful`` (re-ecranees ici), et son
   elitisme rend le meilleur non decroissant ;
7. le modele insulaire exige une population divisible et tourne ;
8. le plancher ecreme les premieres recettes de l'enumeration dans son ordre de
   generation, jusqu'au budget ;
9. la comparaison a budget egal rend des comptes dans les bornes, avec le meme
   budget des deux cotes.

Le corpus de test est le sous-ensemble borne de la tranche 2 (six grilles) : la
mesure complete appartient au corps de la PR, pas a la CI.
"""
from __future__ import annotations

import random
import sys
from collections.abc import Sequence
from pathlib import Path

import pytest

#: Convention des tests voisins : ``recipe_kernel``, ``recipe_search``,
#: ``recipe_evolution`` et ``inference_trace`` vivent dans ``scripts/``,
#: ``dlx_certificates`` a la racine de la serie.
SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_evolution as re                                    # noqa: E402
import recipe_kernel as rk                                       # noqa: E402
import recipe_search as rs                                       # noqa: E402
from dlx_certificates import solve_certificate                   # noqa: E402

PUZZLES_DIR = SUDOKU / "Puzzles"
CORPUS = ("Sudoku_Easy51.txt", "Sudoku_top95.txt", "Sudoku_gen_facile.txt")

#: Recettes connues des quatre verdicts d'ecran, meme jeu que le test voisin de
#: la tranche 2 (``test_screen_sorts_the_four_verdicts``).
_USEFUL = next(r for r in rk.TRANSCRIPTIONS if r.name == "naked_single")
_BROKEN = rk.Recipe(
    "naked_pair_without_eq",
    (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
     rk.Atom("CARD", ("a", "b"), 2, 2)),
    rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
)
_NEVER = rk.Recipe(
    "never",
    (rk.Binder("X", ("x",)), rk.Atom("CARD", ("x",), 0, 0)),
    rk.Conclusion("PLACE", ("sole", "x")),
)
_VACUOUS = rk.Recipe(
    "vacuous",
    (rk.Binder("U", ("u",)), rk.Binder("V", ("v",)),
     rk.Atom("SPOTS", ("u", "v"), 1, 1)),
    rk.Conclusion("ELIM_U", ("unit", "u"), ("value", "v"), ("unit", "u")),
)


def _load_corpus(name: str) -> list[str]:
    return (PUZZLES_DIR / name).read_text(encoding="utf-8").split()


@pytest.fixture(scope="module")
def subset() -> list[str]:
    """Six grilles du corpus stratifie, deux par fichier (convention tranche 2)."""
    grids: list[str] = []
    for name in CORPUS:
        grids.extend(_load_corpus(name)[:2])
    return grids


@pytest.fixture(scope="module")
def solutions(subset: list[str]) -> dict[str, list[int]]:
    """Solution unique de chaque grille, par l'oracle exact."""
    table: dict[str, list[int]] = {}
    for puzzle in subset:
        cert = solve_certificate(puzzle, find_all=True, limit=2)
        assert cert is not None and cert.solutions_found == 1, puzzle
        solution = [0] * 81
        for cell, value in cert.placements:
            solution[cell] = value + 1
        table[puzzle] = solution
    return table


@pytest.fixture(scope="module")
def tables() -> re.GeneTables:
    return re.build_tables()


@pytest.fixture()
def evaluator(subset: list[str], solutions: dict[str, list[int]],
              tables: re.GeneTables) -> re.Evaluator:
    return re.Evaluator(subset, solutions, 10_000, tables=tables)


# --------------------------------------------------------------------------- #
# 1. Tables de genes
# --------------------------------------------------------------------------- #

def test_tables_are_deterministic() -> None:
    """Deux builds de la meme grammaire rendent les memes tables."""
    left = re.build_tables()
    right = re.build_tables()
    assert left == right


def test_tables_index_the_declared_grammar(tables: re.GeneTables) -> None:
    """Les tables couvrent la grammaire ; les motifs unusables sont identifies."""
    reference = list(rs._binder_patterns(rs.GRAMMAR))
    assert len(tables.patterns) == len(reference)
    assert all(patterns == ref
               for patterns, ref in zip(tables.patterns, reference))
    for index in tables.usable:
        assert tables.atoms[index], f"motif {index} usable sans predicats"
        assert tables.conclusions[index], f"motif {index} usable sans conclusions"
    for index in range(len(tables.patterns)):
        if index not in tables.usable:
            assert not tables.atoms[index] or not tables.conclusions[index]
    assert tables.usable, "grammaire sans motif usable"


# --------------------------------------------------------------------------- #
# 2. Genotype : decodage
# --------------------------------------------------------------------------- #

def test_random_genotypes_decode_to_valid_recipes(tables: re.GeneTables) -> None:
    """Quarante tirages : tous decodent en recettes valides, au nom canonique."""
    rng = random.Random(7)
    for _ in range(40):
        genotype = re.random_genotype(rng, tables)
        recipe = re.decode(genotype, tables)
        assert recipe is not None
        recipe.validate()
        assert recipe.name == rs._name_for(rs.canonical_key(recipe))
        assert len(recipe.motif) <= rs.GRAMMAR.motif_max


@pytest.mark.parametrize("mutation", [
    "pattern", "atom", "duplicate", "all_absent", "conclusion",
])
def test_decode_rejects_malformed_genotypes(tables: re.GeneTables,
                                            mutation: str) -> None:
    """Chaque famille de malformation est refusee explicitement (None)."""
    rng = random.Random(11)
    genotype = re.random_genotype(rng, tables)
    if mutation == "pattern":
        genotype = re.Genotype(len(tables.patterns), genotype.atoms, genotype.conclusion)
    elif mutation == "atom":
        atoms = list(genotype.atoms)
        slot = next(i for i, value in enumerate(atoms) if value != re._ABSENT)
        atoms[slot] = len(tables.atoms[genotype.pattern])
        genotype = re.Genotype(genotype.pattern, tuple(atoms), genotype.conclusion)
    elif mutation == "duplicate":
        atoms = list(genotype.atoms)
        slot = next(i for i, value in enumerate(atoms) if value != re._ABSENT)
        atoms[slot] = atoms[next(i for i, value in enumerate(atoms)
                                 if value != re._ABSENT and i != slot)]
        genotype = re.Genotype(genotype.pattern, tuple(atoms), genotype.conclusion)
    elif mutation == "all_absent":
        genotype = re.Genotype(genotype.pattern,
                               (re._ABSENT,) * len(genotype.atoms),
                               genotype.conclusion)
    else:
        genotype = re.Genotype(genotype.pattern, genotype.atoms,
                               len(tables.conclusions[genotype.pattern]))
    assert re.decode(genotype, tables) is None


# --------------------------------------------------------------------------- #
# 3. Fitness : l'ecran comme fonction objectif
# --------------------------------------------------------------------------- #

def test_fitness_sort_orders_the_five_ranks() -> None:
    """Invalide < unsound < no_match < idle < utile, au rang pres."""
    invalid = re.INVALID_FITNESS
    assert invalid.rank == re._INVALID_RANK
    ordered = sorted(
        [invalid,
         re.Fitness(0), re.Fitness(1), re.Fitness(2), re.Fitness(3)],
        key=lambda fitness: fitness.sort_key)
    assert [fitness.rank for fitness in ordered] == [-1, 0, 1, 2, 3]


def test_evaluator_ranks_the_four_screen_verdicts(
        evaluator: re.Evaluator, subset: list[str],
        solutions: dict[str, list[int]]) -> None:
    """Les quatre recettes connues rendent les quatre rangs attendus."""
    assert evaluator.fitness_of_recipe(_USEFUL).rank == 3
    assert evaluator.fitness_of_recipe(_BROKEN).rank == 0
    assert evaluator.fitness_of_recipe(_NEVER).rank == 1
    assert evaluator.fitness_of_recipe(_VACUOUS).rank == 2


# --------------------------------------------------------------------------- #
# 4. Budget : une evaluation par recette distincte
# --------------------------------------------------------------------------- #

def test_evaluator_counts_each_recipe_once(evaluator: re.Evaluator) -> None:
    """Ecremer deux fois la meme recette ne cote qu'une evaluation."""
    before = evaluator.evaluations
    evaluator.fitness_of_recipe(_USEFUL)
    evaluator.fitness_of_recipe(_USEFUL)
    assert evaluator.evaluations == before + 1


def test_evaluator_budget_is_enforced(subset: list[str],
                                      solutions: dict[str, list[int]],
                                      tables: re.GeneTables) -> None:
    """Au-dela du budget, une recette distincte leve au lieu de screener."""
    limited = re.Evaluator(subset, solutions, 2, tables=tables)
    limited.fitness_of_recipe(_USEFUL)
    limited.fitness_of_recipe(_BROKEN)
    assert limited.evaluations == 2
    with pytest.raises(ValueError):
        limited.fitness_of_recipe(_NEVER)
    # une recette deja ecrantee reste gratuite apres epuisement
    assert limited.fitness_of_recipe(_USEFUL).rank == 3


def test_evaluator_truncates_the_sample(subset: list[str],
                                        solutions: dict[str, list[int]],
                                        tables: re.GeneTables) -> None:
    """``grids_per_recipe`` borne les grilles ecranteees par recette."""
    limited = re.Evaluator(subset, solutions, 10, tables=tables,
                           grids_per_recipe=2)
    assert len(limited.sample) == 2
    assert limited.fitness_of_recipe(_USEFUL).grids == 2


# --------------------------------------------------------------------------- #
# 5. Operateurs : forme preservee, jamais de plantage
# --------------------------------------------------------------------------- #

def test_crossover_preserves_shape(tables: re.GeneTables) -> None:
    """Le croisement rend un genotype de forme valide (ou invalide au decodage)."""
    rng = random.Random(13)
    for _ in range(30):
        left = re.random_genotype(rng, tables)
        right = re.random_genotype(rng, tables)
        child = re.crossover(left, right, rng, tables)
        assert len(child.atoms) == len(left.atoms)
        assert 0 <= child.pattern < len(tables.patterns)
        # decodage : recette valide ou refus explicite, jamais d'exception
        re.decode(child, tables)


def test_mutation_preserves_shape(tables: re.GeneTables) -> None:
    """La mutation rend un genotype de forme valide (ou invalide au decodage)."""
    rng = random.Random(17)
    for _ in range(30):
        genotype = re.random_genotype(rng, tables)
        child = re.mutate(genotype, tables, rng)
        assert len(child.atoms) == len(genotype.atoms)
        assert 0 <= child.pattern < len(tables.patterns)
        re.decode(child, tables)


# --------------------------------------------------------------------------- #
# 6. Evolution
# --------------------------------------------------------------------------- #

def test_evolve_is_reproducible_at_equal_seed(
        subset: list[str], solutions: dict[str, list[int]]) -> None:
    """Deux runs, meme graine : meme resultat, meme historique."""
    left = re.evolve(puzzles=subset, solutions=solutions, budget=60,
                     population=8, generations=10, seed=3)
    right = re.evolve(puzzles=subset, solutions=solutions, budget=60,
                      population=8, generations=10, seed=3)
    assert left["best"] == right["best"]
    assert left["history"] == right["history"]
    assert left["useful_keys"] == right["useful_keys"]


def test_evolve_respects_its_budget(subset: list[str],
                                    solutions: dict[str, list[int]]) -> None:
    """Le compte d'evaluations ne depasse jamais le budget."""
    result = re.evolve(puzzles=subset, solutions=solutions, budget=30,
                       population=8, generations=10, seed=5)
    assert 0 < result["evaluations"] <= 30


def test_evolve_zero_budget_is_graceful(subset: list[str],
                                        solutions: dict[str, list[int]]) -> None:
    """Budget nul : aucun run, aucun individu, pas d'exception."""
    result = re.evolve(puzzles=subset, solutions=solutions, budget=0,
                       population=8, generations=10, seed=5)
    assert result["evaluations"] == 0
    assert result["best"] is None
    assert result["useful_count"] == 0
    assert result["history"] == []


def test_evolve_useful_set_is_sound(subset: list[str],
                                    solutions: dict[str, list[int]]) -> None:
    """Le jeu utile ne contient que des recettes ``sound_useful`` (re-ecranees)."""
    result = re.evolve(puzzles=subset, solutions=solutions, budget=80,
                       population=8, generations=15, seed=9)
    useful = result["useful_recipes"]
    assert isinstance(useful, list)
    assert useful, "aucune recette utile sur 80 evaluations -- a investiguer"
    entries = rs.screen(useful, subset, solutions)
    assert all(entry.status == "sound_useful" for entry in entries)


def test_evolve_elitism_is_monotone(subset: list[str],
                                    solutions: dict[str, list[int]]) -> None:
    """La reinsertion elitiste : le meilleur (rang, grilles) ne decroit pas."""
    result = re.evolve(puzzles=subset, solutions=solutions, budget=80,
                       population=8, generations=12, seed=11)
    history = result["history"]
    assert history
    points = [(point["rank"], point["grids"]) for point in history]
    for previous, current in zip(points, points[1:]):
        assert current >= previous


# --------------------------------------------------------------------------- #
# 7. Modele insulaire
# --------------------------------------------------------------------------- #

def test_islands_require_divisible_population(
        subset: list[str], solutions: dict[str, list[int]]) -> None:
    """Meme garde que le coeur TSP : population divisible par island_nb."""
    with pytest.raises(ValueError):
        re.evolve(puzzles=subset, solutions=solutions, budget=60,
                  algorithm="islands", population=7, island_nb=2, seed=5)


def test_islands_run_and_stay_sound(subset: list[str],
                                    solutions: dict[str, list[int]]) -> None:
    """Le modele insulaire tourne, respecte le budget, ne place que de l'utile."""
    result = re.evolve(puzzles=subset, solutions=solutions, budget=60,
                       algorithm="islands", population=8, island_nb=2,
                       generations=10, seed=5)
    assert 0 < result["evaluations"] <= 60
    useful = result["useful_recipes"]
    assert isinstance(useful, list)
    if useful:
        entries = rs.screen(useful, subset, solutions)
        assert all(entry.status == "sound_useful" for entry in entries)


# --------------------------------------------------------------------------- #
# 8. Plancher : l'enumeration canonique a budget egal
# --------------------------------------------------------------------------- #

def test_reference_screens_in_generation_order(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Le plancher ecreme les premieres recettes de l'enumeration, dans l'ordre."""
    budget = 10
    reference = re.reference_enumeration(
        puzzles=subset, solutions=solutions, budget=budget, tables=tables,
        max_length=3)
    enumerated = rs.enumerate_recipes(max_length=3)
    assert reference["evaluations"] == budget
    screened = list(reference["screened_keys"])
    expected = [rs.canonical_key(recipe) for recipe in enumerated[:budget]]
    assert screened == expected


def test_reference_default_ceiling_stops_at_the_budget_prefix(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Le plafond implicite borne la grammaire sans changer son prefixe."""
    budget = 20
    reference = re.reference_enumeration(
        puzzles=subset, solutions=solutions, budget=budget, tables=tables)
    bounded = rs.enumerate_recipes(max_length=3)
    assert reference["evaluations"] == budget
    assert reference["enumerated"] == len(bounded)
    assert list(reference["screened_keys"]) == [
        rs.canonical_key(recipe) for recipe in bounded[:budget]]


def test_reference_useful_recipes_come_from_the_grammar(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Toutes les recettes utiles du plancher sont des recettes enumerees."""
    reference = re.reference_enumeration(
        puzzles=subset, solutions=solutions, budget=30, tables=tables,
        max_length=3)
    enumerated_keys = {rs.canonical_key(recipe)
                       for recipe in rs.enumerate_recipes(max_length=3)}
    useful = reference["useful_recipes"]
    assert isinstance(useful, list)
    assert all(rs.canonical_key(recipe) in enumerated_keys for recipe in useful)


# --------------------------------------------------------------------------- #
# 9. Comparaison a budget egal
# --------------------------------------------------------------------------- #

def test_compare_gives_both_sides_the_same_budget(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Deux recherches, un budget : comptes dans les bornes, ecart calcule."""
    budget = 40
    result = re.compare(puzzles=subset, solutions=solutions, budget=budget,
                        tables=tables, reference_max_length=3,
                        population=8, generations=10, seed=19)
    reference = result["reference"]
    evolution = result["evolution"]
    assert isinstance(reference, dict) and isinstance(evolution, dict)
    assert reference["evaluations"] == budget
    assert 0 < evolution["evaluations"] <= budget
    for side in (reference, evolution):
        assert 0 <= side["solved"] <= len(subset)
    assert result["gap"] == evolution["solved"] - reference["solved"]
    assert result["grids"] == len(subset)


def test_budget_curve_sorts_and_reports_each_ceiling(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Chaque plafond donne deux comptes et une couverture dans les bornes."""
    result = re.budget_curve(
        puzzles=subset, solutions=solutions, budgets=(20, 0, 20), tables=tables,
        reference_max_length=3, population=8, generations=4, seed=19)
    points = result["points"]
    assert isinstance(points, list)
    assert [point["budget"] for point in points] == [0, 20]
    assert result["grids"] == len(subset)
    for point in points:
        assert 0 <= point["reference_evaluations"] <= point["budget"]
        assert 0 <= point["evolution_evaluations"] <= point["budget"]
        assert 0 <= point["reference_solved"] <= len(subset)
        assert 0 <= point["evolution_solved"] <= len(subset)
        assert point["gap"] == (
            point["evolution_solved"] - point["reference_solved"])


def test_budget_curve_rejects_empty_or_negative_budgets(
        subset: list[str], solutions: dict[str, list[int]]) -> None:
    """Une courbe vide ou avec plafond negatif est refusee avant le calcul."""
    with pytest.raises(ValueError, match="au moins un budget"):
        re.budget_curve(puzzles=subset, solutions=solutions, budgets=())
    with pytest.raises(ValueError, match="entiers positifs ou nuls"):
        re.budget_curve(puzzles=subset, solutions=solutions, budgets=(10, -1))


def test_budget_curve_markdown_uses_real_line_breaks(
        subset: list[str], solutions: dict[str, list[int]]) -> None:
    """Le rendu de la courbe est une table lisible, pas une ligne avec '\\n'."""
    result = re.budget_curve(
        puzzles=subset, solutions=solutions, budgets=(0,), reference_max_length=3,
        population=8, generations=2, seed=19)
    rendered = re._render_markdown(result)
    assert "\\n" not in rendered
    assert "| k | Enumeration evals" in rendered
    assert "\n| 0 |" in rendered


def test_compare_useful_sets_are_both_sound(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Les deux jeux utiles (plancher et evolution) sont re-ecranés sains."""
    reference = re.reference_enumeration(
        puzzles=subset, solutions=solutions, budget=30, tables=tables,
        max_length=3)
    evolution = re.evolve(puzzles=subset, solutions=solutions, budget=30,
                          tables=tables, population=6, generations=6, seed=23)
    for side in (reference, evolution):
        useful = side["useful_recipes"]
        assert isinstance(useful, list)
        if useful:
            entries = rs.screen(useful, subset, solutions)
            assert all(entry.status == "sound_useful" for entry in entries)