"""recipe_compare -- tranche 4-5 de #30417 : courbes, desaccord, limites.

Plan de #30417 (section 5), points 4 et 5 :

- point 4 : courbes ``resolues / 186`` contre le budget ``k`` pour les deux
  recherches deja livrees -- l'enumeration canonique (tranches 1-2,
  ``recipe_search`` / ``recipe_evolution.reference_enumeration``) et l'evolution
  MGS (tranche 3, ``recipe_evolution.evolve``) --, puis le **desaccord
  mesure** entre les deux : recettes utiles communes ou propres a chacune,
  grilles resolues par l'une seulement, par l'autre seulement, par les deux
  ou par aucune ;
- point 5 : **limites declarees** (corpus de 186 grilles, noyau borne, pas de
  LLM mutateur, ce que le budget ``k`` ne dit pas) et etat de la confrontation
  au moteur ILP de SL-06. Cette confrontation est **faite** : Aleph 5 tourne
  sur SWI-Prolog, sur les memes grilles, avec le vocabulaire d'atomes du
  noyau ; la mesure est portee par ``recipe_ilp`` (voir
  ``ILP_CONFRONTATION``).

Ce que ce module ne refait pas
------------------------------
- ``recipe_budget_curve.py`` (sur ``main``) mesure une **autre** courbe : les
  grilles resolues par les regles du solveur d'inference ``inference_trace``
  sous un budget ``k`` de *score de recette* du langage descriptif
  (``recipe_language.scores``). Ce n'est pas un budget d'evaluations de
  recherche, et ses regles ne sont pas des recettes du noyau executable. Il
  reste l'organe de la serie pour cette courbe descriptive et n'est pas
  duplique ici.
- ``recipe_evolution.compare`` compare deja les deux recherches a **un** budget
  egal sur le corpus complet : c'est la mesure annoncee de la tranche 3
  (plancher 14/186 a 400 evals, evolution 51/186 a 104 evals, ecart +37,
  graine 42, fitness sur 8 grilles par recette), rejouee sur la tete courante
  -- la mesure de #32206 (49/186 a 69 evals) datait d'avant la canonicalisation
  #32473. Il rend deux comptes et un ecart. Ce module ne le remplace pas : il
  trace la courbe **contre k** en plusieurs points pour les deux recherches,
  mesure le desaccord ensemble par ensemble et grille par grille, et declare
  les limites. La mesure annoncee est reposee telle quelle dans
  ``PUBLISHED_TARGET`` pour que la reproductibilite se lise dans le resultat.

Composition d'organes (regle organ-first)
----------------------------------------
Rien n'est reecrit : le corpus (deduplication et solutions certifiees) vient de
``recipe_evolution._load_corpus`` ; l'enumeration, la cle canonique, la
resolution et le comptage par longueur viennent de ``recipe_search``
(``enumerate_recipes``, ``canonical_key``, ``solve_eager``, ``count_by_length``) et
du noyau ``recipe_kernel`` (``RecipeSet``, ``State``) ; l'evolution vient de
``recipe_evolution`` (``Evaluator``, ``build_tables``, ``evolve``). Ce module
ajoute le decoupage en points de budget, la mesure du desaccord et les limites.

Determinisme
------------
Aucune horloge, aucun reseau, aucune source d'alea hors des graines fixees
(``DEFAULT_SEED`` = 42, celle du contrat TSP). Une execution deux fois de suite
rend le meme resultat (teste). Le seul allegegement est mathematique : une
recherche evolutionnaire dont le budget n'a pas ete epuise
(``evaluations < budget``) rend le meme resultat pour tout budget superieur,
car le budget ne borne plus aucune decision ; les points suivants reutilisent
donc ce resultat, sans relancer la recherche.

Usage :

    python scripts/recipe_compare.py --markdown
    python scripts/recipe_compare.py --json /chemin/comparaison.json
    python scripts/recipe_compare.py --limit 12 --budgets 12,24,48 --markdown
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Mapping, Optional, Sequence

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import recipe_evolution as rev  # noqa: E402
import recipe_ilp as ril  # noqa: E402
import recipe_kernel as rk  # noqa: E402
import recipe_search as rs  # noqa: E402

__all__ = [
    "DEFAULT_BUDGETS",
    "DEFAULT_SEED",
    "ILP_CONFRONTATION",
    "LIMITS",
    "PUBLISHED_BUDGET",
    "PUBLISHED_FITNESS_GRIDS",
    "PUBLISHED_TARGET",
    "compare_searches",
    "enumeration_curve",
    "evolution_curve",
    "load_corpus",
    "main",
    "measure_disagreement",
    "normalise_budgets",
    "render_markdown",
    "run",
    "solved_grids",
]

# --------------------------------------------------------------------------- #
# 1. Protocole publie et limites declarees
# --------------------------------------------------------------------------- #

#: Graine du contrat TSP, reprise par la tranche 3 et donc par les deux courbes.
DEFAULT_SEED = rev.DEFAULT_SEED

#: Budget d'evaluations de la mesure publiee de la tranche 3 (#32206).
PUBLISHED_BUDGET = 400

#: Echantillon de fitness par recette de la mesure publiee (8 grilles).
PUBLISHED_FITNESS_GRIDS = 8

#: Budgets de la courbe par defaut : l'axe k va du petit budget a la cible
#: publiee. Le pas est grossier a dessein (une couverture sur 186 grilles est
#: mesuree a chaque point).
DEFAULT_BUDGETS: tuple[int, ...] = (24, 48, 72, 400)

#: Parametres par defaut de l'evolution, identiques a ceux de la tranche 3
#: (memes constantes que le portage MGS de la serie Search).
DEFAULT_POPULATION = 24
DEFAULT_GENERATIONS = 12
DEFAULT_ISLAND_NB = 4
DEFAULT_MIGRATION_PERIOD = 5
DEFAULT_SCREEN_MAX_STEPS = 60
DEFAULT_COVERAGE_MAX_STEPS = 200

#: Mesure annoncee de la tranche 3 : **rejouee sur la tete courante**. Celle
#: de #32206 (commentaire [DELIVERED] du 2026-12-15 : evolution 49/186 a
#: 69 evals, ecart +35) datait d'avant la canonicalisation #32473
#: (e24e56a856, 16/12 22:20:01 +0100), posterieure a #32206
#: (c3759e1645, 16/12 21:03:11 +0100), qui a change ``recipe_search`` et ses
#: tables de genes : le point d'evolution de la graine 42 s'est deplace, le
#: plancher n'a pas bouge. Mesure du 2026-12-25 (python 3.11) sur les modules
#: ``recipe_*`` de la base ``f20c72279e487`` d'``origin/main`` :
#: ``recipe_evolution.compare`` a budget 400, puis les deux courbes au point
#: k = 400, qui rendent les memes comptes. L'ancienne valeur reste lisible
#: dans ``superseded`` ; c'est une provenance, pas une entree du calcul.
PUBLISHED_TARGET: dict[str, object] = {
    "source": (
        "#32206 (tranche 3 de #30417) ; mesure rejouee sur la tete courante "
        "le 2026-12-25 (modules recipe_* de f20c72279e487), a la demande du "
        "commentaire coordinateur du 2026-12-24 09:06Z sur #30417"),
    "seed": DEFAULT_SEED,
    "fitness_grids_per_recipe": PUBLISHED_FITNESS_GRIDS,
    "budget": PUBLISHED_BUDGET,
    "grids": 186,
    "reference_evaluations": 400,
    "reference_solved": 14,
    "evolution_evaluations": 104,
    "evolution_solved": 51,
    "gap": 37,
    "superseded": {
        "source": "#32206, commentaire [DELIVERED] du 2026-12-15",
        "reference_evaluations": 400,
        "reference_solved": 14,
        "evolution_evaluations": 69,
        "evolution_solved": 49,
        "gap": 35,
    },
}

#: Limites declarees du dispositif (plan de #30417, section 5, point 5).
LIMITS: dict[str, str] = {
    "corpus": (
        "186 grilles distinctes (187 lignes, une grille repetee dans Easy51) "
        "issues des six fichiers du pilote stratifie #26426 ; les courbes ne "
        "portent que sur elles, pas sur l'espace des grilles valides."
    ),
    "noyau": (
        "Le noyau executable (recipe_kernel) est borne : il ne couvre pas tout "
        "le langage descriptif v2 de recipe_language.py ; les recettes hors de "
        "la grammaire declaree de recipe_search ne sont ni enumerees ni mutees."
    ),
    "mutateur": (
        "Aucun LLM mutateur : l'evolution n'utilise que des operateurs "
        "structurels deterministes (croisement, mutation, graine fixe) ; aucun "
        "modele, aucune cle, aucun reseau."
    ),
    "budget": (
        "Le budget k compte des recettes distinctes ecrantees sur l'echantillon "
        "de fitness (8 grilles par recette par defaut), pas des grilles, pas des "
        "pas d'inference et pas des evaluations sur les 186 grilles. La "
        "couverture resolues/186 est mesuree apres coup sur le jeu utile accumule."
    ),
    "ce_que_k_ne_dit_pas": (
        "Un point (k, resolues) ne dit ni l'optimalite du jeu utile, ni la "
        "convergence de la recherche : une evolution dont le budget n'est pas "
        "epuise s'arrete sur le nombre de generations (le point k = 400 porte "
        "donc le nombre reel d'evaluations du run, distingue par "
        "budget_exhausted, et les points suivants rejouent le meme run). Il ne "
        "dit rien non plus au-dela de la grammaire bornee."
    ),
    "soundness": (
        "Le verdict de soundness vient de l'ecran sur les 8 grilles de fitness, "
        "contre l'oracle exact dlx_certificates ; le comptage resolues/186 ne "
        "re-certifie pas chaque trace sur les 186 grilles, et la soundness hors "
        "echantillon n'est pas etablie par ces courbes."
    ),
    "ilp": (
        "Confrontation au moteur ILP FAITE (Aleph 5 via SWI-Prolog, pack "
        "aleph) : sur les huit memes grilles de fitness et avec le vocabulaire "
        "d'atomes du noyau, le moteur induit trois des quatre regles visees a "
        "l'identique (meme cle canonique) et la quatrieme avec une borne haute "
        "declaree plus serree (SPOTS[2,3] au lieu de [2,9]) ; sous le premisse "
        "IN, un bloc croise une ligne en trois cases, donc la borne 9 est "
        "inatteignable et les deux regles sont equivalentes sur toute grille ; "
        "la regle naked_pair reste hors "
        "perimetre, son liant XS n'etant pas un atome. Ce que cette "
        "confrontation ne dit pas : les deux compteurs de cout (clauses "
        "candidates construites par Aleph, recettes canoniques engendrees par "
        "l'enumeration) ne sont pas la meme unite, et le vocabulaire offert au "
        "moteur est restreint aux atomes du noyau -- ce n'est pas une "
        "decouverte libre."
    ),
}

#: Etat declare de la confrontation a la voie symbolique concurrente (SL-06).
#:
#: La confrontation est **faite** : Aleph 5 tourne sur SWI-Prolog, sur les
#: memes huit grilles de fitness, avec le vocabulaire d'atomes du noyau
#: executable. La mesure, son protocole et ses limites sont dans
#: ``recipe_ilp.PUBLISHED_MEASUREMENT``, qui en est le seul proprietaire ;
#: ce module ne fait que la surfacer. Le rejeu est la ligne de commande
#: ``python scripts/recipe_ilp.py --grids 8 --markdown``.
ILP_CONFRONTATION: dict[str, object] = dict(ril.PUBLISHED_MEASUREMENT)


# --------------------------------------------------------------------------- #
# 2. Corpus et resolution par jeu de recettes
# --------------------------------------------------------------------------- #

def load_corpus(corpus_dir: Path, limit: Optional[int] = None
                ) -> tuple[list[str], dict[str, list[int]]]:
    """Grilles distinctes du pilote et solutions uniques certifiees.

    Delegue a ``recipe_evolution._load_corpus`` (deduplication de
    ``recipe_budget_curve.distinct_puzzles``, certification par
    ``dlx_certificates.solve_certificate``) : le corpus et ses solutions sont
    exactement ceux de la mesure publiee de la tranche 3.
    """
    return rev._load_corpus(corpus_dir, limit)


def solved_grids(puzzles: Sequence[str], recipes: Sequence[rk.Recipe],
                 max_steps: int = DEFAULT_COVERAGE_MAX_STEPS) -> list[str]:
    """Grilles resolues par un jeu de recettes, dans l'ordre du corpus.

    Meme resolution que ``recipe_search.coverage`` : un ``RecipeSet`` (qui
    valide chaque recette) et un ``solve_eager`` par grille. Un jeu vide ne
    resout rien, il n'y a pas d'appel inutile.
    """
    if not recipes:
        return []
    recipe_set = rk.RecipeSet(recipes)
    solved: list[str] = []
    for puzzle in puzzles:
        state = rk.State.from_puzzle(puzzle)
        if rs.solve_eager(state, recipe_set, max_steps=max_steps).solved:
            solved.append(puzzle)
    return solved


def normalise_budgets(budgets: Sequence[int]) -> list[int]:
    """Budgets tries et dedoublonnes ; refuse une liste vide ou negative."""
    values = sorted({int(budget) for budget in budgets})
    if not values:
        raise ValueError("liste de budgets vide")
    if values[0] < 0:
        raise ValueError("budget negatif : " + repr(values[0]))
    return values


def _incremental_coverage(puzzles: Sequence[str],
                          recipe_sets: Sequence[Sequence[rk.Recipe]],
                          max_steps: int) -> list[set[str]]:
    r"""Grilles resolues par des jeux **emboites**, en une seule passe par grille.

    Pour des jeux S_1 subset S_2 subset ... (l'ordre de ``solve_eager`` est
    celui du jeu, les recettes nouvelles etant ajoutees en fin), la resolution
    sous S_{i+1} rejoue exactement les pas de S_i jusqu'a son arret : chaque
    pas choisit la premiere recette qui progresse, et les recettes de S_i
    precedent toutes celles de S_{i+1} \ S_i. Reprendre l'etat a l'arret de
    S_i avec S_{i+1}, sur le budget de pas restant (``max_steps`` au total, le
    meme que ``coverage``), rend donc le meme resultat qu'un
    ``solve_eager`` neuf avec S_{i+1}. Un seul parcours des grilles suffit
    pour tous les points ; la parite avec ``recipe_search.coverage`` est
    testee.
    """
    if not recipe_sets:
        return []
    validated = [rk.RecipeSet(recipes) for recipes in recipe_sets]
    solved: list[set[str]] = [set() for _ in validated]
    for puzzle in puzzles:
        state = rk.State.from_puzzle(puzzle)
        used = 0
        is_solved = False
        for index, recipe_set in enumerate(validated):
            if not is_solved and used < max_steps:
                result = rs.solve_eager(state, recipe_set, max_steps=max_steps - used)
                state = result.state
                used += len(result.steps)
                is_solved = result.solved
            if is_solved:
                solved[index].add(puzzle)
    return solved


# --------------------------------------------------------------------------- #
# 3. Courbe de l'enumeration canonique
# --------------------------------------------------------------------------- #

def _enumeration_sweep(
        puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
        budgets: Sequence[int], *, grids_per_recipe: Optional[int],
        max_length: Optional[int], tables: rev.GeneTables, grammar: rs.Grammar,
        sample_rate: int, max_steps: int, coverage_max_steps: int
        ) -> tuple[dict[str, object], dict[int, dict[str, object]]]:
    """Un seul balayage de l'enumeration, des points a chaque budget.

    L'ordre de generation est celui de ``enumerate_recipes`` : le plancher de
    la tranche 3 consomme les premieres recettes dans ce meme ordre. Un seul
    ``Evaluator`` cumule les recettes utiles ; chaque budget est un instantane
    de ce cumul, mesure par ``solved_grids``.
    """
    ordered = normalise_budgets(budgets)
    evaluator = rev.Evaluator(
        puzzles, solutions, max(ordered), tables=tables, grammar=grammar,
        sample_rate=sample_rate, grids_per_recipe=grids_per_recipe,
        max_steps=max_steps)
    recipes = rs.enumerate_recipes(max_length=max_length, grammar=grammar)
    available = len(recipes)
    useful_by_budget: dict[int, list[rk.Recipe]] = {}
    evaluations_by_budget: dict[int, int] = {}
    cursor = 0
    for budget in ordered:
        while evaluator.evaluations < budget and cursor < available:
            evaluator.fitness_of_recipe(recipes[cursor])
            cursor += 1
        useful_by_budget[budget] = evaluator.useful()
        evaluations_by_budget[budget] = evaluator.evaluations
    del recipes  # la liste complete (jusqu'a ~2 M de recettes) n'est plus utile
    # Les jeux utiles de l'enumeration sont emboites (le cache ne fait que
    # s'allonger) : une seule passe par grille rend la couverture de tous les
    # points, equivalente a un coverage neuf par point (teste).
    solved_sets = _incremental_coverage(
        puzzles, [useful_by_budget[budget] for budget in ordered],
        coverage_max_steps)
    points: list[dict[str, object]] = []
    snapshots: dict[int, dict[str, object]] = {}
    for budget, solved in zip(ordered, solved_sets):
        useful = useful_by_budget[budget]
        points.append({
            "budget": budget,
            "evaluations": evaluations_by_budget[budget],
            "useful_count": len(useful),
            "solved": len(solved),
        })
        snapshots[budget] = {"recipes": useful, "solved": set(solved)}
    return {"search": "enumeration", "recipes_available": available,
            "points": points}, snapshots


def enumeration_curve(puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
                      budgets: Sequence[int] = DEFAULT_BUDGETS, *,
                      grids_per_recipe: Optional[int] = PUBLISHED_FITNESS_GRIDS,
                      max_length: Optional[int] = None,
                      tables: Optional[rev.GeneTables] = None,
                      grammar: rs.Grammar = rs.GRAMMAR, sample_rate: int = 1,
                      max_steps: int = DEFAULT_SCREEN_MAX_STEPS,
                      coverage_max_steps: int = DEFAULT_COVERAGE_MAX_STEPS
                      ) -> dict[str, object]:
    """Courbe resolues/k du plancher de l'enumeration canonique.

    ``grids_per_recipe`` est l'echantillon de fitness de l'ecran (8 par defaut,
    comme la mesure publiee) ; ``coverage_max_steps`` borne la resolution de la
    couverture, mesuree sur les grilles entieres passees en argument.
    """
    if tables is None:
        tables = rev.build_tables(grammar)
    result, _snapshots = _enumeration_sweep(
        puzzles, solutions, budgets, grids_per_recipe=grids_per_recipe,
        max_length=max_length, tables=tables, grammar=grammar,
        sample_rate=sample_rate, max_steps=max_steps,
        coverage_max_steps=coverage_max_steps)
    return result


# --------------------------------------------------------------------------- #
# 4. Courbe de l'evolution MGS
# --------------------------------------------------------------------------- #

def _evolution_sweep(
        puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
        budgets: Sequence[int], *, seeds: Sequence[int], algorithm: str,
        population: int, generations: int, island_nb: int,
        migration_period: int, grids_per_recipe: Optional[int],
        tables: rev.GeneTables, grammar: rs.Grammar, sample_rate: int,
        max_steps: int, coverage_max_steps: int
        ) -> tuple[dict[str, object], dict[tuple[int, int], dict[str, object]]]:
    """Un run par budget (et par graine), avec reutilisation apres convergence.

    ``evolve`` ne branche sur le budget que par ``evaluator.remaining`` : si un
    run s'arrete sur les generations avec ``evaluations < budget``, le budget
    n'a jamais borne d'evaluation et tout budget superieur rejoue exactement le
    meme run (meme graine, memes tirages). Les points suivants reutilisent ce
    resultat, ce qui evite de relancer et de re-mesurer une couverture identique.
    """
    ordered = normalise_budgets(budgets)
    if not seeds:
        raise ValueError("liste de graines vide")
    points: list[dict[str, object]] = []
    snapshots: dict[tuple[int, int], dict[str, object]] = {}
    for seed in seeds:
        converged: Optional[dict[str, object]] = None
        for budget in ordered:
            if converged is not None:
                payload = converged
                points.append({
                    "seed": seed,
                    "budget": budget,
                    "evaluations": payload["evaluations"],
                    "useful_count": payload["useful_count"],
                    "solved": len(payload["solved"]),
                    "budget_exhausted": False,
                })
                snapshots[(seed, budget)] = payload
                continue
            result = rev.evolve(
                puzzles=puzzles, solutions=solutions, budget=budget,
                algorithm=algorithm, seed=seed, population=population,
                generations=generations, island_nb=island_nb,
                migration_period=migration_period, tables=tables, grammar=grammar,
                sample_rate=sample_rate, grids_per_recipe=grids_per_recipe,
                max_steps=max_steps)
            useful = list(result["useful_recipes"])
            solved = solved_grids(puzzles, useful, max_steps=coverage_max_steps)
            payload = {
                "recipes": useful,
                "solved": set(solved),
                "evaluations": int(result["evaluations"]),
                "useful_count": len(useful),
            }
            exhausted = payload["evaluations"] >= budget
            points.append({
                "seed": seed,
                "budget": budget,
                "evaluations": payload["evaluations"],
                "useful_count": payload["useful_count"],
                "solved": len(solved),
                "budget_exhausted": exhausted,
            })
            snapshots[(seed, budget)] = payload
            if not exhausted:
                converged = payload
    return {"search": "evolution", "seeds": list(seeds),
            "points": points}, snapshots


def evolution_curve(puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]],
                    budgets: Sequence[int] = DEFAULT_BUDGETS, *,
                    seeds: Sequence[int] = (DEFAULT_SEED,),
                    grids_per_recipe: Optional[int] = PUBLISHED_FITNESS_GRIDS,
                    algorithm: str = "ga", population: int = DEFAULT_POPULATION,
                    generations: int = DEFAULT_GENERATIONS,
                    island_nb: int = DEFAULT_ISLAND_NB,
                    migration_period: int = DEFAULT_MIGRATION_PERIOD,
                    tables: Optional[rev.GeneTables] = None,
                    grammar: rs.Grammar = rs.GRAMMAR, sample_rate: int = 1,
                    max_steps: int = DEFAULT_SCREEN_MAX_STEPS,
                    coverage_max_steps: int = DEFAULT_COVERAGE_MAX_STEPS
                    ) -> dict[str, object]:
    """Courbe resolues/k de l'evolution MGS, a graines fixes.

    Une ligne par (graine, budget) ; ``evaluations`` est le nombre reel de
    recettes distinctes ecrantees, qui peut rester sous le budget quand les
    generations s'epuisent avant lui.
    """
    if tables is None:
        tables = rev.build_tables(grammar)
    result, _snapshots = _evolution_sweep(
        puzzles, solutions, budgets, seeds=seeds, algorithm=algorithm,
        population=population, generations=generations, island_nb=island_nb,
        migration_period=migration_period, grids_per_recipe=grids_per_recipe,
        tables=tables, grammar=grammar, sample_rate=sample_rate,
        max_steps=max_steps, coverage_max_steps=coverage_max_steps)
    return result


# --------------------------------------------------------------------------- #
# 5. Desaccord mesure entre les deux recherches
# --------------------------------------------------------------------------- #

def _length_counts(recipes: Sequence[rk.Recipe]) -> dict[str, int]:
    """Comptage par longueur de motif, cles en chaines pour rester JSON."""
    return {str(length): count
            for length, count in rs.count_by_length(recipes).items()}


def _disagreement(puzzles: Sequence[str], reference_recipes: Sequence[rk.Recipe],
                  evolution_recipes: Sequence[rk.Recipe],
                  reference_solved: Sequence[str],
                  evolution_solved: Sequence[str]) -> dict[str, object]:
    """Desaccord ensemble/ensemble et grille/grille, sans rien rejouer."""
    reference_set = set(reference_solved)
    evolution_set = set(evolution_solved)
    both = reference_set & evolution_set
    only_reference = reference_set - evolution_set
    only_evolution = evolution_set - reference_set
    neither = [puzzle for puzzle in puzzles
               if puzzle not in reference_set and puzzle not in evolution_set]
    reference_keys = {rs.canonical_key(recipe) for recipe in reference_recipes}
    evolution_keys = {rs.canonical_key(recipe) for recipe in evolution_recipes}
    shared_keys = reference_keys & evolution_keys
    return {
        "grids": {
            "total": len(puzzles),
            "both": len(both),
            "only_reference": len(only_reference),
            "only_evolution": len(only_evolution),
            "neither": len(neither),
            "only_reference_list": sorted(only_reference),
            "only_evolution_list": sorted(only_evolution),
        },
        "recipes": {
            "reference_count": len(reference_keys),
            "evolution_count": len(evolution_keys),
            "shared": len(shared_keys),
            "only_reference": len(reference_keys - evolution_keys),
            "only_evolution": len(evolution_keys - reference_keys),
            "only_reference_keys": sorted(reference_keys - evolution_keys),
            "only_evolution_keys": sorted(evolution_keys - reference_keys),
            "reference_lengths": _length_counts(reference_recipes),
            "evolution_lengths": _length_counts(evolution_recipes),
        },
        "gap": len(evolution_set) - len(reference_set),
    }


def measure_disagreement(puzzles: Sequence[str],
                         reference_recipes: Sequence[rk.Recipe],
                         evolution_recipes: Sequence[rk.Recipe], *,
                         max_steps: int = DEFAULT_COVERAGE_MAX_STEPS
                         ) -> dict[str, object]:
    """Desaccord entre deux jeux de recettes : grilles et recettes."""
    reference_solved = solved_grids(puzzles, reference_recipes, max_steps=max_steps)
    evolution_solved = solved_grids(puzzles, evolution_recipes, max_steps=max_steps)
    return _disagreement(puzzles, reference_recipes, evolution_recipes,
                         reference_solved, evolution_solved)


# --------------------------------------------------------------------------- #
# 6. Orchestration : courbes + desaccord + limites
# --------------------------------------------------------------------------- #

def compare_searches(
        puzzles: Sequence[str], solutions: Mapping[str, Sequence[int]], *,
        budgets: Sequence[int] = DEFAULT_BUDGETS,
        reference_budget: int = PUBLISHED_BUDGET,
        seeds: Sequence[int] = (DEFAULT_SEED,),
        grids_per_recipe: Optional[int] = PUBLISHED_FITNESS_GRIDS,
        max_length: Optional[int] = None, algorithm: str = "ga",
        population: int = DEFAULT_POPULATION, generations: int = DEFAULT_GENERATIONS,
        island_nb: int = DEFAULT_ISLAND_NB,
        migration_period: int = DEFAULT_MIGRATION_PERIOD,
        tables: Optional[rev.GeneTables] = None,
        grammar: rs.Grammar = rs.GRAMMAR, sample_rate: int = 1,
        max_steps: int = DEFAULT_SCREEN_MAX_STEPS,
        coverage_max_steps: int = DEFAULT_COVERAGE_MAX_STEPS
        ) -> dict[str, object]:
    """Courbes des deux recherches, desaccord au budget de reference, limites.

    Le meme protocole (budgets, echantillon de fitness, pas d'ecran, pas de
    couverture, graine) est applique aux deux cotes. Le desaccord est mesure
    au ``reference_budget`` (400 par defaut, celui de la mesure publiee) sur les
    instantanes deja calcules : aucune grille n'est resolue une seconde fois.
    """
    if reference_budget < 0:
        raise ValueError("budget de reference negatif")
    seed_list = tuple(int(seed) for seed in seeds)
    if not seed_list:
        raise ValueError("liste de graines vide")
    ordered = normalise_budgets(tuple(budgets) + (int(reference_budget),))
    if tables is None:
        tables = rev.build_tables(grammar)

    enumeration, enumeration_snapshots = _enumeration_sweep(
        puzzles, solutions, ordered, grids_per_recipe=grids_per_recipe,
        max_length=max_length, tables=tables, grammar=grammar,
        sample_rate=sample_rate, max_steps=max_steps,
        coverage_max_steps=coverage_max_steps)
    evolution, evolution_snapshots = _evolution_sweep(
        puzzles, solutions, ordered, seeds=seed_list, algorithm=algorithm,
        population=population, generations=generations, island_nb=island_nb,
        migration_period=migration_period, grids_per_recipe=grids_per_recipe,
        tables=tables, grammar=grammar, sample_rate=sample_rate,
        max_steps=max_steps, coverage_max_steps=coverage_max_steps)

    reference_side = enumeration_snapshots[int(reference_budget)]
    evolution_side = evolution_snapshots[(seed_list[0], int(reference_budget))]
    disagreement = _disagreement(
        puzzles, reference_side["recipes"], evolution_side["recipes"],
        reference_side["solved"], evolution_side["solved"])

    return {
        "issue": "#30417 tranches 4-5",
        "grids": len(puzzles),
        "protocol": {
            "budgets": ordered,
            "reference_budget": int(reference_budget),
            "seed": seed_list[0],
            "seeds": list(seed_list),
            "grids_per_recipe": grids_per_recipe,
            "sample_rate": sample_rate,
            "screen_max_steps": max_steps,
            "coverage_max_steps": coverage_max_steps,
            "max_length": max_length,
            "algorithm": algorithm,
            "population": population,
            "generations": generations,
            "island_nb": island_nb,
            "migration_period": migration_period,
        },
        "enumeration": enumeration,
        "evolution": evolution,
        "disagreement": disagreement,
        "published_target": dict(PUBLISHED_TARGET),
        "limits": dict(LIMITS),
        "ilp_confrontation": dict(ILP_CONFRONTATION),
    }


def run(corpus_dir: Path, *, limit: Optional[int] = None,
        **kwargs: object) -> dict[str, object]:
    """Compare les recherches et indique le chemin du corpus relatif à Sudoku.

    Pour un corpus externe, le rapport indique null sans exposer son chemin.
    """
    puzzles, solutions = load_corpus(corpus_dir, limit=limit)
    result = compare_searches(puzzles, solutions, **kwargs)
    resolved_corpus = corpus_dir.resolve()
    sudoku_root = _SUDOKU.resolve()
    result["corpus_dir"] = (
        resolved_corpus.relative_to(sudoku_root).as_posix()
        if resolved_corpus.is_relative_to(sudoku_root) else None
    )
    return result


# --------------------------------------------------------------------------- #
# 7. Rendu et ligne de commande
# --------------------------------------------------------------------------- #

def render_markdown(result: Mapping[str, object]) -> str:
    """Tableaux des deux courbes, desaccord mesure, limites et etat ILP."""
    grids = int(result["grids"])
    protocol = result["protocol"]
    assert isinstance(protocol, dict)
    lines: list[str] = [
        f"Grilles du corpus : {grids}",
        f"Budgets : {', '.join(str(b) for b in protocol['budgets'])}",
        f"Fitness : {protocol['grids_per_recipe']} grilles par recette ; "
        f"graine {protocol['seed']} ; algorithme {protocol['algorithm']}",
        "",
        "## Courbe de l'enumeration canonique (plancher)",
        "",
    ]
    enumeration = result["enumeration"]
    assert isinstance(enumeration, dict)
    lines.append("| Budget k | Evaluations | Recettes utiles | Grilles resolues |")
    lines.append("|---:|---:|---:|---:|")
    for point in enumeration["points"]:
        lines.append(
            f"| {point['budget']} | {point['evaluations']} | "
            f"{point['useful_count']} | {point['solved']} / {grids} |")
    lines += ["", "## Courbe de l'evolution MGS", "",
              "| Graine | Budget k | Evaluations | Recettes utiles | Grilles resolues |",
              "|---:|---:|---:|---:|---:|"]
    evolution = result["evolution"]
    assert isinstance(evolution, dict)
    for point in evolution["points"]:
        lines.append(
            f"| {point['seed']} | {point['budget']} | {point['evaluations']} | "
            f"{point['useful_count']} | {point['solved']} / {grids} |")

    disagreement = result["disagreement"]
    assert isinstance(disagreement, dict)
    grid_part = disagreement["grids"]
    recipe_part = disagreement["recipes"]
    assert isinstance(grid_part, dict) and isinstance(recipe_part, dict)
    lines += [
        "",
        f"## Desaccord mesure (budget {protocol['reference_budget']})",
        "",
        f"Ecart de couverture (evolution - plancher) : {disagreement['gap']:+d} grilles",
        "",
        "| Grilles | Nombre |",
        "|---|---:|",
        f"| resolues par les deux | {grid_part['both']} |",
        f"| plancher seulement | {grid_part['only_reference']} |",
        f"| evolution seulement | {grid_part['only_evolution']} |",
        f"| aucune des deux | {grid_part['neither']} |",
        "",
        "| Recettes utiles | Nombre |",
        "|---|---:|",
        f"| plancher | {recipe_part['reference_count']} |",
        f"| evolution | {recipe_part['evolution_count']} |",
        f"| communes | {recipe_part['shared']} |",
        f"| plancher seulement | {recipe_part['only_reference']} |",
        f"| evolution seulement | {recipe_part['only_evolution']} |",
        "",
        "## Limites declarees",
        "",
    ]
    limits = result["limits"]
    assert isinstance(limits, dict)
    for name, statement in limits.items():
        lines.append(f"- **{name}** : {statement}")
    ilp = result["ilp_confrontation"]
    assert isinstance(ilp, dict)
    target = result["published_target"]
    assert isinstance(target, dict)
    lines += [
        "",
        "## Confrontation ILP (SL-06)",
        "",
        f"Statut : {ilp['status']}",
        "",
        ril.render_markdown(ilp),
        "",
        "## Mesure annoncee (tranche 3, #32206, rejouee sur la tete courante)",
        "",
        f"plancher {target['reference_solved']}/{target['grids']} a "
        f"{target['reference_evaluations']} evals ; evolution "
        f"{target['evolution_solved']}/{target['grids']} a "
        f"{target['evolution_evaluations']} evals ; ecart {int(target['gap']):+d}.",
        "",
    ]
    return "\n".join(lines)


def _parse_budgets(text: str) -> list[int]:
    return [int(part) for part in text.split(",") if part.strip()]


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Rejoue les courbes, le desaccord et les limites sur le corpus du pilote."""
    parser = argparse.ArgumentParser(
        description="Courbes resolues/186 contre k, desaccord et limites "
                    "(#30417, tranches 4-5).")
    parser.add_argument("--corpus-dir", type=Path,
                        default=_SUDOKU / "Puzzles",
                        help="dossier des six corpus du pilote")
    parser.add_argument("--limit", type=int, default=None,
                        help="borne le nombre de grilles distinctes (diagnostic)")
    parser.add_argument("--budgets", type=_parse_budgets, default=list(DEFAULT_BUDGETS),
                        help="budgets k de la courbe, separes par des virgules")
    parser.add_argument("--reference-budget", type=int, default=PUBLISHED_BUDGET,
                        help="budget du desaccord mesure (defaut : 400)")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--grids-per-recipe", type=int, default=PUBLISHED_FITNESS_GRIDS)
    parser.add_argument("--max-length", type=int, default=None)
    parser.add_argument("--algorithm", choices=rev.ALLOWED_ALGORITHMS, default="ga")
    parser.add_argument("--population", type=int, default=DEFAULT_POPULATION)
    parser.add_argument("--generations", type=int, default=DEFAULT_GENERATIONS)
    parser.add_argument("--island-nb", type=int, default=DEFAULT_ISLAND_NB)
    parser.add_argument("--migration-period", type=int, default=DEFAULT_MIGRATION_PERIOD)
    parser.add_argument("--sample-rate", type=int, default=1)
    parser.add_argument("--max-steps", type=int, default=DEFAULT_SCREEN_MAX_STEPS)
    parser.add_argument("--json", type=Path, default=None)
    parser.add_argument("--markdown", action="store_true")
    args = parser.parse_args(argv)

    result = run(
        args.corpus_dir, limit=args.limit, budgets=args.budgets,
        reference_budget=args.reference_budget, seeds=(args.seed,),
        grids_per_recipe=args.grids_per_recipe, max_length=args.max_length,
        algorithm=args.algorithm, population=args.population,
        generations=args.generations, island_nb=args.island_nb,
        migration_period=args.migration_period, sample_rate=args.sample_rate,
        max_steps=args.max_steps)
    if args.json is not None:
        args.json.write_text(json.dumps(result, indent=1, ensure_ascii=False),
                             encoding="utf-8")
    if args.markdown:
        print(render_markdown(result))
    else:
        reference = next(point for point in result["enumeration"]["points"]
                         if point["budget"] == args.reference_budget)
        evolution = next(point for point in result["evolution"]["points"]
                         if point["budget"] == args.reference_budget)
        print(f"plancher  k={reference['budget']}: {reference['evaluations']} evals, "
              f"{reference['solved']}/{result['grids']}")
        print(f"evolution k={evolution['budget']}: {evolution['evaluations']} evals, "
              f"{evolution['solved']}/{result['grids']}")
        print(f"desaccord : {result['disagreement']['gap']:+d} ; "
              f"ILP : {result['ilp_confrontation']['status']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
