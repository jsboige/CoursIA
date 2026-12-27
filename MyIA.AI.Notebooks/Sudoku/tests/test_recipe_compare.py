"""Scellement de la comparaison des recherches (#30417, tranches 4-5).

Meme discipline que les tests voisins : les proprietes de l'instrument sont
verifiees **avant** toute mesure, et la mesure annoncee de la tranche 3
(plancher 14/186 a 400 evals, evolution 51/186 a 104 evals, ecart +37) est
rejouee par la ligne de commande sur le corpus complet, pas fixee ici.

Ce que ces tests prouvent, dans l'ordre :

1. le protocole par defaut est celui de la mesure publiee (budget 400, fitness
   sur 8 grilles par recette, graine 42) ;
2. les limites declarees couvrent les cinq points du plan et la confrontation
   ILP est la **mesure publiee** de ``recipe_ilp`` (faite, pas supposee) ;
3. la resolution par jeu de recettes et la couverture incrementale des jeux
   emboites rendent exactement les memes comptes que ``recipe_search.coverage``
   et que ``recipe_evolution.reference_enumeration`` a budget egal ;
4. la courbe de l'enumeration est monotone en budget, s'arrete a la taille de
   la grammaire, et celle de l'evolution est reproductible a graine egale ;
5. un budget evolutionnaire non epuise n'est pas relance pour les points
   superieurs (meme run, memes comptes) ;
6. le desaccord partitionne grilles et recettes (somme des classes = total) et
   est nul pour deux jeux identiques ;
7. le resultat complet est serialisable en JSON et reproductible a l'identique ;
8. le module n'importe ni horloge ni reseau (controle AST), et la ligne de
   commande tourne sur un corpus borne.

Le corpus de test est le sous-ensemble borne de la tranche 2 (six grilles) :
la mesure complete sur les 186 grilles appartient a la ligne de commande et au
rapport, pas a la CI.
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_compare as rc                                      # noqa: E402
import recipe_evolution as re                                    # noqa: E402
import recipe_ilp as ril                                         # noqa: E402
import recipe_kernel as rk                                       # noqa: E402
import recipe_search as rs                                       # noqa: E402
from dlx_certificates import solve_certificate                   # noqa: E402

PUZZLES_DIR = SUDOKU / "Puzzles"
MODULE_PATH = SUDOKU / "scripts" / "recipe_compare.py"
CORPUS = ("Sudoku_Easy51.txt", "Sudoku_top95.txt", "Sudoku_gen_facile.txt")

_NAKED = next(recipe for recipe in rk.TRANSCRIPTIONS if recipe.name == "naked_single")
_HIDDEN = next(recipe for recipe in rk.TRANSCRIPTIONS if recipe.name == "hidden_single")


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


# --------------------------------------------------------------------------- #
# 1. Protocole et limites declarees
# --------------------------------------------------------------------------- #

def test_protocol_defaults_are_the_published_ones() -> None:
    """Le protocole par defaut est celui de la tranche 3 annoncee."""
    assert rc.DEFAULT_SEED == 42
    assert rc.PUBLISHED_BUDGET == 400
    assert rc.PUBLISHED_FITNESS_GRIDS == 8
    assert rc.PUBLISHED_BUDGET in rc.DEFAULT_BUDGETS
    assert list(rc.DEFAULT_BUDGETS) == sorted(set(rc.DEFAULT_BUDGETS))
    target = rc.PUBLISHED_TARGET
    assert target["grids"] == 186
    assert target["reference_evaluations"] == 400
    assert target["reference_solved"] == 14
    assert target["evolution_evaluations"] == 104
    assert target["evolution_solved"] == 51
    assert target["gap"] == target["evolution_solved"] - target["reference_solved"] == 37


def test_announced_measure_is_the_replayed_one_and_keeps_the_former() -> None:
    """La mesure annoncee est celle du code actuel ; l'ancienne reste lisible.

    La mesure de #32206 (evolution 49/186 a 69 evals) datait d'avant la
    canonicalisation #32473. Le commentaire coordinateur du 2026-12-24
    09:06Z sur #30417 demande d'annoncer celle du code actuel : elle est la
    valeur principale, l'ancienne est conservee comme provenance, et le
    plancher n'a pas bouge entre les deux.
    """
    target = rc.PUBLISHED_TARGET
    former = target["superseded"]
    assert isinstance(former, dict)
    assert former["evolution_evaluations"] == 69
    assert former["evolution_solved"] == 49
    assert former["gap"] == 35
    assert target["evolution_solved"] > former["evolution_solved"]
    assert target["evolution_evaluations"] > former["evolution_evaluations"]
    assert target["evolution_evaluations"] < target["budget"]
    assert target["reference_solved"] == former["reference_solved"]
    assert target["reference_evaluations"] == former["reference_evaluations"]


def test_normalise_budgets_sorts_dedups_and_rejects_bad_input() -> None:
    assert rc.normalise_budgets([24, 12, 24, 0]) == [0, 12, 24]
    with pytest.raises(ValueError):
        rc.normalise_budgets([])
    with pytest.raises(ValueError):
        rc.normalise_budgets([-1])


def test_limits_declare_the_required_points() -> None:
    """Corpus, noyau borne, pas de LLM mutateur, ce que k ne dit pas."""
    limits = rc.LIMITS
    for name in ("corpus", "noyau", "mutateur", "budget",
                 "ce_que_k_ne_dit_pas", "soundness", "ilp"):
        assert name in limits, name
        assert isinstance(limits[name], str) and limits[name].strip()
    assert "186" in limits["corpus"]
    assert "borne" in limits["noyau"]
    assert "LLM" in limits["mutateur"]
    assert "8 grilles" in limits["budget"]
    assert "k" in limits["budget"]
    assert "optimalite" in limits["ce_que_k_ne_dit_pas"]


def test_ilp_confrontation_is_the_published_measurement() -> None:
    """La confrontation ILP est faite : le module en est le seul proprietaire.

    ``recipe_compare`` ne fait que surfacer la mesure publiee de
    ``recipe_ilp`` : les deux dict sont egaux, le statut est ``run`` et la
    limite declaree le dit.
    """
    confrontation = rc.ILP_CONFRONTATION
    assert confrontation == ril.PUBLISHED_MEASUREMENT
    assert confrontation["status"] == "run"
    tasks = confrontation["tasks"]
    assert isinstance(tasks, list) and len(tasks) == len(ril.TASKS)
    assert "FAITE" in rc.LIMITS["ilp"]


def test_ilp_confrontation_module_path_exists() -> None:
    """Le module de la confrontation cite est un fichier vivant de la serie.

    Revue ai-01 du 2026-12-22 : l'ancien etat citait le chemin d'un carnet,
    mort depuis un deplacement, sans qu'aucun test ne le remarque. Le chemin
    cite doit designer un fichier suivi, sinon la mesure publiee pointe vers
    rien.
    """
    module = rc.ILP_CONFRONTATION["module"]
    assert isinstance(module, str) and module.endswith(".py")
    assert (SUDOKU.parents[1] / module).is_file(), module


# --------------------------------------------------------------------------- #
# 2. Resolution et couverture : parite avec les organes
# --------------------------------------------------------------------------- #

def test_solved_grids_matches_coverage(subset: list[str]) -> None:
    solved = rc.solved_grids(subset, [_NAKED])
    expected = rs.coverage([[_NAKED]], subset)[0]
    assert len(solved) == expected
    assert set(solved) <= set(subset)
    assert rc.solved_grids(subset, []) == []
    assert len(set(solved)) == len(solved)


def test_incremental_coverage_matches_coverage_at_every_point(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """La passe incrementale rend le meme compte qu'un coverage neuf par point."""
    budgets = [0, 4, 20]
    curve = rc.enumeration_curve(
        subset, solutions, budgets=budgets, max_length=3,
        grids_per_recipe=1, tables=tables)
    for point in curve["points"]:
        reference = re.reference_enumeration(
            puzzles=subset, solutions=solutions, budget=point["budget"],
            tables=tables, max_length=3, grids_per_recipe=1)
        useful = reference["useful_recipes"]
        fresh = rs.coverage([useful], subset)[0] if useful else 0
        assert point["evaluations"] == reference["evaluations"]
        assert point["useful_count"] == reference["useful_count"]
        assert point["solved"] == fresh


def test_enumeration_curve_matches_the_published_reference_organ(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Un point de courbe = un reference_enumeration au meme budget."""
    curve = rc.enumeration_curve(
        subset, solutions, budgets=[8, 16], max_length=3,
        grids_per_recipe=1, tables=tables)
    assert [point["budget"] for point in curve["points"]] == [8, 16]
    for point in curve["points"]:
        reference = re.reference_enumeration(
            puzzles=subset, solutions=solutions, budget=point["budget"],
            tables=tables, max_length=3, grids_per_recipe=1)
        assert point["evaluations"] == reference["evaluations"] == point["budget"]


# --------------------------------------------------------------------------- #
# 3. Courbe de l'enumeration
# --------------------------------------------------------------------------- #

def test_enumeration_curve_is_monotone_and_bounded(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    curve = rc.enumeration_curve(
        subset, solutions, budgets=[0, 4, 12, 30], max_length=3,
        grids_per_recipe=1, tables=tables)
    points = curve["points"]
    assert [point["budget"] for point in points] == [0, 4, 12, 30]
    assert points[0] == {"budget": 0, "evaluations": 0,
                         "useful_count": 0, "solved": 0}
    evaluations = [point["evaluations"] for point in points]
    useful = [point["useful_count"] for point in points]
    solved = [point["solved"] for point in points]
    assert evaluations == sorted(evaluations)
    assert useful == sorted(useful)
    assert solved == sorted(solved)
    for point in points:
        assert point["evaluations"] <= point["budget"]
        assert 0 <= point["solved"] <= len(subset)
        assert 0 <= point["useful_count"] <= point["evaluations"]


def test_enumeration_curve_stops_at_grammar_size(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Au-dela de la grammaire, le point est plafonne, pas invente."""
    curve = rc.enumeration_curve(
        subset, solutions, budgets=[2, 50], max_length=2,
        grids_per_recipe=1, tables=tables)
    available = len(rs.enumerate_recipes(max_length=2))
    assert curve["recipes_available"] == available == 5
    first, last = curve["points"]
    assert first["evaluations"] == 2
    assert last["evaluations"] == available
    assert last["useful_count"] <= last["evaluations"]


# --------------------------------------------------------------------------- #
# 4. Courbe de l'evolution
# --------------------------------------------------------------------------- #

def test_evolution_curve_matches_evolve_and_is_reproducible(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Un point = un evolve au meme budget, et deux runs rendent le meme point."""
    kwargs = dict(budgets=[16], seeds=(19,), grids_per_recipe=1,
                  population=4, generations=2, tables=tables)
    left = rc.evolution_curve(subset, solutions, **kwargs)
    right = rc.evolution_curve(subset, solutions, **kwargs)
    assert left == right
    point = left["points"][0]
    direct = re.evolve(puzzles=subset, solutions=solutions, budget=16,
                       seed=19, population=4, generations=2, tables=tables,
                       grids_per_recipe=1)
    useful = direct["useful_recipes"]
    solved = rs.coverage([useful], subset)[0] if useful else 0
    assert point["evaluations"] == direct["evaluations"]
    assert point["useful_count"] == direct["useful_count"] == len(useful)
    assert point["solved"] == solved


def test_evolution_curve_does_not_restart_above_convergence(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    """Un budget non epuise fixe le run : les points suivants le reutilisent."""
    curve = rc.evolution_curve(
        subset, solutions, budgets=[10, 100], seeds=(7,), grids_per_recipe=1,
        population=4, generations=1, tables=tables, max_steps=10)
    first, second = curve["points"]
    assert first["budget_exhausted"] is False
    assert second["budget_exhausted"] is False
    assert first["evaluations"] < first["budget"]
    assert second["evaluations"] == first["evaluations"]
    assert second["useful_count"] == first["useful_count"]
    assert second["solved"] == first["solved"]
    direct = re.evolve(puzzles=subset, solutions=solutions, budget=100,
                       seed=7, population=4, generations=1, tables=tables,
                       grids_per_recipe=1, max_steps=10)
    assert direct["evaluations"] == first["evaluations"]


def test_evolution_curve_rejects_empty_seeds(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    with pytest.raises(ValueError):
        rc.evolution_curve(subset, solutions, budgets=[10], seeds=(),
                           tables=tables, population=4, generations=1)


# --------------------------------------------------------------------------- #
# 5. Desaccord mesure
# --------------------------------------------------------------------------- #

def test_disagreement_partitions_grids_and_recipes(subset: list[str]) -> None:
    result = rc.measure_disagreement(subset, [_NAKED], [_NAKED, _HIDDEN])
    grids = result["grids"]
    assert grids["total"] == len(subset)
    assert (grids["both"] + grids["only_reference"] + grids["only_evolution"]
            + grids["neither"] == len(subset))
    reference_solved = grids["both"] + grids["only_reference"]
    evolution_solved = grids["both"] + grids["only_evolution"]
    assert len(grids["only_reference_list"]) == grids["only_reference"]
    assert len(grids["only_evolution_list"]) == grids["only_evolution"]
    recipes = result["recipes"]
    assert recipes["reference_count"] == 1
    assert recipes["evolution_count"] == 2
    assert recipes["shared"] == 1
    assert recipes["only_reference"] == 0
    assert recipes["only_evolution"] == 1
    assert recipes["only_evolution_keys"] == [rs.canonical_key(_HIDDEN)]
    assert result["gap"] == evolution_solved - reference_solved
    assert sum(recipes["reference_lengths"].values()) == recipes["reference_count"]


def test_disagreement_is_null_for_identical_sets(subset: list[str]) -> None:
    same = rc.measure_disagreement(subset, [_NAKED], [_NAKED])
    assert same["gap"] == 0
    assert same["grids"]["only_reference"] == 0
    assert same["grids"]["only_evolution"] == 0
    assert same["recipes"]["shared"] == 1
    assert same["recipes"]["only_reference"] == 0
    assert same["recipes"]["only_evolution"] == 0
    empty = rc.measure_disagreement(subset, [], [])
    assert empty["grids"]["neither"] == len(subset)
    assert empty["grids"]["both"] == 0
    assert empty["gap"] == 0


# --------------------------------------------------------------------------- #
# 6. Orchestration, rendu, CLI et scellement du module
# --------------------------------------------------------------------------- #

def test_compare_searches_is_json_safe_and_reproducible(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    kwargs = dict(
        budgets=[8, 16], reference_budget=16, seeds=(19,),
        grids_per_recipe=1, max_length=3, tables=tables,
        population=6, generations=2)
    left = rc.compare_searches(subset, solutions, **kwargs)
    right = rc.compare_searches(subset, solutions, **kwargs)
    assert left == right
    payload = json.dumps(left, sort_keys=True)
    assert isinstance(payload, str) and payload
    assert left["grids"] == len(subset)
    protocol = left["protocol"]
    assert protocol["reference_budget"] == 16
    assert protocol["budgets"] == [8, 16]
    assert protocol["seed"] == 19
    for side in ("enumeration", "evolution"):
        budgets = [point["budget"] for point in left[side]["points"]]
        assert budgets == [8, 16]
    assert left["disagreement"]["grids"]["total"] == len(subset)
    assert left["limits"] == rc.LIMITS
    assert left["ilp_confrontation"] == rc.ILP_CONFRONTATION
    assert left["published_target"] == rc.PUBLISHED_TARGET


def test_compare_searches_adds_the_reference_budget_to_the_curve(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    result = rc.compare_searches(
        subset, solutions, budgets=[8], reference_budget=16, seeds=(19,),
        grids_per_recipe=1, max_length=3, tables=tables,
        population=4, generations=1)
    assert result["protocol"]["budgets"] == [8, 16]
    assert [p["budget"] for p in result["enumeration"]["points"]] == [8, 16]
    assert [p["budget"] for p in result["evolution"]["points"]] == [8, 16]


def test_render_markdown_lists_curves_disagreement_limits_and_ilp(
        subset: list[str], solutions: dict[str, list[int]],
        tables: re.GeneTables) -> None:
    result = rc.compare_searches(
        subset, solutions, budgets=[8, 16], reference_budget=16, seeds=(19,),
        grids_per_recipe=1, max_length=3, tables=tables,
        population=4, generations=1)
    text = rc.render_markdown(result)
    assert "Courbe de l'enumeration canonique" in text
    assert "Courbe de l'evolution MGS" in text
    assert "Desaccord mesure" in text
    assert "Limites declarees" in text
    assert "Confrontation ILP" in text
    assert "Statut : run" in text
    assert "Mesure annoncee" in text
    # La ligne de la mesure annoncee est derivee de ``PUBLISHED_TARGET`` : les
    # chiffres ne sont jamais ecrits deux fois.
    assert "plancher 14/186 a 400 evals ; evolution 51/186 a 104 evals ; ecart +37." in text
    assert "49/186" not in text
    assert f"{len(subset)}" in text


def test_module_imports_no_clock_and_no_network() -> None:
    """Aucune horloge, aucun reseau, aucun alea hors graine : controle AST."""
    tree = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    imported: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported.add(node.module.split(".")[0])
    allowed = {"__future__", "argparse", "json", "sys", "pathlib",
               "typing", "recipe_evolution", "recipe_ilp", "recipe_kernel",
               "recipe_search"}
    assert imported <= allowed, sorted(imported - allowed)
    forbidden = {"time", "datetime", "socket", "urllib", "http", "requests",
                 "subprocess", "random", "secrets", "os"}
    assert not (imported & forbidden)


def test_load_corpus_limit_gives_certified_solutions() -> None:
    puzzles, solutions = rc.load_corpus(PUZZLES_DIR, limit=2)
    assert len(puzzles) == 2
    assert set(solutions) == set(puzzles)
    for puzzle in puzzles:
        assert len(puzzle) == 81
        assert len(solutions[puzzle]) == 81


def test_cli_runs_on_a_bounded_corpus(tmp_path: Path) -> None:
    target = tmp_path / "compare.json"
    code = rc.main([
        "--corpus-dir", str(PUZZLES_DIR.resolve()),
        "--limit", "2", "--budgets", "2,4", "--reference-budget", "4",
        "--max-length", "3", "--grids-per-recipe", "1",
        "--population", "4", "--generations", "1", "--json", str(target),
    ])
    assert code == 0
    data = json.loads(target.read_text(encoding="utf-8"))
    assert data["corpus_dir"] == "Puzzles"
    assert data["grids"] == 2
    assert data["protocol"]["budgets"] == [2, 4]
    assert data["ilp_confrontation"]["status"] == "run"


def test_run_does_not_report_external_corpus_path(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def load(path: Path, limit: int | None = None):
        assert path == tmp_path
        assert limit == 2
        return [], {}

    monkeypatch.setattr(rc, "load_corpus", load)
    monkeypatch.setattr(rc, "compare_searches", lambda puzzles, solutions: {})
    assert rc.run(tmp_path, limit=2)["corpus_dir"] is None
