"""Pont recettes candidates -> controle de derivation natif (#32086).

Le controle natif (``trace_document``) rejoue la regle nommee sur l'etat
declare et exige une fidelite exacte. Ces tests fixent, sur le sous-ensemble
de test a six grilles, ce que le pont mesure :

1. une inference de recette transcrite qui **egale** l'effet de la regle
   nommee est ``represented`` ; un document complet dont le premier pas est
   construit depuis la recette est accepte par ``verify_document`` ;
2. une inference **vraie** d'une recette transcrite qui differe de l'effet de
   la regle nommee est ``true_but_other_effect`` : la fidelite du controle
   natif la refuserait (temoignage differentiant) ;
3. une recette candidate non transcrite est ``non_representable`` quand aucune
   regle nommee ne reproduit son effet (``r6f9536760a``), et ``represented``
   quand une regle nommee le reproduit exactement (``r5938a6c06d`` egale
   ``naked_single`` sur la grille 0 : la correspondance se mesure par effet,
   pas par transcription) ;
4. le temoin negatif ``naked_pair_without_eq`` produit un effet que l'oracle
   exact rejette -> ``invalid`` ;
5. une recette muette rend ``no_match`` ;
6. ``transcribed_rule`` reconnait six transcriptions pour cinq noms, les deux
   orientations de ``pointing_pair`` partageant un nom. Le classement va de la
   recette vers la regle : ``no_match`` ne dit pas que la regle est muette ;
7. la chaine complete part d'une recette produite par ``recipe_evolution``
   (graine 42, six generations) et mene au document de trace verifie.
"""
from __future__ import annotations

import sys
from copy import deepcopy
from dataclasses import replace
from pathlib import Path

import pytest

SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_evolution as evolution                          # noqa: E402
import recipe_kernel as rk                                    # noqa: E402
import recipe_search as rs                                    # noqa: E402
import recipe_trace_bridge as bridge                          # noqa: E402
from dlx_certificates import solve_certificate                # noqa: E402
from inference_trace import InferenceSolver                   # noqa: E402
from trace_document import verify_document                    # noqa: E402

RULE_ORDER = set(InferenceSolver.RULE_ORDER)

PUZZLES_DIR = SUDOKU / "Puzzles"
CORPUS = ("Sudoku_Easy51.txt", "Sudoku_top95.txt", "Sudoku_gen_facile.txt")

BROKEN = rk.Recipe(
    "naked_pair_without_eq",
    (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
     rk.Atom("CARD", ("a", "b"), 2, 2)),
    rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
)


def _load_corpus(name: str) -> list[str]:
    return (PUZZLES_DIR / name).read_text(encoding="utf-8").split()


@pytest.fixture(scope="module")
def subset() -> list[str]:
    """Six grilles du corpus stratifie, deux par fichier."""
    grids: list[str] = []
    for name in CORPUS:
        grids.extend(_load_corpus(name)[:2])
    return grids


@pytest.fixture(scope="module")
def solutions(subset: list[str]) -> dict[str, list[int]]:
    """Solution unique de chaque grille du sous-ensemble, par l'oracle exact."""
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
def short_recipes() -> list[rk.Recipe]:
    """Les recettes de la grammaire jusqu'en longueur 3 (435)."""
    return rs.enumerate_recipes(max_length=3)


def _recipe(name: str) -> rk.Recipe:
    return next(recipe for recipe in rk.TRANSCRIPTIONS if recipe.name == name)


def _first_represented(recipe: rk.Recipe, subset: list[str],
                       solutions: dict[str, list[int]]) -> bridge.BridgeVerdict:
    for puzzle in subset:
        verdict = bridge.classify(recipe, puzzle, solutions[puzzle])
        if verdict.kind == bridge.KIND_REPRESENTED:
            return verdict
    raise AssertionError(f"aucune grille du sous-ensemble n'est represented for {recipe.name}")


# --------------------------------------------------------------------------- #
# 1. Temoin positif : inference egale a l'effet de la regle nommee
# --------------------------------------------------------------------------- #

def test_transcribed_recipes_are_recognised() -> None:
    """Chaque transcription est reconnue sous son propre nom."""
    for recipe in rk.TRANSCRIPTIONS:
        assert bridge.transcribed_rule(recipe) == recipe.name
        assert bridge.transcribed_rule(BROKEN) is None


def test_represented_inference_has_the_native_rule_effect(subset, solutions) -> None:
    """``represented`` : la regle nommee rejoue exactement l'effet de la recette."""
    verdict = _first_represented(_recipe("hidden_single"), subset, solutions)
    assert verdict.rule == "hidden_single"
    assert verdict.oracle_valid is True
    assert (verdict.recipe_placements, verdict.recipe_eliminations) == (
        verdict.rule_placements, verdict.rule_eliminations)
    assert verdict.recipe_placements or verdict.recipe_eliminations


def test_native_trace_document_is_accepted(subset) -> None:
    """Le document de trace natif d'une grille est accepte avec fidelite."""
    doc, verdict = bridge.verified_trace_document(subset[0])
    assert doc["steps"]
    assert doc["status"] == "solved"
    assert verdict.accepted is True
    assert verdict.fidelity_ok is True
    assert verdict.continuity_ok is True
    assert verdict.n_steps > 0


def test_all_five_transcriptions_have_a_represented_witness(subset, solutions) -> None:
    """Chaque regle transposee trouve au moins une grille ou elle s'egale au nom."""
    seen: set[str] = set()
    for recipe in rk.TRANSCRIPTIONS:
        for puzzle in subset:
            verdict = bridge.classify(recipe, puzzle, solutions[puzzle])
            if verdict.kind == bridge.KIND_REPRESENTED:
                assert verdict.rule in RULE_ORDER
                seen.add(verdict.rule)
    assert seen == {recipe.name for recipe in rk.TRANSCRIPTIONS}


# --------------------------------------------------------------------------- #
# 2. Temoins differentiants : effet vrai, non reproduit par la regle nommee
# --------------------------------------------------------------------------- #

def test_pointing_pair_true_effect_but_other_than_named_rule(subset, solutions) -> None:
    """Recette #3 (pointing_pair, 1re orientation) sur la grille 4 : vrai, autre effet.

    La regle nommee ``pointing_pair`` tire sur cet etat, mais choisit une autre
    prise : l'effet de la recette est compatible avec la solution unique et
    different de celui du solveur. Le controle de fidelite refuserait ce pas
    porte sous le nom ``pointing_pair``.
    """
    grid = subset[4]
    verdict = bridge.classify(rk.TRANSCRIPTIONS[3], grid, solutions[grid])
    assert verdict.kind == bridge.KIND_TRUE_OTHER
    assert verdict.transcribed_as == "pointing_pair"
    assert verdict.rule is None
    assert verdict.oracle_valid is True
    own = bridge.rule_effects(grid, "pointing_pair")
    assert own is not None
    assert (verdict.rule_placements, verdict.rule_eliminations) == own
    assert own != (verdict.recipe_placements, verdict.recipe_eliminations)


def test_non_representable_candidate_is_true_but_has_no_named_rule(
        subset, solutions, short_recipes) -> None:
    """La candidate r6f9536760a sur la grille 0 : inference valide, non nommable."""
    recipe = next(r for r in short_recipes if r.name == "r6f9536760a")
    assert bridge.transcribed_rule(recipe) is None
    grid = subset[0]
    verdict = bridge.classify(recipe, grid, solutions[grid])
    assert verdict.kind == bridge.KIND_NON_REPRESENTABLE
    assert verdict.transcribed_as is None
    assert verdict.rule is None
    assert verdict.oracle_valid is True
    assert verdict.recipe_placements and verdict.recipe_eliminations
    assert verdict.rule_placements == [] and verdict.rule_eliminations == []


def test_effect_equivalence_represents_a_non_transcribed_recipe(
        subset, solutions, short_recipes) -> None:
    """r5938a6c06d n'est pas une transcription mais egale naked_single sur la grille 0.

    La correspondance du pont se mesure par effet ; une recette non transcrite
    dont l'effet est exactement celui d'une regle nommee est couverte par elle.
    """
    recipe = next(r for r in short_recipes if r.name == "r5938a6c06d")
    assert bridge.transcribed_rule(recipe) is None
    grid = subset[0]
    verdict = bridge.classify(recipe, grid, solutions[grid])
    assert verdict.kind == bridge.KIND_REPRESENTED
    assert verdict.rule == "naked_single"
    assert verdict.transcribed_as is None
    assert (verdict.recipe_placements, verdict.recipe_eliminations) == (
        verdict.rule_placements, verdict.rule_eliminations)


def test_negative_witness_contradicts_the_oracle(subset, solutions) -> None:
    """``naked_pair_without_eq`` : effet incompatible avec la solution unique."""
    grid = subset[0]
    verdict = bridge.classify(BROKEN, grid, solutions[grid])
    assert verdict.kind == bridge.KIND_INVALID
    assert verdict.oracle_valid is False
    assert verdict.recipe_placements == []
    assert verdict.recipe_eliminations
    assert not bridge.valid_against_solution(
        verdict.recipe_placements, verdict.recipe_eliminations, solutions[grid])


def test_silent_recipe_renders_no_match(subset, solutions) -> None:
    """Une recette qui ne mord pas sur l'etat initial rend ``no_match``."""
    never = rk.Recipe(
        "never",
        (rk.Binder("X", ("x",)), rk.Atom("CARD", ("x",), 0, 0)),
        rk.Conclusion("PLACE", ("sole", "x")),
    )
    verdict = bridge.classify(never, subset[0], solutions[subset[0]])
    assert verdict.kind == bridge.KIND_NO_MATCH
    assert verdict.recipe_placements == [] and verdict.recipe_eliminations == []


# --------------------------------------------------------------------------- #
# 3. Traduction et garde de regle inconnue
# --------------------------------------------------------------------------- #

def test_rule_effects_rejects_unknown_rule(subset) -> None:
    with pytest.raises(rk.RecipeError):
        bridge.rule_effects(subset[0], "not_a_rule")


def test_recipe_step_in_complete_document(subset, solutions, short_recipes) -> None:
    grid = subset[0]
    recipes = {r.name: r for r in short_recipes}
    represented = bridge.classify(recipes["r5938a6c06d"], grid, solutions[grid])
    other = bridge.classify(recipes["r6f9536760a"], grid, solutions[grid])
    assert represented.kind == bridge.KIND_REPRESENTED
    assert represented.rule == "naked_single"
    assert other.kind == bridge.KIND_NON_REPRESENTABLE
    doc, native = bridge.verified_trace_document(grid)
    assert native.accepted and len(doc["steps"]) > 1
    doc["steps"][0] = bridge.recipe_document_step(represented)
    accepted = verify_document(doc)
    assert accepted.accepted and accepted.fidelity_ok and accepted.continuity_ok
    rejected_doc = deepcopy(doc)
    rejected_doc["steps"][0] = bridge.recipe_document_step(other, "naked_single")
    rejected = verify_document(rejected_doc)
    assert not rejected.accepted and not rejected.fidelity_ok
    assert rejected.oracle_ok
    with pytest.raises(rk.RecipeError):
        bridge.recipe_document_step(other)


def test_placement_solution_check_rejects_wrong_digit(subset, solutions) -> None:
    solution = solutions[subset[0]]
    cell = next(i for i, value in enumerate(subset[0]) if value in "0.")
    row, col = divmod(cell, 9)
    correct = solution[cell]
    wrong = correct % 9 + 1
    assert bridge.valid_against_solution([(row, col, correct)], [], solution)
    assert not bridge.valid_against_solution([(row, col, wrong)], [], solution)


def test_transcription_recognised_by_key_not_name() -> None:
    original = _recipe("naked_single")
    renamed = replace(original, name="nom_different")
    impostor = replace(BROKEN, name="naked_single")
    assert bridge.transcribed_rule(renamed) == "naked_single"
    assert bridge.transcribed_rule(impostor) is None


# --------------------------------------------------------------------------- #
# 7. Chaine complete : recette evoluee -> document de trace verifie
# --------------------------------------------------------------------------- #

EVOLVED_WITNESS = "r1ad3f7b9b4"


@pytest.fixture(scope="module")
def evolved(subset: list[str], solutions: dict[str, list[int]]) -> dict:
    """Recherche evolutive, graine 42, population 16, budget 60, six generations."""
    return evolution.evolve(puzzles=subset, solutions=solutions, algorithm="ga",
                            seed=42, population=16, budget=60, generations=6,
                            max_steps=10)


def test_seed_42_run_produces_the_witness_recipe(evolved) -> None:
    """La graine 42 produit la recette temoin a la sixieme generation, reproductible."""
    assert len(evolved["history"]) == 6
    assert evolved["evaluations"] == 50
    assert evolved["useful_count"] == 18
    assert evolved["best"]["name"] == EVOLVED_WITNESS


def test_evolved_recipe_reaches_verified_document(
        evolved, subset, solutions) -> None:
    """La recette evoluee, premier pas du document, est acceptee par le controle natif.

    L'ordre natif par defaut rejette le document : le premier pas est fidele
    mais la continuite echoue, car ``hidden_single`` ne vient pas en premier.
    Avec ``hidden_single`` en tete de l'ordre, le document entier est accepte.
    """
    grid = subset[0]
    recipe = next(r for r in evolved["useful_recipes"] if r.name == EVOLVED_WITNESS)
    verdict = bridge.classify(recipe, grid, solutions[grid])
    assert verdict.kind == bridge.KIND_REPRESENTED
    assert verdict.rule == "hidden_single"
    assert verdict.oracle_valid is True

    default_doc, native = bridge.verified_trace_document(grid)
    assert native.accepted is True
    default_doc["steps"][0] = bridge.recipe_document_step(verdict)
    rejected = verify_document(default_doc)
    assert rejected.accepted is False
    assert rejected.fidelity_ok is True
    assert rejected.continuity_ok is False

    order = ["hidden_single"] + [
        rule for rule in InferenceSolver.RULE_ORDER if rule != "hidden_single"]
    doc, native = bridge.verified_trace_document(grid, order)
    assert native.accepted is True
    doc["steps"][0] = bridge.recipe_document_step(verdict)
    accepted = verify_document(doc)
    assert accepted.accepted is True
    assert accepted.schema_ok and accepted.continuity_ok and accepted.fidelity_ok
    assert accepted.terminal_ok and accepted.oracle_ok
    assert accepted.n_steps == len(doc["steps"]) > 1
