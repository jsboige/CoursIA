"""Scellement du noyau executable des recettes (#30417, tranche 1).

Meme discipline que ``Search/Part4-Metaheuristics/test_mgs_tsp_core.py`` (cas de
reference a valeur connue, contrats d'erreur verifies) et que le scellement de
RL-01b : les proprietes du noyau sont verifiees **avant** toute mesure de
recherche, et un desaccord s'accumule en verdict, il ne se leve pas en exception.

Le noyau et son test vivent dans la serie Sudoku depuis le demenagement de
#30417 ; ils ne dependent de rien de la serie Search.

Ce que ces tests prouvent, dans l'ordre :

1. le cout est celui de #26242, aux scores publies pres (3, 4, 5, 6, 6), et le
   sous-ensemble executable est declare par difference avec le langage
   descriptif ;
2. une recette mal formee est refusee a la validation, jamais interpretee par
   voisinage ni echouee a l'application ;
3. l'etat se comporte comme l'organe (candidats initiaux, propagation d'un
   placement) ;
4. les cinq transcriptions font, **au meme etat initial**, exactement ce que
   l'organe ``Sudoku/scripts/inference_trace.py`` fait pour les memes regles --
   etape par etape pour les premieres applications, puis en couverture ;
5. aucune elimination du noyau ne contredit la solution unique rendue par
   l'oracle exact ``dlx_certificates`` (aucun ``UNSOUND``), et le temoin negatif
   d'une recette volontairement fausse est bien rejete ;
6. la boucle est deterministe et ``stalled`` est un resultat, pas une erreur.

Le corpus de test est un sous-ensemble borne (12 grilles) : les tests du depot
tournent en CI, la couverture complete sur 186 grilles appartient a la mesure
de recherche (etapes 2 a 4 de #30417).
"""
from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

#: Convention des tests voisins : ``recipe_kernel`` et ``inference_trace`` vivent
#: dans ``scripts/``, ``dlx_certificates`` a la racine de la serie.
SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_kernel as rk                                    # noqa: E402
from inference_trace import InferenceSolver                   # noqa: E402
from dlx_certificates import solve_certificate                # noqa: E402

FIVE_RULES = ["naked_single", "hidden_single", "naked_pair", "pointing_pair", "x_wing"]

PUZZLES_DIR = SUDOKU / "Puzzles"
CORPUS = ("Sudoku_Easy51.txt", "Sudoku_top95.txt", "Sudoku_gen_facile.txt")


def _load_corpus(name: str) -> list[str]:
    return (PUZZLES_DIR / name).read_text(encoding="utf-8").split()


@pytest.fixture(scope="module")
def subset() -> list[str]:
    """Douze grilles du corpus stratifie, quatre par fichier."""
    grids: list[str] = []
    for name in CORPUS:
        grids.extend(_load_corpus(name)[:4])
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


# --------------------------------------------------------------------------- #
# 1. Cout : la regle de #26242, aux scores publies pres
# --------------------------------------------------------------------------- #

def test_scores_match_published_values() -> None:
    """Les scores des transcriptions sont ceux publies au fil de #26242."""
    published = {
        "naked_single": [3],
        "hidden_single": [4],
        "naked_pair": [5],
        "pointing_pair": [6, 6],
        "x_wing": [6],
    }
    measured: dict[str, list[int]] = {}
    for recipe in rk.TRANSCRIPTIONS:
        measured.setdefault(recipe.name, []).append(recipe.score)
    assert measured == published


def test_score_is_one_terminal_per_element() -> None:
    """``score == len(motif) + 1`` pour chaque recette, sans exception."""
    for recipe in rk.TRANSCRIPTIONS:
        assert recipe.score == len(recipe.motif) + 1


def test_every_symbol_is_in_the_executable_vocabulary() -> None:
    """Le vocabulaire est ferme : aucun symbole n'est implemente hors tableau."""
    for recipe in rk.TRANSCRIPTIONS:
        for term in recipe.motif:
            symbol = term.symbol if isinstance(term, rk.Binder) else term.pred
            assert symbol in rk.EXECUTABLE_VOCABULARY, (recipe.name, symbol)
            assert symbol not in rk.NON_EXECUTABLE, (recipe.name, symbol)
        assert recipe.conclusion.kind in rk.EXECUTABLE_VOCABULARY


def test_unknown_symbol_is_rejected() -> None:
    with pytest.raises(rk.RecipeError):
        rk.Atom("NAKED", ("x",))


def test_parameterised_atom_requires_bounds() -> None:
    with pytest.raises(rk.RecipeError):
        rk.Atom("CARD", ("x",))
    with pytest.raises(rk.RecipeError):
        rk.Atom("SEES", ("x", "y"), 1, 1)


def test_unbound_variable_is_rejected() -> None:
    recipe = rk.Recipe(
        "bad", (rk.Atom("CARD", ("x",), 1, 1),), rk.Conclusion("PLACE", ("sole", "x")),
    )
    with pytest.raises(rk.RecipeError):
        recipe.validate()
    with pytest.raises(rk.RecipeError):
        rk.RecipeSet([recipe])


def test_variable_bound_twice_is_rejected() -> None:
    """Deux liants sur le meme nom : la seconde liaison ecraserait la premiere."""
    recipe = rk.Recipe(
        "rebind",
        (rk.Binder("X", ("x",)), rk.Binder("V", ("x",))),
        rk.Conclusion("PLACE", ("cell", "x"), ("value", "x")),
    )
    with pytest.raises(rk.RecipeError):
        recipe.validate()


def test_form_word_cannot_name_a_variable() -> None:
    """Un nom de forme (``cell``, ``unit``...) ne peut pas etre une variable."""
    recipe = rk.Recipe(
        "shadow",
        (rk.Binder("X", ("cell",)), rk.Atom("CARD", ("cell",), 1, 1)),
        rk.Conclusion("PLACE", ("sole", "cell")),
    )
    with pytest.raises(rk.RecipeError):
        recipe.validate()


def test_conclusion_without_target_is_rejected() -> None:
    with pytest.raises(rk.RecipeError):
        rk.Conclusion("PLACE", ())


@pytest.mark.parametrize("conclusion", [
    rk.Conclusion("PLACE", ("cell", "x")),                            # valeur manquante
    rk.Conclusion("PLACE", ("sole", "x"), ("value", "y")),            # valeur sur candidat unique
    rk.Conclusion("PLACE", ("column", "x"), ("value", "x")),          # forme inconnue
    rk.Conclusion("ELIM", ("unit", "u"), ("value", "v")),             # ELIM sur une unite
    rk.Conclusion("ELIM_U", ("unit", "u"), ("value", "v"), ("cells",)),  # exclusion vide
])
def test_malformed_conclusion_is_rejected_at_validation(conclusion: rk.Conclusion) -> None:
    """Une conclusion bien typee mais mal remplie est refusee avant l'application.

    Sans ce controle, l'erreur ne sortirait qu'a ``apply_recipe``, sous forme
    d'exception -- la ou l'audit doit accumuler des verdicts.
    """
    recipe = rk.Recipe(
        "bad",
        (rk.Binder("U", ("u",)), rk.Binder("X", ("x",)),
         rk.Binder("V", ("v",)), rk.Binder("V", ("y",))),
        conclusion,
    )
    with pytest.raises(rk.RecipeError):
        recipe.validate()


def test_all_transcriptions_validate() -> None:
    assert rk.FIVE_RULES.names() == tuple(r.name for r in rk.TRANSCRIPTIONS)
    assert len(rk.FIVE_RULES) == 6            # cinq regles, deux orientations de pointing


def test_describe_renders_one_token_per_terminal() -> None:
    """Un terminal, un jeton : la forme lisible du cout de #26242."""
    for recipe in rk.TRANSCRIPTIONS:
        text = recipe.describe()
        for term in recipe.motif:
            symbol = term.symbol if isinstance(term, rk.Binder) else term.pred
            assert symbol in text, (recipe.name, symbol)
        assert recipe.conclusion.kind in text
        assert len(text.split()) == len(recipe.motif) + 1, recipe.name


def test_executable_and_declared_subsets_are_disjoint() -> None:
    """Le noyau nomme ses manques : les deux ensembles ne se recoupent pas."""
    assert set(rk.EXECUTABLE_VOCABULARY).isdisjoint(rk.NON_EXECUTABLE)
    assert len(rk.NON_EXECUTABLE) == 29
    assert {"BUG_BIVALUES", "BUG_TWICE", "XOR_CANDIDATES",
            "OPPOSITE_CONFLICTS", "AIC_PATH", "ENDPOINT_CONFLICTS",
            "ALS", "RESTRICTED_COMMON", "CORE", "SECTOR", "DISJOINT",
            "COUNT_LOCKED"} <= rk.NON_EXECUTABLE


def _load_language_module():
    """Le module descriptif de #26242 : ``Sudoku/scripts/recipe_language.py``.

    Le module vit dans la série depuis la fusion de #30423 ; son absence est
    une regression a faire echouer bruyamment, plus un saut conditionnel.
    """
    language = SUDOKU / "scripts" / "recipe_language.py"
    spec = importlib.util.spec_from_file_location("recipe_language", language)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module       # dataclasses lit cls.__module__ dans sys.modules
    spec.loader.exec_module(module)
    return module


def test_vocabulary_partitions_the_descriptive_language() -> None:
    """Executable + hors noyau = le vocabulaire descriptif, exactement.

    ``EQ_ALIGNED`` est le seul nom propre au noyau : il nomme l'alignement que
    l'``EQ`` de l'X-Wing descriptif porte implicitement.
    """
    module = _load_language_module()
    descriptive = set(module.VOCABULARY)
    executable = set(rk.EXECUTABLE_VOCABULARY) - {"EQ_ALIGNED"}
    assert executable | rk.NON_EXECUTABLE == descriptive
    assert executable.isdisjoint(rk.NON_EXECUTABLE)


# --------------------------------------------------------------------------- #
# 2. Etat : memes conventions que l'organe
# --------------------------------------------------------------------------- #

def test_from_puzzle_rejects_wrong_length() -> None:
    with pytest.raises(ValueError):
        rk.State.from_puzzle("123")


def test_initial_candidates_exclude_clue_peers() -> None:
    """Candidats initiaux identiques a ceux de l'organe, case par case."""
    puzzle = _load_corpus("Sudoku_Easy51.txt")[0]
    state = rk.State.from_puzzle(puzzle)
    organ = InferenceSolver(puzzle)
    for row in range(9):
        for col in range(9):
            cell = 9 * row + col
            assert rk.digits_of(state.cands[cell]) == tuple(sorted(organ.cands[row][col]))


def test_place_propagates_like_the_organ() -> None:
    """Un placement retire sa valeur des pairs non resolus, et rien d'autre."""
    puzzle = _load_corpus("Sudoku_Easy51.txt")[0]
    state = rk.State.from_puzzle(puzzle)
    organ = InferenceSolver(puzzle)
    cell = next(c for c in range(81) if state.values[c] == 0)
    row, col = divmod(cell, 9)
    value = min(organ.cands[row][col])
    organ._place(row, col, value)
    state.place(cell, value)
    for other in range(81):
        r, c = divmod(other, 9)
        assert rk.digits_of(state.cands[other]) == tuple(sorted(organ.cands[r][c])), (r, c)


def test_eliminate_reports_whether_the_candidate_was_present() -> None:
    puzzle = _load_corpus("Sudoku_Easy51.txt")[0]
    state = rk.State.from_puzzle(puzzle)
    cell = next(c for c in range(81)
                if state.values[c] == 0 and len(rk.digits_of(state.cands[c])) >= 2)
    digits = rk.digits_of(state.cands[cell])
    assert state.eliminate(cell, digits[0]) is True
    assert state.eliminate(cell, digits[0]) is False
    assert state.eliminate(cell, digits[1]) is True


def test_placing_on_a_solved_cell_is_an_error() -> None:
    puzzle = _load_corpus("Sudoku_Easy51.txt")[0]
    state = rk.State.from_puzzle(puzzle)
    solved = next(c for c in range(81) if state.values[c] != 0)
    with pytest.raises(ValueError):
        state.place(solved, 1)


# --------------------------------------------------------------------------- #
# 3. Parite avec l'organe, regle par regle, au meme etat initial
# --------------------------------------------------------------------------- #

#: Methode de l'organe qui joue chaque regle (``naked_pair`` passe par le
#: moteur commun des tuples nus).
ORGAN_METHOD = {
    "naked_single": lambda s: s._naked_single(),
    "hidden_single": lambda s: s._hidden_single(),
    "naked_pair": lambda s: s._naked_tuple(2, "naked_pair"),
    "pointing_pair": lambda s: s._pointing_pair(),
    # x_wing : la recette du noyau transcrit l'orientation LIGNE ; on la
    # compare a la base ligne de l'organe, pas a _x_wing() qui enchaîne
    # ligne PUIS colonne depuis #30443 (cf. docstring du test ci-dessous).
    "x_wing": lambda s: s._x_wing_base("ligne"),
}


def _organ_first_step(puzzle: str, rule: str):
    """Premiere etape que l'organe produit pour une regle seule, ou None."""
    return ORGAN_METHOD[rule](InferenceSolver(puzzle))


def _kernel_first(puzzle: str, recipe_name: str) -> rk.Inference | None:
    """Premiere application qui progresse, parmi les recettes de ce nom."""
    state = rk.State.from_puzzle(puzzle)
    for recipe in rk.TRANSCRIPTIONS:
        if recipe.name != recipe_name:
            continue
        for binding in rk.match(recipe, state):
            inference = rk.apply_recipe(recipe, state, binding)
            if inference.changed:
                return inference
    return None


@pytest.mark.parametrize("rule", ["naked_single", "hidden_single", "naked_pair", "x_wing"])
def test_first_step_matches_the_organ(rule: str, subset: list[str]) -> None:
    """La premiere application de chaque recette rend ce que l'organe rend.

    Les deux parcourent les unites, les valeurs et les cases dans le meme
    ordre ; la comparaison porte donc sur les memes ensembles de placements
    et d'eliminations, propagation chez les pairs comprise.

    ``pointing_pair`` a son propre test : l'organe interleave ses deux
    orientations (bloc vers ligne, bloc vers colonne) la ou le noyau les joue
    comme deux recettes, ce qui change l'ordre de decouverte sans changer ce
    qui est decouvert. La comparaison y porte donc sur l'agregat.

    ``x_wing`` se compare a la base LIGNE de l'organe
    (``_x_wing_base("ligne")``), pas a ``_x_wing()`` entier : depuis #30443
    l'organe enchaîne la base ligne PUIS la base colonne, alors que la recette
    du noyau ne transcrit que l'orientation ligne. Comparer la recette a
    ``_x_wing()`` ouvrirait un faux ecart des que une grille porte un X-Wing
    colonne sans X-Wing ligne (la base ligne de l'organe rend None).
    L'orientation colonne du noyau est portee par la recette locale
    ``COLUMN_X_WING`` et verifiee a part
    (``test_column_x_wing_is_sound_and_not_vacuous``).
    """
    compared = 0
    for puzzle in subset:
        step = _organ_first_step(puzzle, rule)
        inference = _kernel_first(puzzle, rule)
        assert (step is None) == (inference is None), (puzzle, rule)
        if step is None:
            continue
        organ_placements = {(9 * r + c, v) for r, c, v in step.placements}
        organ_eliminations = {(9 * r + c, v) for r, c, v in step.eliminations}
        assert set(inference.placements) == organ_placements, (puzzle, rule)
        assert set(inference.eliminations) == organ_eliminations, (puzzle, rule)
        compared += 1
    assert compared >= 1


def test_pointing_pair_aggregate_matches_the_organ(subset: list[str]) -> None:
    """Jouee seule jusqu'a epuisement, la famille des pointing rend le meme ensemble.

    C'est une equivalence d'agregat, pas d'ordre : les deux orientations de la
    recette, appliquees jusqu'a ce que plus rien ne change, eliminent les memes
    couples ``(case, valeur)`` que ``_pointing_pair`` de l'organe.
    """
    def kernel_all(puzzle: str) -> set[tuple[int, int]]:
        state = rk.State.from_puzzle(puzzle)
        found: set[tuple[int, int]] = set()
        progressed = True
        while progressed:
            progressed = False
            for recipe in rk.TRANSCRIPTIONS:
                if recipe.name != "pointing_pair":
                    continue
                for binding in rk.match(recipe, state):
                    inference = rk.apply_recipe(recipe, state, binding)
                    if inference.changed:
                        found.update(inference.eliminations)
                        progressed = True
                        break
                if progressed:
                    break
        return found

    def organ_all(puzzle: str) -> set[tuple[int, int]]:
        solver = InferenceSolver(puzzle)
        found: set[tuple[int, int]] = set()
        while True:
            step = solver._pointing_pair()
            if step is None:
                return found
            found |= {(9 * r + c, v) for r, c, v in step.eliminations}

    for puzzle in subset:
        assert kernel_all(puzzle) == organ_all(puzzle), puzzle


def test_coverage_equals_the_organ(subset: list[str]) -> None:
    """Meme couverture que l'organe quand les deux jouent les cinq memes regles."""
    for puzzle in subset:
        mine = rk.solve(rk.State.from_puzzle(puzzle), rk.TRANSCRIPTIONS)
        theirs = InferenceSolver(puzzle).solve(rules=FIVE_RULES)
        assert mine.solved == theirs.solved, puzzle


# --------------------------------------------------------------------------- #
# 4. Correction contre l'oracle exact : aucun UNSOUND, temoin negatif rejete
# --------------------------------------------------------------------------- #

def test_no_transcription_is_ever_unsound(subset, solutions) -> None:
    """Aucune elimination du noyau ne contredit la solution unique."""
    verdicts = []
    for recipe in rk.TRANSCRIPTIONS:
        verdicts.extend(rk.audit_recipe(recipe, subset, solutions))
    unsound = [v for v in verdicts if v.status == "UNSOUND"]
    assert unsound == []
    assert any(v.status == "SOUND" for v in verdicts)


def test_negative_witness_without_eq_is_caught(subset, solutions) -> None:
    """Sans ``EQ``, le motif des deux cases ne fonde plus l'elimination.

    C'est le temoin negatif du scellement : une recette qui *ressemble* a
    ``naked_pair`` mais ne dit pas que les deux cases portent le meme
    ensemble est declaree ``UNSOUND`` par l'oracle, sur le meme corpus.
    """
    broken = rk.Recipe(
        "naked_pair_without_eq",
        (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
         rk.Atom("CARD", ("a", "b"), 2, 2)),
        rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
    )
    verdicts = rk.audit_recipe(broken, subset, solutions)
    statuses = [v.status for v in verdicts]
    assert "UNSOUND" in statuses, statuses
    assert any(v.detail for v in verdicts if v.status == "UNSOUND")


def test_audit_records_no_match_without_raising(subset, solutions) -> None:
    """Une recette qui ne trouve rien est un verdict ``NO_MATCH``, pas une erreur."""
    never = rk.Recipe(
        "never",
        (rk.Binder("X", ("x",)), rk.Atom("CARD", ("x",), 0, 0)),
        rk.Conclusion("PLACE", ("sole", "x")),
    )
    never.validate()                            # recette bien formee...
    verdicts = rk.audit_recipe(never, subset, solutions)
    assert {v.status for v in verdicts} == {"NO_MATCH"}   # ...et sans objet
    assert all(v.steps == 0 for v in verdicts)


def test_well_formed_recipe_never_raises_in_audit(subset, solutions) -> None:
    """Meme absurde, une recette bien formee rend des verdicts, jamais une exception.

    Trois temoins : une elimination massive (``ELIM_U`` sans exclusion, qui
    vide la premiere rangee de chaque chiffre), l'alignement demande sur des
    unites quelconques (le predicat ne retient que des lignes, et l'application
    ne doit pas se plaindre d'un bloc), et un placement arbitraire dans une
    case bivaluee.
    """
    oddities = (
        rk.Recipe(
            "elim_everything",
            (rk.Binder("U", ("u",)), rk.Binder("V", ("v",))),
            rk.Conclusion("ELIM_U", ("unit", "u"), ("value", "v")),
        ),
        rk.Recipe(
            "aligned_any_unit",
            (rk.Binder("V", ("v",)), rk.Binder("U", ("a",)), rk.Binder("U", ("b",)),
             rk.Atom("SPOTS", ("a", "b", "v"), 2, 2),
             rk.Atom("EQ_ALIGNED", ("a", "b", "v"))),
            rk.Conclusion("ELIM_U", ("aligned", "a", "b"), ("value", "v")),
        ),
        rk.Recipe(
            "place_anywhere",
            (rk.Binder("X", ("x",)), rk.Binder("V", ("v",)),
             rk.Atom("CARD", ("x",), 2, 2)),
            rk.Conclusion("PLACE", ("cell", "x"), ("value", "v")),
        ),
    )
    for recipe in oddities:
        verdicts = rk.audit_recipe(recipe, subset, solutions)
        assert len(verdicts) == len(subset), recipe.name
        assert {v.status for v in verdicts} <= {"SOUND", "UNSOUND", "NO_MATCH"}, recipe.name
    # L'elimination massive est fausse des qu'une rangee porte une case non
    # resolue : le temoin doit donc tomber en UNSOUND sur tout le sous-ensemble.
    massive = rk.audit_recipe(oddities[0], subset, solutions)
    assert all(v.status == "UNSOUND" for v in massive), [v.status for v in massive]
    assert all(v.detail for v in massive)


COLUMN_X_WING = rk.Recipe(
    "x_wing_column",
    (rk.Binder("V", ("v",)), rk.Binder("C", ("c1",)), rk.Binder("C", ("c2",)),
     rk.Atom("SPOTS", ("c1", "c2", "v"), 2, 2),
     rk.Atom("EQ_ALIGNED", ("c1", "c2", "v"))),
    rk.Conclusion("ELIM_U", ("aligned", "c1", "c2"), ("value", "v")),
)


def test_column_x_wing_is_sound_and_not_vacuous(subset, solutions) -> None:
    """L'orientation colonne du meme motif : saine, et elle s'applique vraiment.

    La recette officielle du noyau ``x_wing`` ne transcrit que l'orientation
    LIGNE ; l'orientation colonne est portee ici par la recette locale
    ``COLUMN_X_WING`` (deux colonnes de meme axe, ``EQ_ALIGNED`` transpose).
    L'organe, lui, joue les deux bases dans ``_x_wing()`` depuis #30443.
    Ce test borne le gage au corpus de test : aucun ``UNSOUND``, et au moins
    une grille ou le motif transpose elimine quelque chose -- un scellement
    vide ne prouverait rien.
    """
    verdicts = rk.audit_recipe(COLUMN_X_WING, subset, solutions)
    assert [v for v in verdicts if v.status == "UNSOUND"] == []
    assert any(v.status == "SOUND" and v.eliminations for v in verdicts)
    assert COLUMN_X_WING.score == 6


# --------------------------------------------------------------------------- #
# 5. Determinisme, monotonie, ``stalled`` comme resultat
# --------------------------------------------------------------------------- #

def test_matching_is_deterministic(subset: list[str]) -> None:
    recipe = rk.TRANSCRIPTIONS[3]              # pointing_pair, orientation bloc -> ligne
    state = rk.State.from_puzzle(subset[1])
    first = [dict(b) for b in rk.match(recipe, state)]
    second = [dict(b) for b in rk.match(recipe, state)]
    assert first == second
    assert len(first) >= 1


def test_solve_is_deterministic(subset: list[str]) -> None:
    def trace(puzzle: str) -> list[tuple[int, int]]:
        result = rk.solve(rk.State.from_puzzle(puzzle), rk.TRANSCRIPTIONS)
        return [(cell, value) for step in result.steps
                for cell, value in step.placements + step.eliminations]

    assert trace(subset[0]) == trace(subset[0])


def test_candidates_never_grow(subset: list[str]) -> None:
    """Monotonie : l'ensemble des candidats ne fait que decroitre."""
    state = rk.State.from_puzzle(subset[0])
    before = state.cands
    rk.solve(state, rk.TRANSCRIPTIONS)
    for cell, (old, new) in enumerate(zip(before, state.cands)):
        assert new & ~old == 0, cell
        if state.values[cell]:
            assert new == 0, cell


def test_stalled_is_a_result_not_an_exception() -> None:
    """Une grille hors de portee des cinq regles rend ``stalled``, sans lever."""
    hardest = _load_corpus("Sudoku_hardest.txt")[1]
    result = rk.solve(rk.State.from_puzzle(hardest), rk.TRANSCRIPTIONS)
    assert result.solved is False
    assert result.stalled is True
    assert result.steps == [] or all(step.changed for step in result.steps)


def test_max_steps_bounds_the_loop(subset: list[str]) -> None:
    result = rk.solve(rk.State.from_puzzle(subset[0]), rk.TRANSCRIPTIONS, max_steps=2)
    assert len(result.steps) <= 2


def test_transcription_scores_match_the_descriptive_language() -> None:
    """Les scores des cinq transcriptions sont ceux du langage descriptif.

    Croisement inconditionnel depuis la fusion de #30423 : le module
    ``Sudoku/scripts/recipe_language.py`` vit dans la série, son absence est
    une regression et non un saut.
    """
    module = _load_language_module()
    for recipe in rk.TRANSCRIPTIONS:
        descriptive = module.RECIPES[recipe.name]
        assert recipe.score == descriptive.score, recipe.name
