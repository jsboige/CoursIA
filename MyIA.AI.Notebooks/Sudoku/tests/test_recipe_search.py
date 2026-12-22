"""Scellement de l'enumeration canonique des recettes (#30417, tranche 2).

Meme discipline que ``test_recipe_kernel.py`` : les proprietes de l'outil de
recherche sont verifiees **avant** toute mesure, et l'accelerateur (l'appariement
eager) est confronte au noyau, jamais suppose equivalent.

Ce que ces tests prouvent, dans l'ordre :

1. la cle canonique confond ce qui n'est qu'un renommage ou un remaniement
   d'ordre, et separe ce qui change la recette (une borne, un predicat, une
   conclusion) ;
2. l'enumeration rend des recettes bien formees, deux a deux distinctes par
   cette cle, dans un ordre deterministe, et son decompte par longueur est
   reproductible ;
3. la grammaire **contient** les cinq regles publiees dans #26242 -- le plancher
   mesure est bien pris au-dessus d'elles, pas a cote ;
4. l'appariement eager rend les memes liaisons que ``recipe_kernel.match``,
   et la boucle comme l'audit rendent les memes verdicts que le noyau ;
5. l'ecran de soundness rend les quatre verdicts attendus (utile, sonore sans
   changement, non sonore, aucune liaison) et refuse une solution absente ;
6. la couverture ne recule pas quand on ajoute une recette a un jeu ;
7. une conclusion ``aligned`` dont la liaison n'aligne pas deux lignes de meme
   axe est une inference vide -- et l'ecran de la longueur 4, qui en produit
   par centaines, s'acheve au lieu de lever.

Le corpus de test est un sous-ensemble borne (six grilles) : la couverture
complete appartient a la mesure de recherche, rapportee dans le corps de la PR.
"""
from __future__ import annotations

import sys
from collections.abc import Sequence
from pathlib import Path

import pytest

#: Convention des tests voisins : ``recipe_kernel``, ``recipe_search`` et
#: ``inference_trace`` vivent dans ``scripts/``, ``dlx_certificates`` a la racine
#: de la serie.
SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUDOKU))
sys.path.insert(0, str(SUDOKU / "scripts"))

import recipe_kernel as rk                                    # noqa: E402
import recipe_search as rs                                    # noqa: E402
from dlx_certificates import solve_certificate                # noqa: E402

PUZZLES_DIR = SUDOKU / "Puzzles"
CORPUS = ("Sudoku_Easy51.txt", "Sudoku_top95.txt", "Sudoku_gen_facile.txt")

#: Decompte mesure apres canonisation des relations symetriques : les 430
#: recettes de longueur 3 precedentes incluaient 12 orientations dupliquees.
COUNTS_LENGTH_3 = {2: 5, 3: 418}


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
    """Les recettes de la grammaire jusqu'en longueur 3 (423, mesure ci-dessus)."""
    return rs.enumerate_recipes(max_length=3)


@pytest.fixture(scope="module")
def published_recipes() -> list[rk.Recipe]:
    """La grammaire jusqu'en longueur 5, celle des regles de score 6 publiees."""
    return rs.enumerate_recipes(max_length=5)


_VACUOUS = rk.Recipe(
    "vacuous",
    (rk.Binder("U", ("u",)), rk.Binder("V", ("v",)),
     rk.Atom("SPOTS", ("u", "v"), 1, 1)),
    rk.Conclusion("ELIM_U", ("unit", "u"), ("value", "v"), ("unit", "u")),
)

_NEVER = rk.Recipe(
    "never",
    (rk.Binder("X", ("x",)), rk.Atom("CARD", ("x",), 0, 0)),
    rk.Conclusion("PLACE", ("sole", "x")),
)


def _hidden_single(names: tuple[str, str], reverse_atoms: bool = False) -> rk.Recipe:
    unit, value = names
    return rk.Recipe(
        "hidden_single_variant",
        (rk.Binder("U", (unit,)), rk.Binder("V", (value,)),
         rk.Atom("SPOTS", (unit, value), 1, 1)),
        rk.Conclusion("PLACE", ("spot", unit, value)),
    )


# --------------------------------------------------------------------------- #
# 1. Cle canonique
# --------------------------------------------------------------------------- #

def test_canonical_key_confuses_renaming_only() -> None:
    """Renommer les variables ne change pas la cle."""
    left = _hidden_single(("u", "v"))
    right = _hidden_single(("unit_any", "value_any"))
    assert rs.canonical_key(left) == rs.canonical_key(right)


def test_canonical_key_confuses_binder_order_when_independent() -> None:
    """Deux liants independants echanges ont la meme cle (meme appariement)."""
    first = rk.Recipe(
        "pointing_a",
        (rk.Binder("B", ("b",)), rk.Binder("V", ("v",)),
         rk.Atom("SPOTS", ("b", "v"), 2, 9),
         rk.Binder("L", ("l",)), rk.Atom("IN", ("b", "v", "l"))),
        rk.Conclusion("ELIM_U", ("unit", "l"), ("value", "v"), ("unit", "b")),
    )
    swapped = rk.Recipe(
        "pointing_b",
        (rk.Binder("V", ("v",)), rk.Binder("B", ("b",)),
         rk.Atom("SPOTS", ("b", "v"), 2, 9),
         rk.Binder("L", ("l",)), rk.Atom("IN", ("b", "v", "l"))),
        rk.Conclusion("ELIM_U", ("unit", "l"), ("value", "v"), ("unit", "b")),
    )
    assert rs.canonical_key(first) == rs.canonical_key(swapped)


def test_canonical_key_confuses_symmetric_atom_arguments() -> None:
    """``EQ(a, b)`` et ``EQ(b, a)`` disent la meme chose : meme cle."""
    left = rk.Recipe(
        "pair_a",
        (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
         rk.Atom("CARD", ("a", "b"), 2, 2), rk.Atom("EQ", ("a", "b"))),
        rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
    )
    right = rk.Recipe(
        "pair_b",
        (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
         rk.Atom("EQ", ("b", "a")), rk.Atom("CARD", ("b", "a"), 2, 2)),
        rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "b", "a")),
    )
    assert rs.canonical_key(left) == rs.canonical_key(right)


@pytest.mark.parametrize("changed", ["bound", "predicate", "conclusion"])
def test_canonical_key_separates_real_changes(changed: str) -> None:
    """Une borne, un predicat ou une conclusion differents changent la cle."""
    base = _hidden_single(("u", "v"))
    if changed == "bound":
        other = rk.Recipe(
            "hidden_single_other",
            (rk.Binder("U", ("u",)), rk.Binder("V", ("v",)),
             rk.Atom("SPOTS", ("u", "v"), 2, 2)),
            rk.Conclusion("PLACE", ("spot", "u", "v")),
        )
    elif changed == "predicate":
        other = rk.Recipe(
            "hidden_single_other",
            (rk.Binder("U", ("u",)), rk.Binder("V", ("v",)),
             rk.Atom("ONLY", ("u", "v"))),
            rk.Conclusion("PLACE", ("spot", "u", "v")),
        )
    else:
        other = rk.Recipe(
            "hidden_single_other",
            (rk.Binder("U", ("u",)), rk.Binder("V", ("v",)),
             rk.Atom("SPOTS", ("u", "v"), 1, 1)),
            rk.Conclusion("ELIM_U", ("unit", "u"), ("value", "v")),
        )
    assert rs.canonical_key(base) != rs.canonical_key(other)


@pytest.mark.parametrize("predicate", ["SEES", "NOSEES"])
def test_canonical_key_confuses_symmetric_relation_arguments(predicate: str) -> None:
    """Les relations de visibilite ne changent pas en echangeant leurs cases."""
    def related(first: str, second: str) -> rk.Recipe:
        return rk.Recipe(
            "relation_variant",
            (rk.Binder("X", ("x",)), rk.Binder("X", ("y",)),
             rk.Atom(predicate, (first, second))),
            rk.Conclusion("PLACE", ("sole", "x")),
        )
    assert rs.canonical_key(related("x", "y")) == rs.canonical_key(related("y", "x"))


def test_atom_candidates_emit_symmetric_relations_once() -> None:
    """L'enumerateur ne genere qu'une orientation de SEES et NOSEES."""
    pattern = (rk.Binder("X", ("x",)), rk.Binder("X", ("y",)))

    candidates = rs._atom_candidates(pattern, rs.GRAMMAR)
    relations = [atom for atom in candidates if atom.pred in {"SEES", "NOSEES"}]

    assert relations == [rk.Atom("NOSEES", ("x", "y")),
                         rk.Atom("SEES", ("x", "y"))]


def test_canonical_key_confuses_aligned_unit_arguments() -> None:
    """L'alignement reste le meme quand ses deux unites sont echangees."""
    def aligned(first: str, second: str) -> rk.Recipe:
        return rk.Recipe(
            "aligned_variant",
            (rk.Binder("U", ("u1",)), rk.Binder("U", ("u2",)),
             rk.Binder("V", ("v",)), rk.Atom("EQ_ALIGNED", (first, second, "v"))),
            rk.Conclusion("ELIM_U", ("aligned", "u1", "u2"), ("value", "v")),
        )
    assert rs.canonical_key(aligned("u1", "u2")) == rs.canonical_key(
        aligned("u2", "u1"))


def test_canonical_key_keeps_directed_arguments_apart() -> None:
    """L'inclusion n'est pas symetrique : ses deux unites restent ordonnees."""
    def inclusion(outer: str, inner: str) -> rk.Recipe:
        return rk.Recipe(
            "inclusion_variant",
            (rk.Binder("U", ("u1",)), rk.Binder("U", ("u2",)),
             rk.Binder("V", ("v",)), rk.Binder("X", ("x",)),
             rk.Atom("IN", (outer, "v", inner))),
            rk.Conclusion("PLACE", ("sole", "x")),
        )
    assert rs.canonical_key(inclusion("u1", "u2")) != rs.canonical_key(
        inclusion("u2", "u1"))


# --------------------------------------------------------------------------- #
# 2. Enumeration : bien formee, distincte, deterministe, comptee
# --------------------------------------------------------------------------- #

def test_enumeration_is_well_formed_and_pairwise_distinct(short_recipes) -> None:
    """Chaque recette valide, et deux recettes n'ont jamais la meme cle."""
    assert len(short_recipes) == sum(COUNTS_LENGTH_3.values())
    keys = {rs.canonical_key(recipe) for recipe in short_recipes}
    assert len(keys) == len(short_recipes)
    for recipe in short_recipes:
        recipe.validate()


def test_enumeration_keeps_binders_before_atoms(short_recipes) -> None:
    """Un motif enumere lie d'abord, teste ensuite : l'ordre canonique du module."""
    for recipe in short_recipes:
        kinds = [type(term).__name__ for term in recipe.motif]
        assert kinds == sorted(kinds, key=lambda kind: kind != "Binder"), recipe.name


def test_enumeration_is_deterministic(short_recipes) -> None:
    """Deux appels rendent la meme suite, noms compris."""
    again = rs.enumerate_recipes(max_length=3)
    assert [recipe.name for recipe in again] == [recipe.name for recipe in short_recipes]
    assert rs.count_by_length(again) == COUNTS_LENGTH_3


def test_count_by_length_matches_measured_values() -> None:
    """Le decompte mesure compte une classe par relation symetrique."""
    assert rs.count_by_length(rs.enumerate_recipes(max_length=3)) == COUNTS_LENGTH_3


def test_enumeration_names_are_unique_and_keyed(short_recipes) -> None:
    """Le nom derive de la cle : deux recettes distinctes ont deux noms distincts."""
    names = [recipe.name for recipe in short_recipes]
    assert len(set(names)) == len(names)
    assert all(name.startswith("r") and len(name) == 11 for name in names)


# --------------------------------------------------------------------------- #
# 3. La grammaire contient les cinq regles publiees
# --------------------------------------------------------------------------- #

def test_grammar_contains_the_five_published_rules(published_recipes) -> None:
    """Chaque transcription de #26242 est dans l'enumeration, a son score publie.

    C'est la condition du plancher : mesurer au-dessus d'un espace qui
    contient les regles connues. ``pointing_pair`` compte deux orientations,
    toutes deux presences.
    """
    keys = {rs.canonical_key(recipe) for recipe in published_recipes}
    published = {
        "naked_single": 3, "hidden_single": 4, "naked_pair": 5,
        "pointing_pair": 6, "x_wing": 6,
    }
    for recipe in rk.TRANSCRIPTIONS:
        assert rs.canonical_key(recipe) in keys, recipe.name
        assert recipe.score == published[recipe.name]


def test_grammar_contains_the_negative_witness(short_recipes) -> None:
    """Le temoin negatif de la tranche 1 (paire sans ``EQ``) est enumere aussi."""
    broken = rk.Recipe(
        "naked_pair_without_eq",
        (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
         rk.Atom("CARD", ("a", "b"), 2, 2)),
        rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
    )
    keys = {rs.canonical_key(recipe) for recipe in rs.enumerate_recipes(max_length=3)}
    assert rs.canonical_key(broken) in keys


# --------------------------------------------------------------------------- #
# 4. Appariement eager : parite avec le noyau
# --------------------------------------------------------------------------- #

def test_eager_match_agrees_with_kernel(short_recipes, subset) -> None:
    """Memes liaisons, dans le meme ordre, pour un echantillon de la grammaire."""
    states = [rk.State.from_puzzle(puzzle) for puzzle in subset[:2]]
    compared = 0
    for recipe in list(rk.TRANSCRIPTIONS) + short_recipes[::17]:
        for state in states:
            assert list(rs.eager_match(recipe, state)) == list(rk.match(recipe, state)), (
                recipe.name)
            compared += 1
    assert compared > 50


def test_eager_solve_agrees_with_kernel(subset) -> None:
    """La boucle eager reproduit les etapes du noyau, jeu published compris."""
    for grid in subset[:3]:
        reference = rk.solve(rk.State.from_puzzle(grid), list(rk.TRANSCRIPTIONS))
        eager = rs.solve_eager(rk.State.from_puzzle(grid), list(rk.TRANSCRIPTIONS))
        assert (reference.solved, [(s.recipe, s.placements, s.eliminations)
                                   for s in reference.steps]) == (
            eager.solved, [(s.recipe, s.placements, s.eliminations) for s in eager.steps])


def test_eager_audit_agrees_with_kernel(short_recipes, subset, solutions) -> None:
    """L'audit eager rend les verdicts du noyau, detail compris."""
    grids = subset[:3]
    table = {grid: solutions[grid] for grid in grids}
    for recipe in list(rk.TRANSCRIPTIONS) + short_recipes[::23]:
        reference = [vars(verdict) for verdict in rk.audit_recipe(recipe, grids, table)]
        eager = [vars(verdict) for verdict in rs.audit_eager(recipe, grids, table)]
        assert reference == eager, recipe.name


# --------------------------------------------------------------------------- #
# 5. Ecran de soundness et couverture
# --------------------------------------------------------------------------- #

def test_screen_sorts_the_four_verdicts(subset, solutions) -> None:
    """Utile, sonore sans changement, non sonore, sans liaison : quatre cases.

    ``vacuous`` lie son motif mais sa conclusion n'ote rien (elle exclut de
    l'unite ses propres cases) : c'est le cas *sonore sans changement*, celui
    qui distinguerait un ecran naif d'un ecran qui mesure l'effet.
    """
    useful = next(r for r in rk.TRANSCRIPTIONS if r.name == "naked_single")
    broken = rk.Recipe(
        "naked_pair_without_eq",
        (rk.Binder("U", ("u",)), rk.Binder("XS", ("a", "b"), unit="u"),
         rk.Atom("CARD", ("a", "b"), 2, 2)),
        rk.Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
    )
    statuses = [entry.status for entry in rs.screen(
        [useful, broken, _NEVER, _VACUOUS], subset, solutions)]
    assert statuses == ["sound_useful", "unsound", "no_match", "sound_idle"]


def test_screen_refuses_a_missing_solution(subset, solutions) -> None:
    """Une grille sans solution rendue par l'oracle est une erreur, pas un verdict."""
    useful = next(r for r in rk.TRANSCRIPTIONS if r.name == "naked_single")
    with pytest.raises(rk.RecipeError):
        rs.screen([useful], subset, {subset[0]: solutions[subset[0]]})


def test_screen_without_fire_filter_audits_everything(subset, solutions) -> None:
    """``fire_first=False`` soumet toutes les recettes a l'oracle, meme muettes."""
    entries = rs.screen([_NEVER], subset, solutions, fire_first=False)
    assert len(entries) == 1
    assert entries[0].status == "sound_idle"
    assert entries[0].grids == len(subset)


def test_coverage_does_not_decrease_when_a_recipe_is_added(subset) -> None:
    """Ajouter une recette a un jeu ne fait jamais baisser le nombre de grilles."""
    naked = next(r for r in rk.TRANSCRIPTIONS if r.name == "naked_single")
    hidden = next(r for r in rk.TRANSCRIPTIONS if r.name == "hidden_single")
    grids = subset[:4]
    counts = rs.coverage([[naked], [naked, hidden], list(rk.TRANSCRIPTIONS)], grids)
    assert counts == sorted(counts)
    assert counts[0] <= counts[1] <= counts[2]


def test_coverage_counts_only_solved_grids(subset) -> None:
    """Une recette muette ne resout rien : le compte est celui des grilles resolues."""
    assert rs.coverage([[_NEVER]], subset[:3]) == [0]


# --------------------------------------------------------------------------- #
# 7. Conclusion ``aligned`` sans premisse d'alignement
# --------------------------------------------------------------------------- #

#: L'X-Wing prive de son ``EQ_ALIGNED`` : la seconde unite est libre, et la
#: plupart des liaisons la prennent dans une colonne ou un bloc.
_XWING_WITHOUT_ALIGNMENT = rk.Recipe(
    "xwing_without_alignment",
    (rk.Binder("U", ("r",)), rk.Binder("U", ("s",)), rk.Binder("V", ("v",)),
     rk.Atom("SPOTS", ("r", "v"), 2, 2)),
    rk.Conclusion("ELIM_U", ("aligned", "r", "s"), ("value", "v")),
)

#: Convention du noyau, recopiee ici comme oracle independent : 0..8 lignes,
#: 9..17 colonnes, 18..26 blocs ; seules deux lignes de meme axe s'alignent.
_AXIS_OF = {unit: 0 for unit in range(9)} | {unit: 1 for unit in range(9, 18)}


def _aligned_without_premise(recipes: Sequence[rk.Recipe]) -> list[rk.Recipe]:
    """Recettes a conclusion ``aligned`` dont le motif ne porte pas d'``EQ_ALIGNED``."""
    return [recipe for recipe in recipes
            if recipe.conclusion.kind == "ELIM_U"
            and recipe.conclusion.target[0] == "aligned"
            and not any(isinstance(term, rk.Atom) and term.pred == "EQ_ALIGNED"
                        for term in recipe.motif)]


def _misaligned_bindings(recipe: rk.Recipe, state: rk.State) -> list[dict[str, int]]:
    """Liaisons dont les deux unites de la conclusion ne sont pas de meme axe."""
    found: list[dict[str, int]] = []
    for binding in rs.eager_match(recipe, state):
        first, second = (binding[name] for name in recipe.conclusion.target[1:])
        axis = _AXIS_OF.get(first)
        if axis is None or axis != _AXIS_OF.get(second):
            found.append(binding)
    return found


def test_misaligned_aligned_conclusion_is_an_idle_inference(subset) -> None:
    """Deux unites qui ne sont pas deux lignes de meme axe : rien, pas d'erreur.

    ``EQ_ALIGNED`` declarait deja fausse une telle liaison ; la conclusion,
    elle, levait ``RecipeError``. Une liaison dont la conclusion n'a pas de
    prise rend une inference vide, comme les cibles ``sole`` (candidat unique
    absent) et ``spot`` (place unique absente) -- c'est l'appelant qui passe a
    la liaison suivante.
    """
    state = rk.State.from_puzzle(subset[0])
    for second in (9, 18):                      # colonne 0, puis bloc 0
        binding = {"r": 0, "s": second, "v": 1}
        inference = rk.apply_recipe(_XWING_WITHOUT_ALIGNMENT, state, binding)
        assert inference.recipe == _XWING_WITHOUT_ALIGNMENT.name
        assert not inference.changed
        assert not inference.eliminations and not inference.placements


def test_screen_survives_the_grammar_of_length_four(subset, solutions) -> None:
    """L'ecran acheve la longueur 4 : aucune liaison ne leve, les jumeaux s'accordent.

    A la longueur 4, une conclusion ``aligned`` loge avec deux unites, une
    valeur et **un seul** atome : l'enumeration produit donc des X-Wing prives
    de leur ``EQ_ALIGNED``, dont la seconde unite est libre. La precondition
    nomme le temoin -- sans liaison non alignee, ce test ne prouverait rien.
    """
    free = _aligned_without_premise(rs.enumerate_recipes(max_length=4))
    assert rs.canonical_key(_XWING_WITHOUT_ALIGNMENT) in {
        rs.canonical_key(recipe) for recipe in free}
    grid = subset[0]
    table = {grid: solutions[grid]}
    state = rk.State.from_puzzle(grid)
    touching = [recipe for recipe in free if _misaligned_bindings(recipe, state)]
    assert touching, "aucune recette libre ne lie un couple non aligne sur cette grille"
    for recipe in touching:
        reference = [vars(verdict) for verdict in rk.audit_recipe(recipe, [grid], table)]
        eager = [vars(verdict) for verdict in rs.audit_eager(recipe, [grid], table)]
        assert reference == eager, recipe.name
    statuses = {entry.status for entry in rs.screen(touching, [grid], solutions)}
    assert statuses <= {"no_match", "sound_idle", "sound_useful", "unsound"}
