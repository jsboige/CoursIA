"""Tests pour Sudoku/scripts/recipe_language.py (#26242, etape 1).

Couvre les invariants de la fonction objectif de memorisabilite :

  1. Completude : chaque regle de ``InferenceSolver.RULE_ORDER`` a sa recette,
     et aucune recette ne designe une regle que l'organe ne possede pas.
  2. Langage ferme : chaque symbole de chaque recette appartient au vocabulaire
     declare, et aucun ``UNKNOWN`` ne survit (une recette non transcrite est un
     defaut, pas un etat livrable).
  3. Fonction objectif : le score est la longueur de description, motif plus
     conclusion ; la table et le JSON rendent les memes regles.
  4. Controle negatif : un symbole hors langage est refuse par le parseur.
  5. Evidence : chaque recette cite exactement ``[def .. derniere ligne]`` de la
     methode qui la fonde, ou de son helper partage (issue #30995).

Pas d'erreur volontaire (regle C.1) : les controles negatifs construisent des
recettes *fausses* a partir du parseur, jamais du code qui leve a l'execution.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

# Le module et l'organe vivent dans Sudoku/scripts/ ; l'organe importe son oracle
# depuis la racine Sudoku/, d'ou les deux chemins (meme amorce que
# test_inference_trace.py).
_SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(_SUDOKU))
sys.path.insert(0, str(_SUDOKU / "scripts"))

from inference_trace import InferenceSolver  # noqa: E402
import recipe_language as rl  # noqa: E402
import recompute_recipe_evidence as recalc  # noqa: E402

_ROOT = _SUDOKU.parents[1]

_RULES = tuple(InferenceSolver.RULE_ORDER)


# --- 1. Completude -----------------------------------------------------------


def test_every_rule_of_the_organ_has_a_recipe() -> None:
    assert rl.unscored(_RULES) == []


def test_no_recipe_without_a_rule() -> None:
    assert set(rl.RECIPES) == set(_RULES)


def test_the_organ_declares_27_rules() -> None:
    # Ancre l'inventaire mesure : une regle ajoutee a l'organe sans recette fait
    # echouer le test de completude, et ce compte dit laquelle manquait.
    # 25 au langage v2, plus les deux fish a ailerons du lot 10 (#27533).
    assert len(_RULES) == 27
    assert len(set(_RULES)) == 27


# --- 2. Langage ferme --------------------------------------------------------


def test_no_symbol_outside_the_language() -> None:
    assert rl.bad_symbols() == {}


def test_conclusion_is_one_of_the_three_declared() -> None:
    for recipe in rl.RECIPES.values():
        assert recipe.conclusion in rl.CONCLUSIONS, recipe.rule


def test_vocabulary_is_closed_and_disjoint() -> None:
    # Un meme nom dans deux familles rendrait la lecture d'un symbole ambigue.
    families = (rl.LOCI, rl.VALUES, rl.GEOMETRY, rl.LINKS, rl.GUARDS, rl.CONCLUSIONS)
    names = [name for family in families for name in family]
    assert len(names) == len(set(names))


def test_grammar_partitions_the_vocabulary() -> None:
    # Tout nom du vocabulaire (hors UNKNOWN) est soit a parametre obligatoire,
    # soit sans parametre : aucune troisieme categorie, aucun recouvrement.
    names = set(rl.VOCABULARY) - {rl.UNKNOWN}
    assert rl._NEEDS_SUFFIX.isdisjoint(rl._NO_SUFFIX)
    assert rl._NEEDS_SUFFIX | rl._NO_SUFFIX == names


@pytest.mark.parametrize(
    "symbol",
    ["U", "XS(2)", "P", "CARD=1", "CARD[2,3]", "SPOTS<=2", "ALT(3)", "SEES",
     "HYP_UNIQUE", "RECT(2B)", "IN(spots,L)", "EMPTY(4X)", "ELIM_U"],
)
def test_well_formed_symbols(symbol: str) -> None:
    assert rl.is_well_formed(symbol)
    assert not rl.is_unknown(symbol)


@pytest.mark.parametrize("symbol", ["NAKED", "xs(2)", "SPOTS", "CARD", "U(2)", "ALT", ""])
def test_symbols_outside_the_language_are_rejected(symbol: str) -> None:
    assert not rl.is_well_formed(symbol)


def test_unknown_is_recognized_and_never_converted() -> None:
    assert rl.is_unknown("UNKNOWN(un motif que le langage ne couvre pas)")
    assert not rl.is_well_formed("UNKNOWN(x)") or rl.is_unknown("UNKNOWN(x)")


def test_a_recipe_with_an_unknown_is_reported_as_bad() -> None:
    # Controle negatif : le parseur, pas une erreur levee a la main.
    recipe = rl.Recipe(rule="fictive", motif=("U", "UNKNOWN(a trancher)"), conclusion="ELIM")
    assert rl.bad_symbols({"fictive": recipe}) == {"fictive": ["UNKNOWN(a trancher)"]}


# --- 3. Fonction objectif ----------------------------------------------------


def test_score_is_the_description_length() -> None:
    for recipe in rl.RECIPES.values():
        assert recipe.score == len(recipe.motif) + 1
        assert recipe.score == len(recipe.tokens)


def test_no_recipe_is_empty() -> None:
    for recipe in rl.RECIPES.values():
        assert len(recipe.motif) >= 1, recipe.rule


def test_ranked_is_sorted_by_score_then_name() -> None:
    ordered = rl.ranked()
    keys = [(recipe.score, recipe.rule) for recipe in ordered]
    assert keys == sorted(keys)
    assert len(ordered) == len(rl.RECIPES)


def test_naked_single_is_a_shortest_recipe() -> None:
    # Une seule case, un seul candidat : rien de plus court ne se concoit.
    # Egalite avec le minimum, pas unicite : une egalite est un resultat a publier.
    table = rl.scores()
    assert table["naked_single"] == min(table.values())


def test_tuple_families_share_one_score() -> None:
    # Une seule methode parametree par la taille (`_naked_tuple`, `_hidden_tuple`) :
    # la recette est la meme a la borne pres, et la regle de cout le dit.
    table = rl.scores()
    assert len({table["naked_pair"], table["naked_triple"], table["naked_quad"]}) == 1
    assert len({table["hidden_pair"], table["hidden_triple"], table["hidden_quad"]}) == 1


def test_fish_family_grows_by_one_unit() -> None:
    # `_fish(n)` ajoute une unite de base par nageoire : le score doit croitre
    # strictement, sinon la transcription a perdu une unite.
    table = rl.scores()
    assert table["x_wing"] < table["swordfish"] < table["jellyfish"]


def test_variant_counts_are_declared() -> None:
    # Un nom de regle n'est pas une technique : la ou l'implementation traite
    # plusieurs cas, le compte est publie a part du score.
    assert rl.RECIPES["unique_rectangle"].variants == 6
    assert rl.RECIPES["avoidable_rectangle"].variants == 2
    assert all(recipe.variants >= 1 for recipe in rl.RECIPES.values())


def test_parameter_is_part_of_the_symbol_not_of_the_cost() -> None:
    # Regle de cout figee : `SPOTS=2` et `SPOTS=3` coutent le meme nombre de
    # symboles. Verifiee sur une recette construite, independamment du contenu.
    two = rl.Recipe("a", ("U", "SPOTS=2"), "ELIM")
    three = rl.Recipe("b", ("U", "SPOTS=3"), "ELIM")
    assert two.score == three.score == 3


def test_every_recipe_cites_its_evidence_exactly() -> None:
    """La plage ``evidence`` est ``[def .. derniere ligne]`` de la methode cible.

    La cible est la methode homonyme, sauf pour les recettes qui enveloppent une
    implementation partagee : elles citent le helper qui porte l'algorithme
    (``SHARED_TARGETS`` de l'organe). Une plage decalee, tronquee ou absente
    fait echouer la suite : c'est la derive que les lots 7 a 10 de #27533 ont
    produite sans qu'aucun test ne la voie (issue #30995).
    """
    expected = recalc.expected_evidence(_ROOT)
    missing = sorted(set(rl.RECIPES) - set(expected))
    assert not missing, f"methode cible introuvable dans l'organe pour : {missing}"
    wrong = {
        name: {"cite": rl.RECIPES[name].evidence, "attendu": want}
        for name, want in expected.items()
        if rl.RECIPES[name].evidence != want
    }
    assert not wrong, (
        "plages evidence perimees ; relancer "
        "python MyIA.AI.Notebooks/Sudoku/scripts/recompute_recipe_evidence.py --apply "
        f"puis committer : {wrong}"
    )


# --- CLI ---------------------------------------------------------------------


def test_table_lists_every_rule_with_its_score(capsys: pytest.CaptureFixture[str]) -> None:
    assert rl.main(["--table"]) == 0
    lines = capsys.readouterr().out.splitlines()
    assert len(lines) == len(rl.RECIPES) + 2
    for recipe in rl.ranked():
        assert any(line.split()[-len(recipe.tokens):] == list(recipe.tokens) for line in lines)


def test_json_round_trip(capsys: pytest.CaptureFixture[str]) -> None:
    assert rl.main(["--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert [entry["rule"] for entry in payload] == [recipe.rule for recipe in rl.ranked()]
    for entry in payload:
        assert entry["score"] == len(entry["motif"]) + 1
