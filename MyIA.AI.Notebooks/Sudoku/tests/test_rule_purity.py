"""Tests pour Sudoku/scripts/rule_purity.py (EPIC #26242, volet 3).

La frontiere est une **mesure** : elle se derive du code par AST, elle ne se
declare pas. Les tests portent donc sur ce qui fait qu'elle veut dire quelque
chose :

  1. Toutes les regles de ``InferenceSolver.RULE_ORDER`` sont classifiees, aucune
     hors vocabulaire, et la correspondance ``_<regle>`` est complete. Le compte
     ci-dessous est fige : une regle ajoutee a l'organe s'y declare (lot 11,
     #27533 : 28).
  2. La classification suit la cloture d'appels : une regle qui delegue a
     ``_naked_tuple`` ou ``_fish`` est mesuree a travers son helper.
  3. Le critere « sans gomme » est mesure (aucun appel ``_backtrack`` dans la
     classe) et non lu dans la prose du module.
  4. Une table declaree se verifie contre le code, fail-closed : pure qui
     enumere, classe inchangee, lignes citees fausses, regle manquante.
  5. Le predicat d'enumeration est celui qui est nomme, avec ses limites
     publiees et figees par FAMILLE : enumeration en boucles explicites
     (``naked_pair`` pure contre ``naked_triple`` enumerative), poissons
     (``x_wing`` pure, ``_fish`` enumerative), chaines (``xy_chain`` pure
     alors que sa docstring se declare preuve par cas bornee). Le verdict
     « sans gomme » est un appel nomme : une recursion directe ou un appel par
     ``getattr`` ne sont pas vus, et le rapport de pas le mesure au lieu de
     l'ecrire en constante.
  6. Le critere **principal** de la qualification est la longueur de
     description de la recette (``recipe_language``, mandat user 07/12) ; la
     classe de purete est secondaire. La table et le rapport rendent les regles
     dans l'ordre du score, une regle sans recette fait lever (fail-closed), et
     un score court ne change jamais la classe mesuree.
"""
from __future__ import annotations

import ast
import json
import re
import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import recipe_language as rl  # noqa: E402
import rule_purity as rp  # noqa: E402
from inference_trace import InferenceSolver  # noqa: E402

_SOURCE = (Path(_SUDOKU) / "scripts" / "inference_trace.py").read_text(encoding="utf-8")

_SYNTHETIC = '''
import itertools


class InferenceSolver:
    RULE_ORDER = ("alpha", "beta", "gamma")

    def _alpha(self):
        """Sans enumeration."""
        return None

    def _beta(self):
        """Delegue a un helper qui enumere."""
        return self._beta_helper()

    def _beta_helper(self):
        for combo in itertools.combinations([1, 2, 3], 2):
            if combo:
                return combo
        return None

    def _gamma(self):
        """C'est une technique d'unicite, comme les deux autres."""
        return None
'''

_SEARCHING = '''
class InferenceSolver:
    def _backtrack(self):
        return None

    def _alpha(self):
        return self._backtrack()
'''

# Essai ecrit en recursion directe : aucun appel nomme ``_backtrack``.
_DIRECT_RECURSION = '''
class InferenceSolver:
    def _alpha(self, depth):
        if depth:
            return self._alpha(depth - 1)
        return None
'''

# Essai atteint indirectement : l'appel est un ``getattr``, pas un attribut.
_INDIRECT_CALL = '''
class InferenceSolver:
    def _backtrack(self):
        return None

    def _alpha(self):
        return getattr(self, "_backtrack")()
'''


def _methods(source: str):
    """Index nom -> methode de la classe du solveur de ``source``."""
    return rp.method_index(rp.solver_class(rp.parse_source(source)))


def test_every_rule_is_classified_once_and_vocabulary_is_closed() -> None:
    table = rp.rule_table(_SOURCE)
    assert list(table) == list(InferenceSolver.RULE_ORDER)
    assert len(table) == 33
    assert table["aic"].entry_method == "_aic"
    assert table["als_xz"].entry_method == "_als_xz"
    assert table["als_xz"].klass == "enumerative"
    assert table["sue_de_coq"].entry_method == "_sue_de_coq"
    assert table["sue_de_coq"].klass == "enumerative"
    assert table["bug_plus_one"].klass == "uniqueness"
    assert {entry.klass for entry in table.values()} <= set(rp.CLASSES)
    for rule, entry in table.items():
        assert entry.rule == rule
        assert entry.entry_method == f"_{rule}"


def test_classification_follows_the_call_closure() -> None:
    table = rp.rule_table(_SOURCE)
    triple = table["naked_triple"]
    assert "_naked_tuple" in triple.closure
    assert triple.uses_enumeration
    assert triple.klass == rp.CLASS_ENUMERATIVE
    # meme motif chez les poissons : la methode d'entree ne contient rien,
    # l'enumeration est dans ``_fish``.
    assert "_fish" in table["swordfish"].closure
    assert table["swordfish"].klass == rp.CLASS_ENUMERATIVE
    assert "_fish" in table["jellyfish"].closure


def test_uniqueness_marker_wins_over_enumeration() -> None:
    table = rp.rule_table(_SOURCE)
    unique = table["unique_rectangle"]
    assert unique.uses_uniqueness
    assert unique.uses_enumeration  # les combinaisons existent aussi
    assert unique.klass == rp.CLASS_UNIQUENESS
    # le troisieme rectangle suppose l'unicite sans enumerer
    avoidable = table["avoidable_rectangle"]
    assert avoidable.uses_uniqueness
    assert not avoidable.uses_enumeration
    assert avoidable.klass == rp.CLASS_UNIQUENESS


def test_enumeration_predicate_limit_is_measured_not_silent() -> None:
    """La limite du predicat est un fait mesure : pair pure, triple enumerative."""
    table = rp.rule_table(_SOURCE)
    assert table["naked_pair"].klass == rp.CLASS_PURE
    assert table["naked_pair"].combination_lines == ()
    assert table["naked_triple"].klass == rp.CLASS_ENUMERATIVE


def test_enumeration_predicate_limit_fish_family() -> None:
    """Poissons : le X-Wing enumere par boucles, ``_fish`` par combinations."""
    table = rp.rule_table(_SOURCE)
    x_wing = table["x_wing"]
    assert "_x_wing_base" in x_wing.closure
    assert x_wing.combination_lines == ()
    assert x_wing.klass == rp.CLASS_PURE
    # l'organe dit lui-meme que les deux motifs sont de meme famille
    assert "couvre le fish n=2" in (ast.get_docstring(_methods(_SOURCE)["_fish"]) or "")
    for rule in ("swordfish", "jellyfish"):
        assert "_fish" in table[rule].closure
        assert table[rule].klass == rp.CLASS_ENUMERATIVE


def test_enumeration_predicate_limit_chain_family() -> None:
    """Chaines : ``xy_chain`` se declare preuve par cas bornee et sort pure."""
    table = rp.rule_table(_SOURCE)
    chain = table["xy_chain"]
    assert "_xy_chain_from" in chain.closure
    assert chain.combination_lines == ()
    assert chain.klass == rp.CLASS_PURE
    doc = ast.get_docstring(_methods(_SOURCE)["_xy_chain"]) or ""
    assert "preuve par cas bornee" in doc
    # l'organe la dit de meme nature que ``xy_wing``, qui sort enumerative
    assert "de meme nature que ``xy_wing``" in doc
    assert table["xy_wing"].klass == rp.CLASS_ENUMERATIVE
    for rule in ("remote_pairs", "x_chain", "simple_coloring"):
        assert table[rule].klass == rp.CLASS_PURE


def test_search_verdict_is_none_on_the_real_solver() -> None:
    assert rp.search_verdict(_SOURCE) == "none"


def test_search_verdict_reports_a_value_trial_call() -> None:
    verdict = rp.search_verdict(_SEARCHING)
    assert verdict.startswith("essai-de-valeur:")
    assert verdict.count(":") == 1


def test_search_verdict_sees_only_the_named_call() -> None:
    """Limite figee : recursion directe et ``getattr`` restent invisibles."""
    assert rp.search_verdict(_SEARCHING).startswith("essai-de-valeur:")
    assert rp.search_verdict(_DIRECT_RECURSION) == "none"
    assert rp.search_verdict(_INDIRECT_CALL) == "none"


def test_purity_report_measures_the_search_verdict() -> None:
    """``search`` du rapport est mesure sur la source, jamais une constante."""
    assert rp.purity_report(
        {"naked_single": 1}, table=rp.rule_table(_SOURCE))["search"] == "none"
    # meme organe, plus une methode qui essaie une valeur
    tree = ast.parse(_SOURCE)
    rp.solver_class(tree).body.append(
        ast.parse("def _probe(self):\n    return self._backtrack()\n").body[0])
    searching = ast.unparse(tree)
    verdict = rp.search_verdict(searching)
    assert verdict.startswith("essai-de-valeur:")
    assert rp.purity_report({"naked_single": 1}, source=searching)["search"] == verdict
    assert rp.purity_report(
        {"naked_single": 1}, table=rp.rule_table(searching), source=searching,
    )["search"] == verdict
    report = rp.purity_report({"naked_single": 1}, source=searching)
    assert f"sans gomme : **{verdict}**" in rp.render_report(report)


def test_check_table_accepts_the_measured_table() -> None:
    table = rp.rule_table(_SOURCE)
    rp.check_table(table, _SOURCE)  # ne leve pas


def test_check_table_refuses_a_rule_declared_pure_that_enumerates() -> None:
    table = dict(rp.rule_table(_SOURCE))
    entry = table["naked_triple"]
    table["naked_triple"] = rp.RulePurity(
        rule=entry.rule, klass=rp.CLASS_PURE, entry_method=entry.entry_method,
        closure=entry.closure, combination_lines=entry.combination_lines,
        uses_uniqueness=entry.uses_uniqueness)
    with pytest.raises(ValueError, match="declaree pure"):
        rp.check_table(table, _SOURCE)


def test_check_table_refuses_wrong_class_and_wrong_lines() -> None:
    table = dict(rp.rule_table(_SOURCE))
    entry = table["skyscraper"]
    table["skyscraper"] = rp.RulePurity(
        rule=entry.rule, klass=rp.CLASS_ENUMERATIVE,
        entry_method=entry.entry_method, closure=entry.closure,
        combination_lines=entry.combination_lines,
        uses_uniqueness=entry.uses_uniqueness)
    with pytest.raises(ValueError, match="mesuree"):
        rp.check_table(table, _SOURCE)

    table = dict(rp.rule_table(_SOURCE))
    entry = table["naked_triple"]
    table["naked_triple"] = rp.RulePurity(
        rule=entry.rule, klass=entry.klass, entry_method=entry.entry_method,
        closure=entry.closure, combination_lines=(1,), uses_uniqueness=False)
    with pytest.raises(ValueError, match="cite les lignes"):
        rp.check_table(table, _SOURCE)


def test_check_table_refuses_missing_and_unknown_rules() -> None:
    table = dict(rp.rule_table(_SOURCE))
    del table["w_wing"]
    with pytest.raises(ValueError, match="non classifiees"):
        rp.check_table(table, _SOURCE)

    table = dict(rp.rule_table(_SOURCE))
    table["naked_single"] = rp.RulePurity(
        rule="naked_single", klass=rp.CLASS_PURE, entry_method="_naked_single",
        closure=("_naked_single",), combination_lines=(), uses_uniqueness=False)
    table["inventee"] = table["naked_single"]
    with pytest.raises(ValueError, match="hors de RULE_ORDER"):
        rp.check_table(table, _SOURCE)


def test_synthetic_source_classifies_both_directions() -> None:
    table = rp.rule_table(_SYNTHETIC, rule_order=("alpha", "beta", "gamma"))
    assert table["alpha"].klass == rp.CLASS_PURE
    assert table["beta"].klass == rp.CLASS_ENUMERATIVE  # via le helper
    line = [i for i, text in enumerate(_SYNTHETIC.splitlines(), start=1)
            if "itertools.combinations" in text]
    assert table["beta"].combination_lines == tuple(line)
    assert table["gamma"].klass == rp.CLASS_UNIQUENESS
    rp.check_table(table, _SYNTHETIC, rule_order=("alpha", "beta", "gamma"))


def test_synthetic_source_without_the_method_raises() -> None:
    with pytest.raises(ValueError, match="absente de la classe"):
        rp.rule_table(_SYNTHETIC, rule_order=("alpha", "delta"))


def test_purity_report_counts_steps_by_class() -> None:
    table = rp.rule_table(_SOURCE)
    report = rp.purity_report(
        {"naked_single": 5, "naked_triple": 2, "unique_rectangle": 1}, table=table)
    assert report["format"] == rp.FORMAT
    assert report["steps"] == 8
    assert report["by_class"] == {
        rp.CLASS_PURE: 5, rp.CLASS_ENUMERATIVE: 2, rp.CLASS_UNIQUENESS: 1}
    assert report["pure_only"] is False
    assert report["rules"]["naked_triple"]["klass"] == rp.CLASS_ENUMERATIVE

    pure_only = rp.purity_report({"naked_single": 3, "hidden_single": 1},
                                 table=table)
    assert pure_only["pure_only"] is True
    assert pure_only["steps"] == 4


def test_purity_report_is_fail_closed() -> None:
    table = rp.rule_table(_SOURCE)
    with pytest.raises(ValueError, match="hors de la table"):
        rp.purity_report({"inventee": 1}, table=table)
    with pytest.raises(ValueError, match="comptes invalides"):
        rp.purity_report({"naked_single": -1}, table=table)


def test_recipe_scores_come_from_recipe_language_and_cover_every_rule() -> None:
    scores = rp.recipe_scores()
    assert rp.PRIMARY_CRITERION == "recipe_length"
    assert set(InferenceSolver.RULE_ORDER) <= set(scores) == set(rl.RECIPES)
    # un symbole par element de motif, plus la conclusion : jamais recalcule ici
    for rule in InferenceSolver.RULE_ORDER:
        assert scores[rule] == rl.RECIPES[rule].score
        assert scores[rule] == len(rl.RECIPES[rule].motif) + 1


def test_a_short_recipe_does_not_depend_on_the_class() -> None:
    """Les deux axes ne se compensent pas : une enumerative courte est courte."""
    table = rp.rule_table(_SOURCE)
    scores = rp.recipe_scores()
    assert table["hidden_pair"].klass == rp.CLASS_ENUMERATIVE
    assert table["w_wing"].klass == rp.CLASS_PURE
    assert scores["hidden_pair"] < scores["w_wing"]


def test_recipe_scores_fail_closed_on_a_rule_without_recipe() -> None:
    partial = {rule: n for rule, n in rp.recipe_scores().items() if rule != "w_wing"}
    with pytest.raises(ValueError, match="sans recette.*w_wing"):
        rp.recipe_scores(partial)
    with pytest.raises(ValueError, match="sans recette"):
        rp.purity_report({"naked_single": 1}, table=rp.rule_table(_SOURCE),
                         scores=partial)
    # la couverture exigee est celle de l'ensemble nomme
    assert rp.recipe_scores(partial, rules=("naked_single",))["naked_single"] == 3


def test_table_is_ordered_by_the_primary_criterion() -> None:
    table = rp.rule_table(_SOURCE)
    rendered = rp.render_table(table, rp.search_verdict(_SOURCE))
    rows = re.findall(r"^\| (\d+) \| `(\w+)` \| (\w+) \|", rendered, flags=re.M)
    assert len(rows) == len(InferenceSolver.RULE_ORDER)
    scores = rp.recipe_scores()
    assert [(int(score), rule) for score, rule, _ in rows] == sorted(
        (scores[rule], rule) for rule in InferenceSolver.RULE_ORDER)
    # la premiere colonne est le critere principal, la classe vient ensuite
    assert "| Score | Regle | Classe |" in rendered
    assert "Critere **principal**" in rendered
    assert "**secondaire**" in rendered


def test_report_orders_rules_by_score_not_by_application_order() -> None:
    table = rp.rule_table(_SOURCE)
    scores = rp.recipe_scores()
    # RULE_ORDER les rendrait naked_triple, hidden_pair, w_wing
    report = rp.purity_report(
        {"w_wing": 1, "hidden_pair": 1, "naked_triple": 1}, table=table)
    assert report["primary_criterion"] == "recipe_length"
    assert list(report["rules"]) == ["hidden_pair", "naked_triple", "w_wing"]
    for rule, entry in report["rules"].items():
        assert entry["recipe_score"] == scores[rule]
    assert report["by_class"] == {
        rp.CLASS_PURE: 1, rp.CLASS_ENUMERATIVE: 2, rp.CLASS_UNIQUENESS: 0}
    assert "| 5 | `hidden_pair` | enumerative | 1 |" in rp.render_report(report)


def test_synthetic_table_is_rendered_with_the_given_scores() -> None:
    table = rp.rule_table(_SYNTHETIC, rule_order=("alpha", "beta", "gamma"))
    rendered = rp.render_table(
        table, "none", scores={"gamma": 1, "alpha": 2, "beta": 2})
    order = [rendered.index(f"`{rule}`") for rule in ("gamma", "alpha", "beta")]
    assert order == sorted(order)
    with pytest.raises(ValueError, match="sans recette"):
        rp.render_table(table, "none", scores={"alpha": 2, "beta": 2})


def test_cli_json_carries_the_primary_criterion(tmp_path: Path) -> None:
    out = tmp_path / "table.json"
    source = str(Path(_SUDOKU) / "scripts" / "inference_trace.py")
    assert rp.main(["--source", source, "--json", str(out)]) == 0
    payload = json.loads(out.read_text(encoding="utf-8"))
    scores = rp.recipe_scores()
    assert payload["primary_criterion"] == "recipe_length"
    assert [entry["rule"] for entry in payload["rules"]] == sorted(
        InferenceSolver.RULE_ORDER, key=lambda rule: (scores[rule], rule))
    assert all(entry["recipe_score"] == scores[entry["rule"]]
               for entry in payload["rules"])
    assert {entry["klass"] for entry in payload["rules"]} <= set(rp.CLASSES)


def test_renders_name_every_rule_once() -> None:
    table = rp.rule_table(_SOURCE)
    rendered = rp.render_table(table, rp.search_verdict(_SOURCE))
    for rule in InferenceSolver.RULE_ORDER:
        assert rendered.count(f"`{rule}`") == 1
    assert "pure 16/33" in rendered
    assert "enumerative 13/33" in rendered
    assert "uniqueness 4/33" in rendered
    assert "**none**" in rendered
    # la table renvoie a ses limites publiees : qui ne lit qu'elle ne croit
    # pas a une frontiere sans exception
    assert "predicat **nomme**" in rendered
    assert "Ce que la mesure ne couvre pas" in rendered

    report = rp.purity_report({"naked_single": 1}, table=table)
    listed = rp.render_report(report)
    assert "`naked_single`" in listed
    assert "pure" in listed
