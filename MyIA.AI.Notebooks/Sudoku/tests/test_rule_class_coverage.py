"""Tests pour Sudoku/scripts/rule_class_coverage.py (#27214, #29197).

Trois comptes cumulatifs de couverture par classe de regle, puis le compte du
lac Lean. Les tests portent sur des **invariants de definition** de la
partition, jamais sur les valeurs attendues du pilote : un compte est une
mesure, il ne se fixe pas par un test.

  1. La partition couvre exactement ``RULE_ORDER`` : ni regle sans classe, ni
     classe pour une regle absente. Une regle ajoutee sans classe fait echouer
     la mesure (fail-closed) -- c'est la garde des lots suivants.
  2. Les trois comptes sont emboites et le dernier est le solveur entier.
  3. Un sous-ensemble de regles garde l'ordre de ``RULE_ORDER`` : la politique
     de balayage n'est pas modifiee par le decoupage en classes.
  4. Le classement suit les docstrings du solveur : une regle que le module
     declare comme preuve par cas est dans ``cas_borne``, une regle qui
     suppose la solution unique est dans ``unicite``.
  5. Bout en bout : une grille facile du pilote est resolue par le seul compte
     (a), trace acceptee par l'oracle.
  6. Le compte du lac (T7 de #29197) prend exactement les quinze regles gelees
     comme cible de T7, dans l'ordre de balayage, et chacune nomme un theoreme
     qui existe dans les sources du lac. Le lac prouve aussi cinq chaines et
     deux rectangles d'unicite, hors de ce compte par perimetre ; une sixieme
     regle de la classe ``chaine``, ``xor_coloring``, n'a pas de theoreme dans
     le lac et reste hors du compte pour cette raison.
  7. Bout en bout sur un temoin litteral : une grille ou ces regles s'arretent
     en un etat a solution unique, et une grille qu'elles ferment.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import rule_class_coverage as rcc  # noqa: E402
from inference_trace import CoverageRow, InferenceSolver  # noqa: E402


def test_partition_covers_rule_order_exactly() -> None:
    assert rcc.partition_errors() == []
    assert len(rcc.RULE_CLASSES) == len(InferenceSolver.RULE_ORDER)


def test_counts_are_nested_and_end_at_the_whole_solver() -> None:
    a, b, c = (rcc.rules_for(count) for count in ("a", "b", "c"))
    assert set(a) < set(b) < set(c)
    assert c == list(InferenceSolver.RULE_ORDER)


def test_subset_keeps_the_solver_sweep_order() -> None:
    rank = {rule: i for i, rule in enumerate(InferenceSolver.RULE_ORDER)}
    for count in ("a", "b", "c"):
        rules = rcc.rules_for(count)
        assert [rank[r] for r in rules] == sorted(rank[r] for r in rules)


def test_docstring_classes_match_the_declared_partition() -> None:
    # Le solveur nomme lui-meme ces regles : preuve par cas bornee, unicite.
    assert rcc.RULE_CLASSES["xy_chain"] == "cas_borne"
    assert rcc.RULE_CLASSES["w_wing"] == "cas_borne"
    assert rcc.RULE_CLASSES["xy_wing"] == "cas_borne"
    assert rcc.RULE_CLASSES["xyz_wing"] == "cas_borne"
    for rule in ("unique_rectangle", "hidden_rectangle", "avoidable_rectangle"):
        assert rcc.RULE_CLASSES[rule] == "unicite"
    # Chaines de liens forts et faibles, sans hypothese d'unicite ni cas.
    for rule in ("x_chain", "remote_pairs", "skyscraper", "two_string_kite"):
        assert rcc.RULE_CLASSES[rule] == "chaine"


def test_unclassified_rule_fails_closed() -> None:
    order = list(InferenceSolver.RULE_ORDER) + ["nouvelle_regle"]
    errors = rcc.partition_errors(order)
    assert errors == ["regle sans classe : nouvelle_regle"]
    with pytest.raises(ValueError):
        rcc.rules_for("a", order)


def test_unknown_count_is_refused() -> None:
    with pytest.raises(KeyError):
        rcc.rules_for("d")


def test_easy_grid_is_solved_by_the_strict_count_alone() -> None:
    rows, _skipped = rcc.load_puzzles(_SUDOKU / "Puzzles" / "Sudoku_gen_facile.txt")
    key = rcc._key(rows[0])
    measured = rcc._counted(rcc.rules_for("a"), [key], {key: "facile"})
    assert measured["resolues"] == 1
    assert measured["traces_refusees"] == 0


def test_lake_rules_are_fifteen_and_keep_the_sweep_order() -> None:
    rules = rcc.lake_rules()
    assert len(rules) == 15 == len(rcc.LAKE_THEOREMS)
    assert set(rules) == set(rcc.LAKE_THEOREMS)
    rank = {rule: i for i, rule in enumerate(InferenceSolver.RULE_ORDER)}
    assert [rank[r] for r in rules] == sorted(rank[r] for r in rules)


def test_lake_is_the_strict_count_minus_the_chains_plus_the_two_wings() -> None:
    # Sept regles de chaine separent (a) du lac : les cinq que prouve
    # ``Chains.lean``, ainsi que ``xor_coloring`` et ``aic``, sans theoreme
    # declare dans le lac. ``sue_de_coq`` (denombrement) n'en a pas non plus.
    strict = set(rcc.rules_for("a"))
    lake = set(rcc.lake_rules())
    assert strict - lake == {"x_chain", "remote_pairs", "simple_coloring",
                             "skyscraper", "two_string_kite", "xor_coloring", "aic",
                             "sue_de_coq"}
    assert lake - strict == {"xy_wing", "xyz_wing"}


def test_each_lake_rule_names_a_theorem_of_the_lake() -> None:
    sources = _SUDOKU / "sudoku_lean" / "Sudoku"
    text = "\n".join(path.read_text(encoding="utf-8")
                     for path in sorted(sources.glob("*.lean"))
                     if not path.name.endswith("_en.lean"))
    for rule, theorem in rcc.LAKE_THEOREMS.items():
        assert re.search(r"^theorem " + re.escape(theorem) + r"\b", text,
                         re.MULTILINE), rule


def test_lake_rule_missing_from_the_solver_fails_closed() -> None:
    order = [rule for rule in InferenceSolver.RULE_ORDER if rule != "x_wing"]
    assert rcc.lake_errors(order) == ["regle du lac absente de RULE_ORDER : x_wing"]
    with pytest.raises(ValueError):
        rcc.lake_rules(order)


def test_lake_frontier_reports_the_stalled_states() -> None:
    # Temoin recopie en litteral de Sudoku_gen_moyen.txt:9, pour survivre a une
    # regeneration du corpus. Les quinze regles s'y arretent sur un etat a
    # solution unique.
    stalled = rcc._key(
        "807090004430870009000000830000000000060002001920308000000006090200700103308010400")
    rows, _skipped = rcc.load_puzzles(_SUDOKU / "Puzzles" / "Sudoku_gen_facile.txt")
    easy = rcc._key(rows[0])
    out = rcc.lake_frontier([stalled, easy], {stalled: "temoin", easy: "facile"})
    assert out["n_regles"] == 15
    assert out["resolues"] == 1 and out["par_corpus"] == {"facile": 1}
    assert out["traces_refusees"] == 0
    assert out["etats_arretes"] == 1 and out["non_arretes"] == 0
    assert out["solutions_des_etats_arretes"] == {"1": 1}
    etat = out["etats"][0]
    assert etat["puzzle"] == stalled and etat["corpus"] == "temoin"
    assert etat["solutions"] == 1 and etat["statut"] == "exhausted"
    assert len(etat["etat"]) == 81
    assert etat["cases_vides"] == sum(1 for ch in etat["etat"] if ch == "0") > 0


def test_lake_counts_a_solved_but_refused_trace_in_both_totals(monkeypatch) -> None:
    row = CoverageRow(puzzle="0" * 81, solved_by_inference=True, n_steps=1,
                      trace_accepted=False, rules_used={})
    monkeypatch.setattr(rcc, "measure_coverage", lambda puzzles, rules: [row])
    out = rcc.lake_frontier([row.puzzle], {row.puzzle: "temoin"})
    assert out["resolues"] == 1
    assert out["traces_refusees"] == 1
    assert out["etats_arretes"] == 0
    assert out["non_arretes"] == 0


def test_lake_states_are_sorted_simplest_first(monkeypatch) -> None:
    measured = []
    original = rcc.measure_coverage

    def capture(puzzles, rules):
        rows = original(puzzles, rules=rules)
        if list(rules) == rcc.lake_rules():
            measured.extend(rows)
        return rows

    monkeypatch.setattr(rcc, "measure_coverage", capture)
    out = rcc.run(_SUDOKU / "Puzzles", limit=40)
    keys = [(etat["cases_vides"], etat["candidats"]) for etat in out["lake"]["etats"]]
    assert keys == sorted(keys)
    assert out["lake"]["etats_arretes"] == len(keys)
    # Une grille resolue avec trace refusee contribue aux deux comptes.
    overlap = sum(row.solved_by_inference and not row.trace_accepted for row in measured)
    assert len(measured) == out["grids"]["distinctes"]
    assert out["lake"]["resolues"] + out["lake"]["traces_refusees"] + len(keys) \
        + out["lake"]["non_arretes"] == out["grids"]["distinctes"] + overlap
    for limit in (-1, 0, 1, len(keys) + 1):
        markdown = rcc.render_markdown(out, n_temoins=limit)
        shown = min(max(limit, 0), len(keys))
        heading = "Etats arretes les plus simples"
        if shown:
            assert f"{heading} ({shown} premiers sur {len(keys)})" in markdown
        else:
            assert heading not in markdown
