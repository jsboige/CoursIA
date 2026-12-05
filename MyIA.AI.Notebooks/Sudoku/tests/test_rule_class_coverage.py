"""Tests pour Sudoku/scripts/rule_class_coverage.py (#27214).

Trois comptes cumulatifs de couverture par classe de regle. Les tests portent
sur des **invariants de definition** de la partition, jamais sur les valeurs
attendues du pilote : un compte est une mesure, il ne se fixe pas par un test.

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
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import rule_class_coverage as rcc  # noqa: E402
from inference_trace import InferenceSolver  # noqa: E402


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
