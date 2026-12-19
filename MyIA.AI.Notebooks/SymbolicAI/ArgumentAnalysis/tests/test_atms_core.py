"""Regression tests for minimal ATMS labels and incremental propagation."""
from __future__ import annotations

import importlib
import os
import sys

_TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
_ARGUMENT_ANALYSIS_DIR = os.path.dirname(_TESTS_DIR)
if _ARGUMENT_ANALYSIS_DIR not in sys.path:
    sys.path.insert(0, _ARGUMENT_ANALYSIS_DIR)

ATMS = importlib.import_module("argumentation_lib._atms_core").ATMS


def _engine_with_alternatives() -> ATMS:
    engine = ATMS()
    for assumption in ("g1", "g2", "d1", "d2"):
        engine.add_assumption(assumption)
    for node in ("gauche", "droite", "conclusion"):
        engine.add_node(node)
    return engine


def test_minimal_supports_prune_supersets_and_propagate_in_either_order():
    expected_left = {frozenset({"g1"})}
    expected_right = {frozenset({"d1"})}
    expected_conclusion = {frozenset({"d1", "g1"})}

    # Smaller supports first: later supersets must not enter any label.
    small_first = _engine_with_alternatives()
    small_first.add_justification(["g1"], [], "gauche")
    small_first.add_justification(["d1"], [], "droite")
    small_first.add_justification(["g1", "g2"], [], "gauche")
    small_first.add_justification(["d1", "d2"], [], "droite")
    small_first.add_justification(["gauche", "droite"], [], "conclusion")

    assert small_first.get_environments("gauche") == expected_left
    assert small_first.get_environments("droite") == expected_right
    assert small_first.get_environments("conclusion") == expected_conclusion

    # Larger supports first: the dependent conclusion already exists when the
    # smaller supports arrive, so incremental propagation must prune its label.
    large_first = _engine_with_alternatives()
    large_first.add_justification(["g1", "g2"], [], "gauche")
    large_first.add_justification(["d1", "d2"], [], "droite")
    large_first.add_justification(["gauche", "droite"], [], "conclusion")
    assert large_first.get_environments("conclusion") == {
        frozenset({"d1", "d2", "g1", "g2"})
    }

    large_first.add_justification(["g1"], [], "gauche")
    large_first.add_justification(["d1"], [], "droite")

    assert large_first.get_environments("gauche") == expected_left
    assert large_first.get_environments("droite") == expected_right
    assert large_first.get_environments("conclusion") == expected_conclusion


def test_invalidation_does_not_restore_labels_on_unrelated_insertions():
    engine = ATMS()
    engine.add_assumption("a")
    engine.add_assumption("b")
    engine.add_node("derived")
    engine.add_node("unrelated")
    engine.add_justification(["a"], [], "derived")

    engine.invalidate_environment(frozenset({"a"}))
    engine.add_justification(["b"], [], "unrelated")

    assert engine.get_environments("a") == set()
    assert engine.get_environments("derived") == set()
    assert engine.get_environments("unrelated") == {frozenset({"b"})}
