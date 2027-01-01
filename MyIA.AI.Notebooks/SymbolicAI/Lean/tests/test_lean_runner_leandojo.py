"""Regression tests for the LeanDojo-facing helpers of the organ.

Context: the C# twin of the series (`Lean-10-LeanDojo-Lean-CSharp.ipynb`)
drives the organ `lean_runner.py` through a `pythonnet` bridge and through
its CLI in WSL (issue #30968). Two founders showed up while wiring it:

1. LeanDojo does NOT signal a failed tactic by raising, nor by returning
   `None`: `Dojo.run_tac` returns an error object (`LeanError`). A
   classifier that only asked "is it None?" therefore reported a failed
   tactic as applied, and a proof that was never closed as complete
   (measured 2026-12-29: `intro` on the goal `True` "succeeded"). Only a
   `TacticState` (goals remaining) and a `ProofFinished` (proof closed)
   mean "the tactic was applied".

2. `TracedRepo` exposes `get_traced_theorems()` — it exposes no
   `get_theorems()` on any measured version (LeanDojo 2.2.0 and 4.20.0).
   Calling the latter raised `AttributeError` and made the whole tracing
   path unusable.

The tests live under `SymbolicAI/Lean/tests/` (a pytest target of
`scripts-tests.yml`): the sibling `SymbolicAI/Lean/scripts/tests/` carries
a `CI-EXCLUDED` marker, and growing an excluded population trips the
cliquet of `check_testpaths_coverage.py`.
"""

import sys
from pathlib import Path

import pytest

LEAN_DIR = Path(__file__).resolve().parents[1]
if str(LEAN_DIR) not in sys.path:
    sys.path.insert(0, str(LEAN_DIR))

from lean_runner import LeanRunner, _classify_state, _state_goals, _state_kind  # noqa: E402


class LeanError:
    """Stand-in for the error object LeanDojo returns on a failed tactic."""

    def __init__(self, message: str = "tactic failed"):
        self.error = message

    def __str__(self) -> str:
        return self.error


class TacticState:
    """Stand-in for LeanDojo's `TacticState` (goals remaining)."""

    def __init__(self, goals):
        self.goals = goals


class ProofFinished:
    """Stand-in for LeanDojo's `ProofFinished` (proof closed)."""


def _runner() -> LeanRunner:
    """A runner that never touches the filesystem.

    `LeanRunner(backend="subprocess")` probes the local `lean` executable
    and raises `FileNotFoundError` on a seat without Lean (measured on the
    CI runner, 2026-12-29). `lean_path` is given so the probe is skipped:
    the tests below exercise the classification helpers, not the compiler.
    """
    return LeanRunner(lean_path="lean", backend="subprocess")


def test_classify_state_rejects_the_lean_error_object():
    """The founder: a failed tactic is an OBJECT, not None and not an
    exception. It must be classified as a failure, with its message."""
    succes, buts, message, kind = _classify_state(LeanError("insufficient number of binders"))

    assert succes is False
    assert buts is None
    assert "insufficient number of binders" in message
    assert kind == "LeanError"


def test_classify_state_accepts_a_tactic_state_with_its_goals():
    succes, buts, message, kind = _classify_state(TacticState(["p"]))

    assert succes is True
    assert buts == 1
    assert message == ""
    assert kind == "TacticState"


def test_classify_state_accepts_a_finished_proof_with_zero_goal():
    succes, buts, message, kind = _classify_state(ProofFinished())

    assert succes is True
    assert buts == 0
    assert message == ""
    assert kind == "ProofFinished"


def test_classify_state_of_none_is_a_failure_without_a_message():
    succes, buts, message, kind = _classify_state(None)

    assert succes is False
    assert buts is None
    assert message == ""
    assert kind == "None"


def test_state_goals_is_zero_for_a_finished_proof_and_none_for_an_error():
    assert _state_goals(ProofFinished()) == 0
    assert _state_goals(LeanError("boom")) is None
    assert _state_goals(None) is None


def test_state_kind_names_the_type_of_the_state():
    assert _state_kind(TacticState([])) == "TacticState"
    assert _state_kind(None) == "None"


class _TracedRepo:
    """Fake `TracedRepo`: it exposes ONLY `get_traced_theorems()`."""

    def __init__(self, theorems):
        self._theorems = list(theorems)

    def get_traced_theorems(self):
        return list(self._theorems)


class _TracedRepoLegacy:
    """Fake `TracedRepo` of an hypothetical future version: only
    `get_theorems()`."""

    def __init__(self, theorems):
        self._theorems = list(theorems)

    def get_theorems(self):
        return list(self._theorems)


def test_get_theorems_reads_the_method_traced_repo_actually_exposes():
    """The second founder: `TracedRepo` has no `get_theorems()`. The organ
    must call `get_traced_theorems()` instead of raising AttributeError."""
    theorems = _runner().get_theorems(_TracedRepo(["a", "b"]))

    assert theorems == ["a", "b"]


def test_get_theorems_falls_back_on_the_other_name():
    theorems = _runner().get_theorems(_TracedRepoLegacy(["c"]))

    assert theorems == ["c"]


def test_get_theorems_without_a_traced_repository_is_an_explicit_error():
    runner = _runner()
    runner._leandojo_repo = None

    with pytest.raises(RuntimeError, match="No traced repository"):
        runner.get_theorems()
