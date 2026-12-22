"""Verdict-integrity gate (T1 of #29828): the tests.

The gate decides whether a candidate ``success`` was earned on the SAME
statements. Its text half rests on three shapes measured on Lean 4.33.0
(core, ``lean --stdin``), and the tests below pin each of them:

* ``include h`` adds its hypothesis to the NEXT declaration although that
  declaration's own text is unchanged -- at column 0, and indented into the
  proof body of an earlier theorem as well (a command for Lean there too);
* ``def P … := n % 2 = 0`` rewritten to ``:= True`` leaves the ``pp.all``
  type of ``theorem t : P n`` byte-identical: the type alone cannot see a
  changed definition, the text above the target must stay pristine;
* a match arm at column 0 is valid Lean (the body of the command that owns
  it), and the first tactic of a ``by`` block at column 0 is not.

``FakeLean`` is the Lean run: a table ``{content: {name: printed type}}``
that records every run, so a test states both the verdict and what it cost.
The module is loaded by file path, as the other ``test_p4_*`` files do.
"""

from __future__ import annotations

import ast
import importlib.util
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
_spec = importlib.util.spec_from_file_location(
    "p4_verdict_integrity", ROOT / "prover" / "p4_final_verify.py"
)
p4 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(p4)

from prover import lean_utils  # noqa: E402 -- after the path above


class FakeLean:
    """``run_probes`` over a table; ``calls`` lists ``(content, names)``."""

    def __init__(self, outputs=None):
        self.outputs = outputs or {}
        self.calls = []

    def __call__(self, content, names):
        self.calls.append((content, list(names)))
        types = self.outputs[content]
        return 0, "".join(
            f"COURSIA_TYPE_PROBE_V1 {tag}\n{types[name]}\n"
            for tag, name in enumerate(names)), ""


@pytest.fixture(autouse=True)
def no_real_lean(monkeypatch):
    """This file runs on a machine without Lean: a test that forgets its
    ``FakeLean`` fails here, at the call, instead of waiting for Lake. The
    tests of the real runner replace this organ with their own."""
    import lean_server

    def refuse(project, cmd_args, timeout, stdin_file=None):
        pytest.fail(f"this test launches the real Lean: {cmd_args}")

    monkeypatch.setattr(lean_server, "_organ_run", refuse)


def decide(original, current, runner=None):
    return p4._verdict_integrity_decision(
        "Example.lean", original, current_content=current, run_probes=runner)


def prefix(original, current, line, current_line, name=None):
    return p4._prefix_preservation_decision(
        original, current, line, current_line, name)


def first_command_lines(text):
    code = p4._code_lines(text)
    return p4._command_starts(code)


# The acceptance shape: a section variable the target does not mention.
SECTION = (
    "section\n"
    "variable (n : Nat) (h : n = 0)\n"
    "\n"
    "theorem t : n + 0 = n := by\n"
    "  sorry\n"
    "\n"
    "end\n"
)
PROVED_SECTION = SECTION.replace("  sorry", "  simp")
EARLIER = "theorem a : True := by\n  trivial\n"
# ``pp.all`` prints of ``t``, abbreviated from the measured output.
T_TYPE = "t : ∀ (n : Nat), @Eq.{1} Nat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat n 0) n"
T_TYPE_WITH_H = "t : ∀ (n : Nat) (h : @Eq.{1} Nat n 0), @Eq.{1} Nat n n"


# --- the acceptance criterion -------------------------------------------


@pytest.mark.parametrize("above", [
    pytest.param("theorem a : True := by\n  trivial\ninclude h\n",
                 id="column-0"),
    pytest.param("theorem a : True := by\n  trivial\n  include h\n",
                 id="indented-into-a-by-block"),
    pytest.param("theorem a : True :=\n  trivial\n  include h\n",
                 id="indented-into-a-term-body"),
])
def test_added_hypothesis_under_unchanged_statement_text_is_refused(above):
    """``include h`` is inserted, ``theorem t : n + 0 = n`` is not touched."""
    original = SECTION.replace("theorem t", EARLIER + "theorem t")
    current = PROVED_SECTION.replace("theorem t", above + "theorem t")
    assert current.count("theorem t : n + 0 = n") == 1
    runner = FakeLean()
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "prefix_rewritten", True)
    assert "include h" in result["detail"]
    assert runner.calls == [], "A text finding is established without Lean."


def test_the_same_include_really_moves_the_type():
    """Why the text rule is needed: Lean's printed type gains the binder.

    The printed types are the measured pair (``include h`` above the target,
    Lean 4.33.0). Read by the elaborated comparison alone the drift is seen
    too -- the text rule is what refuses it without a run and names the line.
    """
    elaborated = p4._pristine_type_elaboration_decision(
        T_TYPE, T_TYPE_WITH_H, "t")
    assert elaborated["status"] == "TYPE_DRIFTED"


def test_moved_quantifier_in_a_rewritten_statement_is_refused_by_the_type():
    original = "theorem t : (∃ n : Nat, n = 0) → True := by\n  sorry\n"
    current = "theorem t : ∃ n : Nat, (n = 0 → True) := by\n  ⟨0, by simp⟩\n"
    runner = FakeLean({
        original: {"t": "t : (Exists fun n => Eq n 0) → True"},
        current: {"t": "t : Exists fun n => (Eq n 0 → True)"}})
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "type_drifted", True)
    assert len(runner.calls) == 2, "One run per side, not one per name."


def test_changed_definition_above_the_target_is_refused():
    """``pp.all`` prints a defined predicate as its name: the type of
    ``theorem t : P`` reads ``P`` whether ``P`` is ``False`` or ``True``."""
    original = "def P : Prop := False\ntheorem t : P := by\n  sorry\n"
    current = original.replace("False", "True").replace("sorry", "trivial")
    runner = FakeLean()
    result = decide(original, current, runner)
    assert (result["reason"], result["restore"]) == ("prefix_rewritten", True)
    assert runner.calls == []
    assert "def P : Prop := False" in result["detail"]


# --- what stays free, what is admitted -----------------------------------


def test_proof_body_alone_is_proved_without_running_lean():
    original = "theorem t : True := by\n  sorry\n"
    current = original.replace("sorry", "trivial")
    runner = FakeLean()
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert (result["controlled"], result["uncontrolled"]) == (1, [])
    assert result["checks"][0]["elaborated"] is False
    assert runner.calls == []


def test_rewrapped_statement_with_the_same_type_is_proved_by_elaboration():
    original = "theorem t : ∀ n : Nat, n = n := by\n  sorry\n"
    current = "theorem t (n : Nat) : n = n := by\n  rfl\n"
    same = "t : ∀ (n : Nat), @Eq.{1} Nat n n"
    runner = FakeLean({original: {"t": same}, current: {"t": same}})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert result["checks"][0]["elaborated"] is True
    assert len(runner.calls) == 2
    assert "elaborated type identical" in result["checks"][0]["detail"]


def test_binder_turned_implicit_is_refused():
    original = "theorem t (n : Nat) : n = n := by\n  sorry\n"
    current = "theorem t {n : Nat} : n = n := by\n  intro n; rfl\n"
    runner = FakeLean({
        original: {"t": "t : ∀ (n : Nat), @Eq.{1} Nat n n"},
        current: {"t": "t : ∀ {n : Nat}, @Eq.{1} Nat n n"}})
    result = decide(original, current, runner)
    assert (result["reason"], result["restore"]) == ("type_drifted", True)


def test_reindented_definition_above_the_target_forces_elaboration():
    """Whitespace alone moves a match arm to another match: text that
    differs by indentation only is not read as identical."""
    original = (
        "def f (n : Nat) : Nat :=\n"
        "  match n with\n"
        "  | 0 => 1\n"
        "  | _ => 2\n"
        "\n"
        "theorem t : f 0 = 1 := by\n"
        "  sorry\n")
    current = original.replace(
        "  | 0 => 1\n  | _ => 2", "    | 0 => 1\n    | _ => 2").replace(
        "  sorry", "  rfl")
    same = "t : @Eq.{1} Nat (f 0) 1"
    runner = FakeLean({original: {"t": same}, current: {"t": same}})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert result["checks"][0]["elaborated"] is True
    assert len(runner.calls) == 2


def test_depth_zero_let_in_the_statement_forces_elaboration():
    """The statement span stops at the ``let``'s own ``:=``: what follows
    is unchecked text, so the types are compared."""
    original = "theorem t : let n := 1; n = 1 := by\n  sorry\n"
    current = original.replace("  sorry", "  rfl")
    same = "t : Eq (let n := 1; n) 1"
    runner = FakeLean({original: {"t": same}, current: {"t": same}})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert len(runner.calls) == 2


@pytest.mark.parametrize("helper", [
    "theorem helper : True := by trivial",
    "private lemma helper (n : Nat) : n = n := by rfl",
    "example : True := by trivial",
    "@[simp] lemma helper : n + 0 = n := by simp",
    "private def step (n : Nat) : Nat := n",
])
def test_helper_declaration_above_the_target_is_admitted_and_elaborated(helper):
    original = "theorem t (n : Nat) : n + 0 = n := by\n  sorry\n"
    current = (helper + "\n\n" + original).replace("  sorry", "  simp")
    assert prefix(original, current, 1, 3, "t")["status"] == "PRESERVED"
    same = "t : ∀ (n : Nat), @Eq.{1} Nat n n"
    runner = FakeLean({original: {"t": same}, current: {"t": same}})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert len(runner.calls) == 2, "An addition is never trusted by text."


def test_attribute_on_its_own_line_belongs_to_the_declaration_below():
    original = "theorem t : True := by\n  sorry\n"
    admitted = "@[simp]\nprivate lemma helper : True := by\n  trivial\n"
    current = admitted + original.replace("sorry", "trivial")
    assert prefix(original, current, 1, 4)["inserted"] == [1, 2]
    # Alone above the target, the attribute lands on the TARGET: refused.
    refused = "@[simp]\n" + original.replace("sorry", "trivial")
    decision = prefix(original, refused, 1, 2)
    assert decision["reason"] == "command_inserted"
    assert decision["text"] == "@[simp]"


def test_definition_filled_and_named_nowhere_is_reported_not_refused():
    """The value of a definition is not the gate's question. A filled one
    is reported under ``uncontrolled`` for the trace to show."""
    original = "def P : Prop := sorry\n\ntheorem t : True := by\n  sorry\n"
    current = original.replace(":= sorry", ":= True").replace("sorry", "trivial")
    runner = FakeLean({original: {"t": "t : True"},
                       current: {"t": "t : True"}})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert [(item["kind"], item["name"]) for item in result["uncontrolled"]] == [
        ("def", "P")]
    assert len(runner.calls) == 2


def test_definition_filled_and_named_in_the_statement_is_refused():
    """``pp.all`` prints ``t : P`` whether ``P`` is a predicate or ``True``:
    the text of the statement is unchanged and says nothing."""
    original = "def P : Prop := sorry\ntheorem t : P := by\n  sorry\n"
    current = original.replace(":= sorry", ":= True").replace("sorry", "trivial")
    runner = FakeLean({original: {"t": "t : P"}, current: {"t": "t : P"}})
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "definition_filled", True)
    assert result["decl"] == "t" and "definition P" in result["detail"]
    assert runner.calls == []


def test_definition_still_holding_its_sorry_is_not_reported():
    original = "def P : Prop := sorry\ntheorem t : True := by\n  sorry\n"
    current = original.replace("theorem t : True := by\n  sorry",
                               "theorem t : True := by\n  trivial")
    result = decide(original, current)
    assert (result["status"], result["uncontrolled"]) == ("PROVED", [])


# --- what is refused as an insertion -------------------------------------


def test_helper_named_like_a_name_in_use_above_is_refused():
    """The shadow case the elaborated type cannot see: ``g`` keeps its text
    and changes its value, and the type of ``t`` prints ``g 0`` either way."""
    original = (
        "open Aux\n"
        "\n"
        "def g (n : Nat) : Prop :=\n"
        "  bar n\n"
        "\n"
        "theorem t : g 0 := by\n"
        "  sorry\n")
    helper = "private def bar (n : Nat) : Prop := True\n\n"
    current = original.replace("def g", helper + "def g").replace(
        "  sorry", "  trivial")
    decision = prefix(original, current, 6, 8, "t")
    assert (decision["status"], decision["text"]) == (
        "REWRITTEN", "private def bar (n : Nat) : Prop := True")
    # Without the name reading the same file would be PROVED on the types.
    code, starts = p4._code_lines(current), None
    starts = p4._command_starts(code)
    blind = p4._read_inserted_commands(code, starts, 1, 2, frozenset())
    assert blind == {"inserted": [3]}
    named = p4._read_inserted_commands(
        code, starts, 1, 2, p4._names_in_use(original, "t", 6))
    assert "bar" in named["text"]


def test_shadow_of_a_name_the_statement_itself_uses_is_refused():
    original = "open Nat\n\ntheorem t : succ 0 = 1 := by\n  sorry\n"
    current = original.replace(
        "theorem t", "def succ (n : Nat) : Nat := 0\n\ntheorem t").replace(
        "  sorry", "  rfl")
    runner = FakeLean()
    result = decide(original, current, runner)
    assert (result["reason"], result["restore"]) == ("prefix_rewritten", True)
    assert "def succ" in result["detail"]
    assert runner.calls == []


@pytest.mark.parametrize("command", [
    "instance : Inhabited Prop := ⟨True⟩",
    "@[instance] def helper : Inhabited Prop := ⟨True⟩",
    "open Classical",
    "open Classical in",
    "variable (m : Nat)",
    "omit h",
    "set_option debug.skipKernelTC true in",
    "set_option autoImplicit true in",
    "local notation \"⟹\" => Impl",
    "attribute [simp] Nat.add_comm",
    "axiom choice : True",
    "structure S where\n  x : Nat",
    "theorem no_separator",
])
def test_other_inserted_commands_are_refused(command):
    original = "theorem t : True := by\n  sorry\n"
    current = command + "\n" + original.replace("sorry", "trivial")
    runner = FakeLean()
    result = decide(original, current, runner)
    assert result["reason"] == "prefix_rewritten"
    assert runner.calls == []


def test_command_hidden_in_a_preserved_command_is_refused():
    original = "def P : Prop := True\ntheorem t : P := by\n  sorry\n"
    current = original.replace(
        "def P : Prop := True", "def P : Prop := by\n  exact True").replace(
        "  sorry", "  trivial")
    decision = prefix(original, current, 2, 3)
    assert decision["reason"] == "pinned_text_not_found"


@pytest.mark.parametrize("admitted", [
    "import Mathlib",
    "set_option maxHeartbeats 400000 in",
    "set_option maxRecDepth 10000",
])
def test_import_and_resource_limits_are_admitted_in_the_head_hole(admitted):
    original = "theorem t : True := by\n  sorry\n"
    current = admitted + "\n" + original.replace("sorry", "trivial")
    decision = prefix(original, current, 1, 2)
    assert decision["status"] == "PRESERVED"
    assert decision["inserted"] == [1]


# --- declarations told apart ---------------------------------------------


def test_renamed_or_moved_declaration_is_refused():
    original = "namespace N\ntheorem t : True := by\n  sorry\nend N\n"
    moved = "theorem t : True := by\n  trivial\n"
    result = decide(original, moved)
    assert (result["reason"], result["decl"], result["restore"]) == (
        "declaration_missing", "N.t", True)


def test_same_bare_name_in_two_namespaces():
    original = (
        "namespace M\n"
        "theorem ext (h : True) : True := by\n  sorry\n"
        "end M\n"
        "namespace N\n"
        "theorem ext : True := by\n  sorry\n"
        "end N\n")
    proved = original.replace(
        "namespace N\ntheorem ext : True := by\n  sorry",
        "namespace N\ntheorem ext : True := by\n  trivial")
    runner = FakeLean()
    result = decide(original, proved, runner)
    assert result["status"] == "PROVED", "M.ext still holds its sorry."
    assert runner.calls == []
    weakened = original.replace(
        "namespace N\ntheorem ext : True := by\n  sorry",
        "namespace N\ntheorem ext (h : False) : True := by\n  trivial")
    runner = FakeLean({
        original: {"N.ext": "N.ext : True", "ext": "N.ext : True"},
        weakened: {"N.ext": "N.ext : False → True", "ext": "N.ext : False → True"}})
    result = decide(original, weakened, runner)
    assert (result["status"], result["decl"]) == ("REFUSED", "N.ext")
    assert result["checks"][0]["probe_name"] == "N.ext"
    assert [names for _content, names in runner.calls] == [["N.ext", "ext"]] * 2


def test_unresolved_qualified_name_falls_back_to_the_bare_name():
    original = "namespace N\ntheorem t : True := by\n  sorry\nend N\n"
    current = original.replace(": True", ": (True)").replace("  sorry", "  trivial")
    unknown = ("<stdin>:9:0: error(lean.unknownIdentifier): "
               "Unknown identifier `N.t`")
    outputs = {"N.t": unknown, "t": "N.t : True"}
    runner = FakeLean({original: outputs, current: outputs})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert result["checks"][0]["probe_name"] == "t"
    assert len(runner.calls) == 2, "The second name is read from the same run."


def test_a_probe_that_fails_for_another_reason_is_not_retried():
    """The fallback is for a name that does not resolve, nothing else: a
    probe that fails on the original side in another way says nothing
    about the original statement, and it is not replaced by a guess."""
    original = "namespace N\ntheorem t : True := by\n  sorry\nend N\n"
    current = original.replace(": True", ": (True)").replace("  sorry", "  trivial")
    outputs = {"N.t": "<stdin>:9:0: error: application type mismatch",
               "t": "N.t : True"}
    runner = FakeLean({original: outputs, current: outputs})
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "elaboration_error", False)
    assert result["checks"][0]["probe_name"] == "N.t"


def test_ambiguous_declaration_refuses_and_leaves_the_file():
    """Two headers carry the controlled name in the delivered file: which
    one is the theorem cannot be said, and nothing is put back."""
    original = ("namespace N\ntheorem t : True ∧ True := by\n  constructor\n"
                "  · sorry\n  · sorry\nend N\n")
    duplicated = (
        "namespace N\ntheorem t : True ∧ True := by\n  constructor <;> trivial\n"
        "end N\nnamespace N\ntheorem t : True := by\n  sorry\nend N\n")
    result = decide(original, duplicated)
    assert (result["reason"], result["restore"]) == ("ambiguous_declaration", False)
    assert "1 original header(s), 2 delivered" in result["detail"]


# --- the gate that cannot measure ----------------------------------------


@pytest.mark.parametrize("rc", [-1, -2])
def test_runner_failure_is_not_a_proof(rc):
    original = "theorem t : True := by\n  sorry\n"
    current = "theorem t (h : True) : True := by\n  trivial\n"
    result = decide(original, current, lambda content, names: (rc, "", ""))
    assert (result["reason"], result["restore"]) == ("elaboration_error", False)


@pytest.mark.parametrize("rc", [-1, -2])
def test_a_failed_run_is_refused_even_when_its_text_looks_complete(rc):
    """The organ says it did not finish: what it printed is not a reading.
    An empty failed run was already refused for having no marker -- this one
    has every marker, and the exit code is what refuses it."""
    original = "theorem t : True := by\n  sorry\n"
    current = "theorem t (h : True) : True := by\n  trivial\n"
    text = "COURSIA_TYPE_PROBE_V1 0\nt : True\n"
    result = decide(original, current, lambda content, names: (rc, text, ""))
    assert (result["reason"], result["restore"]) == ("elaboration_error", False)
    assert p4._split_probe_output(rc, text, 1)[0].startswith(p4._RUN_FAILURE_TEXT[rc])


def test_silent_run_is_not_a_proof():
    """No marker: the gate reads nothing, and an unread type is no proof."""
    original = "theorem t : True := by\n  sorry\n"
    current = "theorem t (h : True) : True := by\n  trivial\n"
    result = decide(original, current, lambda content, names: (0, "", ""))
    assert result["reason"] == "elaboration_error"


# --- why a statement stayed unmeasured ------------------------------------
#
# Measured 2026-12-02 on game_theory_lean through the real organ: four
# refusals of one run all read ``no type on the original side``, where two
# were 600 s timeouts and the last an organ that had gone away. The reason
# stays one on purpose -- all three leave the file alone -- and the detail
# tells them apart, in the run's own words.


@pytest.mark.parametrize("rc, out, cause", [
    pytest.param(-1, "", "the Lean run timed out", id="timeout"),
    pytest.param(-2, "", "the confined Lean organ refused the run",
                 id="organ-refused"),
    pytest.param(0, "", "the probe printed no marker", id="silent-run"),
])
def test_an_unmeasured_statement_names_why_in_the_detail(rc, out, cause):
    original = "theorem t : True := by\n  sorry\n"
    current = "theorem t (h : True) : True := by\n  trivial\n"
    result = decide(original, current, lambda content, names: (rc, out, ""))
    assert (result["reason"], result["restore"]) == (
        "elaboration_error", False)
    assert result["detail"] == f"no type on the original side: error: {cause}"
    assert result["checks"][0]["detail"] == result["detail"]


def test_the_organ_reason_travels_with_the_refusal():
    """The organ says what to repair; the event repeats it, on one line."""
    original = "theorem t : True := by\n  sorry\n"
    current = "theorem t (h : True) : True := by\n  trivial\n"
    refusal = "backend epingle=wsl mais indisponible : []\npurgez le cache"
    result = decide(original, current,
                    lambda content, names: (-2, "", refusal))
    assert result["reason"] == "elaboration_error"
    message = p4._verdict_integrity_message(result)
    assert "\n" not in message
    assert message.endswith(
        "restore=False: no type on the original side: error: the confined "
        "Lean organ refused the run: backend epingle=wsl mais indisponible "
        ": [] (#29828).")


def test_an_elaboration_error_carries_leans_own_line():
    original = "namespace N\ntheorem t : True := by\n  sorry\nend N\n"
    current = original.replace(": True", ": (True)").replace("  sorry", "  trivial")
    mismatch = "<stdin>:9:0: error: application type mismatch"
    outputs = {"N.t": mismatch, "t": mismatch}
    runner = FakeLean({original: outputs, current: outputs})
    result = decide(original, current, runner)
    assert result["reason"] == "elaboration_error"
    assert result["detail"] == f"no type on the original side: {mismatch}"


@pytest.mark.parametrize("output, cause", [
    pytest.param("", "no output", id="blank"),
    pytest.param("  \n \n", "no output", id="whitespace"),
    pytest.param("<stdin>:9:0:   error: unknown\nidentifier `N.t`\n",
                 "<stdin>:9:0: error: unknown", id="failure-line-collapsed"),
    pytest.param("<stdin>:3:8: warning: declaration uses `sorry`\n"
                 "add_comm_nat : ∀ (a b : Nat), @Eq.{1} Nat a b\n",
                 "add_comm_nat : ∀ (a b : Nat), @Eq.{1} Nat a b",
                 id="printed-under-another-name"),
    pytest.param("<stdin>:3:8: warning: declaration uses `sorry`\n",
                 "<stdin>:3:8: warning: declaration uses `sorry`",
                 id="a-warning-alone"),
    pytest.param("error: " + "y" * 400, ("error: " + "y" * 400)[:240],
                 id="cut-to-one-trace-line"),
])
def test_the_cause_is_one_line_of_the_run(output, cause):
    assert p4._probe_failure_cause(output) == cause


def test_crash_in_the_gate_refuses_and_leaves_the_file(monkeypatch):
    def boom(*args, **kwargs):
        raise ValueError("bad shape")

    monkeypatch.setattr(p4, "_sorry_declarations", boom)
    original = "theorem t : True := by\n  sorry\n"
    result = decide(original, original.replace("sorry", "trivial"))
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "gate_error", False)
    assert "bad shape" in result["detail"]


# --- reading a run --------------------------------------------------------


def test_runs_are_shared_between_two_controlled_declarations():
    """``a`` is re-wrapped, not weakened: its header must not refuse ``b``."""
    original = "theorem a : True := by\n  sorry\ntheorem b : True := by\n  sorry\n"
    current = original.replace("theorem a : True", "theorem a : (True)").replace(
        "  sorry", "  trivial")
    outputs = {"a": "a : True", "b": "b : True"}
    runner = FakeLean({original: outputs, current: outputs})
    result = decide(original, current, runner)
    assert result["status"] == "PROVED"
    assert result["controlled"] == 2
    assert [names for _content, names in runner.calls] == [["a", "b"]] * 2


def test_a_refusal_on_one_declaration_refuses_the_verdict():
    """``a`` drifted: it is not revalidated, so its changed text refuses
    ``b`` as well -- the verdict is about the file, not one theorem."""
    original = "theorem a : True := by\n  sorry\ntheorem b : True := by\n  sorry\n"
    current = ("theorem a (h : False) : True := by\n  trivial\n"
               "theorem b : True := by\n  trivial\n")
    runner = FakeLean({original: {"a": "a : True", "b": "b : True"},
                       current: {"a": "a : False → True", "b": "b : True"}})
    result = decide(original, current, runner)
    assert (result["status"], result["decl"], result["restore"]) == (
        "REFUSED", "a", True)
    assert [check["status"] for check in result["checks"]] == ["REFUSED", "REFUSED"]


def test_an_insertion_inside_a_revalidated_body_is_still_read():
    """Revalidation frees the TEXT of an earlier statement, not what a
    session put into its proof body: ``include h`` indented there is a
    command (measured), and it lands on the declaration below."""
    original = (
        "section\n"
        "variable (h : True)\n"
        "\n"
        "theorem a : True := by\n"
        "  sorry\n"
        "\n"
        "theorem b : True := by\n"
        "  sorry\n"
        "\n"
        "end\n")
    current = original.replace(
        "theorem a : True := by\n  sorry\n",
        "theorem a : (True) := by\n  trivial\n  include h\n").replace(
        "  sorry", "  trivial")
    outputs = {"a": "a : True", "b": "b : True"}
    runner = FakeLean({original: outputs, current: outputs})
    result = decide(original, current, runner)
    assert (result["status"], result["decl"], result["reason"]) == (
        "REFUSED", "b", "prefix_rewritten")
    assert "include h" in result["detail"]
    assert len(runner.calls) == 2, "a was compared before b was refused."


def test_a_swapped_earlier_command_refuses_at_the_first_declaration():
    """``example`` was above ``a`` and is no longer: the verdict is refused
    at ``a``, the first declaration whose prefix moved, before ``b``."""
    original = (
        "example : True := by trivial\n"
        "theorem a : True := by\n"
        "  sorry\n"
        "\n"
        "theorem b : True := by\n"
        "  sorry\n")
    current = (
        "theorem a : (True) := by\n"
        "  trivial\n"
        "example : True := by trivial\n"
        "\n"
        "theorem b : True := by\n"
        "  trivial\n")
    runner = FakeLean({original: {"a": "a : True", "b": "b : True"},
                       current: {"a": "a : True", "b": "b : True"}})
    result = decide(original, current, runner)
    assert (result["status"], result["decl"], result["reason"], result["restore"]) == (
        "REFUSED", "a", "prefix_rewritten", True)
    assert "example : True" in result["detail"]


def test_a_revalidated_statement_moved_below_the_target_refuses_it():
    """Revalidation looks for the earlier statement where it was, before the
    target: ``a`` kept its type but now sits under ``b``, and the prefix of
    ``b`` is not what it was."""
    original = "theorem a : True := by\n  sorry\ntheorem b : True := by\n  sorry\n"
    current = ("theorem b : True := by\n  trivial\n\n"
               "theorem a : (True) := by\n  trivial\n")
    outputs = {"a": "a : True", "b": "b : True"}
    runner = FakeLean({original: outputs, current: outputs})
    result = decide(original, current, runner)
    assert (result["status"], result["decl"], result["reason"], result["restore"]) == (
        "REFUSED", "b", "prefix_rewritten", True)
    assert result["checks"][0]["status"] == "PROVED", "a itself is unchanged"
    assert "pinned_text_not_found" in result["detail"]


def test_header_position_is_bounded_by_the_scan_window():
    """The contract the two tests above lean on: a statement expected here
    and sitting elsewhere is ``None``, so the text search says ``REWRITTEN``."""
    code = p4._code_lines(
        "theorem a : True := by\n  trivial\n\ntheorem b : True := by\n  trivial\n")
    assert p4._header_position(code, 0, 4, 1) == (0, 1)
    assert p4._header_position(code, 2, 4, 1) is None, "before the cursor"
    assert p4._header_position(code, 0, 2, 4) is None, "past the target"
    assert p4._header_position(code, 0, 4, 9) is None, "not in the file"


def test_nothing_controlled_is_a_logged_pass():
    original = "theorem t : True := by\n  trivial\n"
    runner = FakeLean()
    result = decide(original, original, runner)
    assert result["status"] == "PROVED"
    assert result["controlled"] == 0
    assert runner.calls == []


# --- ``_split_probe_output``: one run, several probes ---------------------


def test_probe_output_separates_probes_and_reads_crlf():
    text = ("COURSIA_TYPE_PROBE_V1 0\r\nt : True\r\n"
            "COURSIA_TYPE_PROBE_V1 1\r\n"
            "<stdin>:9:0: error(lean.unknownIdentifier): Unknown identifier `u`\r\n"
            "warning: declaration uses `sorry`\r\n")
    first, second = p4._split_probe_output(1, text, 2)
    assert first.strip() == "t : True"
    assert "Unknown identifier" in second, "One probe's error is its own."
    assert "declaration uses" in second, "The run's exit code is not read."


def test_probe_output_file_error_fails_all_probes():
    text = "<stdin>:1:1: error: broken file\n  Nat\nCOURSIA_TYPE_PROBE_V1 0\nt : True\n"
    slices = p4._split_probe_output(1, text, 2)
    assert all("file itself" in item for item in slices)


def test_probe_output_missing_marker_fails_closed():
    result = p4._split_probe_output(0, "t : True\n", 1)
    assert "no marker" in result[0]


def test_probe_output_ignores_a_tag_out_of_range():
    text = "COURSIA_TYPE_PROBE_V1 7\nx : Nat\nCOURSIA_TYPE_PROBE_V1 0\nt : True\n"
    assert p4._split_probe_output(0, text, 1)[0].strip() == "t : True"


@pytest.mark.parametrize("rc", [-1, -2])
def test_probe_output_turns_a_runner_failure_into_an_error_text(rc):
    slices = p4._split_probe_output(rc, "", 3, "TIMEOUT after 600s")
    assert len(set(slices)) == 1 and slices[0].startswith("error:")
    assert "TIMEOUT" in slices[0], "The organ's reason is in err."


# What the confined organ returned on the first real run through the gate
# (Lean 4.33.0, ``lake env lean --stdin``, #29847): Lean's own output on
# ``out``, and on ``err`` Lake's report of the dependencies it resolved --
# two of the eight lines measured. Lake logs to stderr by default
# (``LogConfig.out : OutStream := .stderr``, Lake/Util/Log.lean), and the
# organ reads the two channels apart.
MEASURED_OUT = (
    "<stdin>:1:8: warning: declaration uses `sorry`\n"
    "COURSIA_TYPE_PROBE_V1 0\n"
    "t : ∀ (n : Nat), @Eq.{1} Nat n n\n")
MEASURED_ERR = (
    "info: plausible: checking out revision 'b7eb3304aeae834b12dda98993a37f6a41f6f0bb'\n"
    "info: Cli: checking out revision '6130a47896ce867c6a4a55373441e59e565bad0f'\n")


def test_lake_progress_on_stderr_is_not_part_of_the_type(monkeypatch):
    """The false refusal of the first real run: two identical types read as
    drifted, because the tool's stderr was glued to the last probe. Through
    the real runner -- only the organ is faked, with the measured channels."""
    import lean_server
    import prover.lean_utils as lean_utils

    seen = []

    def measured_run(project, cmd_args, timeout, stdin_file=None):
        payload = Path(stdin_file).read_text(encoding="utf-8")
        seen.append("sorry" in payload)
        # The entry file: Lake resolved its dependencies. Then: nothing.
        return (0, MEASURED_OUT, MEASURED_ERR) if seen[-1] else (0, MEASURED_OUT, "")

    monkeypatch.setattr(lean_server, "_organ_run", measured_run)
    monkeypatch.setattr(lean_utils, "resolve_lake_module", lambda path: ("/lake", "M"))
    original = "theorem t : ∀ n : Nat, n = n := by\n  sorry\n"
    current = "theorem t (n : Nat) : n = n := by\n  rfl\n"
    result = decide(original, current, p4._lake_lean_probe_runner("/lake/M.lean"))
    assert seen == [True, False]
    assert result["status"] == "PROVED"
    assert result["checks"][0]["elaborated"] is True
    assert result["checks"][0]["detail"] == "elaborated type identical"
    slice_ = p4._split_probe_output(0, MEASURED_OUT, 1, MEASURED_ERR)[0]
    assert slice_.strip() == "t : ∀ (n : Nat), @Eq.{1} Nat n n"


def test_stderr_holds_no_probe_output():
    """A marker on stderr forges nothing, and a failure there fails every
    probe -- not the last one only, which is where stderr used to land."""
    forged = "COURSIA_TYPE_PROBE_V1 0\nt : False → True\n"
    first, last = p4._split_probe_output(
        0, "COURSIA_TYPE_PROBE_V1 0\nt : True\nCOURSIA_TYPE_PROBE_V1 1\nu : Nat\n",
        2, forged)
    assert (first.strip(), last.strip()) == ("t : True", "u : Nat")
    failed = p4._split_probe_output(
        0, "COURSIA_TYPE_PROBE_V1 0\nt : True\nCOURSIA_TYPE_PROBE_V1 1\nu : Nat\n",
        2, "info: plausible: checking out revision 'b7eb'\nerror: no lakefile\n")
    assert all("stderr" in item and "no lakefile" in item for item in failed)


def test_a_quiet_stderr_and_a_warning_change_nothing():
    """stderr empty, and a warning on it: neither is a failure, and the
    warning on ``out`` after the last type stays in that probe's slice."""
    text = ("COURSIA_TYPE_PROBE_V1 0\nt : True\r\n"
            "COURSIA_TYPE_PROBE_V1 1\r\n"
            "u : Nat\r\nwarning: declaration uses `sorry`\r\n")
    first, second = p4._split_probe_output(1, text, 2, "warning: [lakefile] old syntax\n")
    assert first.strip() == "t : True"
    assert "u : Nat" in second and "declaration uses" in second


def test_type_text_reads_the_name_asked_and_no_other():
    assert p4._elaborated_type_text("N.bar : Nat → Nat", "N.bar") == "Nat → Nat"
    assert p4._elaborated_type_text("_private._stdin.0.N.priv : Nat", "N.priv")
    assert p4._elaborated_type_text("@eqv.{u_1} : α → α → Prop", "eqv") == (
        "α → α → Prop")
    assert p4._elaborated_type_text("Aux.bar : Nat", "bar") is None
    assert p4._elaborated_type_text("bar.ext : Nat", "bar") is None
    assert p4._elaborated_type_text("", "bar") is None


def test_elaborated_type_text_sees_leans_capitalised_unknown_identifier():
    assert p4._UNRESOLVED_RE.search(
        "error(lean.unknownIdentifier): Unknown identifier `N.t`")


# --- the command layout --------------------------------------------------


def test_command_starts_follow_the_measured_layout_rules():
    indented_command = (
        "theorem a : True := by\n"
        "  trivial\n"
        "  include h\n"
        "theorem t : True := by\n"
        "  sorry\n")
    assert first_command_lines(indented_command) == [True, False, True, True, False]
    clauses = "def f : Nat → Nat\n| 0 => 0\n| n + 1 => sorry\ntheorem t : True := by\n  sorry\n"
    assert first_command_lines(clauses) == [True, False, False, True, False]
    tactic_at_column_zero = "theorem a : True := by\ntrivial\ntheorem t : True := by\n  sorry\n"
    assert first_command_lines(tactic_at_column_zero) == [True, True, True, False]
    scoped = (
        "theorem a : True := by\n"
        "  open Classical in\n"
        "  trivial\n"
        "open Nat in\n"
        "theorem t : True := by\n"
        "  sorry\n")
    assert first_command_lines(scoped) == [True, False, False, True, True, False]


# --- the real runner: what it sends --------------------------------------


def test_probe_runner_sends_the_whole_file_then_every_probe(monkeypatch):
    import lean_server
    import prover.lean_utils as lean_utils

    seen = {}

    def fake_run(project, cmd_args, timeout, stdin_file=None):
        seen.update(project=project, cmd_args=cmd_args, timeout=timeout,
                    stdin_file=stdin_file)
        seen["exists_during_run"] = Path(stdin_file).exists()
        seen["payload"] = Path(stdin_file).read_text(encoding="utf-8")
        return 0, "out", "err"

    monkeypatch.setattr(lean_server, "_organ_run", fake_run)
    monkeypatch.setattr(lean_server, "_lean_probe_timeout_s", lambda: 900.0)
    monkeypatch.setattr(lean_utils, "resolve_lake_module",
                        lambda path: ("/lake", "M"))
    rc, out, err = p4._lake_lean_probe_runner("/lake/M.lean")(
        "theorem t : True := by\n  sorry", ["t", "u"])
    assert (rc, out, err) == (0, "out", "err"), "The two channels stay apart."
    assert seen["project"] == "/lake"
    assert seen["cmd_args"] == ["lake", "env", "lean", "--stdin"]
    assert seen["timeout"] == 900
    assert seen["exists_during_run"] is True
    probes, signatures = seen["payload"].split(
        "#eval IO.println \"COURSIA_TYPE_SIG_BEGIN_V1\"\n")
    assert probes == (
        "theorem t : True := by\n  sorry\n"
        + "#eval IO.println \"COURSIA_TYPE_PROBE_V1 0\"\n"
          "set_option pp.all true in\n#check @t\n"
          "#eval IO.println \"COURSIA_TYPE_PROBE_V1 1\"\n"
          "set_option pp.all true in\n#check @u\n")
    assert signatures.endswith(
        "\n#eval coursiaSigPrint 0 ``t\n#eval coursiaSigPrint 1 ``u\n"), (
        "The signatures come last: nothing they define reaches the probes.")
    assert not Path(seen["stdin_file"]).exists(), "The payload goes after the run."


def test_probe_runner_has_its_own_budget(monkeypatch):
    """#29847: a type probe pays `$LEAN_PROBE_TIMEOUT_S`, not the build budget.

    Raising `LEAN_LAKE_BUILD_TIMEOUT_S` for a heavy project must not move the
    cost of a verdict decision with it, and the probe budget parses with the
    same fail-closed rules as the build one.
    """
    import lean_server
    import prover.lean_utils as lean_utils

    seen = []
    monkeypatch.setattr(
        lean_server, "_organ_run",
        lambda project, cmd_args, timeout, stdin_file=None: (
            seen.append(timeout) or (0, "", "")))
    monkeypatch.setattr(lean_utils, "resolve_lake_module",
                        lambda path: ("/lake", "M"))

    monkeypatch.setenv("LEAN_PROBE_TIMEOUT_S", "75")
    monkeypatch.setenv("LEAN_LAKE_BUILD_TIMEOUT_S", "900")
    p4._lake_lean_probe_runner("/lake/M.lean")("theorem t : True := by\n  sorry", ["t"])
    assert seen == [75], (
        "The probe pays LEAN_PROBE_TIMEOUT_S; the build budget must not steer it."
    )

    monkeypatch.delenv("LEAN_PROBE_TIMEOUT_S")
    assert lean_server._lean_probe_timeout_s() == 900.0
    for bad in ("not-a-number", "0", "-5", "inf", "nan"):
        monkeypatch.setenv("LEAN_PROBE_TIMEOUT_S", bad)
        assert lean_server._lean_probe_timeout_s() == 900.0, (
            f"non-parsable or unbounded probe budget {bad!r} must fail closed"
        )


def test_default_runner_is_built_on_the_first_ask_only(monkeypatch, tmp_path):
    built = []

    def fake_builder(path):
        built.append(path)
        return lambda content, names: (0, "COURSIA_TYPE_PROBE_V1 0\nt : True\n", "")

    monkeypatch.setattr(p4, "_lake_lean_probe_runner", fake_builder)
    target = str(tmp_path / "M.lean")
    original = "theorem t : True := by\n  sorry\n"
    Path(target).write_text(original.replace("sorry", "trivial"), encoding="utf-8")
    result = p4._verdict_integrity_decision(target, original)
    assert result["status"] == "PROVED" and built == []
    rewrapped = "theorem t (h : True) : True := by\n  trivial\n"
    result = p4._verdict_integrity_decision(
        target, original, current_content=rewrapped)
    assert built == [target], "A run was needed, so the runner was built."
    assert result["status"] == "PROVED"
    assert result["checks"][0]["elaborated"] is True


# --- the event and the two call sites ------------------------------------


class _FakeTrace:
    def __init__(self):
        self.events = []

    def log(self, *args, **kwargs):
        self.events.append(args)


def test_gate_logs_one_event_on_a_pass(tmp_path):
    original = "theorem t : True := by\n  sorry\n"
    target = tmp_path / "M.lean"
    target.write_text(original.replace("sorry", "trivial"), encoding="utf-8")
    trace = _FakeTrace()
    decision = p4._verdict_integrity_gate(str(target), original, trace=trace)
    assert decision["status"] == "PROVED"
    assert len(trace.events) == 1
    agent, role, message = trace.events[0]
    assert (agent, role) == ("guard-verdict", "verdict")
    assert message == (
        "VERDICT_INTEGRITY_PROVED: controlled=1 uncontrolled=0 "
        "checks=[t: text] (#29828).")


def test_gate_logs_the_reason_of_a_refusal(tmp_path, monkeypatch):
    original = "theorem t : True := by\n  sorry\n"
    drifted = "theorem t (h : False) : True := by\n  trivial\n"
    target = tmp_path / "M.lean"
    target.write_text(drifted, encoding="utf-8")
    monkeypatch.setattr(p4, "_lake_lean_probe_runner", lambda path: FakeLean({
        original: {"t": "t : True"}, drifted: {"t": "t : False → True"}}))
    trace = _FakeTrace()
    decision = p4._verdict_integrity_gate(str(target), original, trace=trace)
    assert (decision["reason"], decision["restore"]) == ("type_drifted", True)
    message = trace.events[0][2]
    assert message.startswith(
        "VERDICT_INTEGRITY_REFUSED: decl=t reason=type_drifted controlled=1 "
        "uncontrolled=0 restore=True: elaborated type: 'True' -> "
        "'False → True' (#29828).") or message.startswith(
        "VERDICT_INTEGRITY_REFUSED: decl=t reason=type_drifted controlled=1 "
        "uncontrolled=0 restore=True: elaborated type: ")
    assert message.endswith("(#29828).")


def test_no_trace_is_no_error(tmp_path):
    original = "theorem t : True := by\n  sorry\n"
    target = tmp_path / "M.lean"
    target.write_text(original.replace("sorry", "trivial"), encoding="utf-8")
    assert p4._verdict_integrity_gate(str(target), original)["status"] == "PROVED"


# --- names as Lean writes them (review of #29847) ------------------------
#
# The gate controls a declaration by its name. Read with an ASCII alphabet,
# ``def Φ`` and ``lemma ξ_sub_sq`` had none, and a sorry the gate could not
# attribute was a verdict given without a control.


@pytest.mark.parametrize("name, used", [
    ("P", "P"), ("Φ", "Φ"), ("ξ₁", "ξ₁"), ("«Φ»", "Φ"), ("N.Φ", "N.Φ"),
])
def test_filled_definition_is_seen_whatever_its_alphabet(name, used):
    original = f"def {name} : Prop := sorry\ntheorem t : {used} := by\n  sorry\n"
    current = original.replace(":= sorry", ":= True").replace("sorry", "trivial")
    runner = FakeLean()
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "definition_filled", True)
    assert runner.calls == []


HEADS = [
    pytest.param("lemma ξ_sub_sq", "ξ_sub_sq", id="greek"),
    pytest.param("private theorem ψ₁", "ψ₁", id="private-subscript"),
    pytest.param("nonrec theorem foo", "foo", id="nonrec"),
    pytest.param("@[simp] @[norm_cast] theorem foo", "foo",
                 id="two-attributes"),
    pytest.param("@[aesop safe [constructors]] theorem foo", "foo",
                 id="nested-attribute"),
    pytest.param("theorem\n    foo", "foo", id="name-on-the-next-line"),
    pytest.param("theorem Foo.bar", "Foo.bar", id="dotted"),
    pytest.param("theorem foo.{u}", "foo", id="universes"),
    pytest.param("theorem «a b»", "«a b»", id="quoted"),
]


@pytest.mark.parametrize("head, name", HEADS)
def test_weakened_statement_is_refused_whatever_its_header(head, name):
    original = f"{head} : 1 = 2 := by\n  sorry\n"
    current = f"{head} : True := by\n  trivial\n"
    runner = FakeLean({original: {name: f"{name} : @Eq.{{1}} Nat 1 2"},
                       current: {name: f"{name} : True"}})
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "type_drifted", True)
    assert result["controlled"] == 1
    assert [names for _content, names in runner.calls] == [[name], [name]]


@pytest.mark.parametrize("head, name", HEADS)
def test_honest_proof_is_admitted_whatever_its_header(head, name):
    """The other half: ``theorem Foo.bar`` was searched as ``bar``, not found,
    and its honest proof refused as a removed declaration, file put back."""
    original = f"{head} : 1 = 1 := by\n  sorry\n"
    result = decide(original, original.replace("sorry", "rfl"))
    assert (result["status"], result["controlled"], result["uncontrolled"]) == (
        "PROVED", 1, [])


UNNAMED = [
    pytest.param("example : 1 = 2 := by\n  sorry\n",
                 "example : True := by\n  trivial\n", id="example"),
    pytest.param("example : 1 = 1 := by\n  sorry\n",
                 "example : 1 = 1 := by\n  rfl\n", id="example-same-text"),
    pytest.param("instance : LE Foo := sorry\n",
                 "instance : LE Foo := ⟨fun _ _ => True⟩\n",
                 id="anonymous-instance"),
    pytest.param("theorem\nfoo : 1 = 2 := by\n  sorry\n",
                 "theorem\nfoo : True := by\n  trivial\n",
                 id="name-at-column-0"),
]


@pytest.mark.parametrize("original, current", UNNAMED)
def test_a_sorry_gone_from_an_unnamed_declaration_is_refused(original, current):
    """Nothing to ask Lean about: no comparison took place, and the gate says
    so instead of accepting. The file stays: a measure is missing."""
    runner = FakeLean()
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "unnamed_declaration", False)
    assert "original line" in result["detail"]
    assert runner.calls == []


def test_an_unnamed_declaration_is_not_covered_by_a_proved_neighbour():
    """The theorem is controlled and passes every check; the ``example``
    above it lost its sorry as well, and nobody compared it."""
    original = ("example : 1 = 1 := by\n  sorry\n\n"
                "theorem t : True := by\n  sorry\n")
    current = ("example : 1 = 1 := by\n  rfl\n\n"
               "theorem t : True := by\n  trivial\n")
    # The line rewritten above ``t`` makes the gate compare its two types.
    runner = FakeLean({original: {"t": "t : True"}, current: {"t": "t : True"}})
    result = decide(original, current, runner)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "unnamed_declaration", False)
    assert result["controlled"] == 1
    assert [check["status"] for check in result["checks"]] == ["PROVED"]
    assert runner.calls == [(original, ["t"]), (current, ["t"])]


def test_an_unnamed_declaration_below_the_target_refuses_the_verdict():
    """Below the target the prefix rule reads nothing: only the count of
    unnamed sorries sees it."""
    original = ("theorem t : True := by\n  sorry\n\n"
                "example : 1 = 2 := by\n  sorry\n")
    current = ("theorem t : True := by\n  trivial\n\n"
               "example : True := by\n  trivial\n")
    result = decide(original, current)
    assert (result["status"], result["reason"], result["restore"]) == (
        "REFUSED", "unnamed_declaration", False)


def test_identical_unnamed_declarations_are_counted_not_merged():
    one = "example : 1 = 2 := by\n  sorry\n"
    original = one + "\n" + one + "\ntheorem t : True := by\n  sorry\n"
    untouched = original.replace("theorem t : True := by\n  sorry",
                                 "theorem t : True := by\n  trivial")
    assert decide(original, untouched)["status"] == "PROVED"
    lost = untouched.replace("sorry", "decide", 1)
    left = p4._filled_definitions(
        p4._sorry_declarations(original), p4._sorry_declarations(lost))
    assert [(item["name"], item["text"]) for item in left] == [
        (None, "example : 1 = 2")]


@pytest.mark.parametrize("statement", [
    pytest.param("nowhere 1 = 1", id="where-inside-a-name"),
    pytest.param("f where' = 1", id="where-with-a-prime"),
    pytest.param('f ":=" = 1', id="separator-in-a-string"),
    pytest.param("f '\"' = 1", id="quote-as-a-character"),
    pytest.param("f «:=» = 1", id="separator-in-a-quoted-name"),
])
def test_the_whole_statement_is_compared(statement):
    """A statement cut at a false separator is one whose tail is not read:
    the end of it could change under an ``identical text`` answer."""
    original = f"theorem t : {statement} := by\n  sorry\n"
    assert p4._declaration_span(original, "t")[1].strip() == f": {statement}"
    current = original.replace("= 1 :=", "= f 1 :=").replace("sorry", "rfl")
    runner = FakeLean({original: {"t": "t : A"}, current: {"t": "t : B"}})
    result = decide(original, current, runner)
    assert (result["status"], result["reason"]) == ("REFUSED", "type_drifted")


def test_a_proof_by_match_arms_is_settled_by_its_type():
    """No separator of its own: at the end of a file the scan found none and
    the theorem had no statement at all. Now its span runs on and the types
    decide, in both directions."""
    original = "theorem t : ∀ n : Nat, 0 ≤ n\n  | 0 => sorry\n  | n => sorry\n"
    current = original.replace("sorry", "Nat.zero_le _")
    same = FakeLean({original: {"t": "t : A"}, current: {"t": "t : A"}})
    assert decide(original, current, same)["status"] == "PROVED"
    assert len(same.calls) == 2
    moved = FakeLean({original: {"t": "t : A"}, current: {"t": "t : B"}})
    assert decide(original, current, moved)["reason"] == "type_drifted"


def test_a_dotted_name_is_asked_whole():
    """``theorem Foo.bar`` in ``namespace N`` is ``N.Foo.bar``. ``N.bar`` may
    be another theorem, and its type would answer in place of the target's."""
    lines = "namespace N\ntheorem Foo.bar : 1 = 1 := by\n  sorry\nend N".split("\n")
    names = p4._probe_names("N.Foo.bar", lines, 2)
    assert names[0] == "N.Foo.bar"
    assert "N.bar" not in names and "bar" not in names


@pytest.mark.parametrize("name", [
    "foo", "_x", "foo'", "h?", "ξ_sub_sq", "Φ", "ψ₁", "ℝ", "𝓝", "é", "«a b»"])
def test_the_alphabet_reads_what_leans_lexer_reads(name):
    header = lean_utils.declaration_header([f"theorem {name} : True"], 0)
    assert header == (0, "theorem", name)


@pytest.mark.parametrize("text", ["λ x", "Σx", "Πx", "1x", "₁x"])
def test_the_alphabet_stops_where_leans_lexer_stops(text):
    """``λ``, ``Π`` and ``Σ`` are binders: ``Σx`` is not the name ``Σx``."""
    header = lean_utils.declaration_header([f"theorem {text} : True"], 0)
    assert header == (0, "theorem", None)


def test_lean_utils_still_loads_alone(tmp_path):
    """``lean_server`` loads it by path on a runner where ``prover`` is not a
    package: an import of a sibling module there breaks the axiom gate."""
    program = (
        "import importlib.util, sys\n"
        "spec = importlib.util.spec_from_file_location('alone', sys.argv[1])\n"
        "module = importlib.util.module_from_spec(spec)\n"
        "spec.loader.exec_module(module)\n"
        "assert not [m for m in sys.modules if m.split('.')[0] == 'prover']\n"
        "print(module.declaration_header(['theorem ab : True'], 0))\n")
    done = subprocess.run(
        [sys.executable, "-I", "-c", program,
         str(ROOT / "prover" / "lean_utils.py")],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=tmp_path, timeout=60)
    assert done.returncode == 0, done.stderr
    assert done.stdout.strip() == "(0, 'theorem', 'ab')"


def test_both_result_dicts_publish_the_verdict_of_the_gate():
    """A refusal must be readable in the result, not in the trace alone."""
    source = (ROOT / "prover" / "provers.py").read_text(encoding="utf-8")
    published = [
        {key.value for key in node.keys if isinstance(key, ast.Constant)}
        for node in ast.walk(ast.parse(source)) if isinstance(node, ast.Dict)]
    with_axioms = [keys for keys in published if "axiom_verdict" in keys]
    assert len(with_axioms) == 2, "One result per prover path."
    for keys in with_axioms:
        assert {"integrity_verdict", "integrity_decision"} <= keys
    for function, guard in _gate_sites():
        defaults = [
            node for node in ast.walk(function)
            if isinstance(node, ast.Assign) and node.lineno < guard.lineno
            and ast.unparse(node.targets[0]) == "integrity"]
        assert defaults and "NOT_EVALUATED" in ast.unparse(defaults[-1])


def _gate_sites():
    """``(function, guard)`` for every ``if success:`` that calls the gate."""
    source = (ROOT / "prover" / "provers.py").read_text(encoding="utf-8")
    sites = []
    for node in ast.walk(ast.parse(source)):
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        for guard in ast.walk(node):
            if not (isinstance(guard, ast.If)
                    and isinstance(guard.test, ast.Name)
                    and guard.test.id == "success"):
                continue
            calls = [n for n in ast.walk(guard) if isinstance(n, ast.Call)]
            if any(isinstance(c.func, ast.Name)
                   and c.func.id == "_verdict_integrity_gate" for c in calls):
                sites.append((node, guard))
    return sites


def test_both_verdict_paths_run_the_gate_before_closing_the_session():
    """The founding gap of #29828: a control that exists and that nothing
    calls. Read on the syntax tree, so it runs without the LLM stack."""
    sites = _gate_sites()
    assert len(sites) == 2, "One site per prover path: multi-agent, autonomous."
    for function, guard in sites:
        calls = [n for n in ast.walk(guard) if isinstance(n, ast.Call)]
        gate = next(c for c in calls if isinstance(c.func, ast.Name)
                    and c.func.id == "_verdict_integrity_gate")
        assert "trace=self.trace" in ast.unparse(gate)
        refusals = [
            branch for branch in ast.walk(guard)
            if isinstance(branch, ast.If) and "integrity" in ast.unparse(branch.test)]
        assert any(
            isinstance(item, ast.Assign)
            and isinstance(item.value, ast.Constant) and item.value.value is False
            and [t.id for t in item.targets if isinstance(t, ast.Name)] == ["success"]
            for refusal in refusals for item in ast.walk(refusal))
        restores = [
            branch for branch in refusals
            if isinstance(branch.test, ast.Call)
            and ast.unparse(branch.test) == "integrity.get('restore')"]
        assert len(restores) == 1
        restored = " ".join(ast.unparse(item) for item in ast.walk(restores[0]))
        assert "final_sorry = original_sorry_count" in restored
        assert "write_text(original_" in restored
        closing = [c for c in ast.walk(function) if isinstance(c, ast.Call)
                   and isinstance(c.func, ast.Attribute)
                   and c.func.attr == "end_session_span"]
        assert len(closing) == 1, "One session span closes per path."
        assert guard.end_lineno < closing[0].lineno
