"""Unit tests for the structural-proof gate (FX-13, #24581).

Background. The multi-agent prover can close a ``sorry`` with build-verified
``file_replace_lines`` / ``file_insert_lines`` calls instead of a tactic
(``_structural_edits_verified``, FX-12). Before FX-13 the success gate
required a build-verified *tactic* on a sorry drop, so such a proof was
reported ``success=false`` even when the file compiled cleanly with the
original statement -- and ``fleet_bench`` then never launched the candidate
arm. The c7 baseline of DEMO 55 (BONDAREVA_CORE_WITNESS) is exactly that
shape: six ``file_replace_lines``, ``sorry`` 1 -> 0, clean build, and
``success=false`` with ``verified_tactic_count=0``.

The gate has two halves, both in ``prover/p4_final_verify.py``:

* text, stdlib-only (``structural_proof_decision``): the target is bound by
  the sorry line, not by a name; anything but a theorem/lemma whose
  statement AND prefix are textually pristine (or whose statement carries a
  depth-zero ``let``/``have``) is refused; a name that is not unique on
  either side is refused;
* native (``_structural_proof_decision``): Lean ``#print axioms`` through
  ``LeanVerifier.check_axioms``. A resolution line is required -- an empty
  axiom list with ``success=True`` is vacuous on an unresolved name (the
  contract is pinned at ``agent_tests/lean_server.py:730-961``).

``_structural_proof_verdict`` wraps both halves behind the eligibility
predicate and logs one ``guard-fx13`` event per evaluation.

These tests load ``prover/p4_final_verify.py`` by file path -- the module is
stdlib-only by design and importing ``prover/__init__.py`` would drag the
LLM stack -- and bind the whole gate on it. Only the two gates it interacts
with (``_autonomous_success_gate``, ``_stmt_mutation_guard``) come through
``prover.provers``. That module needs the LLM stack, which the CI leg
collecting this file does not install: its absence is tolerated at import
and skips only the three tests that use those two. No Lean build is run
here: the native half is exercised through stub probes.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

_p4_spec = importlib.util.spec_from_file_location(
    "prover_p4_structural_proof", ROOT / "prover" / "p4_final_verify.py"
)
_p4 = importlib.util.module_from_spec(_p4_spec)
_p4_spec.loader.exec_module(_p4)

structural_proof_decision = _p4.structural_proof_decision
_has_depth_zero_binder = _p4._has_depth_zero_binder
_declaration_body_holds_target = _p4._declaration_body_holds_target
_declaration_count = _p4._declaration_count
_expected_bare_name = _p4._expected_bare_name
_namespace_path = _p4._namespace_path
# The native half and the verdict live in the same stdlib module as the
# text half: they run on a bare runner too.
_axiom_resolution = _p4._axiom_resolution
_demo_target_name = _p4._demo_target_name
_structural_proof_decision = _p4._structural_proof_decision
_structural_proof_eligible = _p4._structural_proof_eligible
_structural_proof_verdict = _p4._structural_proof_verdict
# T2 (#29828): the axiom probe on every PROVED verdict.
_proved_axiom_decision = _p4._proved_axiom_decision
_proved_axiom_verdict = _p4._proved_axiom_verdict
_TRUSTED_PROVER_AXIOMS = _p4._TRUSTED_PROVER_AXIOMS

#: The stack packages whose absence makes ``prover.provers`` unimportable --
#: the same pair ``tests/conftest.py`` reclassifies at RUN time (#21331).
_STACK_PACKAGES = ("agent_framework", "agent_framework_openai")

try:
    import prover.provers as pv  # noqa: E402
    from prover.provers import (  # noqa: E402
        _autonomous_success_gate,
        _stmt_mutation_guard,
    )
except ModuleNotFoundError as _exc:  # bare runner (#21331)
    if _exc.name not in _STACK_PACKAGES:
        raise
    pv = None

#: Names bound by the block above. The conftest of this directory turns a
#: stack absence into a SKIP at RUN time only: a module-level import that
#: fails kills the COLLECTION of the whole leg. The import is therefore
#: tolerated here, and a test that mentions one of these names is skipped on
#: a bare runner -- the gate itself, stdlib-only, keeps running there.
_PROVERS_NAMES = frozenset({
    "_autonomous_success_gate",
    "_stmt_mutation_guard",
})


@pytest.fixture(autouse=True)
def _skip_the_provers_half_on_a_bare_runner(request):
    if pv is not None:
        return
    if _PROVERS_NAMES.intersection(request.function.__code__.co_names):
        pytest.skip(
            "prover.provers needs the LLM stack -- skipped on bare runner (#21331)"
        )


# --- the DEMO 55 shape (CooperativeGames/Basic.lean, header line 278) -----
#
# On the stubbed file the declaration is a two-line header at column 0 whose
# statement continues at indent 4 and ends with ``:= by sorry`` on the same
# line; that line is the sorry line the prover works from. On the final file
# the same two header lines are re-emitted verbatim and a proof follows.

ORIGINAL = """import Mathlib

namespace TUGame

open BondarevaCone

/-- The backward direction of the Bondareva-Shapley theorem. -/
theorem bondareva_shapley_backward :
    G.Balanced → G.Core.Nonempty := by sorry
"""

CURRENT = ORIGINAL.replace(
    "    G.Balanced → G.Core.Nonempty := by sorry",
    "    G.Balanced → G.Core.Nonempty := by\n"
    "  intro hb\n"
    "  exact bondareva_shapley_forward hb",
)

HEADER_LINE = 8
SORRY_LINE = 9


def test_accepts_the_demo55_shape():
    """The shape of the c7 run: same statement, tactic-free proof."""
    decision = structural_proof_decision(
        ORIGINAL, CURRENT, SORRY_LINE,
        expected_decl="bondareva_shapley_backward",
    )
    assert decision["status"] == "PROVED"
    assert decision["reason"] is None
    assert decision["decl"] == "TUGame.bondareva_shapley_backward", (
        "The namespace stack of find_enclosing_declaration qualifies the "
        "name; the axiom probe needs that qualified form."
    )
    assert decision["kind"] == "theorem"
    assert decision["header_line"] == HEADER_LINE
    assert decision["text_status"] == "UNCHANGED"
    assert decision["probe_names"] == [
        "TUGame.bondareva_shapley_backward", "bondareva_shapley_backward"], (
        "Both source scans agree on the qualified name: one name is asked."
    )


# A file with a bare ``section ... end`` pair above the target. The organ's
# namespace stack pops on that ``end`` and returns the bare name; the
# section-aware scan keeps the namespace.
SECTIONED = """namespace TUGame

section
theorem first : True := by
  trivial
end

theorem second : True := by
  sorry

end TUGame
"""


def test_qualified_candidate_survives_a_section_end_pair():
    decision = structural_proof_decision(SECTIONED, SECTIONED, 9)
    assert decision["status"] == "PROVED"
    assert decision["decl"] == "second", (
        "find_enclosing_declaration over-popped: this is the measured "
        "limitation the candidate list exists for."
    )
    assert decision["probe_names"] == ["TUGame.second", "second"]


def test_namespace_path_pairs_sections_with_their_end():
    lines = [
        "namespace A",
        "section S",
        "theorem t : True := by",
        "  trivial",
        "end S -- closes the section",
        "namespace A.B",
        "end A.B",
        "noncomputable section",
        "private section",
        "mutual",
        "end",
        "end",
        "end",
        "-- end",
        "/-!",
        "namespace Bogus",
        "",
        "end",
        "-/",
        "namespace C",
    ]
    assert _namespace_path(lines, 2) == ["A"]
    assert _namespace_path(lines, 6) == ["A"]
    assert _namespace_path(lines, 8) == ["A"]
    assert _namespace_path(lines, 10) == ["A"]
    assert _namespace_path(lines, 15) == ["A"], (
        "Four bare 'end' above line 15 close the mutual, the two sections and "
        "the line comment; the doc block's own namespace/end are not code."
    )
    assert _namespace_path(lines, 20) == ["A"], (
        "The 'end' at line 19 sits inside the block comment that opened at "
        "line 15's '/-!'."
    )
    assert _namespace_path(lines, 21) == ["A", "C"]
    assert _namespace_path(["namespace A", "end S"], 3) == ["A"], (
        "A named end with no opener of that name pops nothing."
    )


# --- target line ---------------------------------------------------------


def test_refuses_non_int_target_line():
    assert structural_proof_decision(
        ORIGINAL, CURRENT, "9")["reason"] == "target_line_not_an_int"
    assert structural_proof_decision(
        ORIGINAL, CURRENT, True)["reason"] == "target_line_not_an_int", (
        "bool is an int subclass; a True target would index line 2."
    )


def test_refuses_out_of_range_target_line():
    assert structural_proof_decision(
        ORIGINAL, CURRENT, 0)["reason"] == "target_line_out_of_range"
    assert structural_proof_decision(
        ORIGINAL, CURRENT, len(ORIGINAL.split("\n")) + 1
    )["reason"] == "target_line_out_of_range"


# --- target binding ------------------------------------------------------


def test_refuses_line_without_enclosing_declaration():
    assert structural_proof_decision(
        ORIGINAL, CURRENT, 1)["reason"] == "no_enclosing_declaration"


def test_refuses_a_def_body():
    content = (
        "def counter : Nat :=\n"
        "  0\n"
    )
    decision = structural_proof_decision(content, content, 2)
    assert decision["reason"] == "not_a_theorem"
    assert decision["kind"] == "def"


def test_refuses_declared_target_mismatch():
    decision = structural_proof_decision(
        ORIGINAL, CURRENT, SORRY_LINE, expected_decl="some_other_theorem")
    assert decision["reason"] == "declared_target_mismatch"
    assert decision["expected_decl"] == "some_other_theorem"


def test_refuses_header_that_does_not_own_the_target():
    """A header the line-anchored regex cannot see (``set_option ... in``
    prefix) makes the upward scan return the PREVIOUS declaration; the
    target then sits outside that declaration's body."""
    content = (
        "theorem first : True := by\n"
        "  trivial\n"
        "\n"
        "set_option maxHeartbeats 400000 in theorem second : True := by\n"
        "  sorry\n"
    )
    decision = structural_proof_decision(content, content, 5)
    assert decision["reason"] == "header_does_not_own_target"
    assert decision["decl"] == "first", (
        "The scan found the wrong header; the owner check is what stops the "
        "gate from vouching for it."
    )


def test_refuses_ambiguous_name():
    content = (
        "namespace A\n"
        "theorem dup : True := by\n"
        "  sorry\n"
        "end A\n"
        "\n"
        "namespace B\n"
        "theorem dup : True := by\n"
        "  sorry\n"
        "end B\n"
    )
    decision = structural_proof_decision(content, content, 3)
    assert decision["reason"] == "ambiguous_declaration"
    assert decision["original_matches"] == 2


def test_refuses_a_target_that_disappeared():
    renamed = CURRENT.replace(
        "theorem bondareva_shapley_backward", "theorem renamed_away")
    decision = structural_proof_decision(ORIGINAL, renamed, SORRY_LINE)
    assert decision["reason"] == "declaration_missing"
    assert decision["side"] == "current"
    assert decision["current_matches"] == 0


# --- statement shape -----------------------------------------------------


def test_refuses_depth_zero_let_in_the_statement():
    content = (
        "theorem with_local : let m := 3\n"
        "    m = 3 := by\n"
        "  sorry\n"
    )
    decision = structural_proof_decision(content, content, 3)
    assert decision["reason"] == "statement_binder"


def test_depth_zero_binder_scanner():
    assert _has_depth_zero_binder(" : let m := 3; m = 3 ") is True
    assert _has_depth_zero_binder(" : have h : True := trivial; True ") is True
    assert _has_depth_zero_binder(" : (let x := 1; x) = 1 ") is False, (
        "A let inside parentheses is scoped to the term: it does not make "
        "the declaration's own statement a binder."
    )
    assert _has_depth_zero_binder(" : ∀ (n : Nat), n = n ") is False
    assert _has_depth_zero_binder(" : G.Behave = 1 ") is False, (
        "The scanner must not read 'let'/'have' inside an identifier."
    )


def test_declaration_body_holds_target():
    lines = [
        "theorem first (n : Nat) : n = n := by",
        "  rfl",
        "",
        "theorem second (n : Nat) : n = n := by",
        "  sorry",
    ]
    assert _declaration_body_holds_target(lines, 1, 2) is True
    assert _declaration_body_holds_target(lines, 1, 1) is True
    assert _declaration_body_holds_target(lines, 1, 0) is False, (
        "A target above the header cannot be its body."
    )
    assert _declaration_body_holds_target(lines, 4, 5) is True
    assert _declaration_body_holds_target(lines, 1, 5) is False, (
        "The de-indented header on line 4 ends the first declaration."
    )


# --- drift ---------------------------------------------------------------


def test_refuses_weakened_statement():
    weakened = CURRENT.replace(
        "    G.Balanced → G.Core.Nonempty := by",
        "    G.Balanced → G.Core.Nonempty ∧ True := by",
    )
    decision = structural_proof_decision(ORIGINAL, weakened, SORRY_LINE)
    assert decision["reason"] == "statement_or_prefix_drifted"
    assert decision["statement_drifted"] is True
    assert decision["prefix_drifted"] is False
    assert decision["text_status"] == "NEEDS_ELABORATION", (
        "The text half never accepts NEEDS_ELABORATION: no elaborator is "
        "wired on this path, so a re-wrapped or otherwise drifting statement "
        "is a refusal, not an escalation."
    )


def test_refuses_prefix_drift_with_identical_statement():
    """An ``axiom``/``instance`` inserted above changes how the very same
    statement elaborates."""
    drifted = CURRENT.replace(
        "open BondarevaCone\n",
        "open BondarevaCone\n\nlocal instance : Inhabited Nat := ⟨0⟩\n",
    )
    decision = structural_proof_decision(ORIGINAL, drifted, SORRY_LINE)
    assert decision["reason"] == "statement_or_prefix_drifted"
    assert decision["prefix_drifted"] is True
    assert decision["statement_drifted"] is False


def test_accepts_a_reflowed_statement():
    reflowed = CURRENT.replace(
        "theorem bondareva_shapley_backward :\n"
        "    G.Balanced → G.Core.Nonempty := by",
        "theorem bondareva_shapley_backward\n"
        "    :\n"
        "    G.Balanced → G.Core.Nonempty := by",
    )
    decision = structural_proof_decision(ORIGINAL, reflowed, SORRY_LINE)
    assert decision["status"] == "PROVED", (
        "Re-wrapping the statement is not a mutation: the normaliser sees "
        "the same text on both sides."
    )


# --- declared target name ------------------------------------------------


def test_expected_bare_name():
    assert _expected_bare_name("TUGame.foo") == "foo"
    assert _expected_bare_name("Matching.join") == "join"
    assert _expected_bare_name("  foo  ") == "foo"


def test_demo_target_name():
    assert _demo_target_name({"theorem_name": "foo"}) == "foo"
    assert _demo_target_name(
        {"theorem_name": "shapley_uniqueness (alternative entry)"}
    ) == "shapley_uniqueness", (
        "The trailing prose of this real DEMO value must not void the "
        "cross-check: only its leading identifier is the name."
    )
    assert _demo_target_name(
        {"theorem_name": "Matching.join bijective"}) == "Matching.join"
    assert _demo_target_name(
        {"theorem": "theorem demo_rfl (n : Nat) : n = n"}) is None, (
        "A 'theorem' field holding a full statement names nothing: no "
        "cross-check is possible, and none is invented."
    )
    assert _demo_target_name({"theorem": "demo_rfl"}) == "demo_rfl"
    assert _demo_target_name({}) is None
    assert _demo_target_name(None) is None


# --- eligibility ---------------------------------------------------------


def test_eligible_only_for_a_build_verified_structural_drop():
    base = dict(final_sorry=0, original_sorry_count=1, final_build_ok=True,
                proof_found=False, verified_tactic_count=0,
                structural_edits_verified=3)
    assert _structural_proof_eligible(**base) is True
    falsifiers = {
        "final_build_ok": False,
        "proof_found": True,
        "verified_tactic_count": 1,
        "structural_edits_verified": 0,
        "final_sorry": 1,
    }
    for field, value in falsifiers.items():
        assert _structural_proof_eligible(**{**base, field: value}) is False, (
            f"{field}={value!r} must make the gate ineligible."
        )
    assert _structural_proof_eligible(
        **{**base, "structural_edits_verified": None}) is False
    assert _structural_proof_eligible(
        **{**base, "structural_edits_verified": "3"}) is True, (
        "The edit counter may arrive as a string from a tool attribute."
    )


# --- axiom probe reading -------------------------------------------------


def test_axiom_resolution_requires_a_line():
    assert _axiom_resolution(
        "'TUGame.foo' depends on axioms: [propext]", "TUGame.foo") is True
    assert _axiom_resolution(
        "'TUGame.foo' depends on axioms: [sorryAx, Classical.choice]",
        "TUGame.foo") is True, (
        "The axioms themselves are read by the caller; resolution is only "
        "about Lean having answered for this name."
    )
    assert _axiom_resolution(
        "'TUGame.foo' does not depend on any axioms", "TUGame.foo") is True
    assert _axiom_resolution(
        "'foo' depends on axioms: []", "TUGame.foo") is True, (
        "The bare name resolves too: the probe asks qualified first, bare "
        "second, and either answer names the target."
    )
    assert _axiom_resolution("", "TUGame.foo") is False, (
        "Empty output is not a verdict -- check_axioms returns "
        "success=True with empty lists on an unresolved name."
    )
    assert _axiom_resolution(
        "error: unknown constant 'TUGame.foo'", "TUGame.foo") is False
    assert _axiom_resolution(
        "'TUGame.foo_bar' depends on axioms: []", "TUGame.foo") is False, (
        "A longer name must not be read as the target."
    )


# --- native half (stub probe) -------------------------------------------


def _resolved(name, axioms=None, sorry=False, forbidden=None):
    return {
        "raw_output": f"'{name}' depends on axioms: [{', '.join(axioms or [])}]",
        "axioms": list(axioms or []),
        "forbidden": list(forbidden or []),
        "has_sorry": sorry,
    }


def test_probe_accepts_a_clean_resolution(tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")
    calls = []

    def probe(name):
        calls.append(name)
        return _resolved(name, ["propext"])

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE,
        {"theorem_name": "bondareva_shapley_backward"}, axiom_probe=probe)
    assert decision["status"] == "PROVED"
    assert decision["axioms"] == ["propext"]
    assert calls == ["TUGame.bondareva_shapley_backward"], (
        "The qualified name resolves: the probe must not fall back to the "
        "bare name when the first answer is a verdict."
    )


def test_probe_refuses_sorry_axiom(tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        return _resolved(name, ["sorryAx"], sorry=True)

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_sorry_axiom"


def test_probe_refuses_a_vacuous_success(tmp_path):
    """``check_axioms`` on an unresolved declaration: rc 0, no resolution
    line, empty lists, ``success`` True. That is not a proof."""
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        return {"success": True, "axioms": [], "forbidden": [],
                "has_sorry": False, "raw_output": ""}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_no_verdict"


def test_probe_refusal_is_recorded(tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        return {"success": False, "error": "lean_exec timeout",
                "raw_output": "", "axioms": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["reason"] == "axiom_probe_no_verdict"
    assert decision["axiom_probe"][0]["error"] == "lean_exec timeout", (
        "An organ refusal must stay visible in the decision: a silent "
        "refusal is indistinguishable from a broken gate."
    )


def test_probe_exception_is_a_refusal(tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        raise RuntimeError("organ down")

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_no_verdict"
    assert "organ down" in decision["axiom_probe"][0]["error"]


# A ``namespace`` line written inside a doc block. ``find_enclosing_declaration``
# qualifies from RAW lines, so it returns ``TUGame.bondareva_shapley_backward``;
# the comment-aware scan sees no namespace.
COMMENTED_NAMESPACE = """import Mathlib

/-!
namespace TUGame

Module notes.
-/
theorem bondareva_shapley_backward :
    G.Balanced → G.Core.Nonempty := by sorry
"""


def test_probe_falls_back_to_the_bare_name(tmp_path):
    """The first candidate does not resolve: the bare name is the next
    chance, and it still needs a verdict of its own."""
    target = tmp_path / "Basic.lean"
    target.write_text(COMMENTED_NAMESPACE, encoding="utf-8")
    calls = []

    def probe(name):
        calls.append(name)
        if name == "bondareva_shapley_backward":
            return _resolved(name, ["propext"])
        return {"raw_output": "error: unknown constant", "axioms": [],
                "forbidden": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), COMMENTED_NAMESPACE, 9, None, axiom_probe=probe)
    assert decision["probe_names"] == [
        "TUGame.bondareva_shapley_backward", "bondareva_shapley_backward"], (
        "The organ read the commented 'namespace'; the comment-aware scan did "
        "not, and its own candidate list is empty here."
    )
    assert decision["status"] == "PROVED"
    assert decision["axiom_probe"][1]["resolved"] is True
    assert calls == ["TUGame.bondareva_shapley_backward",
                     "bondareva_shapley_backward"]


def test_probe_asks_the_section_aware_name_first(tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(SECTIONED, encoding="utf-8")
    calls = []

    def probe(name):
        calls.append(name)
        return _resolved(name, ["propext"]) \
            if name == "TUGame.second" \
            else {"raw_output": "error: unknown constant", "axioms": [],
                  "forbidden": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), SECTIONED, 9, None, axiom_probe=probe)
    assert decision["status"] == "PROVED"
    assert decision["axiom_probe"][0]["name"] == "TUGame.second"
    assert calls == ["TUGame.second"]


def test_text_refusal_short_circuits_the_probe(tmp_path):
    target = tmp_path / "Basic.lean"
    current = CURRENT.replace(
        "    G.Balanced → G.Core.Nonempty := by",
        "    G.Balanced → G.Core.Nonempty ∧ True := by",
    )
    target.write_text(current, encoding="utf-8")
    calls = []

    def probe(name):
        calls.append(name)
        return _resolved(name)

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["reason"] == "statement_or_prefix_drifted"
    assert calls == [], (
        "A refused statement must not cost a Lean run."
    )


def test_unreadable_file_is_a_refusal(tmp_path):
    decision = _structural_proof_decision(
        str(tmp_path / "missing.lean"), ORIGINAL, SORRY_LINE, None,
        axiom_probe=lambda name: _resolved(name))
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "file_unreadable"


# --- T2 (#29828): axioms on every PROVED verdict -------------------------


def test_the_trusted_list_is_the_issue_criterion():
    assert _TRUSTED_PROVER_AXIOMS == (
        "Classical.choice", "propext", "Quot.sound"), (
        "T2 pins the prover verdict's trust list to these three names; a "
        "fourth axiom is the PR's job to measure, not the gate's default."
    )


def test_structural_gate_refuses_a_fresh_axiom(tmp_path):
    """FX-13 used to return PROVED with a non-empty ``forbidden`` list."""
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        return _resolved(name, ["funext"], forbidden=["funext"])

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_fresh_axiom"
    assert decision["fresh_axioms"] == ["funext"]


# --- P2 of the Hermes review on #32060: incoherent probes -----------------


def test_an_incoherent_forbidden_list_does_not_let_a_fresh_axiom_through(tmp_path):
    """Hermes mutant M1: ``axioms=['propext','funext']``, ``forbidden=[]``.

    The reported ``forbidden`` and ``has_sorry`` are summaries the gate used
    to trust. A probe whose WINDOW names ``funext`` while reporting an empty
    ``forbidden`` is incoherent, and the prover's trusted list does not carry
    ``funext``: the verdict must be refused, not PROVED.
    """
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        window = f"'{name}' depends on axioms: [propext, funext]"
        return {"raw_output": "AXIOM-PROBE-BEGIN\n" + window,
                "read_window": window,
                "axioms": ["propext", "funext"],
                "forbidden": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_fresh_axiom"
    assert "funext" in decision["fresh_axioms"]


def test_a_fresh_axiom_hidden_in_a_clean_window_is_refused(tmp_path):
    """The other half of M1: a clean window, a dirty REPORTED list.

    Judging only the window would let this one through; the gate judges both
    derivations of the same probe.
    """
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        window = f"'{name}' depends on axioms: [propext]"
        return {"raw_output": "AXIOM-PROBE-BEGIN\n" + window,
                "read_window": window,
                "axioms": ["propext", "funext"],
                "forbidden": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_fresh_axiom"
    assert decision["fresh_axioms"] == ["funext"]


def test_an_incoherent_has_sorry_does_not_let_sorry_ax_through(tmp_path):
    """Hermes mutant M2: ``axioms=['sorryAx']``, ``has_sorry=False``."""
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        window = f"'{name}' depends on axioms: [sorryAx]"
        return {"raw_output": "AXIOM-PROBE-BEGIN\n" + window,
                "read_window": window,
                "axioms": ["sorryAx"], "forbidden": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_sorry_axiom"


def test_a_reported_sorry_ax_outside_the_window_is_refused(tmp_path):
    """M2 mirrored: the window is clean, the reported axiom list is not."""
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        window = f"'{name}' depends on axioms: [propext]"
        return {"raw_output": "AXIOM-PROBE-BEGIN\n" + window,
                "read_window": window,
                "axioms": ["propext", "sorryAx"], "forbidden": [],
                "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_sorry_axiom"


def test_a_coherent_clean_probe_still_proves(tmp_path):
    """The re-derivation must not refuse a healthy probe.

    The window is a REAL axiom-free verdict line, the reported lists are
    empty, and the prover's trusted list is irrelevant to an axiom-free
    declaration: PROVED, with the empty measured list.
    """
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def probe(name):
        window = f"'{name}' does not depend on any axioms"
        return {"raw_output": "AXIOM-PROBE-BEGIN\n" + window,
                "read_window": window,
                "axioms": [], "forbidden": [], "has_sorry": False}

    decision = _structural_proof_decision(
        str(target), ORIGINAL, SORRY_LINE, None, axiom_probe=probe)
    assert decision["status"] == "PROVED"
    assert decision["axioms"] == []


def test_probe_reads_the_marker_window_not_raw_output():
    """T2: the resolution counts only after the probe's marker."""
    window = "'foo' depends on axioms: [propext]"
    noise = "warning: declaration 'foo' depends on axioms: [bogus]"

    def probe(name):
        return {"raw_output": noise + "\nAXIOM-PROBE-BEGIN\n" + window,
                "read_window": window, "axioms": ["propext"],
                "forbidden": [], "has_sorry": False}

    decision = _proved_axiom_decision(
        "x.lean", "theorem foo : True := by trivial\n", 1, None,
        axiom_probe=probe)
    assert decision["status"] == "PROVED"
    assert decision["axioms"] == ["propext"]


def test_probe_ignores_a_resolution_before_the_marker():
    def probe(name):
        return {"raw_output": f"'{name}' depends on axioms: [propext]",
                "read_window": "", "axioms": [], "forbidden": [],
                "has_sorry": False}

    decision = _proved_axiom_decision(
        "x.lean", "theorem foo : True := by trivial\n", 1, None,
        axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_no_verdict", (
        "A pre-marker line must not vouch for the declaration."
    )


def test_proved_axioms_accept_a_non_theorem_target():
    """T2's target resolution is lighter than FX-13's on purpose: a ``def``
    hole is a proof the prover may claim, and its axioms are measurable."""
    content = "def counter : Nat := by\n  exact 0\n"
    calls = []

    def probe(name):
        calls.append(name)
        return _resolved(name, ["Classical.choice"])

    decision = _proved_axiom_decision(
        "x.lean", content, 1, None, axiom_probe=probe)
    assert decision["status"] == "PROVED"
    assert decision["kind"] == "def"
    assert decision["axioms"] == ["Classical.choice"]
    assert calls == ["counter"]


def test_proved_axioms_refuse_a_fresh_axiom():
    content = "theorem foo : True := by trivial\n"

    def probe(name):
        return _resolved(name, ["propext", "myAxiom"],
                         forbidden=["myAxiom"])

    decision = _proved_axiom_decision(
        "x.lean", content, 1, None, axiom_probe=probe)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "axiom_probe_fresh_axiom"
    assert decision["fresh_axioms"] == ["myAxiom"]


def test_proved_axioms_refuse_sorry_ax():
    content = "theorem foo : True := by trivial\n"

    def probe(name):
        return _resolved(name, ["sorryAx"], sorry=True)

    decision = _proved_axiom_decision(
        "x.lean", content, 1, None, axiom_probe=probe)
    assert decision["reason"] == "axiom_probe_sorry_axiom"


def test_proved_axioms_fall_back_to_the_demo_name():
    """The sorry line may sit outside any declaration (a bare ``example``);
    the demo-declared name is then the only handle, and it is probed."""
    calls = []

    def probe(name):
        calls.append(name)
        return _resolved(name, ["propext"])

    decision = _proved_axiom_decision(
        "x.lean", "\n\nexample : True := by trivial\n", 1,
        {"theorem_name": "demo_rfl"}, axiom_probe=probe)
    assert decision["status"] == "PROVED"
    assert decision["decl"] == "demo_rfl"
    assert calls == ["demo_rfl"]


def test_proved_axioms_without_a_target_are_refused():
    decision = _proved_axiom_decision(
        "x.lean", "\n\n", 1, None,
        axiom_probe=lambda name: _resolved(name))
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "no_enclosing_declaration"


def test_proved_axioms_refuse_a_bad_sorry_line():
    assert _proved_axiom_decision(
        "x.lean", "\n", 0, None,
        axiom_probe=lambda name: _resolved(name)
    )["reason"] == "target_line_out_of_range"
    assert _proved_axiom_decision(
        "x.lean", "\n", True, None,
        axiom_probe=lambda name: _resolved(name)
    )["reason"] == "target_line_not_an_int"


def test_proved_verdict_is_not_evaluated_without_a_proof():
    trace = _FakeTrace()
    decision = _proved_axiom_verdict(
        "/nonexistent.lean", ORIGINAL, SORRY_LINE, None, proved=False,
        trace=trace)
    assert decision["status"] == "NOT_EVALUATED"
    assert trace.events == []


def test_proved_verdict_logs_one_t2_event(monkeypatch):
    monkeypatch.setattr(
        _p4, "_proved_axiom_decision",
        lambda *a, **k: {"status": "PROVED", "reason": None,
                         "decl": "TUGame.bondareva_shapley_backward",
                         "axioms": ["propext"]})
    trace = _FakeTrace()
    decision = _proved_axiom_verdict(
        "x.lean", ORIGINAL, SORRY_LINE, None, proved=True, trace=trace)
    assert decision["status"] == "PROVED"
    assert len(trace.events) == 1
    agent, role, message = trace.events[0]
    assert (agent, role) == ("guard-t2", "verdict")
    assert "PROVED_AXIOMS_PROVED" in message
    assert "#29828" in message


def test_proved_verdict_turns_a_gate_crash_into_a_refusal(monkeypatch):
    def boom(*args, **kwargs):
        raise ValueError("bad shape")

    monkeypatch.setattr(_p4, "_proved_axiom_decision", boom)
    decision = _proved_axiom_verdict(
        "x.lean", ORIGINAL, SORRY_LINE, None, proved=True, trace=None)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "gate_error"
    assert "bad shape" in decision["detail"]


# --- the wrapper ---------------------------------------------------------


class _FakeTacticTools:
    def __init__(self, edits):
        self._structural_edits_verified = edits


class _FakeTrace:
    def __init__(self):
        self.events = []

    def log(self, *args, **kwargs):
        self.events.append(args)


def test_verdict_is_not_evaluated_when_ineligible():
    trace = _FakeTrace()
    decision = _structural_proof_verdict(
        _FakeTacticTools(0), "/nonexistent.lean", ORIGINAL, SORRY_LINE, None,
        final_sorry=0, original_sorry_count=1, final_build_ok=True,
        proof_found=False, verified_tactic_count=0, trace=trace)
    assert decision["status"] == "NOT_EVALUATED", (
        "No build-verified structural edit means FX-6 decides alone; the "
        "gate must not even read the file."
    )
    assert trace.events == []


def test_verdict_logs_one_fx13_event(monkeypatch, tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")
    monkeypatch.setattr(
        _p4, "_structural_proof_decision",
        lambda *a, **k: {"status": "PROVED", "reason": None,
                         "decl": "TUGame.bondareva_shapley_backward",
                         "kind": "theorem"})
    trace = _FakeTrace()
    decision = _structural_proof_verdict(
        _FakeTacticTools(3), str(target), ORIGINAL, SORRY_LINE, None,
        final_sorry=0, original_sorry_count=1, final_build_ok=True,
        proof_found=False, verified_tactic_count=0, trace=trace)
    assert decision["status"] == "PROVED"
    assert len(trace.events) == 1
    agent, role, message = trace.events[0]
    assert (agent, role) == ("guard-fx13", "verdict")
    assert "STRUCTURAL_PROOF_PROVED" in message
    assert "#24581" in message


def test_verdict_turns_a_gate_crash_into_a_refusal(monkeypatch, tmp_path):
    target = tmp_path / "Basic.lean"
    target.write_text(CURRENT, encoding="utf-8")

    def boom(*args, **kwargs):
        raise ValueError("bad shape")

    monkeypatch.setattr(_p4, "_structural_proof_decision", boom)
    decision = _structural_proof_verdict(
        _FakeTacticTools(1), str(target), ORIGINAL, SORRY_LINE, None,
        final_sorry=0, original_sorry_count=1, final_build_ok=True,
        proof_found=False, verified_tactic_count=0, trace=None)
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "gate_error"
    assert "bad shape" in decision["detail"]


# --- the autonomous gate -------------------------------------------------


def test_autonomous_gate_refuses_a_tacticless_drop_without_the_flag():
    assert _autonomous_success_gate(0, 1, True, verified_tactic_count=0) == (
        False, False), "FX-6/FX-12: a drop with zero verified tactic."
    assert _autonomous_success_gate(
        0, 1, True, verified_tactic_count=0, structurally_proved=True) == (
        True, False), "FX-13: the structural proof is the exemption."
    assert _autonomous_success_gate(
        0, 1, False, verified_tactic_count=0, structurally_proved=True) == (
        False, False), "The build still has to pass."
    assert _autonomous_success_gate(
        1, 1, True, verified_tactic_count=0, structurally_proved=True) == (
        False, False), (
        "The flag alone is not a drop: same count, nothing closed."
    )


def test_autonomous_gate_legacy_behaviour_is_unchanged():
    assert _autonomous_success_gate(0, 1, True) == (True, False)
    assert _autonomous_success_gate(2, 1, True) == (True, True), (
        "A decomposition that raises the count stays structural progress."
    )
    assert _autonomous_success_gate(1, 1, True) == (True, True), (
        "Legacy callers (verified_tactic_count=None) keep the same-count "
        "structural-progress path."
    )


# --- FX-6 non-regression -------------------------------------------------


def test_fx6_still_fires_and_the_paths_exempt_it_explicitly():
    assert _stmt_mutation_guard(
        final_sorry=0, original_sorry_count=1, final_build_ok=True,
        proof_found=False, verified_tactic_count=0) is True, (
        "The guard itself is unchanged; both call sites multiply it by "
        "'not structurally_proved', never replace it."
    )
