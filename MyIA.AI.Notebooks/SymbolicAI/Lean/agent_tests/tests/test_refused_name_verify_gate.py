"""A name the exact oracle refused is not paid for twice (Epic #1453, #32526).

Founder trace (2026-12-12, ``multi_custom_Panel_L88_local_pass34``, commit
9c7fa75c11, 67 entries + 259 spans), read cold on 2026-12-16. The session's
clock, in seconds:

===========  =========  ====================================================
t (s)        who        what
===========  =========  =====================================================
   647.686   Tactic     submission 1 (293 chars)
   697.804   Verify     rejected ``unsolved_goals`` (50.05 s of verifier)
  1019.797   Search     ``tendsto_coe_tsum`` refused ``not_in_environment``
  1129.627   Search     ``tendsto_coe_tsum`` refused again
  1171.259   Search     summary: "tendsto_coe_tsum: The correct lemma name"
  1710.136   Tactic     submission 2 (503 chars) names ``tendsto_coe_tsum``
  1828.104   Verify     rejected ``unsolved_goals`` (117.97 s of verifier)
  2096.326   Search     ``tendsto_summable`` refused ``not_in_environment``
  2257.059   Search     summary: "tendsto_summable: ... c'est bien le nom
                         correct dans Mathlib complet"
  2410.217   Tactic     submission 3 (268 chars) names ``tendsto_summable``
  2435.433   Verify     ``p1_noprogress_yield``, "consecutive_noprogress=0"
===========  =========  ====================================================

Two submissions named a name the oracle had refused 690.3 s and 313.9 s
before, and each paid a build to hear a generic ``unsolved_goals``. The
third verification handed the session back BEFORE its own ``verify`` entry:
two reports read the candidate as never verified.

The policy: the exact oracle's refusal is kept for the session, and a
submission that uses such a name is refused before any build. One
exception: the oracle is complete for Lean's environment and only
confirming for the project's own declarations, so a refused name the
project's sources write is left to the build.

These tests pin the decision offline (verifier mocked, no real lake, no
GPU).
"""
from __future__ import annotations

import asyncio
import re
import sys
from pathlib import Path
from unittest.mock import AsyncMock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from prover import tools as prover_tools  # noqa: E402
from prover.knowledge import ProofKnowledgeBase  # noqa: E402
from prover.lemma_admission import (  # noqa: E402
    ABSENT_IDENTIFIER_TYPE,
    hypothesis_names,
    names_in_project_sources,
    refused_names_in_tactic,
    refused_names_message,
)
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.workflow import ProofMessage, VerifyExecutor  # noqa: E402

# ── the trace, as recorded ──────────────────────────────────────────────────

#: The three submissions, verbatim (lengths 293, 503 and 268 as the
#: ``tactic_bridge`` entries record them).
ATTEMPT_1 = (
    "unfold coopValue\n"
    "have hsum : Summable (fun k : ℕ => δ ^ k * R) := by\n"
    "  simpa using (summable_geometric_of_lt_one h0 h1).mul_left R\n"
    "have hlim := tendsto_summable hsum\n"
    "convert hlim using 1\n"
    "rw [tsum_mul_right _ R (summable_geometric_of_lt_one h0 h1), "
    "geom_sum h0 h1, mul_comm, div_eq_mul_inv]\n"
    "rfl")
ATTEMPT_2 = (
    "have hsum : Summable (fun k : ℕ => δ ^ k * R) :=\n"
    "    (summable_geometric_of_lt_one h0 h1).mul_right R\n"
    "  have htend := tendsto_coe_tsum hsum\n"
    "  have hsum_eq : coopValue R δ = ∑' k : ℕ, δ ^ k * R := by\n"
    "    calc\n"
    "      coopValue R δ = R / (1 - δ) := by rw [coopValue]\n"
    "      _ = R * (1 - δ)⁻¹ := by rw [div_eq_mul_inv]\n"
    "      _ = (1 - δ)⁻¹ * R := by rw [mul_comm]\n"
    "      _ = (∑' k : ℕ, δ ^ k) * R := by rw [← geom_sum h0 h1]\n"
    "      _ = ∑' k : ℕ, δ ^ k * R := by rw [← tsum_mul_left]\n"
    "  simpa [hsum_eq] using htend")
ATTEMPT_3 = (
    "have hsum : Summable (fun k => δ ^ k * R) :=\n"
    "    (summable_geometric_of_lt_one h0 h1).mul_right R\n"
    "  have h_eq : ∑' k, δ ^ k * R = R / (1 - δ) := by\n"
    "    rw [tsum_mul_left hsum R, geom_sum h0 h1]\n"
    "    field_simp\n"
    "  rw [coopValue]\n"
    "  simpa [h_eq] using tendsto_summable hsum")
ATTEMPTS = (ATTEMPT_1, ATTEMPT_2, ATTEMPT_3)

#: ``{refused name: [t of each refusal]}``, entries 32, 33, 51 and 58.
REFUSALS = {
    "tendsto_coe_tsum": [1019.797, 1129.627],
    "tendsto_summable": [2096.326],
    "Summable.tendsto": [2211.595],
}
#: ``t`` of each submission, entries 17, 38 and 63.
SUBMITTED_AT = [647.686, 1710.136, 2410.217]
#: Seconds of the verifier per submission (spans
#: ``executor.process verify_executor``).
VERIFIER_SECONDS = [50.05, 117.97, 25.16]

REJECTED_TEXT = (
    "Tactic left UNSOLVED GOALS. The tactic at line 3 executed but did not "
    "close all goals."
)
UNPROVED_FILE = "import Mathlib.Tactic\ntheorem t : True := by\n  sorry\n"

NEIGHBOURS = ["Summable.tendsto_sum_tsum_nat", "summable_geometric_of_lt_one"]


def refused_before(index: int) -> dict:
    """The refusals on record when submission ``index`` was made.

    The refusals of that trace carried no neighbour (its payload held
    ``suggestions`` only); the neighbour a refusal carries today is pinned
    by the admission tests below.
    """
    return {name: [] for name, times in REFUSALS.items()
            if any(time < SUBMITTED_AT[index] for time in times)}


# ── the pure decision ────────────────────────────────────────────────────────

def test_replayed_tactics_are_the_trace_s_text():
    """The replay is worth what its fidelity is: lengths as recorded."""
    assert [len(tactic) for tactic in ATTEMPTS] == [293, 503, 268]


def test_attempt_two_names_a_name_refused_690_s_earlier():
    assert round(SUBMITTED_AT[1] - REFUSALS["tendsto_coe_tsum"][0], 1) == 690.3
    assert round(SUBMITTED_AT[1] - REFUSALS["tendsto_coe_tsum"][1], 1) == 580.5
    refused = refused_names_in_tactic(ATTEMPT_2, refused_before(1))

    assert list(refused) == ["tendsto_coe_tsum"]


def test_attempt_three_names_a_name_refused_314_s_earlier():
    assert round(SUBMITTED_AT[2] - REFUSALS["tendsto_summable"][0], 1) == 313.9
    refused = refused_names_in_tactic(ATTEMPT_3, refused_before(2))

    assert list(refused) == ["tendsto_summable"]
    # ``tendsto_coe_tsum`` is on record too, and not in this tactic.
    assert "tendsto_coe_tsum" not in ATTEMPT_3


def test_attempt_one_names_nothing_refused_at_that_time():
    """At 647.7 s no refusal had happened: the name had been stored
    ``unconfirmed`` (oracle cache race, #31915)."""
    assert refused_before(0) == {}

    assert refused_names_in_tactic(ATTEMPT_1, refused_before(0)) == {}


def test_attempt_one_is_refused_once_the_oracle_refused_its_name():
    refused = refused_names_in_tactic(ATTEMPT_1, {"tendsto_summable": []})

    assert list(refused) == ["tendsto_summable"]


def test_a_tactic_naming_only_held_names_is_not_refused():
    absent = refused_before(2)

    assert refused_names_in_tactic("rw [mul_comm, tsum_mul_left]", absent) == {}
    assert refused_names_in_tactic("", absent) == {}
    assert refused_names_in_tactic("trivial", {}) == {}


def test_a_longer_token_is_another_name():
    absent = {"tendsto_summable": []}

    assert refused_names_in_tactic("exact tendsto_summable' _", absent) == {}
    assert refused_names_in_tactic("exact tendsto_summable₀ _", absent) == {}
    assert refused_names_in_tactic("exact Mytendsto_summable _", absent) == {}
    # A dotted token is compared whole, never cut to a segment.
    assert refused_names_in_tactic("exact Summable.tendsto_summable _",
                                   absent) == {}
    dotted = refused_names_in_tactic("rw [Summable.tendsto]", refused_before(2))
    assert list(dotted) == ["Summable.tendsto"]


def test_a_name_the_tactic_itself_binds_is_not_refused():
    absent = {"tendsto_summable": [], "h_sum": []}

    bound = [
        "have tendsto_summable : T := by\n  exact h0\nexact tendsto_summable",
        "obtain ⟨tendsto_summable, h⟩ := hp\nexact tendsto_summable",
        "rintro (tendsto_summable : T)\nexact tendsto_summable",
        "intro h_sum\nexact h_sum",
        "fun tendsto_summable => tendsto_summable",
        "∀ tendsto_summable : T, tendsto_summable = tendsto_summable",
        "let h_sum := h0\nexact h_sum",
    ]
    for tactic in bound:
        assert refused_names_in_tactic(tactic, absent) == {}, tactic

    used = [
        "have hlim := tendsto_summable hsum",
        "refine tendsto_summable ?_",
        "exact h_sum",
        "apply tendsto_summable",
    ]
    for tactic in used:
        assert refused_names_in_tactic(tactic, absent), tactic


def test_a_quoted_name_is_not_a_use():
    absent = {"tendsto_summable": []}
    quoted = [
        "-- tendsto_summable does not exist\nexact h0",
        "/- see tendsto_summable -/ exact h0",
        "/- outer\n   tendsto_summable\n   inner -/ exact h0",
        "/- outer /- inner -/ tendsto_summable -/ exact rfl",
        'norm_num ["tendsto_summable"] using h0',
    ]

    for tactic in quoted:
        assert refused_names_in_tactic(tactic, absent) == {}, tactic


def test_every_name_of_a_binder_list_is_bound():
    """A binder list binds all its names: the second one is no lemma."""
    absent = {"h_sum": [], "tendsto_summable": []}

    for tactic in (
            "intro h h_sum; exact h_sum",
            "intro h h_sum\nexact h_sum",
            "intros h h_sum\nexact h_sum",
            "obtain ⟨h, h_sum⟩ := hp\nexact h_sum",
            "rintro ⟨h, h_sum⟩\nexact h_sum",
            "rintro h h_sum\nexact h_sum",
            "rcases hp with ⟨h, h_sum⟩\nexact h_sum",
            "intro h (h_sum : True)\nexact h_sum",
            "fun h h_sum => h_sum",
            "∀ h h_sum : True, h_sum = h_sum",
            "obtain ⟨h, h_sum⟩ := ⟨trivial, trivial⟩; exact h_sum"):
        assert refused_names_in_tactic(tactic, absent) == {}, tactic

    # A name after the binder list is still a use.
    for tactic in ("intro h; exact h_sum",
                   "intro h h_sum; exact tendsto_summable",
                   "obtain ⟨h, h_sum⟩ := hp; exact tendsto_summable"):
        assert refused_names_in_tactic(tactic, absent), tactic


def test_a_hypothesis_of_the_proof_context_is_no_lemma():
    """A local hypothesis is no lemma, whatever the oracle says of its
    name: the admission of ``h_sum`` as a lemma was the agent's error."""
    absent = {"h_sum": [], "tendsto_summable": []}
    bound = hypothesis_names(
        ["δ : ℝ", "[h0 : 0 < δ]", "h_sum : Summable f", "intro'd",
         "split_ifs: h_pos", "case: pos", "", None])

    assert bound == {"δ", "h0", "h_sum", "intro'd", "h_pos", "pos"}
    refused = refused_names_in_tactic("exact tendsto_summable h_sum", absent,
                                      bound)
    assert list(refused) == ["tendsto_summable"]


def test_refusal_message_hands_back_the_nearest_real_names():
    message = refused_names_message({"tendsto_coe_tsum": NEIGHBOURS,
                                     "h_lim": []})

    assert message.startswith("ABSENT IDENTIFIER (no build was run)")
    assert "`tendsto_coe_tsum`" in message
    assert "`Summable.tendsto_sum_tsum_nat`" in message
    assert "`h_lim` -> no near name was found" in message
    assert "search_mathlib" in message


def test_refusal_message_fits_the_cut_without_cutting_a_neighbour():
    """``msg.error`` is cut at 500: the message fits it as built, every
    neighbour it prints is printed whole, and the advice line survives."""
    long_neighbours = [
        "Summable.tendsto_sum_tsum_nat_of_nonneg_of_le",
        "summable_geometric_of_lt_one",
        "tendsto_coe_tsum_of_tendsto_norm_atTop",
        "another_real_lemma_name_here",
        "yet_another_real_lemma_name"]
    refused = {"tendsto_coe_tsum": long_neighbours,
               "tendsto_summable": long_neighbours,
               "Summable.tendsto": long_neighbours}
    message = refused_names_message(refused)

    assert len(message) <= 500
    assert message.endswith(
        "Take a real name from search_mathlib or search_via_lsp, "
        "or prove that step without it.")
    # every backticked token is a whole name: no neighbour is cut in half
    whole = set(refused) | {item for near in refused.values() for item in near}
    for token in re.findall(r"`([^`]*)`", message):
        assert token in whole, token
    assert message.count("`") % 2 == 0
    # the bound holds whatever the neighbours
    assert len(refused_names_message(refused, limit=300)) <= 300


# ── the session keeps the refusals ──────────────────────────────────────────

def test_state_keeps_a_refusal_and_its_neighbours():
    state = ProofState(theorem_statement="test")

    state.note_absent_lemma(" tendsto_coe_tsum ", NEIGHBOURS)
    state.note_absent_lemma("tendsto_coe_tsum", [])
    state.note_absent_lemma("Summable.tendsto")
    state.note_absent_lemma("", NEIGHBOURS)
    state.note_absent_lemma(None)

    assert state.absent_lemma_names == {
        "tendsto_coe_tsum": list(NEIGHBOURS), "Summable.tendsto": []}


def test_state_refreshes_neighbours_without_erasing_them():
    """The policy of ``note_absent_lemma``: a refusal without neighbours is
    recorded; later neighbours fill and refresh the list, never erase it."""
    state = ProofState(theorem_statement="test")

    state.note_absent_lemma("tendsto_coe_tsum")
    assert state.absent_lemma_names == {"tendsto_coe_tsum": []}
    state.note_absent_lemma("tendsto_coe_tsum", NEIGHBOURS)
    assert state.absent_lemma_names == {
        "tendsto_coe_tsum": list(NEIGHBOURS)}
    state.note_absent_lemma("tendsto_coe_tsum", [])
    assert state.absent_lemma_names == {
        "tendsto_coe_tsum": list(NEIGHBOURS)}
    state.note_absent_lemma("tendsto_coe_tsum", ["fresh_neighbour"])
    assert state.absent_lemma_names == {
        "tendsto_coe_tsum": ["fresh_neighbour"]}


def test_admission_refusal_is_kept_and_nothing_else_is(tmp_path, monkeypatch):
    """Only the exact oracle's ``not_in_environment`` is kept: an
    ``invalid_identifier`` verdict says nothing of the environment."""
    decisions = {
        "tendsto_coe_tsum": {
            "admitted": False, "reason": "not_in_environment",
            "neighbors": list(NEIGHBOURS), "suggestions": []},
        "a b": {"admitted": False, "reason": "invalid_identifier"},
    }
    monkeypatch.setattr(prover_tools, "admit_discovered_lemma",
                        lambda name, filepath: dict(decisions[name],
                                                    name=name))
    state = ProofState(theorem_statement="test")
    search = prover_tools.SearchTools(
        state, str(tmp_path / "Target.lean"),
        kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))

    for name in decisions:
        answer = search.add_discovered_lemma(name)
        assert '"admitted": false' in answer

    assert state.absent_lemma_names == {
        "tendsto_coe_tsum": list(NEIGHBOURS)}


# ── the verifier refuses before the build ────────────────────────────────────

class _Trace:
    """A trace that keeps every entry in memory."""

    def __init__(self):
        self.entries = []

    def log(self, agent, role, content, duration_s=0, tool_name=None,
            tool_args=None, tool_result=None, **kwargs):
        self.entries.append({"agent": agent, "role": role,
                             "content": content, "tool_name": tool_name,
                             "tool_result": tool_result})

    def of_role(self, role):
        return [entry for entry in self.entries if entry["role"] == role]


class _Verifier:
    """Stands in for ``verify_sorry_replacement``: counts the builds."""

    def __init__(self):
        self.builds = 0

    def __call__(self, **kwargs):
        self.builds += 1
        return {"success": False, "errors": REJECTED_TEXT,
                "error_type": "unsolved_goals"}


def _run_handle(executor, msg):
    """Drive one ``handle`` call with a mock workflow context."""
    ctx = AsyncMock()
    ctx.yield_output = AsyncMock()
    ctx.send_message = AsyncMock()
    asyncio.run(executor.handle(msg, ctx))
    return ctx


def _lake(tmp_path):
    """A lake holding the target file alone (once created, the caller may
    add files to it). Its root is the only place the tests let the
    project's sources be read from: without a lakefile the root falls back
    two levels up, which the whole test session shares."""
    lake = tmp_path / "lake"
    lake.mkdir(exist_ok=True)
    (lake / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\n\npackage "t"\n', encoding="utf-8")
    return lake


def _verify_executor(tmp_path, state, trace=None, has_director=False,
                     source=UNPROVED_FILE, sorry_line=3):
    lake = _lake(tmp_path)
    fake = lake / "Target.lean"
    fake.write_text(source, encoding="utf-8")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=sorry_line, indentation=2, indent_str="  ",
        full_file=source, goal_state="True",
    )
    return VerifyExecutor(sorry_context=sctx, imports="", state=state,
                          trace=trace, has_director=has_director)


def _replay(tmp_path, monkeypatch, index):
    """Submission ``index`` of the trace through the verifier, with the
    refusals on record at that time."""
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.absent_lemma_names = refused_before(index)
    msg = ProofMessage(content="Tactic soumise.", tactic=ATTEMPTS[index],
                       sorry_count=1)
    ctx = _run_handle(_verify_executor(tmp_path, state), msg)
    return verifier, state, msg, ctx


def test_attempt_two_is_refused_without_a_build(tmp_path, monkeypatch):
    verifier, state, msg, ctx = _replay(tmp_path, monkeypatch, 1)

    assert verifier.builds == 0
    assert msg.proof_found is False
    assert msg.error_type == ABSENT_IDENTIFIER_TYPE
    assert "`tendsto_coe_tsum`" in msg.error
    assert msg.next_agent == "critic"
    assert msg.absent_identifiers == ["tendsto_coe_tsum"]
    assert state.last_error == msg.error
    ctx.send_message.assert_awaited_once()
    ctx.yield_output.assert_not_awaited()


def test_attempt_three_is_refused_without_a_build(tmp_path, monkeypatch):
    verifier, state, msg, ctx = _replay(tmp_path, monkeypatch, 2)

    assert verifier.builds == 0
    assert msg.error_type == ABSENT_IDENTIFIER_TYPE
    assert "`tendsto_summable`" in msg.error
    assert "`tendsto_coe_tsum`" not in msg.error
    assert msg.next_agent == "critic"
    assert msg.absent_identifiers == ["tendsto_summable"]
    ctx.send_message.assert_awaited_once()


def test_the_saved_builds_are_the_verifier_s_measured_time():
    """On the trace as recorded: submissions 2 and 3, 143.13 s of verifier;
    with the full oracle from the start (#31915), the three, 193.18 s."""
    assert round(VERIFIER_SECONDS[1] + VERIFIER_SECONDS[2], 2) == 143.13
    assert round(sum(VERIFIER_SECONDS), 2) == 193.18


def test_attempt_one_goes_to_the_build_on_the_trace_as_recorded(
        tmp_path, monkeypatch):
    verifier, state, msg, ctx = _replay(tmp_path, monkeypatch, 0)

    assert verifier.builds == 1
    assert msg.error_type == "unsolved_goals"
    assert msg.error == REJECTED_TEXT
    assert msg.absent_identifiers is None
    ctx.send_message.assert_awaited_once()


def test_attempt_one_is_refused_with_the_full_oracle(tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_summable")
    executor = _verify_executor(tmp_path, state)
    msg = ProofMessage(content="x", tactic=ATTEMPT_1, sorry_count=1)

    _run_handle(executor, msg)

    assert verifier.builds == 0
    assert msg.error_type == ABSENT_IDENTIFIER_TYPE


def test_the_refusal_carries_the_nearest_real_names(tmp_path, monkeypatch):
    """``msg.error`` is cut at 500 characters: the names and their
    neighbours come first, and reach the next agent whole."""
    import prover.lean_utils as lu

    monkeypatch.setattr(lu, "verify_sorry_replacement", _Verifier())
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_coe_tsum", NEIGHBOURS)
    state.note_absent_lemma("tendsto_summable", NEIGHBOURS)
    msg = ProofMessage(content="x", tactic=ATTEMPT_2.replace(
        "tendsto_coe_tsum", "tendsto_summable") + "\nexact tendsto_coe_tsum",
        sorry_count=1)

    _run_handle(_verify_executor(tmp_path, state), msg)

    assert msg.error.startswith("ABSENT IDENTIFIER (no build was run)")
    for text in ("`tendsto_summable`", "`tendsto_coe_tsum`",
                 "`tendsto_summable` -> real names nearest to it: "
                 "`Summable.tendsto_sum_tsum_nat`",
                 "`tendsto_coe_tsum` -> real names nearest to it: "
                 "`Summable.tendsto_sum_tsum_nat`"):
        assert text in msg.error, text


def test_a_tactic_naming_only_held_names_goes_to_the_build(
        tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_summable", NEIGHBOURS)
    executor = _verify_executor(tmp_path, state)

    for tactic in ("rw [mul_comm, tsum_mul_left]",
                   "have tendsto_summable : T := h0\nexact tendsto_summable",
                   "exact tendsto_summable'"):
        msg = ProofMessage(content="x", tactic=tactic, sorry_count=1)
        _run_handle(executor, msg)
        assert msg.error_type == "unsolved_goals", tactic

    assert verifier.builds == 3


def test_a_hypothesis_of_the_context_is_not_a_missing_lemma(
        tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.available_hypotheses = ["δ : ℝ", "h_sum : Summable (fun k => δ ^ k)"]
    state.note_absent_lemma("h_sum")
    msg = ProofMessage(content="x", tactic="exact h_sum", sorry_count=1)

    _run_handle(_verify_executor(tmp_path, state), msg)

    assert verifier.builds == 1
    assert msg.error_type == "unsolved_goals"


def test_a_second_name_of_a_binder_list_reaches_the_build(
        tmp_path, monkeypatch):
    """Goal ``True → True → True``, ``h_sum`` refused in session: ``intro h
    h_sum; exact h_sum`` binds ``h_sum`` itself and must reach the verifier.
    It was refused while ``_BINDER_RE`` captured only the first name of the
    list; the second name of ``obtain ⟨h, h_sum⟩`` is the same defect."""
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="True → True → True")
    state.note_absent_lemma("h_sum")
    executor = _verify_executor(tmp_path, state)
    before = verifier.builds

    for tactic in ("intro h h_sum; exact h_sum",
                   "intro h h_sum\nexact h_sum",
                   "obtain ⟨h, h_sum⟩ := ⟨trivial, trivial⟩; exact h_sum"):
        msg = ProofMessage(content="x", tactic=tactic, sorry_count=1)
        _run_handle(executor, msg)
        assert verifier.builds == before + 1, tactic
        before = verifier.builds
        assert msg.error_type == "unsolved_goals", tactic


def test_a_name_used_after_the_binder_list_is_still_refused(
        tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="True → True → True")
    state.note_absent_lemma("h_sum")
    msg = ProofMessage(content="x", tactic="intro h; exact h_sum",
                       sorry_count=1)

    _run_handle(_verify_executor(tmp_path, state), msg)

    assert verifier.builds == 0
    assert msg.error_type == ABSENT_IDENTIFIER_TYPE
    assert "`h_sum`" in msg.error


def test_no_build_means_no_build_fail(tmp_path, monkeypatch):
    """The refusal counts for the no-progress bound only."""
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    trace = _Trace()
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_coe_tsum")
    executor = _verify_executor(tmp_path, state, trace=trace)
    counters = ("_consecutive_build_fails", "_total_fails",
                "_cumulative_fails", "_consecutive_sorry_rejections")
    msg = ProofMessage(content="x", tactic=ATTEMPT_2, sorry_count=1)

    _run_handle(executor, msg)

    assert verifier.builds == 0
    assert [getattr(executor, name) for name in counters] == [0, 0, 0, 0]
    assert executor._consecutive_noprogress == 1
    assert [entry["content"] for entry in trace.of_role(
        "absent_identifier_gate")] == [
        "refused before build: tendsto_coe_tsum -> no near name"]
    verify = trace.of_role("verify")
    assert len(verify) == 1
    assert verify[0]["tool_name"] == "absent_identifier_gate"
    assert verify[0]["tool_result"] == (
        "success=False, error_type=absent_identifier, no_build=True")


def test_a_failed_check_of_the_names_falls_through_to_the_build(
        tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    trace = _Trace()
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_summable")
    executor = _verify_executor(tmp_path, state, trace=trace)

    def broken(_tactic):
        raise RuntimeError("oracle unreadable")

    executor._refused_names = broken
    msg = ProofMessage(content="x", tactic=ATTEMPT_1, sorry_count=1)
    _run_handle(executor, msg)

    assert verifier.builds == 1
    assert msg.error_type == "unsolved_goals"
    assert len(trace.of_role("absent_identifier_gate_error")) == 1


def test_without_a_shared_state_nothing_is_refused(tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    msg = ProofMessage(content="x", tactic=ATTEMPT_2, sorry_count=1)

    _run_handle(_verify_executor(tmp_path, None), msg)

    assert verifier.builds == 1
    assert msg.error_type == "unsolved_goals"


def test_a_refused_decomposition_is_not_taken_for_progress(
        tmp_path, monkeypatch):
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_coe_tsum")
    tactic = ("have htend : T := by\n"
              "  exact tendsto_coe_tsum hsum\n"
              "convert htend using 1")
    msg = ProofMessage(content="x", tactic=tactic, sorry_count=0,
                       is_decomposition=True)

    _run_handle(_verify_executor(tmp_path, state), msg)

    assert verifier.builds == 0
    assert msg.error_type == ABSENT_IDENTIFIER_TYPE
    assert msg.next_agent == "critic"
    assert "Decomposition" not in msg.error


def test_three_refusals_without_a_director_ask_the_coordinator_first(
        tmp_path, monkeypatch):
    """#30707 : sur une suite d'echecs de build, ce seuil (3) precede F1 (5),
    et les deux compteurs montent de pair sur le meme echec. Sans Director, la
    session rendait la main SANS que le plan d'attaque (quatre etapes, prises
    au demarrage) ait jamais ete revise. Elle demande une revision au
    Coordinateur -- une fois par episode -- puis rend la main."""
    import prover.lean_utils as lu

    monkeypatch.setattr(lu, "verify_sorry_replacement", _Verifier())
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_coe_tsum")
    executor = _verify_executor(tmp_path, state)
    msg = ProofMessage(content="x", tactic=ATTEMPT_2, sorry_count=1)

    ctx = _run_handle(executor, msg)
    assert msg.next_agent == "critic"
    ctx = _run_handle(executor, msg)
    assert msg.next_agent == "critic"

    ctx = _run_handle(executor, msg)
    assert "[P1 no-progress -> Coordinator] 3 consecutive" in msg.error
    assert msg.next_agent == "coordinator"
    assert executor._consecutive_noprogress == 0
    ctx.send_message.assert_awaited_once()
    ctx.yield_output.assert_not_awaited()

    # Episode suivant : la main est rendue quand le plan a deja ete revise.
    for _ in range(2):
        _run_handle(executor, msg)
        assert msg.next_agent == "critic"
    ctx = _run_handle(executor, msg)
    assert "[P1 no-progress] 3 consecutive iterations" in msg.error
    ctx.yield_output.assert_awaited_once()
    ctx.send_message.assert_not_awaited()


def test_three_refusals_with_a_director_route_to_it(tmp_path, monkeypatch):
    import prover.lean_utils as lu

    monkeypatch.setattr(lu, "verify_sorry_replacement", _Verifier())
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_coe_tsum")
    executor = _verify_executor(tmp_path, state, has_director=True)
    msg = ProofMessage(content="x", tactic=ATTEMPT_2, sorry_count=1)

    for _ in range(2):
        _run_handle(executor, msg)
        assert msg.next_agent == "critic"
    _run_handle(executor, msg)

    assert msg.next_agent == "director"
    assert "[P1 no-progress -> Director] 3 consecutive" in msg.error


def test_every_rejected_verification_is_in_the_trace(tmp_path, monkeypatch):
    """The trace of pass 34 ended on ``p1_noprogress_yield``. Since #30707
    the third rejection is handed to the Coordinator (a plan revision) and
    the hand-back happens on the next stall."""
    import prover.lean_utils as lu

    monkeypatch.setattr(lu, "verify_sorry_replacement", _Verifier())
    trace = _Trace()
    executor = _verify_executor(tmp_path, ProofState(theorem_statement="t"),
                                 trace=trace)

    for tactic in ATTEMPTS + ATTEMPTS + (ATTEMPTS[0],):
        msg = ProofMessage(content="x", tactic=tactic, sorry_count=1)
        ctx = _run_handle(executor, msg)

    verify = trace.of_role("verify")
    assert len(verify) == 7
    assert [entry["tool_name"] for entry in verify] == [
        "verify_sorry_replacement"] * 7
    assert verify[2]["tool_result"] == (
        "success=False, error_type=unsolved_goals")
    assert verify[6]["tool_result"] == (
        "success=False, error_type=unsolved_goals, yielded=True")
    assert len(trace.of_role("p1_noprogress_coordinator")) == 1
    assert trace.of_role("f1_escalation_coordinator") == []
    assert trace.of_role("p1_noprogress_yield")[0]["content"] == (
        "consecutive_noprogress=3, no Director available, yielding")
    assert "[P1 no-progress] 3 consecutive iterations" in msg.error
    ctx.yield_output.assert_awaited_once()
    ctx.send_message.assert_not_awaited()


def test_a_build_failure_keeps_its_trace_entry_unchanged(tmp_path, monkeypatch):
    import prover.lean_utils as lu

    monkeypatch.setattr(lu, "verify_sorry_replacement", _Verifier())
    trace = _Trace()
    executor = _verify_executor(tmp_path, None, trace=trace)
    msg = ProofMessage(content="x", tactic=ATTEMPT_1, sorry_count=1)

    _run_handle(executor, msg)

    verify = trace.of_role("verify")
    assert len(verify) == 1
    assert verify[0]["tool_name"] == "verify_sorry_replacement"
    assert verify[0]["tool_result"] == "success=False, error_type=unsolved_goals"
    assert trace.of_role("absent_identifier_gate") == []


# ── the exception: a name the project's sources write ────────────────────────

PRIVATE_LEMMA_FILE = (
    "import Mathlib.Tactic\n"
    "private lemma tendsto_summable : True := trivial\n"
    "theorem t : True := by\n"
    "  sorry\n")
SIBLING_FILE = (
    "import Mathlib.Tactic\n"
    "/- tendsto_coe_tsum, quoted in a doc comment -/\n"
    "structure Game where\n"
    "  tendsto_summable : Nat\n")


def test_sources_answer_the_names_the_project_writes(tmp_path):
    lake = _lake(tmp_path)
    (lake / "Game").mkdir()
    target = lake / "Game" / "Panel.lean"
    target.write_text("import A\ntheorem t : True := trivial\n",
                      encoding="utf-8")
    (lake / "Game" / "Other.lean").write_text(
        "-- Summable.tendsto, in a line comment\n"
        "def tendsto_summable' := 0\n"
        "def Mytendsto_summable := 0\n"
        "def tendsto_summable! := 0\n"
        "abbrev Tendsto_summable := Nat\n", encoding="utf-8")

    # ``tendsto_summable'``, ``Mytendsto_summable`` and
    # ``tendsto_summable!`` are other names; a line comment is no
    # declaration.
    assert names_in_project_sources(
        ["tendsto_summable", "Summable.tendsto"], str(target)) == set()
    assert names_in_project_sources(
        ["tendsto_summable'", "Mytendsto_summable"], str(target)) == {
            "tendsto_summable'", "Mytendsto_summable"}

    (lake / "Game" / "Fields.lean").write_text(SIBLING_FILE, encoding="utf-8")

    # A structure field is a projection: a declaration the environment
    # holds under that name. The doc comment that quotes
    # ``tendsto_coe_tsum`` is not one.
    assert names_in_project_sources(
        ["tendsto_summable", "Summable.tendsto", "tendsto_coe_tsum"],
        str(target)) == {"tendsto_summable"}


def test_the_target_file_is_read_even_without_a_lake(tmp_path):
    target = tmp_path / "loose" / "Target.lean"  # no lakefile: no lake
    target.parent.mkdir()
    target.write_text(PRIVATE_LEMMA_FILE, encoding="utf-8")

    assert names_in_project_sources(["tendsto_summable", "h_lim"],
                                    str(target)) == {"tendsto_summable"}


def test_an_underscored_target_file_is_still_read(tmp_path):
    lake = _lake(tmp_path)
    target = lake / "_Panel.lean"  # own_lean_files leaves it out
    target.write_text(SIBLING_FILE, encoding="utf-8")

    assert names_in_project_sources(["tendsto_coe_tsum"], str(target)) == set()
    target.write_text("def tendsto_coe_tsum := 0\n", encoding="utf-8")
    assert names_in_project_sources(["tendsto_coe_tsum"], str(target)) == {
        "tendsto_coe_tsum"}


def test_an_unreadable_source_refuses_nothing(tmp_path):
    """An absence that could not be measured is not an absence."""
    lake = _lake(tmp_path)
    target = lake / "Target.lean"
    target.write_text(UNPROVED_FILE, encoding="utf-8")

    assert names_in_project_sources(["tendsto_summable"], str(target)) == set()
    (lake / "Broken.lean").write_bytes(b"def x := '\xff\xfe'\n")
    assert names_in_project_sources(["tendsto_summable"], str(target)) == {
        "tendsto_summable"}
    assert names_in_project_sources(["tendsto_summable"],
                                    str(lake / "Missing.lean")) == {
        "tendsto_summable"}
    assert names_in_project_sources([], "") == set()
    assert names_in_project_sources(["", None], "") == set()


def test_a_private_lemma_of_the_target_file_goes_to_the_build(
        tmp_path, monkeypatch):
    """Lean holds a ``private`` name mangled (``_private.M.0.name``): the
    oracle refuses the short name, and the file that declares it can still
    use it."""
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_summable")
    executor = _verify_executor(tmp_path, state, source=PRIVATE_LEMMA_FILE,
                                sorry_line=4)
    msg = ProofMessage(content="x", tactic="exact tendsto_summable",
                       sorry_count=1)

    _run_handle(executor, msg)

    assert verifier.builds == 1
    assert msg.error_type == "unsolved_goals"
    assert msg.absent_identifiers is None


def test_a_projection_of_a_sibling_file_goes_to_the_build(
        tmp_path, monkeypatch):
    """``scan_local_declarations`` reads no projection and no instance, so
    such a name of the project reaches the oracle unconfirmed."""
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_summable")
    executor = _verify_executor(tmp_path, state)
    (tmp_path / "lake" / "Fields.lean").write_text(SIBLING_FILE,
                                                   encoding="utf-8")
    msg = ProofMessage(content="x", tactic="exact game.tendsto_summable",
                       sorry_count=1)

    _run_handle(executor, msg)

    assert verifier.builds == 1
    assert msg.error_type == "unsolved_goals"


def test_a_name_the_sources_only_quote_is_still_refused(
        tmp_path, monkeypatch):
    """``tendsto_coe_tsum`` is written in the lake, in a doc comment."""
    import prover.lean_utils as lu

    verifier = _Verifier()
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    trace = _Trace()
    state = ProofState(theorem_statement="test")
    state.note_absent_lemma("tendsto_coe_tsum")
    executor = _verify_executor(tmp_path, state, trace=trace)
    (tmp_path / "lake" / "Fields.lean").write_text(SIBLING_FILE,
                                                   encoding="utf-8")
    msg = ProofMessage(content="x", tactic=ATTEMPT_2, sorry_count=1)

    _run_handle(executor, msg)

    assert verifier.builds == 0
    assert msg.error_type == ABSENT_IDENTIFIER_TYPE
    assert msg.absent_identifiers == ["tendsto_coe_tsum"]
    assert trace.of_role("absent_identifier_gate")[0]["content"] == (
        "refused before build: tendsto_coe_tsum -> no near name")
