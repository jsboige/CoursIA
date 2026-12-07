"""Verifier verdict must reach the LLM agents downstream (Epic #1453, pass 29).

Founder trace (2026-12-06, spans ``multi_custom_Panel_L67_local_1796520473``):
``VerifyExecutor`` rejected both submissions with ``unsolved_goals`` and
forwarded the message with ``msg.content`` untouched -- still the TacticAgent's
own claim "The proof compiles successfully". Agents are run on ``msg.content``
only, and the Critic's ``get_proof_state`` answered ``last_error: null``: five
designations to the Coordinator ("P2 est prouvé"), zero verdict fed back, then
the iteration cap.

These tests pin the decision offline (agent and verifier mocked, no lake).
"""
from __future__ import annotations

import asyncio
import sys
from pathlib import Path
from unittest.mock import AsyncMock, MagicMock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from prover.state import ProofState, SorryContext  # noqa: E402
from prover.workflow import (  # noqa: E402
    HARNESS_FEEDBACK_MARKER,
    AgentExecutor,
    ProofMessage,
    ProofWorkflowBuilder,
    VerifyExecutor,
)

REJECTED_TEXT = (
    "Tactic left UNSOLVED GOALS. The tactic at line 67 executed but did not "
    "close all goals."
)
UNPROVED_FILE = "import Mathlib.Tactic\ntheorem t : True := by\n  sorry\n"


def _run_handle(executor, msg):
    """Drive one ``handle`` call with a mock workflow context."""
    ctx = AsyncMock()
    ctx.yield_output = AsyncMock()
    ctx.send_message = AsyncMock()
    asyncio.run(executor.handle(msg, ctx))
    return ctx


def _agent_executor(name="CriticAgent", reply="routed"):
    agent = MagicMock()
    agent.name = name
    agent.run = AsyncMock(return_value=MagicMock(
        messages=[MagicMock(text=reply)]
    ))
    return agent, AgentExecutor(agent)


def _rejected_message(**overrides):
    fields = dict(
        content="The proof compiles successfully.",
        tactic="rw [div_le_div_iff]",
        error=REJECTED_TEXT,
        error_type="unsolved_goals",
        next_agent="critic",
    )
    fields.update(overrides)
    return ProofMessage(**fields)


def test_verdict_prepended_to_content_of_downstream_agent():
    """A rejected submission is announced to the agent that runs next."""
    agent, executor = _agent_executor("CriticAgent")
    _run_handle(executor, _rejected_message())

    content = agent.run.call_args[0][0]
    assert content.startswith(HARNESS_FEEDBACK_MARKER), content[:200]
    assert "error_type=unsolved_goals" in content
    assert REJECTED_TEXT in content
    # The agent's own claim survives below the verdict, clearly labelled.
    assert "The proof compiles successfully." in content
    assert content.index(REJECTED_TEXT) < content.index(
        "The proof compiles successfully.")


def test_verdict_reaches_the_tactician_on_the_backedge():
    """The Critic's paraphrase is not the only carrier: ``next_agent=tactic``
    hands the message straight back to the author of the rejected tactic."""
    agent, executor = _agent_executor("TacticAgent", reply="retrying")
    _run_handle(executor, _rejected_message(next_agent="tactic"))

    content = agent.run.call_args[0][0]
    assert content.startswith(HARNESS_FEEDBACK_MARKER), content[:200]


def test_no_verdict_header_without_error():
    """A fresh message carries no header (session start, first hop)."""
    agent, executor = _agent_executor("CoordinatorAgent")
    _run_handle(executor, ProofMessage(content="Prouve le sorry."))

    content = agent.run.call_args[0][0]
    assert HARNESS_FEEDBACK_MARKER not in content
    assert content == "Prouve le sorry."


def test_verdict_comes_before_the_attack_plan():
    """Order pin: verdict, then absent-identifier warning, then plan."""
    agent, executor = _agent_executor("TacticAgent")
    _run_handle(executor, _rejected_message(
        plan=["step1: intro x"],
        absent_identifiers=["Mathlib.no_such_lemma"],
    ))

    content = agent.run.call_args[0][0]
    assert content.index(HARNESS_FEEDBACK_MARKER) < content.index(
        "ABSENT IDENTIFIERS") < content.index("PLAN D'ATTAQUE")


def _patch_rejection(monkeypatch, error_text=REJECTED_TEXT):
    """The probe rejects the tactic without touching a lake."""
    import prover.lean_utils as lu

    monkeypatch.setattr(
        lu, "verify_sorry_replacement",
        lambda **k: {"success": False, "errors": error_text,
                     "error_type": "unsolved_goals"},
    )


def _verify_executor(tmp_path, state=None):
    fake = tmp_path / "Target.lean"
    fake.write_text(UNPROVED_FILE, encoding="utf-8")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=3, indentation=2, indent_str="  ",
        full_file=UNPROVED_FILE, goal_state="True",
    )
    return VerifyExecutor(sorry_context=sctx, imports="", state=state)


def test_verify_executor_mirrors_verdict_into_state(tmp_path, monkeypatch):
    """``get_proof_state`` must agree with the message: ``last_error`` holds
    the rejection, not the ``None`` written at submission time."""
    _patch_rejection(monkeypatch)
    state = ProofState(theorem_statement="test")
    state.add_tactic_attempt("rw [div_le_div_iff]", success=False, error=None)
    assert state.last_error is None  # the state the Critic used to read

    msg = ProofMessage(content="The proof compiles successfully.",
                       tactic="rw [div_le_div_iff]", sorry_count=1)
    ctx = _run_handle(_verify_executor(tmp_path, state=state), msg)

    assert msg.proof_found is False
    assert state.last_error == REJECTED_TEXT
    assert state.get_state_snapshot()["last_error"] == REJECTED_TEXT
    assert msg.next_agent == "critic"
    ctx.send_message.assert_awaited_once()


def test_verify_executor_keeps_working_without_state(tmp_path, monkeypatch):
    """``state`` stays optional: direct constructions (tests) are unaffected."""
    _patch_rejection(monkeypatch)
    msg = ProofMessage(content="x", tactic="rw [div_le_div_iff]",
                       sorry_count=1)
    ctx = _run_handle(_verify_executor(tmp_path, state=None), msg)

    assert msg.error == REJECTED_TEXT
    assert msg.error_type == "unsolved_goals"
    ctx.send_message.assert_awaited_once()


def test_workflow_builder_hands_state_to_verify_executor():
    """The graph wires the shared state into the verifier; without this the
    mirror would stay inert in real runs."""
    state = ProofState(theorem_statement="test")
    sorry_ctx = SorryContext(filepath="fake.lean", sorry_line=1, indentation=0)
    mock_agents = [MagicMock(name=f"agent_{i}") for i in range(4)]
    for a in mock_agents:
        a.name = f"Agent_{a._mock_name}"

    builder = ProofWorkflowBuilder(*mock_agents, sorry_ctx, "", state=state)

    assert builder._verify._state is state
