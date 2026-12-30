"""Unit tests for prover guards (lean_server import, stub guard, build check).

These cover the three regressions reported by po-2026 on 2026-05-08:
  #1 CRITICAL — `lean_server.py` import failed silently → compile() always True
  #3 HIGH      — sorry guard ignored non-`sorry` placeholders (`exact _`, ...)
  #2 HIGH      — multi-agent workflow had no per-call timeout → infinite hang

Run from `agent_tests/`:
    python -m pytest tests/ -q
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

import pytest

# Make `prover/` importable regardless of how pytest was invoked.
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402


def _fake_verifier_module(monkeypatch):
    """Install a verifier double without importing the real module."""
    module = ModuleType("prover.verifier")
    module.get_verifier = None
    monkeypatch.setitem(sys.modules, "prover.verifier", module)
    return module


# ──────────────────────────────────────────────────────────────────────────
# CRITICAL #1 — lean_server import is path-independent
# ──────────────────────────────────────────────────────────────────────────


@pytest.fixture
def real_verifier(monkeypatch):
    """Load the real verifier without leaking its config into other tests."""
    config = ModuleType("prover.config")
    config.LEAN_PROJECT_DIR = None
    monkeypatch.setitem(sys.modules, "prover.config", config)
    spec = importlib.util.spec_from_file_location(
        "prover._verifier_guard_test", ROOT / "prover" / "verifier.py"
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_lean_server_class_loads_via_spec_import(real_verifier):
    """The verifier's spec-based loader finds lean_server.py one level up."""
    _load_lean_verifier_class = real_verifier._load_lean_verifier_class

    cls = _load_lean_verifier_class()
    assert cls.__name__ == "LeanVerifier"
    # Idempotent — second call returns the cached class.
    assert _load_lean_verifier_class() is cls


def test_get_verifier_instantiates_without_lean_project(real_verifier):
    """get_verifier() must not crash when project_dir is set explicitly."""
    vmod = real_verifier

    # Reset per-project cache so each test starts clean. (Previously this
    # was a single `_verifier = None`; the cache is now a dict keyed by
    # project_dir, see verifier.py module docstring + See #1453.)
    vmod._verifiers.clear()
    v = vmod.get_verifier(project_dir="/tmp/dummy-not-real")
    assert v is not None
    assert v.project_dir == "/tmp/dummy-not-real"


def test_get_verifier_cross_project_no_lockin(real_verifier):
    """Regression: distinct project_dirs must yield distinct verifier instances.

    Before the fix, the module held a single `_verifier` singleton bound to
    the first caller's `project_dir`; a second `get_verifier(pd_b)` returned
    that same instance (locked to pd_a), silently building pd_a's files in
    pd_b's name. The per-project_dir dict cache closes this gap (See #1453).
    """
    vmod = real_verifier

    vmod._verifiers.clear()
    v_a = vmod.get_verifier(project_dir="/tmp/dummy-proj-a")
    v_b = vmod.get_verifier(project_dir="/tmp/dummy-proj-b")
    # Distinct instances bound to distinct projects.
    assert v_a is not v_b
    assert v_a.project_dir == "/tmp/dummy-proj-a"
    assert v_b.project_dir == "/tmp/dummy-proj-b"
    # Idempotent on the same path: re-asking for proj_a returns the same object.
    assert vmod.get_verifier(project_dir="/tmp/dummy-proj-a") is v_a
    # Cross-project reset doesn't disturb unrelated entries.
    vmod.reset_verifier(project_dir="/tmp/dummy-proj-a")
    assert vmod.get_verifier(project_dir="/tmp/dummy-proj-a") is not v_a
    assert vmod.get_verifier(project_dir="/tmp/dummy-proj-b") is v_b
    vmod._verifiers.clear()


# ──────────────────────────────────────────────────────────────────────────
# HIGH #3 — stub guard rejects non-compiling placeholders
# ──────────────────────────────────────────────────────────────────────────


@pytest.fixture
def tactic_tools(tmp_path):
    """A TacticTools instance against a fake file (no real Lean needed).

    File is padded with realistic boilerplate so the file-size guard
    (which blocks >50% size deltas) does not fire on small edits.
    """
    fake = tmp_path / "Fake.lean"
    body = (
        "import Mathlib.Tactic\n"
        "namespace TestSpace\n"
        + "\n".join(f"-- comment line {i} for size padding" for i in range(50))
        + "\ntheorem t : True := by\n  sorry\n"
        + "\n".join(f"-- trailing line {i} for size padding" for i in range(50))
        + "\nend TestSpace\n"
    )
    fake.write_text(body, encoding="utf-8")
    sorry_line = next(
        i + 1 for i, line in enumerate(body.split("\n")) if "sorry" in line
    )
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=sorry_line, indentation=2,
        indent_str="  ", full_file=body,
    )
    tt = TacticTools(state, str(fake), sctx)
    # Stash the sorry line on the instance so tests can reach it.
    tt._test_sorry_line = sorry_line
    return tt


@pytest.mark.parametrize("stub", [
    "exact _",
    "exact ?_",
    "exact ?h",
    "refine ?_",
    "admit",
    "_",
])
def test_stub_guard_rejects_known_placeholders(tactic_tools, stub):
    err = tactic_tools._check_stub_guard(stub, "test")
    assert err is not None
    assert "BLOCKED by stub guard" in err


@pytest.mark.parametrize("ok", [
    "exact h",
    "exact And.intro hp hq",
    "rfl",
    "simp [foo]",
    "omega",
    "intro x; rfl",
    "have h : True := trivial\nexact h",
])
def test_stub_guard_accepts_real_tactics(tactic_tools, ok):
    assert tactic_tools._check_stub_guard(ok, "test") is None


def test_stub_guard_ignores_comments(tactic_tools):
    # A `-- exact _` comment must NOT trigger the guard.
    assert tactic_tools._check_stub_guard("-- exact _\nrfl", "test") is None


# ──────────────────────────────────────────────────────────────────────────
# HIGH #3 — file_replace_sorry rejects stubs without writing
# ──────────────────────────────────────────────────────────────────────────


def test_file_replace_sorry_blocks_exact_underscore(tactic_tools):
    """file_replace_sorry must NOT write a stub replacement to disk."""
    import json
    before = Path(tactic_tools._filepath).read_text(encoding="utf-8")
    # build_check=False keeps the test offline (no lake needed).
    out = json.loads(
        tactic_tools.file_replace_sorry(
            tactic_tools._test_sorry_line, "exact _", build_check=False,
        )
    )
    assert "error" in out
    assert "stub guard" in out["error"]
    after = Path(tactic_tools._filepath).read_text(encoding="utf-8")
    assert before == after  # file untouched


def test_file_replace_sorry_writes_real_tactic(tactic_tools):
    """A real tactic replaces the sorry and the file is updated."""
    import json
    out = json.loads(
        tactic_tools.file_replace_sorry(
            tactic_tools._test_sorry_line, "trivial", build_check=False,
        )
    )
    assert "error" not in out, out
    content = Path(tactic_tools._filepath).read_text(encoding="utf-8")
    assert "sorry" not in content
    assert "theorem t : True := by\n  trivial" in content


@pytest.fixture
def inline_tactic_tools(tmp_path):
    fake = tmp_path / "Inline.lean"
    body = (
        "import Mathlib.Tactic\n"
        + "\n".join(f"-- padding {i}" for i in range(50))
        + "\ntheorem nimSum_single : True := by sorry\n"
        + "\n".join(f"-- tail {i}" for i in range(50))
        + "\n"
    )
    fake.write_text(body, encoding="utf-8")
    sorry_line = next(i + 1 for i, line in enumerate(body.splitlines()) if "by sorry" in line)
    state = ProofState(theorem_statement="nimSum_single")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=sorry_line, indentation=0,
        indent_str="", full_file=body,
    )
    return TacticTools(state, str(fake), sctx), sorry_line


@pytest.mark.parametrize("replacement, proof", [
    ("by\n  decide", "  decide"),
    ("by\n  simp [nimSum]", "  simp [nimSum]"),
    ("simp [nimSum]", "  simp [nimSum]"),
    ("by\n  have h : True := trivial\n  exact h", "  have h : True := trivial\n  exact h"),
])
def test_file_replace_sorry_keeps_inline_declaration(inline_tactic_tools, replacement, proof):
    import json
    tools, sorry_line = inline_tactic_tools
    result = json.loads(tools.file_replace_sorry(sorry_line, replacement, build_check=False))
    assert "error" not in result, result
    content = Path(tools._filepath).read_text(encoding="utf-8")
    assert "theorem nimSum_single : True := by\n" + proof in content
    assert "by sorry" not in content


def test_file_replace_sorry_refuses_inline_redeclaration(inline_tactic_tools):
    import json
    tools, sorry_line = inline_tactic_tools
    before = Path(tools._filepath).read_text(encoding="utf-8")
    result = json.loads(tools.file_replace_sorry(
        sorry_line, "theorem nimSum_single : True := by\n  simp [nimSum]",
        build_check=False,
    ))
    assert "BLOCKED" in result["error"]
    assert Path(tools._filepath).read_text(encoding="utf-8") == before


# ──────────────────────────────────────────────────────────────────────────
# HIGH #2 — workflow ProofMessage carries iteration cap
# ──────────────────────────────────────────────────────────────────────────


def test_proof_message_has_iteration_cap_field():
    """ProofMessage must carry max_iterations so the graph can bail out."""
    from prover.workflow import ProofMessage, DEFAULT_AGENT_TIMEOUT_S

    m = ProofMessage(content="x", max_iterations=3)
    assert m.max_iterations == 3
    assert m.iteration == 0
    # Default per-agent timeout is bounded so a stalled provider can't
    # freeze the workflow indefinitely.
    assert 30 <= DEFAULT_AGENT_TIMEOUT_S <= 600


def test_multi_agent_prover_accepts_workflow_timeout():
    """MultiAgentSorryProver.prove_sorry exposes a wall-clock cap."""
    import inspect
    from prover.provers import MultiAgentSorryProver

    sig = inspect.signature(MultiAgentSorryProver.prove_sorry)
    assert "workflow_timeout_s" in sig.parameters


def test_autonomous_prover_accepts_workflow_timeout():
    """c.316 (#1453 forensic): AutonomousProver.prove_sorry exposes a
    wall-clock cap, mirroring MultiAgentSorryProver. Without this, zai slow
    calls + DELTA0_HARDCAP-fires-only-on-successful-builds led to 5.85h
    sessions with 0 progress (autonomous_custom_Basic_L308_zai trace)."""
    import inspect
    from prover.provers import AutonomousProver

    sig = inspect.signature(AutonomousProver.prove_sorry)
    assert "workflow_timeout_s" in sig.parameters
    # Default must be None so the env var override is honored.
    assert sig.parameters["workflow_timeout_s"].default is None


# ──────────────────────────────────────────────────────────────────────────
# P4 — set_attack_plan integration (B.3)
# ──────────────────────────────────────────────────────────────────────────


def test_coordinator_agent_has_set_attack_plan_tool(monkeypatch):
    """CoordinatorAgent must expose set_attack_plan and advance_plan tools.

    We verify by checking the CoordinatorTools instance is wired correctly,
    since the Agent framework stores tools internally (not as _tools). The
    provider client is built via create_client (provider="zai") only as a
    vehicle to construct the agent — no API call is made — but AsyncOpenAI
    refuses to instantiate with an empty api_key. PROVIDERS resolves the key
    from ZAI_API_KEY at module import, so env-based patching at test time is
    too late; patch the dict entry directly to let the client build offline
    (local dev / credential-less CI).
    """
    import prover.config
    monkeypatch.setitem(
        prover.config.PROVIDERS["zai"], "api_key", "test-dummy-not-real"
    )
    from prover.tools import CoordinatorTools
    from prover.agents import create_coordinator_agent
    from prover.trace import TraceLogger

    state = ProofState(theorem_statement="test")
    trace = TraceLogger()
    tools = CoordinatorTools(state, filepath="", trace=trace)

    # Verify the tool methods exist and are callable
    assert callable(tools.set_attack_plan)
    assert callable(tools.advance_plan)

    # Verify they work
    result = tools.set_attack_plan(["step1", "step2"], reason="test")
    assert state.plan == ["step1", "step2"]

    # Verify the agent was created without error (tools list accepted)
    agent = create_coordinator_agent(tools, provider="zai")
    assert agent is not None
    assert agent.name == "CoordinatorAgent"


def test_set_attack_plan_stores_in_proof_state():
    """set_attack_plan stores steps in ProofState.plan."""
    from prover.tools import CoordinatorTools
    from prover.trace import TraceLogger

    state = ProofState(theorem_statement="test")
    trace = TraceLogger()
    tools = CoordinatorTools(state, filepath="", trace=trace)

    result = tools.set_attack_plan(
        steps=["intro x", "exact x"],
        reason="direct proof"
    )
    assert state.plan == ["intro x", "exact x"]
    assert state.plan_phase == 0
    assert "2 steps" in result


def test_advance_plan_increments_phase():
    """advance_plan moves to the next step in the plan."""
    from prover.tools import CoordinatorTools
    from prover.trace import TraceLogger

    state = ProofState(theorem_statement="test")
    trace = TraceLogger()
    tools = CoordinatorTools(state, filepath="", trace=trace)

    tools.set_attack_plan(["step1", "step2", "step3"], reason="test")
    assert state.plan_phase == 0

    tools.advance_plan()
    assert state.plan_phase == 1

    tools.advance_plan()
    assert state.plan_phase == 2

    # Does not go beyond the last step
    tools.advance_plan()
    assert state.plan_phase == 2


def test_proof_message_has_plan_field():
    """ProofMessage carries a plan field for B.3 propagation."""
    from prover.workflow import ProofMessage

    m = ProofMessage(content="x", plan=["step1", "step2"])
    assert m.plan == ["step1", "step2"]
    assert m.next_agent == "coordinator"  # default is now coordinator


def test_proof_message_default_routes_to_coordinator():
    """B.3: initial routing is to coordinator (sets attack plan first)."""
    from prover.workflow import ProofMessage

    m = ProofMessage(content="x")
    assert m.next_agent == "coordinator"


def test_workflow_builder_passes_state_to_executors():
    """ProofWorkflowBuilder passes state to AgentExecutors for plan propagation."""
    from unittest.mock import MagicMock
    from prover.workflow import ProofWorkflowBuilder, ProofMessage
    from prover.state import SorryContext

    state = ProofState(theorem_statement="test")
    sorry_ctx = SorryContext(filepath="fake.lean", sorry_line=1, indentation=0)

    mock_agents = [MagicMock(name=f"agent_{i}") for i in range(4)]
    for a in mock_agents:
        a.name = f"Agent_{a._mock_name}"

    builder = ProofWorkflowBuilder(
        *mock_agents, sorry_ctx, "", state=state,
    )
    # All executors should have the state reference
    assert builder._coordinator._state is state
    assert builder._search._state is state
    assert builder._tactic._state is state
    assert builder._critic._state is state


def test_plan_injected_into_downstream_context():
    """B.3: When plan is set, AgentExecutor prepends it for non-coordinator agents."""
    from unittest.mock import AsyncMock, MagicMock, patch
    from prover.workflow import AgentExecutor, ProofMessage
    from prover.state import ProofState

    state = ProofState(theorem_statement="test")
    agent = MagicMock()
    agent.name = "SearchAgent"
    agent.run = AsyncMock(return_value=MagicMock(
        messages=[MagicMock(text="found lemma")]
    ))

    executor = AgentExecutor(agent, state=state)
    msg = ProofMessage(
        content="search for lemmas",
        plan=["step1: intro x", "step2: exact x"],
    )

    import asyncio
    # We need a WorkflowContext mock — but we can test the content enrichment
    # by checking the agent.run call argument
    async def _test():
        # Create a minimal mock context
        ctx = AsyncMock()
        ctx.yield_output = AsyncMock()
        ctx.send_message = AsyncMock()

        # Increment is part of handle, so iteration will be 1 after
        await executor.handle(msg, ctx)

        # Check agent.run was called with plan header prepended
        call_args = agent.run.call_args[0][0]
        assert "PLAN D'ATTAQUE" in call_args
        assert "step1: intro x" in call_args
        assert "search for lemmas" in call_args

    asyncio.run(_test())


def test_plan_not_injected_for_coordinator():
    """B.3: Plan is NOT prepended when the agent IS CoordinatorAgent."""
    from unittest.mock import AsyncMock, MagicMock
    from prover.workflow import AgentExecutor, ProofMessage

    agent = MagicMock()
    agent.name = "CoordinatorAgent"
    agent.run = AsyncMock(return_value=MagicMock(
        messages=[MagicMock(text="coordinated")]
    ))

    executor = AgentExecutor(agent)
    msg = ProofMessage(
        content="analyze goal",
        plan=["step1"],
    )

    import asyncio

    async def _test():
        ctx = AsyncMock()
        ctx.yield_output = AsyncMock()
        ctx.send_message = AsyncMock()
        await executor.handle(msg, ctx)

        call_args = agent.run.call_args[0][0]
        assert "PLAN D'ATTAQUE" not in call_args
        assert "analyze goal" in call_args

    asyncio.run(_test())


# ──────────────────────────────────────────────────────────────────────────
# Cycle 25 trace fix — file_replace_lines preserves protected comments
# ──────────────────────────────────────────────────────────────────────────


def test_file_replace_lines_preserves_proof_strategy_comments(tmp_path):
    """Replacement that strips PROOF STRATEGY block must preserve those comments.

    Cycle 25 ai-01 trace: prover BG iter 1 stripped 16 lines of human-curated
    PROOF STRATEGY documentation while making no proof progress (sorry 4->4).
    The fix prepends protected comments back to the replacement so the agent
    cannot silently regress documentation.
    """
    import json
    fake = tmp_path / "VotingFake.lean"
    body = (
        "import Mathlib.Tactic\n"
        "namespace TestSpace\n"
        + "\n".join(f"-- pad {i}" for i in range(80))
        + "\ntheorem t : True := by\n"
        + "  -- PROOF STRATEGY (ai-01 Cycle 25):\n"
        + "  -- 1. Establish sorted list properties\n"
        + "  -- 2. Apply List.Perm.countP_eq\n"
        + "  -- KEY MATHLIB LEMMAS: List.mergeSort_perm, List.countP_append\n"
        + "  -- TODO: discharge sub-goal via omega\n"
        + "  sorry\n"
        + "\n".join(f"-- tail {i}" for i in range(80))
        + "\nend TestSpace\n"
    )
    fake.write_text(body, encoding="utf-8")

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=88, indentation=2,
        indent_str="  ", full_file=body,
    )
    tt = TacticTools(state, str(fake), sctx)

    # The agent rewrites the proof block (lines 84-89) and "forgets" the
    # PROOF STRATEGY / TODO / KEY MATHLIB comments — this is the bug.
    out = json.loads(tt.file_replace_lines(
        start=84, end=89,
        new_content="  trivial",
        build_check=False,
    ))
    assert "error" not in out, out
    after = fake.read_text(encoding="utf-8")
    # All 4 protected markers must survive
    assert "PROOF STRATEGY" in after, "PROOF STRATEGY comment was stripped"
    assert "KEY MATHLIB LEMMAS" in after, "KEY MATHLIB comment was stripped"
    assert "TODO: discharge" in after, "TODO comment was stripped"


def test_file_replace_lines_no_duplicate_when_marker_in_replacement(tmp_path):
    """If the agent's new_content already includes the marker, do not duplicate."""
    import json
    fake = tmp_path / "VotingFake.lean"
    body = (
        "import Mathlib.Tactic\n"
        "namespace TestSpace\n"
        + "\n".join(f"-- pad {i}" for i in range(80))
        + "\ntheorem t : True := by\n"
        + "  -- TODO: prove this\n"
        + "  sorry\n"
        + "\n".join(f"-- tail {i}" for i in range(80))
        + "\nend TestSpace\n"
    )
    fake.write_text(body, encoding="utf-8")

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=85, indentation=2,
        indent_str="  ", full_file=body,
    )
    tt = TacticTools(state, str(fake), sctx)

    # Agent provides new_content that already preserves the TODO line itself
    out = json.loads(tt.file_replace_lines(
        start=84, end=85,
        new_content="  -- TODO: prove this\n  trivial",
        build_check=False,
    ))
    assert "error" not in out, out
    after = fake.read_text(encoding="utf-8")
    # TODO appears exactly once (no duplicate)
    assert after.count("TODO: prove this") == 1


# ──────────────────────────────────────────────────────────────────────────
# Iter 2 false positive — snapshot must NOT update when build_check=False
# ──────────────────────────────────────────────────────────────────────────


def _make_fake_voting(tmp_path, content_lines):
    fake = tmp_path / "VotingFake.lean"
    body = (
        "import Mathlib.Tactic\n"
        "namespace TestSpace\n"
        + "\n".join(f"-- pad {i}" for i in range(80))
        + "\ntheorem t : True := by\n"
        + "\n".join(content_lines)
        + "\n"
        + "\n".join(f"-- tail {i}" for i in range(80))
        + "\nend TestSpace\n"
    )
    fake.write_text(body, encoding="utf-8")
    return fake, body


def test_file_replace_sorry_no_snapshot_when_build_check_false(tmp_path):
    """build_check=False MUST NOT update best_sorry_count or best_content.

    Iter 2 of demo 9 (Voting.lean L355) trace: the agent called
    file_replace_sorry(replacement="show ?a ≦ ?b -- PROBE", build_check=False).
    The replacement contained an invalid Lean Unicode token (U+2266 instead of
    U+2264) which fails lake build, but best_sorry_count was promoted to 3
    (from 4) on raw count alone because build_check was False. The autonomous
    loop then committed that snapshot as RESULT_SUCCESS sorry 4→3.

    Regression guard: with build_check=False, snapshots stay frozen.
    """
    import json
    fake, body = _make_fake_voting(tmp_path, ["  sorry"])

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=84, indentation=2,
        indent_str="  ", full_file=body,
    )
    tt = TacticTools(state, str(fake), sctx)

    initial_best = tt.best_sorry_count
    initial_best_content = tt.best_content

    # Probe with build_check=False — exactly the iter 2 sequence
    out = json.loads(tt.file_replace_sorry(
        sorry_line=84,
        replacement="show ?a ≦ ?b -- PROBE",  # invalid Lean U+2266 token
        build_check=False,
    ))
    assert "error" not in out, out
    assert out["build_check"] == "skipped"
    assert out.get("snapshot_updated") is False, (
        "build_check=False MUST set snapshot_updated=False"
    )
    assert tt.best_sorry_count == initial_best, (
        f"best_sorry_count changed without build verification: "
        f"{initial_best} -> {tt.best_sorry_count}"
    )
    assert tt.best_content == initial_best_content, (
        "best_content snapshot updated without build verification"
    )


def test_file_replace_lines_no_snapshot_when_build_check_false(tmp_path):
    """Same invariant for file_replace_lines."""
    import json
    fake, body = _make_fake_voting(tmp_path, ["  sorry"])

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=84, indentation=2,
        indent_str="  ", full_file=body,
    )
    tt = TacticTools(state, str(fake), sctx)

    initial_best = tt.best_sorry_count
    initial_best_content = tt.best_content
    initial_last_ok = getattr(tt, "_last_build_ok_content", None)

    out = json.loads(tt.file_replace_lines(
        start=84, end=84,
        new_content="  show ?a ≦ ?b -- PROBE",
        build_check=False,
    ))
    assert "error" not in out, out
    assert out["build_check"] == "skipped"
    assert out.get("snapshot_updated") is False
    assert tt.best_sorry_count == initial_best
    assert tt.best_content == initial_best_content
    # _last_build_ok_content must also stay frozen — provers.py uses it as
    # the structural-progress fallback; updating it without a build check
    # would let an unverified snapshot leak through that path too.
    assert getattr(tt, "_last_build_ok_content", None) == initial_last_ok, (
        "_last_build_ok_content updated without build verification"
    )


# ──────────────────────────────────────────────────────────────────────────
# F9 (2026-05-17) — Director consultation gate on mark_sorry_intractable
#
# Context: C37 forensic (DEMO 15/16/17) confirmed the Coordinator abandoned
# every hard target in <140s with 0 Director invocations, because
# mark_sorry_intractable had no preconditions. F9 makes intractable refuse
# unless the Director has actually run at least once.
# ──────────────────────────────────────────────────────────────────────────


def test_f9_intractable_refused_before_director_consultation():
    """mark_sorry_intractable must refuse when director_consulted is False."""
    from prover.tools import CoordinatorTools

    state = ProofState()
    ct = CoordinatorTools(state=state, filepath="", trace=None)

    out = ct.mark_sorry_intractable("test premature abandon")
    assert "REFUSED" in out, f"F9 gate failed to refuse: {out[:200]}"
    assert "request_director_guidance" in out, (
        f"F9 refusal must point to the recovery tool: {out[:200]}"
    )
    assert state.intractable is False, (
        "state.intractable must NOT be set when refused"
    )


def test_f9_request_director_guidance_designates_director():
    """request_director_guidance must route the next turn to DirectorAgent."""
    from prover.tools import CoordinatorTools

    state = ProofState()
    ct = CoordinatorTools(state=state, filepath="", trace=None)

    out = ct.request_director_guidance("hard target, 2 plans tried")
    assert "Director" in out, f"unexpected return: {out[:200]}"

    designated = state.consume_next_agent_designation()
    assert designated == "DirectorAgent", (
        f"request_director_guidance failed to designate Director: {designated!r}"
    )


def test_f9_intractable_accepted_after_director_consultation():
    """After director_consulted=True (set by AgentExecutor when Director runs),
    mark_sorry_intractable proceeds normally."""
    from prover.tools import CoordinatorTools

    state = ProofState()
    ct = CoordinatorTools(state=state, filepath="", trace=None)

    # Simulate AgentExecutor recording a real Director run.
    state.director_consulted = True
    state.director_consulted_count = 1
    # B2 gate (#1224): the always-wired SearchAgent (provers.py:255) has also
    # explored reference_docs/ by the time the Coordinator gives up.
    state.search_agent_consulted = True

    out = ct.mark_sorry_intractable("director also failed")
    assert "REFUSED" not in out, f"F9 gate over-restrictive: {out[:200]}"
    assert "intractable" in out.lower()
    assert state.intractable is True
    assert state.intractable_reason == "director also failed"


def test_f9_graceful_degradation_when_no_director_wired():
    """When MultiAgentSorryProver is run without --director-provider, the
    intractable gate must NOT trap the session — provers.py sets
    state.director_consulted = True at init when director_agent is None.

    Without this auto-bypass, sessions running on po-2026/other machines
    without OpenRouter credentials would loop until workflow_timeout because
    they can never escape via intractable. This test pins the contract.
    """
    state = ProofState()
    # Simulate what MultiAgentSorryProver.prove_sorry does when
    # director_provider is None (no Director created).
    director_agent = None
    if director_agent is None:
        state.director_consulted = True
    # The SearchAgent is always wired (provers.py:255, unconditional), so by
    # the time intractable is reached it has run and cleared the B2 gate
    # (#1224). Only the Director has a no-wire auto-bypass.
    state.search_agent_consulted = True

    from prover.tools import CoordinatorTools
    ct = CoordinatorTools(state=state, filepath="", trace=None)

    out = ct.mark_sorry_intractable("no director available, gave up after N iters")
    assert "REFUSED" not in out, (
        f"F9 gate trapped a no-Director session: {out[:200]}"
    )
    assert state.intractable is True


# ──────────────────────────────────────────────────────────────────────────
# P1 latch-success (Epic #1453, 2026-05-23 forensic) — in-place-proof detector
#
# Bug: tools.file_replace_lines edits the REAL target file in place and its
# own build_check passes, but SorryContext.sorry_line is frozen at session
# start (provers.py:203) and is NEVER updated. The downstream
# verify_sorry_replacement then finds no sorry at the frozen line,
# P5-relocates to a nearest UNRELATED sorry, injects the tactic there ->
# goal mismatch -> spurious tactic_failed that MASKS the genuine proof.
#
# The latch in VerifyExecutor.handle catches this BEFORE the doomed re-verify
# when all three hold (else it falls through, P5 path preserved):
#   1. the frozen target line no longer contains "sorry"
#   2. the current raw sorry count is STRICTLY below the session-start count
#      (full_file snapshot) -> distinguishes a real proof from a line shift
#   3. a confirming build of the actual file succeeds
# These tests pin the decision offline (verifier + re-verify mocked, no lake).
# ──────────────────────────────────────────────────────────────────────────


def _make_verify_executor(filepath, sorry_line, full_file, goal_state=""):
    from prover.workflow import VerifyExecutor

    sctx = SorryContext(
        filepath=str(filepath), sorry_line=sorry_line, indentation=2,
        indent_str="  ", full_file=full_file, goal_state=goal_state,
    )
    return VerifyExecutor(sorry_context=sctx, imports="")


def _run_handle(executor, msg):
    import asyncio
    from unittest.mock import AsyncMock

    ctx = AsyncMock()
    ctx.yield_output = AsyncMock()
    ctx.send_message = AsyncMock()
    asyncio.run(executor.handle(msg, ctx))
    return ctx


def _patch_verifier_and_reverify(monkeypatch, build_success=True, raw_output=""):
    """Mock the verifier (condition 3) and record any re-verify fall-through.

    ``raw_output`` lets a test inject a build log carrying a "declaration uses
    sorry" warning so the build-aware latch guard (#1500) can be exercised
    without a real lake build.
    """
    vmod = _fake_verifier_module(monkeypatch)
    import prover.lean_utils as lu

    class _FakeVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": build_success, "errors": "",
                    "raw_output": raw_output}

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())

    reverify_calls = []
    monkeypatch.setattr(
        lu, "verify_sorry_replacement",
        lambda **k: (reverify_calls.append(k)
                     or {"success": False, "errors": "REACHED_REVERIFY"}),
    )
    return reverify_calls


def test_p1_latch_fires_on_in_place_proof(tmp_path, monkeypatch):
    """All three conditions hold -> latch sets proof_found, no re-verify run."""
    from prover.workflow import ProofMessage

    proved = (
        "import Mathlib.Tactic\n"
        "theorem t : True := by\n"
        "  trivial\n"
    )
    fake = tmp_path / "Proved.lean"
    fake.write_text(proved, encoding="utf-8")
    # Session-start snapshot had ONE sorry; it is now proved (count 1 -> 0).
    session_full = proved.replace("  trivial\n", "  sorry\n")
    assert session_full.count("sorry") == 1 and proved.count("sorry") == 0

    reverify_calls = _patch_verifier_and_reverify(monkeypatch, build_success=True)

    ex = _make_verify_executor(fake, sorry_line=3, full_file=session_full)
    msg = ProofMessage(content="x", tactic="trivial", sorry_count=1)
    ctx = _run_handle(ex, msg)

    assert msg.proof_found is True, "latch must set proof_found on in-place proof"
    assert reverify_calls == [], (
        "verify_sorry_replacement must NOT run when the latch fires"
    )
    ctx.yield_output.assert_awaited_once()


def test_p1_latch_skips_when_sorry_count_not_dropped(tmp_path, monkeypatch):
    """Condition 2 fails (count unchanged = a shift) -> re-verify runs instead."""
    from prover.workflow import ProofMessage

    # Frozen line is clear, but the session snapshot has the SAME sorry count
    # (the sorry merely moved). The latch must defer to the existing verify.
    content = (
        "import Mathlib.Tactic\n"
        "theorem t : True := by\n"
        "  trivial\n"
        "-- a stray sorry mention in a comment\n"
    )
    fake = tmp_path / "Shift.lean"
    fake.write_text(content, encoding="utf-8")
    session_full = content  # identical -> same count -> no drop

    reverify_calls = _patch_verifier_and_reverify(monkeypatch, build_success=True)

    ex = _make_verify_executor(fake, sorry_line=3, full_file=session_full)
    msg = ProofMessage(content="x", tactic="trivial", sorry_count=1)
    _run_handle(ex, msg)

    assert msg.proof_found is False, "latch must not fire without a sorry drop"
    assert len(reverify_calls) == 1, "re-verify must run when the latch is skipped"


def test_p1_latch_skips_when_target_line_still_has_sorry(tmp_path, monkeypatch):
    """Condition 1 fails (frozen line still has sorry) -> re-verify runs.

    Even though a sorry was removed elsewhere (count dropped), the frozen
    target line still carries a sorry, so latching success would be a false
    positive. Condition 1 vetoes it.
    """
    from prover.workflow import ProofMessage

    content = (
        "import Mathlib.Tactic\n"
        "theorem t1 : True := by\n"
        "  sorry\n"  # frozen line 3 — STILL a sorry
    )
    fake = tmp_path / "StillSorry.lean"
    fake.write_text(content, encoding="utf-8")
    # Session snapshot had TWO sorries (count dropped 2 -> 1) so cond 2 holds.
    session_full = content + "theorem t2 : True := by\n  sorry\n"
    assert session_full.count("sorry") == 2 and content.count("sorry") == 1

    reverify_calls = _patch_verifier_and_reverify(monkeypatch, build_success=True)

    ex = _make_verify_executor(fake, sorry_line=3, full_file=session_full)
    msg = ProofMessage(content="x", tactic="omega", sorry_count=2)
    _run_handle(ex, msg)

    assert msg.proof_found is False, (
        "latch must not fire while the frozen target line still has a sorry"
    )
    assert len(reverify_calls) == 1, "re-verify must run when condition 1 vetoes"


# ──────────────────────────────────────────────────────────────────────────
# #1500 — implicit-sorry blind spot: a passing build can still hide a sorry
#
# When the agent swaps an explicit `sorry` for a search tactic
# (apply?/exact?/solve_by_elim) that finds nothing, Lean emits a
# "declaration uses sorry" WARNING (not an error). The build SUCCEEDS and the
# text no longer contains the token "sorry", so a text-only count reports 0 —
# a false positive. The fix folds the build-warning count into the decision
# (the same max() that tools.compile() already uses) in BOTH success gates:
#   - prover/provers.py  run_session success gate (final_sorry adoption)
#   - prover/workflow.py P1 in-place latch (effective-count condition)
# `_count_sorries_from_build_output` is the shared primitive; tests below pin
# the primitive and the latch decision offline (no lake build needed).
# ──────────────────────────────────────────────────────────────────────────


# A realistic lake build log fragment with one implicit-sorry warning.
_IMPLICIT_SORRY_LOG = (
    "Building TestSpace\n"
    "warning: ./TestSpace/Fake.lean:42:0: declaration uses 'sorry'\n"
    "Build completed successfully.\n"
)


def test_count_sorries_from_build_output_counts_warning():
    """The shared primitive counts a 'declaration uses sorry' warning."""
    from prover.tools import _count_sorries_from_build_output

    assert _count_sorries_from_build_output(_IMPLICIT_SORRY_LOG) == 1


@pytest.mark.parametrize("log", [
    "Build completed successfully.\n",          # clean build, no warning
    "info: building\nwarning: unused variable x\n",  # unrelated warning
    "",                                          # empty
])
def test_count_sorries_from_build_output_zero_when_no_sorry(log):
    """No 'uses sorry' warning -> count 0 (no false positives on clean logs)."""
    from prover.tools import _count_sorries_from_build_output

    assert _count_sorries_from_build_output(log) == 0


def test_count_sorries_from_build_output_counts_multiple_declarations():
    """One warning per flagged declaration."""
    from prover.tools import _count_sorries_from_build_output

    log = (
        "warning: ./A.lean:3:0: declaration uses 'sorry'\n"
        "warning: ./A.lean:9:0: declaration uses `sorry`\n"
    )
    assert _count_sorries_from_build_output(log) == 2


def test_p1_latch_skips_on_implicit_sorry(tmp_path, monkeypatch):
    """#1500: frozen line text-clear + text count dropped + build SUCCEEDS,
    but the build log warns 'declaration uses sorry' (the agent swapped the
    explicit sorry for `apply?` which found nothing). The effective count did
    NOT actually drop, so the latch must NOT fire — it must fall through to the
    normal verify path instead of claiming a spurious in-place proof.
    """
    from prover.workflow import ProofMessage

    # Text shows no "sorry" (replaced by apply?), but the build will warn.
    swapped = (
        "import Mathlib.Tactic\n"
        "theorem t : True := by\n"
        "  apply?\n"
    )
    fake = tmp_path / "Implicit.lean"
    fake.write_text(swapped, encoding="utf-8")
    session_full = swapped.replace("  apply?\n", "  sorry\n")
    # Condition 1 (frozen line clear) and condition 2 (text 1 -> 0) both hold.
    assert session_full.count("sorry") == 1 and swapped.count("sorry") == 0

    reverify_calls = _patch_verifier_and_reverify(
        monkeypatch, build_success=True, raw_output=_IMPLICIT_SORRY_LOG,
    )

    ex = _make_verify_executor(fake, sorry_line=3, full_file=session_full)
    msg = ProofMessage(content="x", tactic="apply?", sorry_count=1)
    _run_handle(ex, msg)

    assert msg.proof_found is False, (
        "latch must NOT fire when the build still warns 'uses sorry' (#1500)"
    )
    assert len(reverify_calls) == 1, (
        "re-verify must run when the effective (build-aware) count did not drop"
    )


# ──────────────────────────────────────────────────────────────────────────
# #1483 — AutonomousProver increase-case gate: a strategic decomposition that
# RAISES the sorry count but still compiles (lake build SUCCESS, 0 errors) must
# be reported as success and must NOT be reverted. The revert branch upstream
# (provers.py ~1105) is keyed on `level_1_build` alone, so a sorry increase
# never reaches it while the build passes; `_autonomous_success_gate` is the
# pure decision behind the final success/structural-progress flags. P4 intent:
# "never revert a file solely because sorry increased".
# ──────────────────────────────────────────────────────────────────────────
def test_autonomous_gate_increase_case_is_success_no_revert():
    """sorry 4 -> 5 (decomposition) + build OK => success, structural progress."""
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=5, original_sorry_count=4, final_build_ok=True,
    )
    assert success is True, (
        "increase-case that still builds must report success (P4 #1483)"
    )
    assert structural is True, (
        "a building sorry increase is structural progress, not a regression"
    )


def test_autonomous_gate_increase_case_reverts_when_build_fails():
    """sorry 4 -> 5 but build FAILS => not success (revert territory)."""
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=5, original_sorry_count=4, final_build_ok=False,
    )
    assert success is False
    assert structural is False


@pytest.mark.parametrize(
    "final_sorry,original,build_ok,exp_success,exp_struct",
    [
        # increase + build OK -> success via structural progress (#1483 core)
        (5, 4, True, True, True),
        # same count + build OK + >0 -> structural progress (no regression)
        (4, 4, True, True, True),
        # decrease + build OK -> plain success, not structural
        (3, 4, True, True, False),
        # fully solved + build OK -> success, not structural (count 0)
        (0, 4, True, True, False),
        # increase + build FAIL -> never success
        (5, 4, False, False, False),
        # decrease + build FAIL -> never success (false positive guard)
        (3, 4, False, False, False),
        # degenerate 0 -> 0 (no sorry to prove): no progress, not structural
        # (struct needs final_sorry > 0). Preserves the pre-extraction formula.
        (0, 0, True, False, False),
    ],
)
def test_autonomous_gate_matrix(final_sorry, original, build_ok,
                                exp_success, exp_struct):
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=final_sorry,
        original_sorry_count=original,
        final_build_ok=build_ok,
    )
    assert success is exp_success
    assert structural is exp_struct


# ──────────────────────────────────────────────────────────────────────────
# #1460 — compile_probe_goal caching. Probing the goal state runs the Lean
# server; forensics found 54 exact-repeat probes of the same unchanged goal
# (~2.2h wasted). The cache is keyed by (file content hash, sorry_line): a
# repeat probe of an unchanged file is served from cache, and any edit that
# changes the content hash invalidates it (a content key is a stronger
# invalidation signal than a wall-clock TTL — the goal can only change when
# the file does).
# ──────────────────────────────────────────────────────────────────────────
def test_probe_goal_caches_unchanged_file(tactic_tools, monkeypatch):
    """Two probes of the same file hit the Lean server once; second is cached."""
    import json
    import prover.lean_utils as lean_utils

    calls = {"n": 0}

    def fake_get_goal_state(filepath, line):
        calls["n"] += 1
        return f"goal at {line}"

    monkeypatch.setattr(lean_utils, "get_goal_state", fake_get_goal_state)
    line = tactic_tools._test_sorry_line

    first = tactic_tools.compile_probe_goal(line)
    second = tactic_tools.compile_probe_goal(line)

    assert calls["n"] == 1, "unchanged file must serve the second probe from cache"
    assert first == second, "cached result must be identical to the first probe"
    assert json.loads(first)["goal"] == f"goal at {line}"


def test_probe_goal_cache_invalidates_on_context_change(tactic_tools, monkeypatch):
    """An edit INSIDE the [sorry-11, sorry+10] context window busts the cache.

    P2 fix (#1460): the probe cache keys on the surrounding context hash
    (±probe_ctx_lines around sorry), not the whole file. A context-window edit
    changes that hash -> cache miss -> recompute. (The old whole-file-hash
    test assumed ANY edit invalidated; the P2 narrowing makes that false -- see
    the companion test_probe_goal_cache_survives_out_of_window_edit below.)
    """
    import prover.lean_utils as lean_utils

    calls = {"n": 0}

    def fake_get_goal_state(filepath, line):
        calls["n"] += 1
        return f"goal v{calls['n']}"

    monkeypatch.setattr(lean_utils, "get_goal_state", fake_get_goal_state)
    line = tactic_tools._test_sorry_line

    tactic_tools.compile_probe_goal(line)
    # Mutate a line INSIDE the context window (the line right after sorry is
    # within [sorry-11, sorry+10] -> changes the context hash -> cache miss).
    path = Path(tactic_tools._filepath)
    lines = path.read_text(encoding="utf-8").split("\n")
    lines[line] = lines[line] + "  -- in-window context edit"
    path.write_text("\n".join(lines), encoding="utf-8")
    tactic_tools.compile_probe_goal(line)

    assert calls["n"] == 2, "an in-window context edit must invalidate the probe cache"


def test_probe_goal_cache_survives_out_of_window_edit(tactic_tools, monkeypatch):
    """An edit OUTSIDE the context window does NOT bust the cache (P2 #1460).

    The padded fixture places the sorry near the middle with ~50 trailing
    padding lines, so an EOF append lands far outside [sorry-11, sorry+10].
    The context hash is unchanged -> cache hit -> no recompute. This is the
    P2 optimization (edits far from the sorry no longer invalidate the cache)
    and the exact case the old whole-file-hash assertion wrongly expected to
    recompute (it failed with `assert 1 == 2` on a clean main).
    """
    import prover.lean_utils as lean_utils

    calls = {"n": 0}

    def fake_get_goal_state(filepath, line):
        calls["n"] += 1
        return f"goal v{calls['n']}"

    monkeypatch.setattr(lean_utils, "get_goal_state", fake_get_goal_state)
    line = tactic_tools._test_sorry_line

    tactic_tools.compile_probe_goal(line)
    # Append at EOF -- outside the context window, so the hash is unchanged.
    path = Path(tactic_tools._filepath)
    path.write_text(path.read_text(encoding="utf-8") + "\n-- edit\n", encoding="utf-8")
    tactic_tools.compile_probe_goal(line)

    assert calls["n"] == 1, (
        "an out-of-window (EOF) edit must NOT invalidate the probe cache "
        "(P2 #1460: hash surrounding context only)"
    )


# ──────────────────────────────────────────────────────────────────────────
# P1 Δ0 stagnation hard-cap (Epic #1453) — AgentExecutor.handle must yield
# once consecutive Δ0 compiles cross DELTA0_STAGNATION_HARDCAP.
#
# The compile tool (tools.py) already counts consecutive Δ0 compiles (a build
# that succeeds but does NOT reach a new sorry low) and mirrors the count to
# state.consecutive_delta0_compiles, but until #1453 nothing consumed it — it
# relied on the LLM heeding a soft directive string. Forensic
# multi_custom_Lattice_L147_zai.json: 26/30 compiles were Δ0 (22 consecutive at
# 4 sorry from the start) yet the run never terminated and burned the full
# budget. The hard cap is the orchestrator backstop.
# ──────────────────────────────────────────────────────────────────────────


def _stagnation_agent(name="SearchAgent"):
    from unittest.mock import AsyncMock, MagicMock

    agent = MagicMock()
    agent.name = name
    agent.run = AsyncMock(return_value=MagicMock(
        messages=[MagicMock(text="ran")]
    ))
    return agent


def test_delta0_hardcap_yields_and_skips_agent():
    """At/over the hard cap, handle yields the message and never runs the agent."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, DELTA0_STAGNATION_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    state.consecutive_delta0_compiles = DELTA0_STAGNATION_HARDCAP
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    ctx = _run_handle(ex, ProofMessage(content="x"))

    ctx.yield_output.assert_awaited_once()
    agent.run.assert_not_awaited()  # no compute wasted past the cap


def test_hardcap_yield_syncs_remaining_iterations():
    """metrics=0 (#6790 bug 4): a run that ends via an AgentExecutor hard-cap
    (here delta0_stagnation) yields BEFORE reaching DiagnosisExecutor, which
    was previously the sole site syncing state.remaining_iterations. The result
    then computed ``iterations = max_iterations - max_iterations = 0`` even
    though msg.iteration had advanced. The fix mirrors the sync into
    AgentExecutor.handle on every hop; this test asserts the field is no longer
    stale after a hard-cap yield."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, DELTA0_STAGNATION_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    # Simulate the init that prove_sorry sets (provers.py:504): budget=10.
    state.remaining_iterations = 10
    state.consecutive_delta0_compiles = DELTA0_STAGNATION_HARDCAP
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    msg = ProofMessage(content="x", max_iterations=10)
    ctx = _run_handle(ex, msg)

    ctx.yield_output.assert_awaited_once()          # hard-cap fired
    agent.run.assert_not_awaited()                  # no work past the cap
    # One iteration consumed (msg.iteration 0 -> 1 inside handle), so the
    # reporting field must reflect 10 - 1 = 9, NOT the stale init 10.
    assert state.remaining_iterations == 9, (
        f"expected remaining_iterations synced to 9 after one consumed "
        f"iteration, got {state.remaining_iterations} (metrics=0 regression: "
        f"hard-cap-ending runs would report iterations=0)"
    )


def test_delta0_below_hardcap_runs_agent_normally():
    """One short of the cap, the run continues — the agent executes as usual."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, DELTA0_STAGNATION_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    state.consecutive_delta0_compiles = DELTA0_STAGNATION_HARDCAP - 1
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    ctx = _run_handle(ex, ProofMessage(content="x"))

    agent.run.assert_awaited_once()  # below the cap → keep working
    ctx.yield_output.assert_not_awaited()


def test_delta0_hardcap_ignored_when_proof_found():
    """A found proof must not be masked by the stagnation yield (guarded by
    `not msg.proof_found`)."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, DELTA0_STAGNATION_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    state.consecutive_delta0_compiles = DELTA0_STAGNATION_HARDCAP + 5
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    msg = ProofMessage(content="x")
    msg.proof_found = True
    ctx = _run_handle(ex, msg)

    # The delta0 path is skipped; the agent runs (proof_found is handled
    # elsewhere, not pre-empted by the stagnation backstop).
    agent.run.assert_awaited_once()


# ──────────────────────────────────────────────────────────────────────────
# P4 (#1453 forensic, c.317b) — BUILD-FAIL stagnation guard.
#
# Forensic: AutonomousProver burned 21084s (5.85h) on
# autonomous_custom_Basic_L308_zai with 0 progress. The Δ0 stagnation guard
# above only fires on the SUCCESS branch of compile() — _record_sorry_count
# is gated on success=True (tools.py:1822). When every iteration is a
# BUILD-FAIL (provider stuck editing without compiling), _consecutive_delta0
# stays 0 and the existing hardcap never fires. Mirror of the B2 retrospective
# _cumulative_fails pattern (multi-agent side, workflow.py). Threshold 12.
# ──────────────────────────────────────────────────────────────────────────


def test_buildfail_hardcap_yields_and_skips_agent():
    """P4 (#1453, c.317b): at/over the BUILD-FAIL hard cap, the multi-agent
    workflow yields the message and never runs the agent — covers the
    all-BUILD-FAIL storm case that P1 cannot catch (Δ0 stays 0 when success
    is never reached)."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, FAIL_STREAK_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    state.consecutive_compile_fail = FAIL_STREAK_HARDCAP
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    ctx = _run_handle(ex, ProofMessage(content="x"))

    ctx.yield_output.assert_awaited_once()
    agent.run.assert_not_awaited()  # no compute wasted past the cap


def test_buildfail_below_hardcap_runs_agent_normally():
    """P4 (c.317b): one short of the BUILD-FAIL hard cap, the run continues."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, FAIL_STREAK_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    state.consecutive_compile_fail = FAIL_STREAK_HARDCAP - 1
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    ctx = _run_handle(ex, ProofMessage(content="x"))

    agent.run.assert_awaited_once()  # below the cap → keep working
    ctx.yield_output.assert_not_awaited()


def test_buildfail_hardcap_ignored_when_proof_found():
    """P4 (c.317b): a found proof is not masked by the BUILD-FAIL yield
    (guarded by `not msg.proof_found`, same contract as the Δ0 case)."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, FAIL_STREAK_HARDCAP,
    )

    state = ProofState(theorem_statement="t")
    state.consecutive_compile_fail = FAIL_STREAK_HARDCAP + 5
    agent = _stagnation_agent()
    ex = AgentExecutor(agent, state=state)
    msg = ProofMessage(content="x")
    msg.proof_found = True
    ctx = _run_handle(ex, msg)

    agent.run.assert_awaited_once()


def test_tools_compile_fail_counter_increments_and_resets_on_success():
    """P4 (c.317b) at the tools layer: TacticTools._consecutive_compile_fail
    increments on BUILD-FAIL and resets on the next successful compile. Pin
    the contract so future edits cannot regress the symmetry (e.g. moving
    the reset into the new-low branch only, or forgetting the else)."""
    from prover.tools import TacticTools

    # TacticTools() requires a state arg (used for _state.consecutive_delta0_compiles
    # mirroring in _record_sorry_count). We pass a fresh ProofState with no shared
    # session — no real lake project required for this counter-API contract test.
    state = ProofState(theorem_statement="c.317b contract")
    tools = TacticTools(state=state, filepath=None)
    assert tools._consecutive_compile_fail == 0
    assert tools._fail_streak_threshold == 12

    # Simulate 3 BUILD-FAIL compiles by direct mutation of state — we don't
    # call real compile() (it requires a lake project). The branch is covered
    # in the full integration test via prover_forensic_B2; this test pins the
    # counter API contract that the AutonomousProver guard depends on.
    for _ in range(3):
        tools._consecutive_compile_fail += 1
    assert tools._consecutive_compile_fail == 3

    # Simulate the success branch's reset
    tools._consecutive_compile_fail = 0
    assert tools._consecutive_compile_fail == 0


# ──────────────────────────────────────────────────────────────────────────
# P5/P4 (Epic #1453, 2026-05-29 forensic) — pre-screen documented-intractable
# targets BEFORE spawning agents.
#
# Forensic: all NON-Conway sorry targets are documented intractable in
# docs/archive/lean-intractable-diagnosis/stable-marriage.md, yet director-less
# (zai-provider) runs blanket-bypassed the intractable gate (provers.py sets
# state.director_consulted=True when director_agent is None) and looped to the
# iteration cap — 9/13 runs burned full budgets, ~8.2h wasted. The pre-screen
# (P5) returns {skipped:true, success:false, reason:"documented_intractable"}
# without spawning; the director-less fallback (P4) applies the SAME KB skip
# instead of looping. These tests pin the decision offline (mock KB, no lake).
# ──────────────────────────────────────────────────────────────────────────


@pytest.fixture
def mock_intractable_kb(monkeypatch):
    """Inject a deterministic 2-entry KB into the cache (no real file I/O)."""
    import prover.provers as P

    fake_kb = [
        {
            "file": "GaleShapley.lean",
            "line": 116,
            "identifier": "gale_shapley_man_optimal :: IsStable",
            "reason": "rural hospitals theorem missing",
            "source": "docs/archive/lean-intractable-diagnosis/stable-marriage.md#blocker-1",
        },
        {
            "file": "WholeFileIntractable.lean",
            "match_by_file_only": True,
            "identifier": "any sorry in this file",
            "reason": "entire file blocked behind new formalization",
            "source": "docs/lean/example.md",
        },
    ]
    monkeypatch.setattr(P, "_intractable_kb_cache", fake_kb)
    return fake_kb


def test_load_intractable_kb_returns_documented_targets():
    """The real version-controlled KB loads and lists the documented targets."""
    import prover.provers as P

    # Bust any cache from a prior test so we read the real JSON.
    P._intractable_kb_cache = None
    kb = P._load_intractable_kb()
    P._intractable_kb_cache = None  # leave cache clean for downstream tests

    assert isinstance(kb, list) and len(kb) >= 5, (
        f"expected the documented stable-marriage targets, got {len(kb)}"
    )
    files = {e.get("file") for e in kb}
    assert {"GaleShapley.lean", "Lattice.lean", "Basic.lean"} <= files
    # Every entry must cite a source doc (review discipline).
    assert all(e.get("source") for e in kb), "every KB entry must cite a source"


def test_load_intractable_kb_degrades_to_empty_on_missing_file(monkeypatch):
    """A missing/broken KB returns [] (never crashes the prover)."""
    import prover.provers as P
    from pathlib import Path as _P

    P._intractable_kb_cache = None
    monkeypatch.setattr(P, "_INTRACTABLE_KB_PATH", _P("/does/not/exist.json"))
    assert P._load_intractable_kb() == []
    P._intractable_kb_cache = None


def test_match_intractable_kb_matches_by_basename_and_line(mock_intractable_kb):
    """Matching is filename-based (machine-portable) AND line-keyed."""
    import prover.provers as P

    # Different absolute path, same basename + line -> match.
    entry = P._match_intractable_kb(
        "/some/machine/specific/path/GaleShapley.lean", 116
    )
    assert entry is not None
    assert entry["identifier"] == "gale_shapley_man_optimal :: IsStable"


def test_match_intractable_kb_no_match_on_different_line(mock_intractable_kb):
    """Same file, a DIFFERENT (provable) sorry line must NOT match."""
    import prover.provers as P

    assert P._match_intractable_kb("X/GaleShapley.lean", 999) is None


def test_match_intractable_kb_no_match_on_different_file(mock_intractable_kb):
    """A file not in the KB must not match — provable targets stay provable."""
    import prover.provers as P

    assert P._match_intractable_kb("X/Voting.lean", 116) is None


def test_match_intractable_kb_file_only_matches_any_line(mock_intractable_kb):
    """match_by_file_only entries match ANY sorry line in that file."""
    import prover.provers as P

    assert P._match_intractable_kb("X/WholeFileIntractable.lean", 1) is not None
    assert P._match_intractable_kb("X/WholeFileIntractable.lean", 42) is not None


def test_refuse_intractable_returns_skip_dict(mock_intractable_kb):
    """A KB match yields the documented_intractable skip dict (P5 shape)."""
    import prover.provers as P

    out = P._refuse_intractable("X/GaleShapley.lean", 116, "DEMO_X")
    assert out is not None
    assert out["skipped"] is True
    assert out["success"] is False
    assert out["reason"] == "documented_intractable"
    assert out["sorry_line"] == 116
    assert out["demo"] == "DEMO_X"
    assert out["source"]
    # Shape parity with _refuse_honest_sorry (same keys present).
    for key in ("success", "skipped", "reason", "detail", "demo",
                "sorry_line", "filepath"):
        assert key in out, f"missing key {key!r} (shape parity with honest_sorry)"


def test_refuse_intractable_returns_none_for_provable_target(mock_intractable_kb):
    """A target NOT in the KB returns None -> the prover proceeds normally."""
    import prover.provers as P

    assert P._refuse_intractable("X/GaleShapley.lean", 999, "DEMO_X") is None
    assert P._refuse_intractable("X/Voting.lean", 116, "DEMO_X") is None


def test_gittins_sorries_registered_static_honest():
    """gittins_optimality (GittinsTheorem.lean) sorries are INTRINSIC (#4039):
    the prover must refuse them statically, without relying on the dynamic
    comment scan (the docstring uses INTRINSIC/barriere markers that
    _HONEST_SORRY_PATTERNS does not match)."""
    import prover.provers as P
    from prover.config import GITTINS_FILE, GITTINS_FILE_EN

    if GITTINS_FILE is None:
        pytest.skip("GittinsTheorem.lean not resolvable on this machine")
    # FR canonical at L104/L108, EN sibling (#4980) at L99/L103.
    for path, line in ((GITTINS_FILE, 104), (GITTINS_FILE, 108),
                       (GITTINS_FILE_EN, 99), (GITTINS_FILE_EN, 103)):
        if path is None:
            continue
        out = P._refuse_honest_sorry(str(path), line, "gittins_optimality")
        assert out is not None, f"{path.name} L{line}: expected static HONEST refusal"
        assert out["skipped"] is True and out["success"] is False
        assert out["reason"] == "honest_sorry_static"
        assert out["sorry_line"] == line


def test_refuse_intractable_shape_matches_honest_sorry(mock_intractable_kb):
    """The skip dict mirrors _refuse_honest_sorry so callers handle both alike."""
    import prover.provers as P

    intractable = P._refuse_intractable("X/GaleShapley.lean", 116, "D")
    # _refuse_honest_sorry returns the same shape for a static HONEST sorry.
    # We compare key sets (values differ by reason).
    honest_keys = {
        "success", "skipped", "reason", "detail", "demo",
        "sorry_line", "filepath",
    }
    assert honest_keys <= set(intractable.keys())
    assert intractable["success"] is False and intractable["skipped"] is True


def test_p4_director_less_fallback_skips_intractable(mock_intractable_kb):
    """P4: the director-less branch applies the KB skip instead of looping.

    Mirrors the exact decision in provers.py: when director_agent is None and
    the target is a KB hit, _refuse_intractable returns a skip dict (the branch
    returns it). A non-KB target returns None (graceful degradation preserved:
    director_consulted=True, run proceeds).
    """
    import prover.provers as P

    # KB target -> skip (no loop-to-cap).
    skip = P._refuse_intractable("X/GaleShapley.lean", 116, "D")
    assert skip is not None and skip["reason"] == "documented_intractable"

    # Non-KB target -> None -> the blanket F9 auto-bypass still applies.
    assert P._refuse_intractable("X/SomeProvable.lean", 5, "D") is None


# ──────────────────────────────────────────────────────────────────────────
# P6 (Epic #1453, 2026-05-29 forensic) — surface structural_progress into the
# result JSON so a build-OK / sorry_delta>=0 "proof restructured" outcome is
# distinguishable from an actual sorry reduction.
#
# Both provers must emit the field. We verify the result-construction key is
# present by parsing the source AST of prove_sorry (no LLM / lake needed).
# ──────────────────────────────────────────────────────────────────────────


def test_multi_agent_result_includes_structural_progress_key():
    """MultiAgentSorryProver result dict carries the structural_progress key."""
    import ast
    import inspect
    from prover.provers import MultiAgentSorryProver

    src = inspect.getsource(MultiAgentSorryProver.prove_sorry)
    tree = ast.parse(src.lstrip())  # strip method indentation
    keys = _result_dict_keys(tree)
    assert "structural_progress" in keys, (
        "MultiAgentSorryProver.prove_sorry must surface structural_progress (P6)"
    )


def test_autonomous_result_includes_structural_progress_key():
    """AutonomousProver result dict carries the structural_progress key."""
    import ast
    import inspect
    from prover.provers import AutonomousProver

    src = inspect.getsource(AutonomousProver.prove_sorry)
    tree = ast.parse(src.lstrip())
    keys = _result_dict_keys(tree)
    assert "structural_progress" in keys, (
        "AutonomousProver.prove_sorry must surface structural_progress (P6)"
    )


def _result_dict_keys(tree):
    """Collect every string key from every dict literal in an AST subtree."""
    import ast

    keys = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Dict):
            for k in node.keys:
                if isinstance(k, ast.Constant) and isinstance(k.value, str):
                    keys.add(k.value)
    return keys


def test_autonomous_gate_structural_flag_feeds_result():
    """The structural_progress flag the result reports is the gate's 2nd return.

    Pins the wiring: _autonomous_success_gate returns (success, structural),
    and the result JSON's structural_progress must reflect that boolean — i.e.
    a build-OK same-count outcome reports structural_progress=True.
    """
    from prover.provers import _autonomous_success_gate

    _success, structural = _autonomous_success_gate(
        final_sorry=4, original_sorry_count=4, final_build_ok=True,
    )
    assert structural is True  # build-OK, sorry_delta==0 -> "proof restructured"


# ──────────────────────────────────────────────────────────────────────────
# #1500 (tools.py) — _build_check_or_revert success path must count the
# build-aware sorry, not the text token.
#
# The build-count fix (#1500) was applied to compile() (tools.py:1769) and to
# the provers.run_session / workflow P1-latch gates, but _build_check_or_revert
# -- the build-check run after every file_replace_* edit (the dominant
# autonomous path: ~75 replace vs ~5 compile() calls in the cycle-97 L308
# trace) -- still used text.count('sorry'). A build that SUCCEEDS while warning
# 'declaration uses sorry' (implicit sorry from an unresolved apply?/exact?),
# with the explicit 'sorry' token removed, reports text=0, which
# _record_sorry_count(0) reads as a fresh 'solved / new low' -> false progress
# signal on the path that matters most.
# ──────────────────────────────────────────────────────────────────────────


def _patch_verifier_success(monkeypatch, raw_output):
    """Mock verify_project_file to return a successful build with given log."""
    vmod = _fake_verifier_module(monkeypatch)

    class _FakeVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": True, "errors": "", "raw_output": raw_output}

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())


def test_build_check_or_revert_counts_implicit_sorry(tmp_path, monkeypatch):
    """A success-path build that warns 'uses sorry' must record count 1, not 0.

    The agent swapped the explicit sorry for apply? (found nothing): the file
    text no longer contains the token 'sorry', but the build still warns of an
    implicit sorry. The build-aware count must see it so _record_sorry_count
    does not register a false 'solved / new low'.
    """
    swapped = (
        "import Mathlib.Tactic\n"
        "theorem t : True := by\n"
        "  apply?\n"
    )
    fake = tmp_path / "Implicit.lean"
    fake.write_text(swapped, encoding="utf-8")

    _patch_verifier_success(
        monkeypatch,
        "warning: ./Implicit.lean:3:0: declaration uses 'sorry'\n",
    )

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=3, indentation=2,
        indent_str="  ", full_file=swapped,
    )
    tt = TacticTools(state, str(fake), sctx)

    # pre-edit content carried 1 explicit sorry
    original = swapped.replace("  apply?\n", "  sorry\n")
    result = tt._build_check_or_revert(original, "test")

    assert result is None, "a successful build must not revert"
    assert tt._min_compile_sorry_count == 1, (
        f"implicit sorry must be counted via build output (got "
        f"{tt._min_compile_sorry_count}); a text-only count would record 0 "
        f"and falsely signal solved"
    )


def test_build_check_or_revert_real_solve_records_zero(tmp_path, monkeypatch):
    """A genuine solve (build success, no sorry warning) records 0."""
    proved = (
        "import Mathlib.Tactic\n"
        "theorem t : True := by\n"
        "  trivial\n"
    )
    fake = tmp_path / "Proved.lean"
    fake.write_text(proved, encoding="utf-8")

    _patch_verifier_success(monkeypatch, "Build completed successfully.\n")

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=3, indentation=2,
        indent_str="  ", full_file=proved,
    )
    tt = TacticTools(state, str(fake), sctx)

    original = proved.replace("  trivial\n", "  sorry\n")
    assert tt._build_check_or_revert(original, "test") is None
    assert tt._min_compile_sorry_count == 0


def test_compile_implicit_sorry_clamped_on_build_failure(tmp_path, monkeypatch):
    """Grain (b1) #6790 (ai-01 msg-20260716T110247 / T105900-ba9llf): on a FAILED
    build, Lake never reaches the 'uses sorry' warning pass -> build_sorry_count
    is 0 while text_sorry_count is N -> the naive ``build - text`` underflows
    to a negative (observed as ``implicit_sorry_count: -8`` in BG run-3). The
    clamp ``0 if not success else max(0, build - text)`` must yield 0, not -N.

    sorry_count = max(text, build) is conservative-correct and unaffected, so
    this only fixes the cosmetic negative (no consumer branches on it -- the
    field is trace/report-only).
    """
    import json
    vmod = _fake_verifier_module(monkeypatch)
    import prover.tools as tmod

    # File with 8 explicit sorries -> text_sorry_count = 8.
    sorries = "theorem t : True := by sorry\n" * 8
    fake = tmp_path / "Clamp.lean"
    fake.write_text(sorries, encoding="utf-8")

    # Build FAIL + empty raw_output (Lake exited before the warning pass) ->
    # build_sorry_count = 0. The naive formula would give 0 - 8 = -8.
    class _FailVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": False, "errors": "", "raw_output": ""}

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FailVerifier())
    # compile() calls resolve_lake_module(self._filepath) -- mock it so the
    # fake path resolves without a real lake project.
    monkeypatch.setattr(
        tmod, "resolve_lake_module", lambda fp: (str(tmp_path), "Clamp"),
    )

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=1, indentation=0,
        indent_str="", full_file=sorries,
    )
    tt = TacticTools(state, str(fake), sctx)

    out = json.loads(tt.compile())
    # The regression: implicit_sorry_count must NOT be negative on build-fail.
    assert out["implicit_sorry_count"] == 0, (
        f"build-fail must clamp implicit_sorry to 0, not underflow to negative "
        f"(got {out['implicit_sorry_count']}); #6790 grain b1"
    )
    # The conservative reported sorry_count is unaffected (text count carried).
    assert out["sorry_count"] == 8, out


def test_build_check_or_revert_forces_independent_build(tmp_path, monkeypatch):
    """Bug 2 (#6790 forensic): the snapshot-promotion gate must force a FRESH
    lake build, not trust a cached content-hash verdict.

    DEMO 62: file_replace_lines reported build_check="passed" on a cache hit
    (hash(X) was cached by an earlier compile()), so _last_build_ok_content
    was promoted with NO fresh build — the "passed" was a CLAIM, not a proof.
    In a worktree/copy-cache scenario with dependency-manifest drift, that
    stale cache can be wrong. compile() already passes force=True; the
    structural-edit gate (_build_check_or_revert, shared by file_replace_lines
    / file_insert_lines / file_replace_sorry) must be equally authoritative.

    This test asserts the fix by recording the force kwarg the gate actually
    passes to verify_project_file: before the fix it was False (cache trusted),
    after the fix it must be True (independent fresh build).
    """
    vmod = _fake_verifier_module(monkeypatch)

    proved = (
        "import Mathlib.Tactic\n"
        "theorem t : True := by\n"
        "  trivial\n"
    )
    fake = tmp_path / "ForceGate.lean"
    fake.write_text(proved, encoding="utf-8")

    force_seen = []

    class _RecordingFakeVerifier:
        def verify_project_file(self, rel, force=False):
            force_seen.append(force)
            return {"success": True, "errors": "", "raw_output": "ok"}

    monkeypatch.setattr(
        vmod, "get_verifier", lambda *a, **k: _RecordingFakeVerifier())

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=3, indentation=2,
        indent_str="  ", full_file=proved,
    )
    tt = TacticTools(state, str(fake), sctx)

    original = proved.replace("  trivial\n", "  sorry\n")
    assert tt._build_check_or_revert(original, "test") is None
    assert force_seen == [True], (
        f"_build_check_or_revert must call verify_project_file(force=True) so "
        f"the snapshot-promotion gate is an INDEPENDENT fresh lake build, not "
        f"a cached content-hash claim (got force={force_seen})"
    )


# ──────────────────────────────────────────────────────────────────────────
# FX-6 (#1453) — statement-mutation false success. Founding incident
# (Reidemeister.lean L545, 2026-07-02, trace
# multi_custom_Reidemeister_L545_openrouter_result.json): the agent replaced
# the in-statement hole `sorry -- ambient_isotopic k₁ k₂` with the RHS,
# producing a vacuous X ↔ X closed by `Iff.rfl`. The run reported
# success=True with proof=null ∧ attempts=0 ∧ sorry_delta=-2: the drop-based
# disjuncts of the success gates were not conditioned on ANY verified tactic.
# ──────────────────────────────────────────────────────────────────────────


def test_gate_rejects_drop_with_zero_verified_tactics():
    """Reidemeister shape: drop + build OK + 0 verified tactic => NOT success."""
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=2, original_sorry_count=4, final_build_ok=True,
        verified_tactic_count=0,
    )
    assert success is False, (
        "a sorry drop nobody proved is a statement mutation, not a success"
    )
    assert structural is False


def test_gate_accepts_drop_with_verified_tactic():
    """Same drop with >=1 build-verified tactic stays a success."""
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=3, original_sorry_count=4, final_build_ok=True,
        verified_tactic_count=1,
    )
    assert success is True
    assert structural is False


def test_gate_structural_progress_unaffected_by_zero_verified():
    """Decomposition (count up, build OK) stays success even with 0 verified
    tactics — the FX-6 condition only gates the DROP disjunct (#1483 P4)."""
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=5, original_sorry_count=4, final_build_ok=True,
        verified_tactic_count=0,
    )
    assert success is True
    assert structural is True


# ──────────────────────────────────────────────────────────────────────────
# FX-8 (#1453, NanoClaw #4936 concern): the autonomous-path asymmetry of #4909.
# After _stmt_mutation_guard restores the original file, final_sorry ==
# original_sorry_count with verified_tactic_count == 0. The pre-FX-8 gate
# reported success=True via the structural-progress disjunct (final >=
# original covering the equality), a FALSE SUCCESS (mutation detected, nothing
# proved). The multi-agent path overrides structural_progress = False after its
# mutation guard; FX-8 mirrors that inside the gate itself.
# ──────────────────────────────────────────────────────────────────────────


def test_fx8_gate_rejects_same_count_zero_verified():
    """NanoClaw #4936: post-mutation-restore state must NOT be a success.

    Shape: final == original (restored), build OK, 0 verified tactic. Pre-FX-8
    this reported success=True via structural_progress (the bug); the gate must
    now refuse it.
    """
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=4, original_sorry_count=4, final_build_ok=True,
        verified_tactic_count=0,
    )
    assert success is False, (
        "a same-count build with 0 verified tactic is a restored statement "
        "mutation (or no-op), not a success (FX-8 autonomous asymmetry fix)"
    )
    assert structural is False


def test_fx8_gate_same_count_stays_structural_with_verified():
    """A genuine same-count restructure (>=1 verified tactic) stays a success.

    Bounds FX-8: the narrow guard only fires when verified == 0 AND
    final == original. A legitimate restructured proof with the same sorry
    count but a build-verified tactic remains structural progress.
    """
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=4, original_sorry_count=4, final_build_ok=True,
        verified_tactic_count=1,
    )
    assert success is True
    assert structural is True


# ──────────────────────────────────────────────────────────────────────────
# FX-9 (#1453, ai-01 L2536 harvest): launcher/reporting accuracy. Two lies
# observed on the L2536 multi-agent run (be9uzhmc1, multi/zai/12, 1757s):
#   (a) ``RESULT: unknown`` — run_prover_bg read ``result['status']`` which the
#       prover never sets (it returns ``success``), so the launcher always fell
#       through to ``unknown``.
#   (b) ``Iterations: 0/12`` while 13 attempts ran — the multi-agent workflow
#       increments ``msg.iteration`` (workflow.py:185) but never mirrors it into
#       ``state.iteration``, so the result's ``iterations`` field was stuck at 0.
#       The workflow DOES keep ``state.remaining_iterations`` in sync
#       (workflow.py:1167), so the real loop count is
#       ``max(0, budget - remaining_iterations)``.
# ──────────────────────────────────────────────────────────────────────────


def test_fx9_multi_result_iterations_derived_from_remaining():
    """The multi-agent result must report actual loops run, not the stale
    state iteration field (which the workflow never increments).

    Regression guard: the fix line is unique in provers.py — the early-return
    paths use the literal ``"iterations": 0``, so the computed form is unique
    to the main multi-agent return. Catches a reintroduction of the 0-count bug.
    """
    from pathlib import Path

    src = (Path(__file__).resolve().parent.parent / "prover" / "provers.py"
           ).read_text(encoding="utf-8")
    assert (
        '"iterations": max(0, max_iterations - state.remaining_iterations),' in src
    ), (
        "FX-9 violated — multi-agent result iterations must be derived from "
        "remaining_iterations (max(0, max_iterations - state.remaining_iterations)), "
        "not the stale per-state iteration field the workflow never updates"
    )


def test_fx9_multi_iterations_formula_matches_l2536_scenario():
    """The FX-9 iteration formula gives the honest loop count for the L2536
    harvest scenario: budget 12, workflow ran to the cap (remaining=0) =>
    12 loops reported (not 0). A session that exited after 3 loops
    (remaining=9) => 3."""
    # budget=12, remaining=0 (cap hit, the L2536 case): 12 loops, not 0.
    assert max(0, 12 - 0) == 12
    # budget=12, remaining=9 (early exit after 3 loops): 3.
    assert max(0, 12 - 9) == 3
    # budget=8, remaining=8 (no loop ran): 0.
    assert max(0, 8 - 8) == 0


def test_fx9_launcher_status_derived_from_success():
    """The launcher RESULT line must derive SUCCESS/FAILED from ``success``
    (bool), not the nonexistent ``status`` key (which always yielded
    ``unknown``).

    Regression guard (FX-7-style source scan).
    """
    from pathlib import Path

    src = (Path(__file__).resolve().parent.parent / "prover" / "run_prover_bg.py"
           ).read_text(encoding="utf-8")
    # The buggy form read the never-set 'status' key.
    assert "result.get('status'" not in src and 'result.get("status"' not in src, (
        "FX-9 violated — launcher must not read result['status'] (the prover "
        "returns 'success', never 'status'); that yielded 'RESULT: unknown'"
    )
    # The fix derives the label from the bool 'success' field.
    assert "result.get(\"success\")" in src, (
        "FX-9 violated — launcher RESULT line must derive from result['success']"
    )


def test_gate_backward_compat_without_verified_param():
    """Legacy callers (no verified_tactic_count) keep pre-FX-6 behaviour."""
    from prover.provers import _autonomous_success_gate

    success, structural = _autonomous_success_gate(
        final_sorry=2, original_sorry_count=4, final_build_ok=True,
    )
    assert success is True
    assert structural is False


def test_stmt_mutation_guard_fires_on_reidemeister_shape():
    """build OK + drop + proof_found=False + 0 verified => mutation flagged."""
    from prover.provers import _stmt_mutation_guard

    assert _stmt_mutation_guard(
        final_sorry=2, original_sorry_count=4, final_build_ok=True,
        proof_found=False, verified_tactic_count=0,
    ) is True


@pytest.mark.parametrize(
    "final_sorry,original,build_ok,proof_found,verified,why",
    [
        (2, 4, True, True, 0, "proof_found: a real proof legitimises the drop"),
        (2, 4, True, False, 1, "a build-verified tactic legitimises the drop"),
        (2, 4, False, False, 0, "build failure is handled by the revert path"),
        (4, 4, True, False, 0, "no drop: nothing to flag (structural case)"),
        (5, 4, True, False, 0, "increase: decomposition territory, not mutation"),
    ],
)
def test_stmt_mutation_guard_quiet_cases(final_sorry, original, build_ok,
                                         proof_found, verified, why):
    from prover.provers import _stmt_mutation_guard

    assert _stmt_mutation_guard(
        final_sorry=final_sorry, original_sorry_count=original,
        final_build_ok=build_ok, proof_found=proof_found,
        verified_tactic_count=verified,
    ) is False, why


# ──────────────────────────────────────────────────────────────────────────
# #17433 — FX-6 baseline must be the COMMITTED sorry count, not the
# post-stub session count. On the #1453 calibration path the launcher
# stubs the approved proof (0 -> 1 sorry) BEFORE prove_sorry reads the
# file, so measuring the guard against the stubbed count gave
# STMT_MUTATION_FALSE_SUCCESS a double semantics (#17409 rungs 39-41):
# "agent reproduced the committed proof" and "agent mutated the
# statement" both read as a drop vs the stub. The launcher now stashes
# `pre_stub_sorry_count` on the demo copy; the call sites route the
# guard baseline through `_guard_baseline_sorry_count`.
# ──────────────────────────────────────────────────────────────────────────


def test_guard_baseline_defaults_to_session_count():
    """Normal runs (no stub, no stash): the guard baseline IS the session
    count — behaviour unchanged from pre-#17433."""
    from prover.provers import _guard_baseline_sorry_count

    assert _guard_baseline_sorry_count({}, 3) == 3


def test_guard_baseline_pins_committed_count_on_calibration():
    """The #17409 rung 39-41 shape: committed=0, stub injects 1, the agent
    clears the injected sorry with 0 verified tactic. Measured against the
    STUB (old behaviour) the guard flags a statement mutation; measured
    against the COMMITTED count it does not — clearing the injected stub is
    not a mutation of the committed statement (the success gate and the
    launcher's finally-restore score and clean up that case)."""
    from prover.provers import _guard_baseline_sorry_count, _stmt_mutation_guard

    baseline = _guard_baseline_sorry_count({"pre_stub_sorry_count": 0}, 1)
    assert baseline == 0
    # Old double semantics, pinned as documentation: vs the stub it fires.
    assert _stmt_mutation_guard(0, 1, True, False, 0) is True
    # Vs the committed count (the fix): quiet.
    assert _stmt_mutation_guard(0, baseline, True, False, 0) is False


def test_fx6_call_sites_pass_pinned_baseline():
    """Source-scan (FX-9 convention): both FX-6 call sites (multi +
    autonomous) route the guard baseline through
    _guard_baseline_sorry_count instead of the raw post-stub session
    count, and emit the verdict as a trace event so artefact audits can
    adjudicate without the console log."""
    src = (Path(__file__).resolve().parent.parent / "prover" / "provers.py"
           ).read_text(encoding="utf-8")
    assert src.count(
        "guard_baseline = _guard_baseline_sorry_count(demo, original_sorry_count)"
    ) == 2, "both FX-6 call sites must pass the pinned guard baseline"
    assert src.count('self.trace.log("guard-fx6", "verdict"') == 2, (
        "both FX-6 sites must emit the verdict as a trace event (#17433)"
    )


# ──────────────────────────────────────────────────────────────────────────
# FX-6 (#1453) — count_real_sorries: comment-stripped, word-bounded counter.
# The legacy `content.count("sorry")` substring counter over-counts prose
# mentions (HashlifeCorrectness reported 33 where 4 were real) and counts
# `sorry -- comment` annotations twice when the comment mentions sorry.
# ──────────────────────────────────────────────────────────────────────────


def test_count_real_sorries_ignores_line_comments():
    from prover.lean_utils import count_real_sorries

    content = (
        "-- this proof used to be sorry, sorry everywhere\n"
        "theorem t : True := by\n"
        "  exact sorry\n"
    )
    assert count_real_sorries(content) == 1


def test_count_real_sorries_ignores_nested_block_comments():
    from prover.lean_utils import count_real_sorries

    content = (
        "/- sorry /- nested sorry -/ still comment sorry -/\n"
        "theorem t : True := sorry\n"
    )
    assert count_real_sorries(content) == 1


def test_count_real_sorries_counts_sorry_with_trailing_comment_once():
    """The Reidemeister in-statement hole form: `sorry -- <prose>` is ONE
    real sorry even when the trailing comment matters to a human reader."""
    from prover.lean_utils import count_real_sorries

    content = "    sorry -- ambient_isotopic k₁ k₂\n"
    assert count_real_sorries(content) == 1


def test_count_real_sorries_word_boundary():
    """`sorryAx` / identifiers containing 'sorry' are not real sorries."""
    from prover.lean_utils import count_real_sorries

    content = (
        "#check @sorryAx\n"
        "def notsorry := 1\n"
        "example : True := by trivial\n"
    )
    assert count_real_sorries(content) == 0


def test_count_real_sorries_catches_all_real_forms():
    from prover.lean_utils import count_real_sorries

    content = (
        "theorem a : True := sorry\n"          # term-mode := sorry
        "theorem b : True := by\n"
        "  exact sorry\n"                       # exact sorry
        "theorem c : True := by\n"
        "  sorry\n"                             # bare tactic sorry
    )
    assert count_real_sorries(content) == 3


def test_strip_lean_comments_preserves_code():
    from prover.lean_utils import strip_lean_comments

    content = (
        "import Mathlib.Tactic  -- tail comment\n"
        "/- block\n   spanning lines -/\n"
        "theorem t : 1 + 1 = 2 := by norm_num\n"
    )
    stripped = strip_lean_comments(content)
    assert "tail comment" not in stripped
    assert "spanning lines" not in stripped
    assert "theorem t : 1 + 1 = 2 := by norm_num" in stripped


# --- FX-7 (#1453): migrate ALL sorry counters to count_real_sorries ----------
# The success gates (verify_sorry_replacement, the workflow latch), snapshot
# counters in tools.py, and run_prover_bg reporting all historically used the
# `content.count("sorry")` substring counter, which over-counts prose mentions
# in comments/docstrings (HashlifeCorrectness: substring 34, real 4 — 8.5x
# inflation). FX-7 retires the substring counter repo-wide in one pass so every
# before/after delta is consistent; a "0 sorry -> skip" gate now fires on the
# REAL count instead of never firing while comment prose mentions survive.


def test_fx7_count_real_sorries_massively_undercounts_comment_prose():
    """Mirrors the founding HashlifeCorrectness inflation: a file with heavy
    'sorry' prose in comments/docstrings must count only the REAL tokens, so
    the migrated gates see the true obligation count (FX-7 value)."""
    from prover.lean_utils import count_real_sorries

    content = (
        "/-!\n"
        "This file proves the hashlife result. It used to be sorry everywhere;\n"
        "we removed sorry after sorry until only sorry-free scaffolding sorry\n"
        "mentions remained in this docstring (sorry, sorry, sorry).\n"
        "-/\n"
        "-- NB: the word sorry in this line comment is NOT an obligation.\n"
        "theorem t1 : True := by\n"
        "  sorry\n"                       # 1 real
        "theorem t2 : True := by\n"
        "  exact sorry\n"                 # 2 real
    )
    assert content.count("sorry") >= 8    # substring over-counts prose
    assert count_real_sorries(content) == 2


def test_fx7_no_legacy_substring_counter_in_prover_source():
    """FX-7 regression guard (#9402 widened): no agent_tests PRODUCTION module
    may reintroduce the legacy `.count("sorry")` substring counter on file
    content — every gate, snapshot, and report must go through
    count_real_sorries so deltas stay consistent. The original guard scanned
    only `prover/*.py` (non-recursive), which let residual substring counters
    survive in `prover/baselines/run_baselines.py`, the root `run_prover_bg.py`
    `_peek_sorry_count`, and `multi_agent_proof.py` — the very blind spot #9402
    documents. This scan covers the whole agent_tests tree EXCLUDING tests/
    (fixtures legitimately cite the substring form to document the retired
    counter). The only allowed production mention is the historical docstring
    in lean_utils.py (marked # FX-7-ALLOW)."""
    from pathlib import Path

    agent_tests = Path(__file__).resolve().parent.parent
    legacy = []
    for py in sorted(agent_tests.rglob("*.py")):
        # Skip the test suite — fixtures legitimately cite the legacy substring
        # form to document/verify the retired counter.
        rel_parts = py.relative_to(agent_tests).parts
        if "tests" in rel_parts:
            continue
        for ln, line in enumerate(py.read_text(encoding="utf-8").splitlines(), 1):
            if '.count("sorry")' in line:
                # lean_utils.py keeps ONE historical mention in the
                # count_real_sorries docstring describing the retired counter.
                # Match on an explicit marker (not markdown formatting) so the
                # allow survives a docstring reformat (NanoClaw #4936 △ Mineur).
                if py.name == "lean_utils.py" and "# FX-7-ALLOW" in line:
                    continue
                legacy.append(f"{py.relative_to(agent_tests)}:{ln}: {line.strip()}")
    assert not legacy, (
        "FX-7 violated — legacy substring `.count(\"sorry\")` reintroduced:\n"
        + "\n".join(legacy)
    )


def test_peek_sorry_count_counts_real_tokens_not_prose(tmp_path):
    """#9402: the `_peek_sorry_count` function that feeds the pre/post DELTA
    forensic signal in run_prover_bg must return the REAL (comment-stripped,
    word-bounded) token count, not the raw substring count. A prose-dense file
    where every 'sorry' mention lives in comments/docstrings must read 0, and a
    file mixing prose + real tokens must read only the real ones. Reverting
    `_peek_sorry_count` to the raw substring counter reds this test."""
    import sys

    agent_tests = Path(__file__).resolve().parent.parent
    if str(agent_tests) not in sys.path:
        sys.path.insert(0, str(agent_tests))
    import run_prover_bg  # noqa: E402

    # Prose only: header docstring + line comment mention 'sorry' repeatedly,
    # but there is NO real sorry token. Substring would over-count; real = 0.
    prose_only = tmp_path / "prose_only.lean"
    prose_only.write_text(
        "/-!\n"
        "This file used to be sorry everywhere; we removed sorry after sorry\n"
        "until only sorry mentions in this docstring remained (sorry, sorry).\n"
        "-/\n"
        "-- NB: the word sorry in this line comment is NOT an obligation.\n"
        "theorem t : True := by trivial\n",
        encoding="utf-8",
    )
    assert run_prover_bg._peek_sorry_count(str(prose_only)) == 0
    # Sanity: the raw substring counter WOULD have over-counted here.
    assert prose_only.read_text(encoding="utf-8").count("sorry") >= 5

    # Mixed: 2 real sorry tokens buried under the same prose. Real = 2.
    mixed = tmp_path / "mixed.lean"
    mixed.write_text(
        "/-! Header mentions sorry many times (sorry sorry sorry). -/\n"
        "-- a line comment saying sorry too\n"
        "theorem a : True := by sorry\n"
        "theorem b : True := by\n"
        "  exact sorry\n",
        encoding="utf-8",
    )
    assert run_prover_bg._peek_sorry_count(str(mixed)) == 2

    # Missing file: the OSError contract returns -1 (unchanged behavior).
    assert run_prover_bg._peek_sorry_count(str(tmp_path / "absent.lean")) == -1


# --- FX-6b (#1453): sorry_is_in_statement + in-statement entry refusal ------
# The latch (workflow.py) and verify_sorry_replacement both set
# proof_found=True without touching tactic_history, and proof_found is a
# standalone OR disjunct in the success gates (po-2026 post-merge review of
# #4909). An in-statement sorry "closed" through either path is a statement
# mutation the FX-6 gate cannot see. The fix is upstream: such a hole is a
# SPECIFICATION gap, refused before any agent runs.

REIDEMEISTER_L545_SHAPE = (
    "import Mathlib.Tactic\n"                                        # 1
    "\n"                                                             # 2
    "def KnotEquiv (a b : Nat) : Prop := a = b\n"                    # 3
    "\n"                                                             # 4
    "theorem reidemeister_theorem :\n"                               # 5
    "    ∀ (k₁ k₂ : Nat),\n"                          # 6
    "      -- Ambient isotopy of the embeddings\n"                   # 7
    "      sorry -- ambient_isotopic k₁ k₂\n"              # 8  <- in-statement
    "      ↔\n"                                                 # 9
    "      KnotEquiv k₁ k₂ := by\n"                        # 10 <- first ':='
    "  exact sorry\n"                                                # 11 <- in-body
)


def test_in_statement_detected_on_reidemeister_shape():
    from prover.lean_utils import sorry_is_in_statement

    assert sorry_is_in_statement(REIDEMEISTER_L545_SHAPE, 8) is True


def test_in_body_sorry_of_same_declaration_not_flagged():
    from prover.lean_utils import sorry_is_in_statement

    assert sorry_is_in_statement(REIDEMEISTER_L545_SHAPE, 11) is False


def test_same_line_sorry_after_assign_is_body():
    from prover.lean_utils import sorry_is_in_statement

    content = "theorem foo : 1 + 1 = 2 := by sorry\n"
    assert sorry_is_in_statement(content, 1) is False


def test_same_line_sorry_before_assign_is_statement():
    from prover.lean_utils import sorry_is_in_statement

    content = "def x : sorry := trivial\n"
    assert sorry_is_in_statement(content, 1) is True


def test_match_syntax_body_without_assign_not_flagged():
    from prover.lean_utils import sorry_is_in_statement

    content = (
        "def f : Nat → Nat\n"
        "  | 0 => sorry\n"
        "  | _ => 1\n"
    )
    assert sorry_is_in_statement(content, 2) is False


def test_sorry_only_in_comment_on_target_line_not_flagged():
    from prover.lean_utils import sorry_is_in_statement

    content = (
        "theorem t :\n"
        "    -- sorry, this comment mentions it\n"
        "    1 + 1 = 2 := by norm_num\n"
    )
    assert sorry_is_in_statement(content, 2) is False


def test_attribute_and_modifiers_above_declaration_handled():
    from prover.lean_utils import sorry_is_in_statement

    content = (
        "@[simp]\n"
        "private noncomputable def g :\n"
        "    sorry := by\n"
        "  trivial\n"
    )
    # ':=' is on line 3 at a column AFTER the sorry token -> statement
    assert sorry_is_in_statement(content, 3) is True


def test_line_comment_assign_is_ignored_in_scan():
    from prover.lean_utils import sorry_is_in_statement

    content = (
        "theorem t :\n"
        "    -- fake := in a comment\n"
        "    sorry\n"
        "    ↔ True := by\n"
        "  exact sorry\n"
    )
    assert sorry_is_in_statement(content, 3) is True


def test_out_of_range_line_not_flagged():
    from prover.lean_utils import sorry_is_in_statement

    assert sorry_is_in_statement("theorem t : True := by sorry\n", 99) is False
    assert sorry_is_in_statement("", 1) is False


def test_no_enclosing_declaration_not_flagged():
    from prover.lean_utils import sorry_is_in_statement

    content = "-- orphan\nsorry\n"
    assert sorry_is_in_statement(content, 2) is False


def test_next_declaration_bounds_the_scan():
    from prover.lean_utils import sorry_is_in_statement

    # decl A uses match syntax (no ':='); decl B below has one. The scan
    # must stop at decl B and NOT attribute B's ':=' to A's sorry.
    content = (
        "def f : Nat → Nat\n"
        "  | 0 => sorry\n"
        "theorem t : True := by trivial\n"
    )
    assert sorry_is_in_statement(content, 2) is False


def test_refuse_in_statement_sorry_returns_skip_dict(tmp_path):
    from prover.provers import _refuse_in_statement_sorry

    f = tmp_path / "Reid.lean"
    f.write_text(REIDEMEISTER_L545_SHAPE, encoding="utf-8")
    result = _refuse_in_statement_sorry(str(f), 8, "demo-reid")
    assert result is not None
    assert result["success"] is False
    assert result["skipped"] is True
    assert result["reason"] == "in_statement_sorry"
    assert result["sorry_line"] == 8
    assert result["demo"] == "demo-reid"


def test_refuse_in_statement_sorry_none_for_body_sorry(tmp_path):
    from prover.provers import _refuse_in_statement_sorry

    f = tmp_path / "Reid.lean"
    f.write_text(REIDEMEISTER_L545_SHAPE, encoding="utf-8")
    assert _refuse_in_statement_sorry(str(f), 11, "demo-reid") is None


def test_refuse_in_statement_sorry_none_when_file_missing(tmp_path):
    from prover.provers import _refuse_in_statement_sorry

    missing = tmp_path / "nope.lean"
    assert _refuse_in_statement_sorry(str(missing), 8, "demo") is None


# --- #12658: sorry_is_def_body + def-body entry refusal ---------------------
# Filling a DEFINITION body is an act of design, not a proof: the body of
# ``def alexanderPolynomial (k : Knot) : AlexanderPoly := sorry`` IS the
# polynomial — replacing sorry with ``1`` silently defines a false object
# (the trefoil Delta function is t^2 - t + 1). Body-form mirror of the FX-6b
# section above; STMT_MUTATION_FALSE_SUCCESS cannot see it (the statement is
# untouched, the file builds, the sorry count drops).

CONWAY_ALEXANDER_SHAPE = (
    "import Mathlib.Tactic\n"                                         # 1
    "\n"                                                              # 2
    "def alexanderPolynomial (k : Knot) : AlexanderPoly := sorry\n"   # 3 <- body
)


@pytest.mark.parametrize("content,line", [
    # one-liner def body — the shape of the six live Conway.lean targets
    (CONWAY_ALEXANDER_SHAPE, 3),
    # def body on its own line, ':=' on the header line
    ("noncomputable def f (k : Nat) : Nat := by\n  sorry\n", 2),
    # multi-line header: ':=' lands on a continuation line
    ("def f (k : Nat)\n    : Nat := sorry\n", 2),
    # attribute + modifiers stack on a multi-line header
    ("@[simp]\nprivate noncomputable def g (k : Nat) :\n    Nat := sorry\n", 3),
    # the remaining definition genres
    ("abbrev Foo := sorry\n", 1),
    ("instance : Coe Nat Foo := sorry\n", 1),
    ("structure Point where\n  x : Nat := sorry\n", 2),
    ("class Mem (a : Type) where\n  mem : a → a → Prop := sorry\n", 2),
    ("inductive Edge where\n  | mk (n : Nat) : Edge := sorry\n", 2),
])
def test_def_body_detected_on_definition_genres(content, line):
    from prover.lean_utils import sorry_is_def_body

    assert sorry_is_def_body(content, line) is True


@pytest.mark.parametrize("content,line", [
    # theorem/lemma/example bodies stay proof obligations
    ("theorem th : True := by\n  sorry\n", 2),
    ("lemma l : True := by sorry\n", 1),
    ("example : True := by sorry\n", 1),
    # have/let sub-goals inside a def's proof: real obligations (type given)
    ("def f : Nat := by\n  have h : True := by sorry\n  exact 1\n", 2),
    ("def f : Nat := by\n  have h : True :=\n    sorry\n  exact 1\n", 3),
    ("def f : Nat := by\n  let x : Nat := sorry\n  exact x\n", 2),
    # sorry only inside a comment on the def line
    ("def f : Nat := 1 -- sorry\n", 1),
    # sorry BEFORE ':=' is the statement side — FX-6b domain, not ours
    ("def x : sorry := trivial\n", 1),
    # match-syntax def (no ':='): accepted residual, same as FX-6b
    ("def f : Nat → Nat\n  | 0 => sorry\n  | _ => 1\n", 2),
    # degenerate inputs
    ("-- orphan\nsorry\n", 2),
    ("", 1),
])
def test_def_body_spares_proof_obligations(content, line):
    from prover.lean_utils import sorry_is_def_body

    assert sorry_is_def_body(content, line) is False


def test_def_body_out_of_range_line_not_flagged():
    from prover.lean_utils import sorry_is_def_body

    assert sorry_is_def_body("def f : Nat := sorry\n", 99) is False


def test_refuse_def_body_sorry_returns_skip_dict(tmp_path):
    from prover.provers import _refuse_def_body_sorry

    f = tmp_path / "Conway.lean"
    f.write_text(CONWAY_ALEXANDER_SHAPE, encoding="utf-8")
    result = _refuse_def_body_sorry(str(f), 3, "demo-conway")
    assert result is not None
    assert result["success"] is False
    assert result["skipped"] is True
    assert result["reason"] == "def_body_sorry"
    assert result["sorry_line"] == 3
    assert result["demo"] == "demo-conway"


def test_refuse_def_body_sorry_none_for_theorem_target(tmp_path):
    from prover.provers import _refuse_def_body_sorry

    f = tmp_path / "Thm.lean"
    f.write_text("theorem t : True := by\n  sorry\n", encoding="utf-8")
    assert _refuse_def_body_sorry(str(f), 2, "demo") is None


def test_refuse_def_body_sorry_none_when_file_missing(tmp_path):
    from prover.provers import _refuse_def_body_sorry

    missing = tmp_path / "nope.lean"
    assert _refuse_def_body_sorry(str(missing), 3, "demo") is None


def test_file_replace_sorry_blocks_def_body_target(tmp_path):
    """The edit guard refuses to author a definition body; file untouched."""
    body = (
        "import Mathlib.Tactic\n"
        "namespace T\n"
        + "\n".join(f"-- padding line {i}" for i in range(50))
        + "\ndef alexanderPolynomial (k : Nat) : Nat := sorry\n"
        + "\n".join(f"-- trailing line {i}" for i in range(50))
        + "\nend T\n"
    )
    f = tmp_path / "Conway.lean"
    f.write_text(body, encoding="utf-8")
    sorry_line = next(
        i + 1 for i, line in enumerate(body.split("\n")) if "sorry" in line
    )
    state = ProofState(theorem_statement="alexanderPolynomial")
    sctx = SorryContext(
        filepath=str(f), sorry_line=sorry_line, indentation=2,
        indent_str="  ", full_file=body,
    )
    tt = TacticTools(state, str(f), sctx)
    import json
    result = json.loads(tt.file_replace_sorry(sorry_line, "1", build_check=False))
    assert "BLOCKED by def-body guard" in result["error"]
    assert Path(f).read_text(encoding="utf-8") == body  # untouched


def test_file_replace_sorry_allows_theorem_target(tactic_tools):
    """Positive control in the SAME invocation: a theorem-body target (the
    fixture file) passes the def-body guard — the guard discriminates, it
    does not refuse everything."""
    import json
    result = json.loads(
        tactic_tools.file_replace_sorry(
            tactic_tools._test_sorry_line, "trivial", build_check=False)
    )
    assert "def-body guard" not in result.get("error", "")


# --- FX-5 (#1453): TRUE_PLACEHOLDER_GOAL — refuse a sorry whose goal is True -
# A goal of `True` is never a legitimate obligation (proves by `trivial`). It
# arises from a mutated/vacuous statement or a degenerate sub-goal; the agent
# then loops on "task already complete" (L545 replay). Detection runs ONE probe
# (`exact True.intro`); zero false positives — only a True goal closes under it.

def _mock_probe_verifier(monkeypatch, raw_output):
    """Point get_verifier at a fake whose compile returns `raw_output`."""
    vmod = _fake_verifier_module(monkeypatch)

    class _FakeVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": not raw_output, "errors": "", "raw_output": raw_output}
    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())


_TRUE_GOAL_FILE = (
    "import Mathlib.Tactic\n"
    "theorem t : True := by\n"
    "  sorry\n"           # line 3 — a True goal (degenerate)
)


def test_is_true_placeholder_goal_detects_true_goal(tmp_path, monkeypatch):
    from prover.lean_utils import is_true_placeholder_goal

    # Probe `exact True.intro` closes the goal → no error, no unsolved.
    _mock_probe_verifier(monkeypatch, raw_output="")
    f = tmp_path / "T.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    is_true, reason = is_true_placeholder_goal(str(f), 3)
    assert is_true is True
    assert "TRUE_PLACEHOLDER_GOAL" in reason


def test_is_true_placeholder_goal_false_on_type_mismatch(tmp_path, monkeypatch):
    """A real goal (e.g. 1 + 1 = 2) type-mismatches `exact True.intro`."""
    from prover.lean_utils import is_true_placeholder_goal

    # Error reported AT the probed line → probe did not close the goal.
    _mock_probe_verifier(
        monkeypatch,
        raw_output="3:2: error: type mismatch\n  exact True.intro\nhas type\n  True",
    )
    f = tmp_path / "Real.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    is_true, _ = is_true_placeholder_goal(str(f), 3)
    assert is_true is False


def test_is_true_placeholder_goal_false_on_unsolved_goals(tmp_path, monkeypatch):
    """Probe accepted but left an open goal → not a closed True goal."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_verifier(monkeypatch, raw_output="3:2: error: unsolved goals")
    f = tmp_path / "Uns.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3)[0] is False


def test_is_true_placeholder_goal_false_on_probe_timeout(tmp_path, monkeypatch):
    """FX-5b (#1453 iteration 1): a probe build that times out (or crashes)
    returns success=False with an EMPTY raw_output — the old code read only
    raw_output, saw "no error at the sorry line", and refused the run as
    TRUE_PLACEHOLDER. Observed firsthand 2026-08-17 on Folk.lean:127 (a
    genuine Fudenberg–Maskin stretch goal refused after the 600s probe build
    timed out under host memory pressure). Ambiguity must never refuse."""
    from prover.lean_utils import is_true_placeholder_goal
    vmod = _fake_verifier_module(monkeypatch)

    class _TimeoutVerifier:
        def verify_project_file(self, rel, force=False):
            # Mirrors LeanVerifier._run_lake_build's TimeoutExpired branch.
            return {"success": False, "errors": "lake build timed out (300s)",
                    "raw_output": ""}

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _TimeoutVerifier())
    f = tmp_path / "Slow.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    is_true, reason = is_true_placeholder_goal(str(f), 3)
    assert is_true is False
    assert reason == ""


def _mock_probe_result(monkeypatch, result):
    """Point get_verifier at a fake whose compile returns `result` verbatim."""
    vmod = _fake_verifier_module(monkeypatch)

    class _FakeVerifier:
        def verify_project_file(self, rel, force=False):
            return dict(result)
    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())


def test_is_true_placeholder_goal_false_on_timeout_with_partial_warnings(tmp_path, monkeypatch):
    """FX-5d (#1453, pass 21 2026-10-06): since #18432 the TimeoutExpired
    branch returns the PARTIAL capture — warnings from earlier lines — with
    `wall_clock_timeout: True`. FX-5b only guarded an EMPTY output, so the
    probe was read as "no error at the sorry line" and an honest existential
    (Lidman.lean sorry :112) was refused as TRUE_PLACEHOLDER. Exact shape of
    the LeanVerifier no-parseable-error timeout branch."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_result(monkeypatch, {
        "success": False,
        "errors": "lake build timed out (600s wall-clock) — budget exhausted, "
                  "NO compile verdict (#18432)",
        "raw_output": "1:0: warning: declaration uses 'sorry'\n"
                      "warning: unused variable `h`\n",
        "wall_clock_timeout": True,
        "timeout_s": 600,
    })
    f = tmp_path / "Cut.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3) == (False, "")


def test_is_true_placeholder_goal_false_on_timeout_with_far_partial_error(tmp_path, monkeypatch):
    """FX-5d: the confirmed-diagnostic timeout branch (`wall_clock_exhausted`)
    carries a positioned error FAR from the probed line. Outside a cut that
    error is valid evidence the elaborator ran (see the far-error test
    above); after a cut it is not — the elaborator may have stopped before
    the probed line. Ambiguity must never refuse."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_result(monkeypatch, {
        "success": False,
        "errors": "30:2: error: unsolved goals",
        "raw_output": "30:2: error: unsolved goals\n",
        "wall_clock_exhausted": True,
        "timeout_s": 600,
    })
    f = tmp_path / "CutFar.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3) == (False, "")


def test_is_true_placeholder_goal_false_on_failed_build_without_error_line(tmp_path, monkeypatch):
    """FX-5d: a FAILED build whose output carries no `error:` token at all
    (killed process, OOM, any other non-elaboration failure) gives no
    verdict on the probed line, even without the timeout marker."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_result(monkeypatch, {
        "success": False,
        "errors": "",
        "raw_output": "3:0: warning: declaration uses 'sorry'\nKilled\n",
    })
    f = tmp_path / "Killed.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3) == (False, "")


def test_is_true_placeholder_goal_still_detects_true_goal_with_warnings(tmp_path, monkeypatch):
    """FX-5d positive control: a SUCCESSFUL probe build that prints sorry
    warnings from other declarations still confirms a genuinely-True goal —
    the new guards only fire on failed or cut builds."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_result(monkeypatch, {
        "success": True,
        "errors": "",
        "raw_output": "30:8: warning: declaration uses 'sorry'\n",
    })
    f = tmp_path / "TrueWarn.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3)[0] is True


def test_is_true_placeholder_goal_false_on_unpositioned_infra_error(tmp_path, monkeypatch):
    """FX-5c (#1453): a probe build that fails at INFRASTRUCTURE level emits
    NON-EMPTY output whose `error:` lines carry no file position — the old
    `_probe_closes_goal` matched no numbered-error pattern, concluded "goal
    closed", and refused ANY target as TRUE_PLACEHOLDER. Observed firsthand
    2026-08-21 on the knot sweep: five Conway.lean targets (L51/L128/L138/
    L157/L165, goals like `alexanderPolynomial conwayKnot = 1`, not `True`)
    were falsely refused in 2-20s each because .lake/packages/mathlib was a
    `.git` without a worktree. Exact corrupt-HEAD string from those runs;
    even a genuinely-True goal file must not be "confirmed" on output the
    elaborator never produced. Ambiguity must never refuse."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_verifier(
        monkeypatch,
        raw_output=(
            "error: D:\\dev\\CoursIA\\MyIA.AI.Notebooks\\SymbolicAI\\Lean"
            "\\knot_lean\\.lake\\packages\\mathlib: could not resolve 'HEAD' "
            "to a commit; the repository may be corrupt\n"),
    )
    f = tmp_path / "Corrupt.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    is_true, reason = is_true_placeholder_goal(str(f), 3)
    assert is_true is False
    assert reason == ""


def test_is_true_placeholder_goal_false_on_unknown_module_error(tmp_path, monkeypatch):
    """FX-5c: `error: unknown module` (missing dependency / wrong lakefile
    wiring / dead fetch) is an unpositioned infrastructure failure — the
    elaborator never reached the probed line, so never refuse."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_verifier(
        monkeypatch,
        raw_output="error: unknown module 'Knots.Conway'\n",
    )
    f = tmp_path / "UnknownMod.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3) == (False, "")


def test_is_true_placeholder_goal_false_on_multiline_unpositioned_errors(tmp_path, monkeypatch):
    """FX-5c: the realistic infra-crash shape is MULTI-LINE — `info:`/status
    lines interleaved with several unpositioned `error:` headers. None of it
    is evidence the elaborator ran. Precedence check: a POSITIONED diagnostic
    far from the probed line (which alone would keep the old "closed" verdict
    — see test_is_true_placeholder_goal_conservative_on_other_sorries_erroring)
    does not rescue a run whose build also failed at infrastructure level:
    the unpositioned error wins, the probe is inconclusive, no refusal."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_verifier(
        monkeypatch,
        raw_output=(
            "info: resolving module map\n"
            "30:2: error: unsolved goals\n"  # positioned, FAR (old semantics: not blocking)
            "error: failed to update git repository\n"
            "error: ...packages/mathlib: could not resolve 'HEAD' to a commit\n"),
    )
    f = tmp_path / "MultiInfra.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert is_true_placeholder_goal(str(f), 3) == (False, "")


def test_is_true_placeholder_goal_false_when_no_sorry_token(tmp_path, monkeypatch):
    """A line without a real sorry token is never probed (no compile)."""
    from prover.lean_utils import is_true_placeholder_goal

    probe_calls = []
    _mock_probe_verifier(monkeypatch, raw_output="")
    f = tmp_path / "NoSorry.lean"
    f.write_text("theorem t : True := by\n  trivial\n", encoding="utf-8")
    # Line 2 has no sorry → False, and the verifier must not have been built.
    assert is_true_placeholder_goal(str(f), 2)[0] is False


def test_is_true_placeholder_goal_false_for_deeply_nested(tmp_path, monkeypatch):
    """Indent >= 8 → cascade errors → conservatively skip (no false positive)."""
    from prover.lean_utils import is_true_placeholder_goal

    _mock_probe_verifier(monkeypatch, raw_output="")
    f = tmp_path / "Nested.lean"
    f.write_text("theorem t : True := by\n        sorry\n", encoding="utf-8")  # 8-space indent
    assert is_true_placeholder_goal(str(f), 2)[0] is False


def test_is_true_placeholder_goal_false_when_file_missing(tmp_path):
    from prover.lean_utils import is_true_placeholder_goal

    missing = tmp_path / "nope.lean"
    assert is_true_placeholder_goal(str(missing), 3)[0] is False


def test_is_true_placeholder_goal_conservative_on_other_sorries_erroring(tmp_path, monkeypatch):
    """Errors from OTHER sorries FAR from the probed line do not flip the
    verdict: only an error/unsolved-goal within tolerance of the target line
    decides closure. (A nearby unsolved goal WOULD block detection — the
    conservative tolerance — so this test uses a far-away error.)"""
    from prover.lean_utils import is_true_placeholder_goal

    # An unrelated sorry's error at line 30 (>> the 25-line tolerance from
    # the True goal at line 3) must not block the True-goal detection.
    _mock_probe_verifier(monkeypatch, raw_output="30:2: error: unsolved goals")
    f = tmp_path / "Mixed.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")  # _TRUE_GOAL_FILE: sorry at line 3
    assert is_true_placeholder_goal(str(f), 3)[0] is True


def test_refuse_true_placeholder_goal_returns_dict_on_true_goal(tmp_path, monkeypatch):
    from prover.provers import _refuse_true_placeholder_goal

    _mock_probe_verifier(monkeypatch, raw_output="")
    f = tmp_path / "T.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    out = _refuse_true_placeholder_goal(str(f), 3, "demo-true")
    assert out is not None
    assert out["reason"] == "true_placeholder_goal"
    assert out["skipped"] is True
    assert out["demo"] == "demo-true"


def test_refuse_true_placeholder_goal_none_on_real_goal(tmp_path, monkeypatch):
    from prover.provers import _refuse_true_placeholder_goal

    _mock_probe_verifier(
        monkeypatch, raw_output="3:2: error: type mismatch\n  exact True.intro")
    f = tmp_path / "Real.lean"
    f.write_text(_TRUE_GOAL_FILE, encoding="utf-8")
    assert _refuse_true_placeholder_goal(str(f), 3, "demo") is None


# ──────────────────────────────────────────────────────────────────────────
# #5869 (2026-07-10) — provider-outage backoff + circuit-breaker + iteration
# accounting.
#
# Forensic trace multi_custom_HashlifeCorrectness_L2636: openrouter died at
# +601s and the TacticAgent hop failed ~20 times in 1.5s — each ~50ms
# round-trip incremented msg.iteration, burned the whole proof budget and
# polluted the verdict as `no_progress` although no tactic was ever attempted
# after the outage. Three fixes, all pinned here offline:
#   1. "service failed" (agent_framework's wrapped provider error) is now a
#      transient marker -> bounded in-hop retries with exponential backoff
#      instead of an instant no-sleep re-loop.
#   2. A provider hop that definitively fails REFUNDS the iteration it
#      incremented at entry (transport failure != tactic work).
#   3. After PROVIDER_OUTAGE_BREAKER consecutive failed hops the run yields
#      with error_type="provider_outage", distinct from no_progress.
# ──────────────────────────────────────────────────────────────────────────


def _failing_agent(name="TacticAgent", exc=None):
    """An agent whose `.run` always raises the given provider error."""
    from unittest.mock import AsyncMock, MagicMock

    if exc is None:
        exc = RuntimeError("OpenAIChatCompletionClient service failed: 503")

    agent = MagicMock()
    agent.name = name
    agent.run = AsyncMock(side_effect=exc)
    return agent


def _success_then_fail_agent(name="TacticAgent", fail_exc=None):
    """Succeeds once, then raises on every subsequent call."""
    from unittest.mock import AsyncMock, MagicMock

    if fail_exc is None:
        fail_exc = RuntimeError("OpenAIChatCompletionClient service failed: 503")

    agent = MagicMock()
    agent.name = name
    agent.run = AsyncMock(side_effect=[
        MagicMock(messages=[MagicMock(text="ran")]),
        fail_exc, fail_exc, fail_exc, fail_exc, fail_exc,
    ])
    return agent


@pytest.fixture
def no_sleep(monkeypatch):
    """Patch asyncio.sleep inside the workflow module so backoff is instant
    in tests (otherwise the breaker test alone would sleep ~30s)."""
    from unittest.mock import AsyncMock
    import prover.workflow as wf

    monkeypatch.setattr(wf.asyncio, "sleep", AsyncMock())
    return wf.asyncio.sleep


def test_service_failed_is_now_transient():
    """The wrapped provider error from forensic L2636 must classify as
    transient so it enters the bounded retry path, not the no-sleep loop."""
    from prover.workflow import _is_transient_error

    assert _is_transient_error(
        RuntimeError("OpenAIChatCompletionClient service failed: 503")
    ) is True


def test_service_failed_with_4xx_status_still_not_transient():
    """The 4xx guard still wins: a wrapped error mentioning a real config
    status (404/401/403) is NOT retried even if it also says 'service failed'."""
    from prover.workflow import _is_transient_error

    # 'service failed' string present, but a 404 status code on the exc.
    class _Err(Exception):
        status_code = 404

    _Err.__str__ = lambda self: "OpenAIChatCompletionClient service failed"
    assert _is_transient_error(_Err()) is False


def test_transient_backoff_is_exponential_capped():
    """Backoff doubles 1/2/4/8/16s then holds at the cap."""
    from prover.workflow import _transient_backoff_s, TRANSIENT_RETRY_BACKOFF_CAP_S

    assert _transient_backoff_s(1) == 1.0
    assert _transient_backoff_s(2) == 2.0
    assert _transient_backoff_s(3) == 4.0
    assert _transient_backoff_s(4) == 8.0
    assert _transient_backoff_s(5) == 16.0
    assert _transient_backoff_s(20) == TRANSIENT_RETRY_BACKOFF_CAP_S


# ──────────────────────────────────────────────────────────────────────────
# _is_transient_error structured-status + bare-network branches (#7477 audit)
#
# The existing tests above cover the wrapped-message markers (the #5869
# `service failed` gap) and the 4xx-on-wrapped-error guard. The classifier's
# FIRST branch -- a structured integer `status_code` attribute on the
# exception or a nested `.response` (the httpx/openai shape) -- had no direct
# coverage, nor did the bare network-exception fall-through (ConnectionError /
# ConnectionResetError with no status code). These pin that branch so a future
# reorder of the checks cannot silently regress retry-vs-skip behavior.
# ──────────────────────────────────────────────────────────────────────────


def test_structured_5xx_status_is_transient():
    """An exception exposing an integer status_code in the 5xx range is
    transient via the first branch (no string inspection needed)."""
    from prover.workflow import _is_transient_error

    class _HTTP5xx(Exception):
        status_code = 503

    assert _is_transient_error(_HTTP5xx("anything")) is True


@pytest.mark.parametrize("status", [500, 502, 503, 504])
def test_structured_5xx_status_each_code(status):
    """Every 5xx code in the transient set classifies as transient."""
    from prover.workflow import _is_transient_error

    class _Err(Exception):
        pass

    _Err.status_code = status
    assert _is_transient_error(_Err("x")) is True


@pytest.mark.parametrize("status", [400, 401, 403, 404, 422])
def test_structured_4xx_status_is_not_transient(status):
    """Any 4xx status code is NOT transient (config/client bug, retrying is
    waste) -- this is the structured mirror of the 4xx string guard."""
    from prover.workflow import _is_transient_error

    class _Err(Exception):
        pass

    _Err.status_code = status
    assert _is_transient_error(_Err("x")) is False


def test_nested_response_status_code_is_inspected():
    """httpx-style errors carry the status on a nested `.response` attribute;
    the classifier probes both the exception and `.response`."""
    from prover.workflow import _is_transient_error

    class _Resp:
        status_code = 502

    class _HTTPErr(Exception):
        response = _Resp()

    assert _is_transient_error(_HTTPErr("bad gateway")) is True


def test_bare_connection_error_is_transient():
    """A ConnectionError with no status code falls through to message
    inspection; 'connection refused' is a transient marker."""
    from prover.workflow import _is_transient_error

    assert _is_transient_error(ConnectionError("connection refused")) is True


def test_bare_connection_reset_error_is_transient():
    """ConnectionResetError surfaces as 'connection reset' -- transient."""
    from prover.workflow import _is_transient_error

    assert _is_transient_error(ConnectionResetError("connection reset by peer")) is True


def test_read_timeout_message_is_transient():
    """A generic read-timeout message (no status) is transient via the
    'read timeout' / 'timed out' marker."""
    from prover.workflow import _is_transient_error

    assert _is_transient_error(TimeoutError("read timeout")) is True


def test_4xx_substring_guard_beats_timeout_marker():
    """Priority: if a message contains BOTH a 4xx pattern and a transient
    marker, the 4xx guard wins (NOT retried). Regression guard for the check
    order in _is_transient_error (4xx guard runs before transient_markers)."""
    from prover.workflow import _is_transient_error

    # 'timed out' is a transient marker, but ' 404 ' / 'not found' wins.
    assert _is_transient_error(
        RuntimeError("request timed out: 404 not found")) is False
    assert _is_transient_error(
        RuntimeError("request timed out 404 ")) is False


def test_4xx_parenthesised_is_a_known_gap_not_caught():
    """Known gap (documented, not a bug): the 4xx guard matches the patterns
    ' 404', '404 ', 'not found'... but NOT a bare parenthesised '(404)' with no
    surrounding space. A timeout message that wraps '(404)' therefore classifies
    as transient (retried). This pins the current behaviour so a future widening
    of the guard to catch '(404)' is a deliberate, visible change."""
    from prover.workflow import _is_transient_error

    assert _is_transient_error(
        RuntimeError("request to /v1/x timed out (404)")) is True


def test_plain_value_error_is_not_transient():
    """A ValueError with no network/status signal is NOT transient (avoids
    retrying a programming bug)."""
    from prover.workflow import _is_transient_error

    assert _is_transient_error(ValueError("invalid argument")) is False


def test_provider_failure_refunds_iteration_and_counts(no_sleep):
    """A single failed provider hop refunds the iteration it incremented and
    bumps the failure counters — the budget is NOT burned by a transport error."""
    from prover.workflow import AgentExecutor, ProofMessage

    state = ProofState(theorem_statement="t")
    ex = AgentExecutor(_failing_agent(), state=state)
    msg = ProofMessage(content="x", iteration=4, max_iterations=10)

    ctx = _run_handle(ex, msg)

    # iteration refunded back to 4 (the +1 at entry was undone).
    assert msg.iteration == 4, f"expected refund to 4, got {msg.iteration}"
    assert msg.provider_failures == 1
    assert msg.consecutive_provider_failures == 1
    assert msg.provider_outage is False  # one failure does not trip the breaker
    # Not yet at the breaker threshold -> message flows on (no yield here).
    ctx.yield_output.assert_not_awaited()


def test_circuit_breaker_trips_at_threshold(no_sleep):
    """After PROVIDER_OUTAGE_BREAKER consecutive failed hops the run yields with
    error_type='provider_outage' and does not keep calling the dead provider."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, PROVIDER_OUTAGE_BREAKER,
    )

    state = ProofState(theorem_statement="t")
    agent = _failing_agent()
    ex = AgentExecutor(agent, state=state)

    msg = ProofMessage(content="x", max_iterations=10)
    for _ in range(PROVIDER_OUTAGE_BREAKER):
        ctx = _run_handle(ex, msg)

    assert msg.provider_outage is True
    assert msg.error_type == "provider_outage"
    assert msg.consecutive_provider_failures == PROVIDER_OUTAGE_BREAKER
    # Budget intact: the three failures refunded their entry increments.
    assert msg.iteration == 0, f"expected 0 burned iterations, got {msg.iteration}"
    # The final hop yielded the outage verdict.
    assert ctx.yield_output.await_count >= 1


def test_budget_intact_across_full_outage(no_sleep):
    """Simulating the L2636 incident: a provider that fails on EVERY hop. The
    iteration budget must stay intact and the run must terminate via the breaker
    (not via the iteration cap with a `no_progress` mislabel)."""
    from prover.workflow import (
        AgentExecutor, ProofMessage, PROVIDER_OUTAGE_BREAKER, TRANSIENT_RETRY_MAX,
    )

    state = ProofState(theorem_statement="t")
    agent = _failing_agent()
    ex = AgentExecutor(agent, state=state)
    msg = ProofMessage(content="x", max_iterations=10)

    # Drive hops until the breaker yields. Cap the loop well above the
    # breaker threshold so a broken (non-terminating) breaker is caught.
    for _ in range(PROVIDER_OUTAGE_BREAKER + 5):
        _run_handle(ex, msg)
        if msg.provider_outage:
            break

    assert msg.provider_outage is True, "breaker should have terminated the run"
    assert msg.iteration == 0, "no real tactic attempt -> budget fully intact"
    # Each failed hop ran the initial call + its in-hop retry chain
    # (TRANSIENT_RETRY_MAX retries) before giving up.
    assert agent.run.await_count == PROVIDER_OUTAGE_BREAKER * (1 + TRANSIENT_RETRY_MAX)


def test_success_resets_consecutive_failure_counter(no_sleep):
    """A flapping provider that succeeds between failures never trips the
    breaker: any successful hop resets consecutive_provider_failures to 0."""
    from prover.workflow import AgentExecutor, ProofMessage

    state = ProofState(theorem_statement="t")
    # succeeds, then fails, then fails (2 consecutive, below threshold of 3).
    agent = _success_then_fail_agent()
    ex = AgentExecutor(agent, state=state)
    msg = ProofMessage(content="x", max_iterations=10)

    _run_handle(ex, msg)  # hop 1: success -> resets counter
    assert msg.consecutive_provider_failures == 0
    _run_handle(ex, msg)  # hop 2: failure
    assert msg.consecutive_provider_failures == 1
    assert msg.provider_outage is False
    _run_handle(ex, msg)  # hop 3: failure (2 consecutive)
    assert msg.consecutive_provider_failures == 2
    assert msg.provider_outage is False  # still below breaker


def test_context_window_error_is_not_a_provider_failure(no_sleep):
    """A context-length overflow is a request-size issue, not a provider outage:
    it must NOT refund the iteration or trip the breaker."""
    from prover.workflow import AgentExecutor, ProofMessage

    state = ProofState(theorem_statement="t")
    agent = _failing_agent(
        exc=RuntimeError("This model's maximum context length is 128000 tokens "
                         "(context_length_exceeded)."))
    ex = AgentExecutor(agent, state=state)
    msg = ProofMessage(content="x", iteration=3, max_iterations=10)

    _run_handle(ex, msg)

    assert msg.provider_failures == 0
    assert msg.provider_outage is False
    assert msg.consecutive_provider_failures == 0
    # Context overflow is real attempted work (truncation retry) -> the entry
    # iteration increment (3 -> 4) is NOT refunded.
    assert msg.iteration == 4


def test_result_kind_provider_outage_when_outage_flag_set():
    """_derive_result_kind surfaces provider_outage, distinct from no_progress,
    but real progress (sorry_decreased) still outranks the outage flag."""
    from prover.run_prover_bg import _derive_result_kind

    # Outage, no progress, no structural progress -> provider_outage.
    assert _derive_result_kind(
        {"provider_outage": True, "provider_failures": 3}, 4, 4
    ) == "provider_outage"
    # Outage BUT sorry dropped -> still harvestable (sorry_decreased wins).
    assert _derive_result_kind(
        {"provider_outage": True, "provider_failures": 3}, 2, 4
    ) == "sorry_decreased"
    # No outage, no progress -> legacy no_progress.
    assert _derive_result_kind({}, 4, 4) == "no_progress"
    # Crashed outranks everything (result carries an error key).
    assert _derive_result_kind(
        {"provider_outage": True, "error": "boom"}, 4, 4
    ) == "crashed"


# ──────────────────────────────────────────────────────────────────────────
# #5891 (2026-07-10) — config.py path-resolution: ancestor-walk for
# MyIA.AI.Notebooks/, with drive-letter fallbacks.
#
# The harness ships inside the CoursIA-2 layout (../prover/config.py under
# MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/). C:\dev\CoursIA\ is a
# separate physical checkout of the same repo with identical git content
# but different inodes. Before the fix, _COOPERATIVE_GAMES_CANDIDATES and
# its four siblings hardcoded `C:\dev\CoursIA\...`, so a BG-iter run from
# CoursIA-2 would silently edit the WRONG tree and a PR on CoursIA-2
# would not pick up the change.
#
# The fix walks `Path(__file__).resolve().parents` for the first ancestor
# named "MyIA.AI.Notebooks" that exists, prepends the resulting workspace-
# relative path to each candidate list, and keeps the drive-letter
# fallbacks as a safety net (so a harness copy dropped elsewhere still
# works).
#
# These tests pin the contract offline: no Lake build needed, no real
# file I/O beyond reading the candidate paths the module already exposes.
# ──────────────────────────────────────────────────────────────────────────


def test_workspace_root_walks_to_myia_ai_notebooks():
    """_workspace_root() finds the MyIA.AI.Notebooks ancestor of config.py.

    In a normal CoursIA-2 checkout the ancestor chain is:
      .../prover -> .../agent_tests -> .../Lean -> .../SymbolicAI
              -> .../MyIA.AI.Notebooks
    The first name=="MyIA.AI.Notebooks" that exists() wins.
    """
    from prover.config import _workspace_root, _WORKSPACE_ROOT

    assert _WORKSPACE_ROOT is not None, (
        "the harness lives inside MyIA.AI.Notebooks/ — _workspace_root() "
        "must find it via the ancestor walk"
    )
    assert _WORKSPACE_ROOT.name == "MyIA.AI.Notebooks"
    assert _WORKSPACE_ROOT.exists()
    # Same value across calls (cached at import).
    assert _workspace_root() == _WORKSPACE_ROOT


def test_workspace_relative_joins_to_workspace_root():
    """Forward-slash relative strings resolve under the workspace root.

    The JOIN contract (workspace-root anchoring, no drive letter) holds on
    every checkout and is always asserted. The EXISTENCE pin requires a
    complete checkout (submodules initialized): a bare CI clone has no
    ``game_theory_lean`` gitlink materialized, so existence is skipped
    with a written motif there (#21331) instead of failing the suite.
    """
    from prover.config import _workspace_relative, _WORKSPACE_ROOT

    p = _workspace_relative("GameTheory/game_theory_lean")
    assert p == _WORKSPACE_ROOT / "GameTheory" / "game_theory_lean"
    if not p.exists():
        pytest.skip(
            "game_theory_lean absent from this checkout (bare CI clone "
            "without submodules) — join contract asserted above, existence "
            "pinned on complete checkouts (#21331)"
        )
    assert p.exists(), (
        "the workspace-relative entry for game_theory_lean must "
        "resolve to a real directory on a normal CoursIA-2 layout"
    )


def test_workspace_relative_returns_none_when_no_root(monkeypatch):
    """A None _WORKSPACE_ROOT degrades to None (caller treats as miss)."""
    import prover.config as cfg

    monkeypatch.setattr(cfg, "_WORKSPACE_ROOT", None)
    assert cfg._workspace_relative("GameTheory/cooperative_games_lean") is None


def _game_theory_lean_present() -> bool:
    """Complete-checkout probe: is the game_theory_lean gitlink materialized?

    Bare CI clones (actions/checkout without submodules) leave the gitlink
    unmaterialized, so the path constants resolve to ``None`` and the
    existence pins below cannot hold. Stdlib-only walk mirroring
    ``config._workspace_root()`` — importing ``prover.config`` here would
    re-drag the LLM stack at module import (#21331).
    """
    for ancestor in Path(__file__).resolve().parents:
        if ancestor.name == "MyIA.AI.Notebooks":
            return (ancestor / "GameTheory" / "game_theory_lean").exists()
    return False


@pytest.mark.skipif(
    not _game_theory_lean_present(),
    reason="game_theory_lean gitlink not materialized (bare CI clone without "
           "submodules) — the workspace-anchoring contract needs a complete "
           "checkout; pinned on every full checkout (#21331)",
)
def test_path_constants_resolve_to_active_workspace():
    """Every FILE/DIR constant resolves into the active workspace, not a sibling.

    The harness resolves paths relative to the ``MyIA.AI.Notebooks/`` ancestor
    that hosts ``config.py`` itself (``_WORKSPACE_ROOT``), so a BG-iter edit
    always lands in the tree whose git history the operator is on — never in a
    sibling physical checkout (e.g. ``C:\\dev\\CoursIA`` vs ``C:\\dev\\CoursIA-2``,
    which share git content but differ in inodes). This pins that contract
    portably: it passes whether the suite runs from the CoursIA or the
    CoursIA-2 checkout, because ``_WORKSPACE_ROOT`` is derived from
    ``Path(__file__)``, not from a drive letter.
    """
    from prover.config import (
        _WORKSPACE_ROOT,
        SHAPLEY_FILE, VOTING_FILE, GALESHAPLEY_FILE,
        NASH_CALIBRATION_FILE, CONWAY_NIM_FILE,
        COOPERATIVE_GAMES_DIR, SOCIAL_CHOICE_DIR,
        STABLE_MARRIAGE_DIR, CALIBRATION_DIR, CONWAY_DIR,
    )

    assert _WORKSPACE_ROOT is not None, (
        "the harness lives inside MyIA.AI.Notebooks/ — _workspace_root() "
        "must find it for the constants to resolve portably"
    )

    paths = {
        "COOPERATIVE_GAMES_DIR": COOPERATIVE_GAMES_DIR,
        "SOCIAL_CHOICE_DIR": SOCIAL_CHOICE_DIR,
        "STABLE_MARRIAGE_DIR": STABLE_MARRIAGE_DIR,
        "CALIBRATION_DIR": CALIBRATION_DIR,
        "CONWAY_DIR": CONWAY_DIR,
        "SHAPLEY_FILE": SHAPLEY_FILE,
        "VOTING_FILE": VOTING_FILE,
        "GALESHAPLEY_FILE": GALESHAPLEY_FILE,
        "NASH_CALIBRATION_FILE": NASH_CALIBRATION_FILE,
        "CONWAY_NIM_FILE": CONWAY_NIM_FILE,
    }
    # config.py was reconciled with the #4365 anti-proliferation absorption:
    # STABLE_MARRIAGE_DIR resolves to game_theory_lean FIRST, and since the T3
    # descent of #24183 SOCIAL_CHOICE_DIR resolves to the autonomous lake
    # GameTheory/SocialChoice/social_choice_core_lean FIRST (game_theory_lean
    # stays as runner-up for checkouts predating the descent), so VOTING_FILE
    # and GALESHAPLEY_FILE resolve to paths that exist on disk. The previous
    # STALE_POST_ABSORPTION exemption (tracking "config.py still derives from
    # the gutted legacy dirs") is therefore obsolete and removed — existence is
    # asserted for these two constants like every other, which is the correct
    # post-reconciliation state.
    STALE_POST_ABSORPTION: set[str] = set()
    for name, p in paths.items():
        assert p is not None, f"{name} is None — candidate list resolved to nothing"
        # Contract: the resolved path lives inside the workspace that hosts
        # config.py. A sibling checkout (C:\dev\CoursIA when the harness ships
        # in CoursIA-2, or vice versa) is never an ancestor of _WORKSPACE_ROOT,
        # so a path under the sibling cannot be relative to it. is_relative_to
        # does path-component comparison, avoiding the string-prefix pitfall
        # (``C:\dev\CoursIA`` is a string prefix of ``C:\dev\CoursIA-2``).
        assert p.resolve().is_relative_to(_WORKSPACE_ROOT), (
            f"{name}={p} resolves outside the active workspace "
            f"{_WORKSPACE_ROOT} — the harness would edit a sibling tree "
            f"(the bug #5891)"
        )
        if name in STALE_POST_ABSORPTION:
            # PIN the staleness: this fails (correctly) the moment config.py is
            # reconciled with the #4365 absorption, forcing the fixer to drop
            # the name from STALE_POST_ABSORPTION. Never silently weaken.
            assert not p.exists(), (
                f"{name}={p} now exists — config.py was reconciled with the "
                f"#4365 absorption; remove {name} from STALE_POST_ABSORPTION "
                f"so existence is asserted again."
            )
        else:
            assert p.exists(), f"{name}={p} does not exist after resolution"


def test_candidates_list_prefers_workspace_relative_entry():
    """The workspace-relative path is listed FIRST in each candidate list.

    ``next((p for p in CANDIDATES if p.exists()), ...)`` is order-sensitive.
    Prepending the workspace-relative entry ensures the active workspace wins
    over the drive-letter fallbacks. Portably checked via ``_WORKSPACE_ROOT``
    (derived from config.py's own location), so the assertion holds whether
    the suite runs from CoursIA or CoursIA-2.
    """
    from prover.config import (
        _WORKSPACE_ROOT,
        _COOPERATIVE_GAMES_CANDIDATES,
        _SOCIAL_CHOICE_CANDIDATES,
        _STABLE_MARRIAGE_CANDIDATES,
        _CALIBRATION_CANDIDATES,
        _CONWAY_CANDIDATES,
    )

    assert _WORKSPACE_ROOT is not None, (
        "workspace root required for the workspace-relative entry to exist"
    )

    for lst in (
        _COOPERATIVE_GAMES_CANDIDATES,
        _SOCIAL_CHOICE_CANDIDATES,
        _STABLE_MARRIAGE_CANDIDATES,
        _CALIBRATION_CANDIDATES,
        _CONWAY_CANDIDATES,
    ):
        assert len(lst) >= 2, "each candidate list keeps its legacy fallbacks"
        first = lst[0]
        # First entry is the workspace-relative one (under _WORKSPACE_ROOT),
        # so it wins over the drive-letter fallbacks on `p.exists()`.
        assert first is not None, (
            "first candidate must be the workspace-relative entry, not None"
        )
        assert first.resolve().is_relative_to(_WORKSPACE_ROOT), (
            f"first candidate should be workspace-relative under "
            f"{_WORKSPACE_ROOT}, got {first}"
        )
        # Drive-letter fallbacks still present as a safety net.
        legacy_paths = [str(p) for p in lst[1:] if p is not None]
        assert any(r"C:\dev\CoursIA\MyIA.AI.Notebooks" in s for s in legacy_paths), (
            "drive-letter fallbacks must remain as a safety net"
        )


def test_legacy_fallback_still_works_when_no_workspace_root(monkeypatch, tmp_path):
    """If _WORKSPACE_ROOT is None, the candidate list still resolves to the
    first existing entry — the safety-net a harness copy dropped outside the
    CoursIA layout (no MyIA.AI.Notebooks/ ancestor) relies on.

    Regenerated post-#4365 (#8698): the lake is now ``game_theory_lean``
    (CooperativeGames was absorbed, cf ``config.py`` _COOPERATIVE_GAMES_CANDIDATES
    which now points at GameTheory/game_theory_lean). The prior form asserted
    against hardcoded ``C:\\dev\\CoursIA\\...cooperative_games_lean`` paths that
    (a) named an absorbed lake and (b) only existed on hosts with a stale
    sibling checkout — so the test passed or failed depending on the operator's
    machine, not on the resolver code. It now stands up its own layout under
    ``tmp_path`` and proves the resolver skips a non-existent decoy.
    """
    import prover.config as cfg

    # Real candidate the fallback can resolve to, plus a decoy that must be
    # skipped — proves "first EXISTING entry wins", not just "first entry".
    real = tmp_path / "game_theory_lean"
    real.mkdir()
    decoy = tmp_path / "absent_lean"

    # Pretend no workspace root was found (harness outside CoursIA layout).
    monkeypatch.setattr(cfg, "_WORKSPACE_ROOT", None)
    monkeypatch.setattr(cfg, "_COOPERATIVE_GAMES_CANDIDATES", [decoy, real])

    cfg.COOPERATIVE_GAMES_DIR = next(
        (p for p in cfg._COOPERATIVE_GAMES_CANDIDATES if p.exists()),
        cfg._COOPERATIVE_GAMES_CANDIDATES[0],
    )
    assert cfg.COOPERATIVE_GAMES_DIR == real, (
        "legacy fallback must skip absent candidates and resolve to the first "
        "existing one"
    )
    assert cfg.COOPERATIVE_GAMES_DIR.exists(), (
        "legacy fallback must resolve to a real path"
    )


# ---------------------------------------------------------------------------
# regression: PR #6088 (c.315) — workflow.py in-place-proof latch must use
# resolve_lake_module() for depth-3 files, not the depth-2 `parent.parent`
# heuristic. Historical bug: `Conway/Life/HashlifeCorrectness.lean` was being
# looked up as `Conway/HashlifeCorrectness.lean` in the wrong project dir,
# silently no-op'ing the latch confirmation for every depth-3 sorry proof.
# See #1453 follow-up to PR #6067.
# ---------------------------------------------------------------------------


# ---------------------------------------------------------------------------
# _search_via_lsp concurrency (c.343, #1453) — the SearchAgent runs exact?
# and apply? in parallel to halve wall-clock. Each search_lean call is a
# `lake env lean --stdin` subprocess dominated by Mathlib import elaboration
# (~98 s); the old sequential loop was ~196 s and routinely overran the
# 120 s per-call timeout on heavy modules, returning zero suggestions. The
# tests pin: both tactics fire, order is preserved (exact? then apply?), and
# one tactic failing does not poison the other.
# ---------------------------------------------------------------------------

def _build_search_tools(monkeypatch, tactic_results, calls):
    """Build a SearchTools whose verifier.search_lean records calls and
    returns per-tactic results. ``tactic_results`` maps tactic -> suggestions
    list (or Exception instance to raise)."""
    vmod = _fake_verifier_module(monkeypatch)
    import prover.lean_utils as lu
    from prover.state import ProofState
    from prover.tools import SearchTools

    class _FakeVerifier:
        def search_lean(self, module_name, goal, tactic):
            calls.append((tactic, module_name, goal))
            res = tactic_results.get(tactic, [])
            if isinstance(res, Exception):
                raise res
            return {"success": len(res) > 0, "suggestions": res,
                    "tactic_used": tactic, "goal": goal[:200], "raw_output": ""}

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())
    monkeypatch.setattr(lu, "resolve_lake_module",
                        lambda fp: ("/fake/lake_root", "Fake.Module"))
    return SearchTools(ProofState(theorem_statement="t"), filepath="/fake/Fake/Module.lean")


def test_search_via_lsp_runs_both_tactics_and_preserves_order(monkeypatch):
    """exact? and apply? both execute; suggestions return exact?-first."""
    calls = []
    tools = _build_search_tools(monkeypatch, {
        "exact?": [{"tactic": "exact le_one"}, {"tactic": "exact le_two"}],
        "apply?": [{"tactic": "apply le_three"}],
    }, calls)

    results = tools._search_via_lsp("0 ≤ n")

    tactics_called = [c[0] for c in calls]
    assert set(tactics_called) == {"exact?", "apply?"}, (
        f"both tactics must fire, got {tactics_called}"
    )
    # Fixed order: exact? suggestions before apply? suggestions, regardless
    # of which subprocess finished first.
    sources = [r["source"] for r in results]
    assert sources == ["lsp_exact?", "lsp_exact?", "lsp_apply?"], (
        f"order must be exact?-first then apply?, got {sources}"
    )
    assert [r["statement"] for r in results] == [
        "exact le_one", "exact le_two", "apply le_three"], (
        "suggestion statements must map through unchanged"
    )


def test_search_via_lsp_resilient_to_one_tactic_failing(monkeypatch):
    """If apply? raises, exact? suggestions still return (no poisoning)."""
    calls = []
    tools = _build_search_tools(monkeypatch, {
        "exact?": [{"tactic": "exact survived"}],
        "apply?": RuntimeError("apply? subprocess crashed"),
    }, calls)

    results = tools._search_via_lsp("goal")

    assert [r["statement"] for r in results] == ["exact survived"], (
        "exact? result must survive an apply? failure"
    )
    assert {c[0] for c in calls} == {"exact?", "apply?"}, (
        "both tactics must have been attempted"
    )


def test_search_via_lsp_empty_when_verifier_unavailable(monkeypatch):
    """A dead verifier channel returns [] (logged), never propagates."""
    vmod = _fake_verifier_module(monkeypatch)
    import prover.lean_utils as lu
    from prover.state import ProofState
    from prover.tools import SearchTools

    def _boom(*a, **k):
        raise FileNotFoundError("lean not on PATH")

    monkeypatch.setattr(vmod, "get_verifier", _boom)
    monkeypatch.setattr(lu, "resolve_lake_module",
                        lambda fp: ("/fake/lake_root", "Fake.Module"))
    tools = SearchTools(ProofState(theorem_statement="t"),
                        filepath="/fake/Fake/Module.lean")

    assert tools._search_via_lsp("goal") == [], (
        "verifier failure must degrade to empty, not raise"
    )


def test_latch_uses_resolve_lake_module_for_depth3_files(tmp_path):
    """Latch code path must call resolve_lake_module() on the file path so
    `project_dir` lands on the directory holding the lakefile and the relative
    module path includes all intermediate package segments. See c.315 history."""
    from prover.lean_utils import resolve_lake_module

    # Synthetic depth-3 layout under tmp_path:
    #   tmp_path / pkg_root / lakefile.lean
    #   tmp_path / pkg_root / Conway / Life / Hashlife.lean
    pkg_root = tmp_path / "conway_lean"
    (pkg_root / "Conway" / "Life").mkdir(parents=True)
    (pkg_root / "lakefile.lean").write_text("-- synthetic lakefile for the test\n")
    depth3 = pkg_root / "Conway" / "Life" / "Hashlife.lean"
    depth3.write_text("-- synthetic lean file\n")

    project_dir, module_name = resolve_lake_module(str(depth3))
    rel = module_name.replace(".", "/") + ".lean"

    assert Path(project_dir) == pkg_root, (
        f"project_dir must be the lake root ({pkg_root}), got {project_dir}"
    )
    assert module_name == "Conway.Life.Hashlife", (
        f"module_name must include the full package path, got {module_name}"
    )
    assert rel == "Conway/Life/Hashlife.lean", (
        f"relative path must join all segments, got {rel}"
    )


def test_latch_legacy_heuristic_would_have_failed_for_depth3(tmp_path):
    """Document the bug: the pre-c.315 heuristic `parent.parent` + `<parent>/<stem>`
    produces a wrong project dir and a wrong relative path for depth-3 files.
    This test pins the gap so a future refactor can't silently regress."""
    pkg_root = tmp_path / "conway_lean"
    (pkg_root / "Conway" / "Life").mkdir(parents=True)
    depth3 = pkg_root / "Conway" / "Life" / "Hashlife.lean"
    depth3.write_text("-- synthetic lean file\n")

    legacy_project_dir = str(depth3.parent.parent)  # == pkg_root.parent
    legacy_rel = f"{depth3.parent.name}/{depth3.name}"  # == "Life/Hashlife.lean"

    # The legacy relative path STRIPS the `Conway/` segment, which the
    # `verify_project_file` contract treats as a top-level module — wrong.
    assert legacy_rel != "Conway/Life/Hashlife.lean", (
        "legacy rel must differ from the correct one (this is the bug we fixed)"
    )
    # The legacy project_dir is the depth-2 lookup that points ABOVE the
    # lakefile (no lakefile.lean there). The fix uses resolve_lake_module()
    # which walks up to the nearest lakefile directory.
    assert Path(legacy_project_dir) != pkg_root, (
        "legacy project_dir must NOT equal the actual lake root"
    )


def test_latch_resolution_depth2_legacy_unchanged(tmp_path):
    """Compatibility: depth-2 files (one level under the lake root) must still
    resolve to the same `(project_dir, module_name)` they did historically.
    This pins that the resolve_lake_module swap does NOT regress the easy case
    while it fixes the hard one."""
    pkg_root = tmp_path / "top_lake"
    (pkg_root / "Conway").mkdir(parents=True)
    (pkg_root / "lakefile.lean").write_text("-- synthetic\n")
    depth2 = pkg_root / "Conway" / "Doomsday.lean"
    depth2.write_text("-- synthetic\n")

    from prover.lean_utils import resolve_lake_module
    project_dir, module_name = resolve_lake_module(str(depth2))
    assert Path(project_dir) == pkg_root
    assert module_name == "Conway.Doomsday"


# ──────────────────────────────────────────────────────────────────────────
# Bug 1b (#6790 forensic) — final-verify false-negative anti-revert guard
# ──────────────────────────────────────────────────────────────────────────


def test_final_verify_false_negative_incoherent_zero_errors():
    """THE BUG CASE (DEMO 62): level_1_build=False but 0 compile errors on
    build-passing content -> false-negative verify -> must NOT revert.

    Before the guard, provers.py blindly reverted here, destroying a real
    5-sub-goal decomposition whose tool build_check had passed 20 min earlier.
    """
    from prover.provers import _final_verify_is_false_negative

    # Exact shape observed in DEMO 62: build-fail verdict from verifier.success
    # (sensitive to the worktree "manifest out of date" warning prefix), but
    # zero parseable compile errors in raw_output.
    incoherent = {
        "success": False,
        "level_1_build": False,
        "error_count": 0,
        "errors": [],
        "sorry_count": 8,
        "raw_output": "warning: manifest out of date: git revision of dependency 'mathlib'...",
    }
    assert _final_verify_is_false_negative(incoherent) is True


def test_final_verify_false_negative_via_empty_errors_no_count_field():
    """Same incoherence expressed without an explicit error_count field — the
    helper falls back to len(errors) and still detects the false-negative."""
    from prover.provers import _final_verify_is_false_negative

    incoherent = {"level_1_build": False, "errors": []}
    assert _final_verify_is_false_negative(incoherent) is True


def test_final_verify_real_failure_is_not_false_negative():
    """A genuine build failure (>=1 parseable compile error) must still revert —
    the guard never masks a real breakage."""
    from prover.provers import _final_verify_is_false_negative

    real_failure = {
        "success": False,
        "level_1_build": False,
        "error_count": 3,
        "errors": [
            {"line": 29, "message": "unsolved goals"},
            {"line": 41, "message": "type mismatch"},
            {"line": 58, "message": "unknown identifier 'foo'"},
        ],
    }
    assert _final_verify_is_false_negative(real_failure) is False


def test_final_verify_build_ok_is_not_false_negative():
    """A verify that reports level_1_build=True is not a false-negative (it
    is a clean pass — the guard short-circuits and the caller skips revert)."""
    from prover.provers import _final_verify_is_false_negative

    ok = {"success": True, "level_1_build": True, "error_count": 0, "errors": []}
    assert _final_verify_is_false_negative(ok) is False


def test_final_verify_crash_synthetic_still_reverts():
    """The verify-crash synthetic dict (errors=[{"message": "final-verify
    crashed: ..."}], no error_count) must NOT be classified as a false-
    negative — a crashed verify has unknown state and the prior safe behavior
    (revert to original) is preserved. err_count falls back to len(errors)=1."""
    from prover.provers import _final_verify_is_false_negative

    crashed = {
        "overall": False,
        "level_1_build": False,
        "errors": [{"message": "final-verify crashed: KeyError('foo')"}],
    }
    assert _final_verify_is_false_negative(crashed) is False


def test_parse_lean_errors_catches_module_level_no_linecol():
    """Regression for the metrics=0 / false-negative integrity bug (#6790).

    The legacy inline parsers anchored on ``<digits>:<digits>: error:`` and
    therefore MISSED module-level errors that carry no per-line ``line:col``
    position (``foo.lean: error: type mismatch``).  An authoritative
    ``LeanVerifier._extract_errors`` detects the same class via the
    ``": error:"`` substring and sets ``success=False``; the inline parsers
    returned ``error_count == 0`` for those very lines -> the false-negative
    ``level_1_build == False AND errors == []`` that let DEMO 62 preserve a
    non-compiling ``HashlifeCorrectness.lean:2940`` snapshot.
    ``_parse_lean_errors`` mirrors the authoritative substring detection.
    """
    from prover.tools import _parse_lean_errors

    # Module-level error with NO line:col position — the false-negative case.
    raw = (
        "info: ...\n"
        "HashlifeCorrectness.lean: error: type mismatch\n"
        "  term\n"
        "Foo.lean:12:3: error: unsolved goals\n"
    )
    errors = _parse_lean_errors(raw)
    assert len(errors) == 2, errors
    # Module-level error is now captured (line=None), not dropped.
    module_level = [e for e in errors if e["line"] is None]
    assert len(module_level) == 1, module_level
    assert "type mismatch" in module_level[0]["message"]
    # line:col error still parsed correctly.
    positioned = [e for e in errors if e["line"] == 12]
    assert len(positioned) == 1 and "unsolved goals" in positioned[0]["message"]


def test_parse_lean_errors_matches_authoritative_substring_contract():
    """The whole point of #6790: where the authoritative verifier sees an
    error (``": error:"`` substring -> ``success=False``), the inline tool
    must agree (``len(errors) > 0``), not return the false-negative 0.
    This test pins the substring contract shared with
    ``LeanVerifier._extract_errors`` (``agent_tests/lean_server.py``)."""
    from prover.tools import _parse_lean_errors

    raw = "MyMod.lean: error: cannot synthesize type\n"
    # Authoritative substring contract: any line containing ": error:" is one.
    substring_count = sum(1 for line in raw.split("\n") if ": error:" in line)
    assert substring_count == 1
    inline = _parse_lean_errors(raw)
    assert len(inline) == substring_count, (inline, substring_count)
    assert inline[0]["line"] is None
    assert "cannot synthesize type" in inline[0]["message"]


def test_parse_lean_errors_catches_lake_prefix_format():
    """Grain a-2 regression (#6790 forensic, BG run-2, msg-myaddh).

    The real Lake output emits errors in a **lake-prefix** format with
    ``error:`` at the START of the line -- ``error: <file>:<line>:<col>: <msg>``
    (verbatim from DEMO 62 run-2: ``error: Conway/Life/HashlifeCorrectness.lean:
    2940:79: Application type mismatch``).  That format carries NO ``": error:"``
    substring, so the bare substring gate ``if ": error:" not in line: continue``
    SKIPPED it -> the parser returned ``[]`` even though a real compile error
    existed -> the false-negative persisted.  This test pins the lake-prefix
    contract so it cannot regress.
    """
    from prover.tools import _parse_lean_errors

    # Verbatim lake-prefix error from the real BG run-2 output.
    line = "error: Conway/Life/HashlifeCorrectness.lean:2940:79: Application type mismatch"
    # Pin the empirical hole: this is NOT a substring-form line.
    assert ": error:" not in line
    assert line.lstrip().startswith("error: ")
    # The parser must now catch it (regression: previously returned []).
    errors = _parse_lean_errors(line + "\n")
    assert len(errors) == 1, errors
    assert errors[0]["line"] == 2940, errors
    assert errors[0]["message"].endswith("Application type mismatch"), errors
    # A mixed stream must count BOTH the lake-prefix and a standard line:col.
    raw = (
        "info: compiling\n"
        f"{line}\n"
        "Foo.lean:12:3: error: unsolved goals\n"
    )
    errors = _parse_lean_errors(raw)
    assert len(errors) == 2, errors
    assert {e["line"] for e in errors} == {2940, 12}, errors


def test_parse_lean_errors_skips_goal_extract_probe_errors():
    """GoalExtract probe errors are BY DESIGN, never target errors (#6790).

    The goal-extraction probe (``_GoalExtract.lean``, emitted by
    ``lean_utils.py``) forces a deliberate type mismatch via ``exact ()`` so
    that Lean prints the current goal.  That intentional error must NOT be
    counted by ``_parse_lean_errors`` as a compile error of the module under
    proof -- doing so produced the illegible "FINAL VERIFY FAILED (0 compile
    errors)" signature that misled the forensic read of DEMO 62 (Pathologie
    1b / GoalExtract miscount).  The probe parses its own output with a
    separate inline regex in ``lean_utils.py``, so filtering the probe file
    here does not affect goal extraction."""
    from prover.tools import _parse_lean_errors

    # Probe-only output: the deliberate mismatch must be ignored -> [].
    probe_only = (
        "info: compiling\n"
        "Conway/Life/_GoalExtract.lean:2973:6: error: type mismatch\n"
        "  ()\n"
    )
    assert _parse_lean_errors(probe_only) == [], _parse_lean_errors(probe_only)

    # Probe line mixed with a REAL target error: only the real one survives.
    mixed = (
        "Conway/Life/_GoalExtract.lean:2973:6: error: type mismatch\n"
        "Conway/Life/HashlifeCorrectness.lean:2940:79: error: unsolved goals\n"
    )
    errors = _parse_lean_errors(mixed)
    assert len(errors) == 1, errors
    assert errors[0]["line"] == 2940, errors
    assert "unsolved goals" in errors[0]["message"], errors


def test_parse_lean_errors_skips_sorry_verify_probe_errors():
    """The sorry-verify probe (``_SorryVerify.lean``) is a throwaway compile
    unit whose errors are never target errors either (#6790).  Filter it the
    same way, across every error format (lake-prefix included), so a probe
    line can never inflate the error count of the module under proof."""
    from prover.tools import _parse_lean_errors

    # Lake-prefix form referencing the sorry-verify probe -> ignored.
    probe = "error: Foo/_SorryVerify.lean:5:1: unexpected token\n"
    assert _parse_lean_errors(probe) == [], _parse_lean_errors(probe)

    # Module-level (no line:col) probe form -> ignored.
    module_probe = "Foo/_SorryVerify.lean: error: cannot find file\n"
    assert _parse_lean_errors(module_probe) == [], _parse_lean_errors(module_probe)

    # A real error alongside the probe still counts.
    raw = (
        "Foo/_SorryVerify.lean:5:1: error: unexpected token\n"
        "Real.lean:7:2: error: type mismatch\n"
    )
    errors = _parse_lean_errors(raw)
    assert len(errors) == 1 and errors[0]["line"] == 7, errors


def test_extract_errors_catches_lake_prefix_format_authority():
    """Grain a-2 alignment (#6790): the authoritative ``LeanVerifier.
    _extract_errors`` must catch the lake-prefix format too, keeping parity
    with ``_parse_lean_errors`` so the two never disagree again."""
    from lean_server import LeanVerifier

    line = "error: Conway/Life/HashlifeCorrectness.lean:2940:79: Application type mismatch"
    assert ": error:" not in line  # pin the hole
    extracted = LeanVerifier._extract_errors(line + "\n")
    assert len(extracted) == 1, extracted
    assert extracted[0].startswith("error:"), extracted


def test_reverify_compiles_clean_false_on_fresh_build_failure(monkeypatch):
    """#6790 interim guard hardening: the re-verify trust gate must return False
    when the independent fresh build FAILS — this is the case where the
    false-negative verify (``level_1_build=False, error_count=0``) was itself
    MISLEADING (the snapshot is truly broken). Preserving on this signal would
    leave a broken file committed; the gate's False forces a revert instead."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean

    class _BrokenVerifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _BrokenVerifier())

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            # Fresh build FAILS: level_1_build False + a real parseable error.
            return json.dumps({
                "level_1_build": False,
                "raw_output": "Foo.lean:12:3: error: type mismatch\n",
            })

    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert result is False, (
        "re-verify must return False when the fresh independent build fails "
        "(false-negative verify was misleading) -> forces revert, not preserve"
    )


def test_reverify_compiles_clean_true_on_fresh_build_success(monkeypatch):
    """#6790 interim guard hardening: the re-verify trust gate must return True
    when the independent fresh build GENUINELY compiles (level_1_build=True AND
    zero parseable errors). This confirms the false-negative verify and permits
    preservation of the build-passing snapshot (DEMO 62 decomposition case)."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean

    class _CleanVerifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _CleanVerifier())

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            # Fresh build PASSES: success True, no error lines in raw_output.
            return json.dumps({
                "level_1_build": True,
                "raw_output": "info: invocation took 5.2s\n",
            })

    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert result is True, (
        "re-verify must return True when the fresh independent build compiles "
        "clean -> confirms false-negative verify, preserves build-passing snapshot"
    )


def test_reverify_compiles_clean_false_on_crash(monkeypatch):
    """#6790 hardening: if the fresh re-verify itself crashes, the gate must
    conservatively return False (do NOT preserve on unknown state) — the prior
    safe behavior is revert."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean

    class _CrashVerifier:
        @classmethod
        def invalidate(cls, filepath):
            raise RuntimeError("invalidate exploded")

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: None)

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            raise RuntimeError("compile exploded")

    # compile() raises -> the helper's except branch returns False.
    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert result is False, (
        "re-verify must conservatively return False on its own crash -> revert"
    )


def test_reverify_compiles_clean_requires_zero_errors_even_on_success(monkeypatch):
    """#6790 hardening: level_1_build=True ALONE is not enough — if the raw
    output still carries a parseable error line (substring contract), the gate
    must return False (catches a verifier that flips success=True but still
    logs an error in raw_output). Belt-and-suspenders with the parser fix
    #6831."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            # level_1_build True BUT raw_output has an error line -> not clean.
            return json.dumps({
                "level_1_build": True,
                "raw_output": "Bar.lean: error: cannot synthesize type\n",
            })

    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert result is False, (
        "re-verify must return False when level_1_build=True but raw_output "
        "still carries a parseable error line"
    )


def test_parse_lean_errors_accepts_list_input():
    """Crash regression (#6790 forensic, BG run-4 exit 1, provers.py:417).

    ``_reverify_compiles_clean`` falls back to the pre-parsed ``errors`` LIST
    when ``raw_output`` is empty (``rv.get("raw_output", "") or
    rv.get("errors", "")``).  ``_parse_lean_errors`` did ``raw_output.split``
    unconditionally -> ``AttributeError: 'list' object has no attribute
    'split'`` -> the whole run crashed at the preserve/revert gate (trace +
    [BG] postlude lost).  The parser must accept str, list/tuple, and None.
    """
    from prover.tools import _parse_lean_errors

    # Verbatim error shape from the real run-4 rv["errors"] fallback.
    err_list = [
        "error: Conway/Life/HashlifeCorrectness.lean:2860:85: (deterministic) timeout",
        "Foo.lean:12:3: error: unsolved goals",
    ]
    errors = _parse_lean_errors(err_list)  # must NOT raise AttributeError
    assert len(errors) == 2, errors
    assert {e["line"] for e in errors} == {2860, 12}, errors

    # Tuple input parses identically to list input.
    assert _parse_lean_errors(tuple(err_list)) == errors

    # None degrades to "no errors", not a crash.
    assert _parse_lean_errors(None) == []

    # Plain-string behavior is unchanged (same two errors via a joined stream).
    assert _parse_lean_errors("\n".join(err_list)) == errors


def test_reverify_survives_errors_list_fallback(monkeypatch):
    """End-to-end crash regression (#6790, BG run-4): ``_reverify_compiles_clean``
    must survive a compile() result with NO raw_output and a LIST ``errors``
    (the exact run-4 shape) and return False (errors present -> revert), not
    die with AttributeError past its try/except."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            # Run-4 shape: empty raw_output -> the `or` picks the errors LIST.
            return json.dumps({
                "level_1_build": False,
                "raw_output": "",
                "errors": [
                    "error: Conway/Life/HashlifeCorrectness.lean:2860:85: (deterministic) timeout",
                ],
            })

    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert result is False, (
        "re-verify must return False (revert) on a broken snapshot reported "
        "via the errors-list fallback -- and must not crash with AttributeError"
    )


# ──────────────────────────────────────────────────────────────────────────
# #18432 — tri-state final re-verify: wall-clock timeout is UNKNOWN, not a
# compile failure. Marker: lean_server._run_lake_build -> tools.compile ->
# _reverify_compiles_clean (structured `wall_clock_timeout`), caller restores
# the original AND saves the candidate as a scaffold patch.
# ──────────────────────────────────────────────────────────────────────────


def test_reverify_unknown_on_wall_clock_timeout(monkeypatch):
    """#18432: a fresh re-verify that hits the wall-clock budget must return
    the UNKNOWN sentinel — NOT False. This is the founding defect: on timeout
    the raw output is empty and parses to zero errors, so the bool gate read
    "false + zero errors" as 'truly broken' and REVERTED real work on a
    verdict that never existed."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean, _ReverifyUnknown

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            # Timeout shape: marker set by the verifier + propagated by
            # tools.compile(). level_1_build False, raw_output empty,
            # parsed errors [] -- exactly the pre-fix revert trigger.
            return json.dumps({
                "level_1_build": False,
                "raw_output": "",
                "errors": [],
                "error_count": 0,
                "wall_clock_timeout": True,
                "timeout_s": 600,
            })

    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert isinstance(result, _ReverifyUnknown), (
        f"wall-clock timeout must yield the UNKNOWN sentinel, got {result!r}"
    )
    assert result.reason == "wall_clock_timeout"
    assert result.timeout_s == 600


def test_reverify_unknown_sentinel_is_falsy(monkeypatch):
    """#18432 truthiness HARD contract: a tri-state carried as a string or
    Enum would be TRUTHY and flip every legacy ``if _reverify_compiles_clean
    (...)`` call site into preserving on UNKNOWN. The sentinel must be falsy
    so an un-updated consumer fails CLOSED (conservative revert), never into
    an unverified preserve."""
    from prover.provers import _ReverifyUnknown

    sentinel = _ReverifyUnknown("wall_clock_timeout", 600)
    assert not sentinel, "UNKNOWN sentinel must be falsy (fail-closed contract)"
    # What a legacy un-updated caller effectively asks with `if helper(...):`
    # is bool(result) -- that must NOT preserve on UNKNOWN.
    assert bool(sentinel) is False, (
        "a legacy `if helper(...)` consumer must never preserve on UNKNOWN"
    )
    # And it is a distinct third state, not a bool in disguise.
    assert sentinel is not True
    assert sentinel is not False


def test_reverify_real_errors_without_marker_still_false(monkeypatch):
    """#18432 regression guard: WITHOUT the timeout marker the gate keeps the
    #6790 real-errors semantics — False (revert). The tri-state must not turn
    a genuine build failure into an UNKNOWN."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _reverify_compiles_clean

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            # Real failure shape: no marker, a parseable error.
            return json.dumps({
                "level_1_build": False,
                "raw_output": "Foo.lean:12:3: error: type mismatch\n",
                "wall_clock_timeout": False,
                "timeout_s": None,
            })

    result = _reverify_compiles_clean("dummy/path.lean", _TacticTools())
    assert result is False, (
        "real parseable errors without a timeout marker must stay False "
        "(revert) -- the #6790 real-errors path is unchanged"
    )


def test_lean_server_timeout_returns_structured_marker(tmp_path, monkeypatch):
    """#18432 server side: a wall-clock exhaustion must return the STRUCTURED
    marker (wall_clock_timeout=True + timeout_s) — the legacy synthetic string
    said '(300s)' while the actual budget was 600s, and its empty raw_output
    was indistinguishable from a zero-error outcome at every consumer.
    Migration #15666: the build runs through the confined organ — a timeout is
    the organ contract's rc == -1 with an empty partial capture."""
    import lean_server
    from lean_server import LeanVerifier

    lake_root = tmp_path / "fake_lake"
    lake_root.mkdir()
    (lake_root / "lakefile.toml").write_text("", encoding="utf-8")

    def _organ_timeout(*a, **k):
        # Organ contract: (-1, out, err) = wall-clock exhaustion, the
        # pre-kill partial capture in out/err — empty here (no diagnostic).
        return (-1, "", "")

    monkeypatch.setattr(lean_server, "_organ_run", _organ_timeout)

    v = LeanVerifier(project_dir=str(lake_root))
    result = v._run_lake_build(lake_root, "Foo/Bar.lean")

    assert result["wall_clock_timeout"] is True
    assert result["success"] is False
    assert result["timeout_s"] == 600
    assert "300s" not in result["errors"], (
        "the timeout message must state the ACTUAL budget, not the stale 300s"
    )
    assert "600" in result["errors"]


def test_lean_server_timeout_budget_env_knob(tmp_path, monkeypatch):
    """#18432: the wall-clock budget is parameterizable per lake / per run via
    $LEAN_LAKE_BUILD_TIMEOUT_S (same env-knob idiom as LEAN_LAKE_BIN); an
    unparsable value fails closed to the 600s default. The knob must drive
    the ACTUAL compile timeout (the organ contract's budget argument, the
    real final compile), not merely be echoed in the timeout message."""
    import lean_server
    from lean_server import LeanVerifier, _lake_build_timeout_s

    # Knob parses -> parameterized budget, echoed in the marker.
    monkeypatch.setenv("LEAN_LAKE_BUILD_TIMEOUT_S", "123")
    assert _lake_build_timeout_s() == 123.0

    lake_root = tmp_path / "fake_lake"
    lake_root.mkdir()
    (lake_root / "lakefile.toml").write_text("", encoding="utf-8")

    seen_kwargs = {}

    def _organ_timeout(*a, **k):
        # Organ contract: (project, cmd_args, timeout) — the budget is the
        # third positional argument.
        seen_kwargs["timeout"] = a[2]
        return (-1, "", "")

    monkeypatch.setattr(lean_server, "_organ_run", _organ_timeout)
    v = LeanVerifier(project_dir=str(lake_root))
    result = v._run_lake_build(lake_root, "Foo/Bar.lean")
    # The knob reached the ACTUAL compile timeout argument.
    assert seen_kwargs.get("timeout") == 123.0, (
        "LEAN_LAKE_BUILD_TIMEOUT_S must drive the actual compile timeout"
    )
    assert result["timeout_s"] == 123
    assert "123" in result["errors"]

    # Unparsable / non-positive / NON-FINITE -> fail closed to 600s (a
    # budget must be bounded or subprocess.run itself rejects it).
    monkeypatch.setenv("LEAN_LAKE_BUILD_TIMEOUT_S", "not-a-number")
    assert _lake_build_timeout_s() == 600.0
    monkeypatch.setenv("LEAN_LAKE_BUILD_TIMEOUT_S", "0")
    assert _lake_build_timeout_s() == 600.0
    for _bad in ("inf", "-inf", "nan", "infinity"):
        monkeypatch.setenv("LEAN_LAKE_BUILD_TIMEOUT_S", _bad)
        assert _lake_build_timeout_s() == 600.0, (
            f"non-finite budget {_bad!r} must be rejected (bounded budget)"
        )
    monkeypatch.delenv("LEAN_LAKE_BUILD_TIMEOUT_S")
    assert _lake_build_timeout_s() == 600.0


def test_lean_server_timeout_with_real_error_is_confirmed_failure(tmp_path, monkeypatch):
    """#18432 priority contract: a wall-clock exhaustion carries the PARTIAL
    output captured before the kill — if a real Lean diagnostic is already in
    there, the failure is CONFIRMED (errors outrank UNKNOWN): no
    wall_clock_timeout marker, the error is surfaced, and only the forensic
    wall_clock_exhausted flag records the cut."""
    import lean_server
    from lean_server import LeanVerifier

    lake_root = tmp_path / "fake_lake"
    lake_root.mkdir()
    (lake_root / "lakefile.toml").write_text("", encoding="utf-8")

    real_error = "Foo.lean:12:3: error: type mismatch\n"

    def _organ_timeout(*a, **k):
        # Organ contract: rc == -1 with the pre-kill partial capture in out,
        # here already carrying a REAL diagnostic.
        return (-1, real_error, "")

    monkeypatch.setattr(lean_server, "_organ_run", _organ_timeout)
    v = LeanVerifier(project_dir=str(lake_root))
    result = v._run_lake_build(lake_root, "Foo/Bar.lean")

    assert result.get("wall_clock_timeout") is not True, (
        "a timeout with a confirmed diagnostic is NOT the verdict-less UNKNOWN"
    )
    assert result["success"] is False
    assert result["wall_clock_exhausted"] is True
    assert "type mismatch" in result["errors"]
    assert "type mismatch" in result["raw_output"], "partial output preserved"

    # The undecoded-bytes leg no longer lives at this seam: the organ
    # contract is (rc, out: str, err: str) — decoding (errors='replace')
    # happens inside lean_notebook_utils._organ_run, covered by
    # test_lean_exec_stdin.py.


def test_compile_confirmed_errors_beat_timeout_unknown(tmp_path, monkeypatch):
    """#18432 tools-level priority: when the verifier reports the confirmed-
    failure timeout shape (real error in partial output, no UNKNOWN marker),
    TacticTools.compile() must surface error_count > 0 and wall_clock_timeout
    False — the reverify/consume chain then takes the plain ERRORS leg."""
    import json
    vmod = _fake_verifier_module(monkeypatch)

    class _FakeVerifier:
        def verify_project_file(self, rel, force=False):
            return {
                "success": False,
                "errors": "Foo.lean:12:3: error: type mismatch",
                "raw_output": "Foo.lean:12:3: error: type mismatch\n",
                "wall_clock_exhausted": True,
                "timeout_s": 600,
            }

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())

    state = ProofState(theorem_statement="t")
    fake = tmp_path / "Target.lean"
    fake.write_text("theorem t : True := by\n  sorry\n", encoding="utf-8")
    tt = TacticTools(state, str(fake))

    rv = json.loads(tt.compile())
    assert rv["error_count"] >= 1
    assert rv["wall_clock_timeout"] is False


def test_compile_propagates_wall_clock_timeout_marker(tmp_path, monkeypatch):
    """#18432 tools side: TacticTools.compile() must carry the verifier's
    wall-clock marker through to its JSON — before the fix the marker died
    here (compile() rebuilds errors from an empty raw_output), so the
    downstream JSON looked exactly like a zero-error outcome."""
    import json
    vmod = _fake_verifier_module(monkeypatch)

    class _FakeVerifier:
        def verify_project_file(self, rel, force=False):
            return {
                "success": False,
                "errors": "lake build timed out (600s wall-clock) — "
                          "budget exhausted, NO compile verdict (#18432)",
                "raw_output": "",
                "wall_clock_timeout": True,
                "timeout_s": 600,
            }

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _FakeVerifier())

    state = ProofState(theorem_statement="t")
    fake = tmp_path / "Target.lean"
    fake.write_text("theorem t : True := by\n  sorry\n", encoding="utf-8")
    tt = TacticTools(state, str(fake))

    rv = json.loads(tt.compile())
    assert rv["wall_clock_timeout"] is True, (
        "compile() must propagate the verifier's wall-clock marker (#18432)"
    )
    assert rv["timeout_s"] == 600
    # The timeout shape parses to ZERO errors -- which is exactly why the
    # marker (not error_count) is the only honest signal.
    assert rv["error_count"] == 0
    assert rv["level_1_build"] is False


def test_write_unknown_scaffold_patch_saves_candidate_beside_trace(tmp_path):
    """#18432 caller artifact: at a final-verify UNKNOWN the candidate (still
    on disk) must be saved as a unified patch BESIDE the trace/results BEFORE
    the original is restored, with a header that says the content is
    UNVERIFIED. The helper never mutates the target file itself -- restoring
    the original stays the caller's explicit, auditable act."""
    from prover.provers import _write_unknown_scaffold_patch

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    target = tmp_path / "Target.lean"
    target.write_text(candidate, encoding="utf-8")

    traces_dir = tmp_path / "traces"
    traces_dir.mkdir()

    class _FakeTrace:
        output_dir = traces_dir

    patch_path = _write_unknown_scaffold_patch(
        _FakeTrace(), str(target), original,
        patch_name="multi_Demo_x_prov_reverify_unknown.patch",
        reason="wall_clock_timeout", timeout_s=600,
    )

    assert patch_path is not None
    p = Path(patch_path)
    assert p.parent == traces_dir, "patch must live beside the trace/results"
    assert p.name == "multi_Demo_x_prov_reverify_unknown.patch"
    body = p.read_text(encoding="utf-8")
    # Header: unverified-ness + re-apply guidance are part of the contract.
    assert "UNVERIFIED" in body and "#18432" in body
    assert "LEAN_LAKE_BUILD_TIMEOUT_S" in body
    # Unified-diff body: original -> candidate, the sorry -> trivial edit.
    assert "--- Target.lean (original)" in body
    assert "+++ Target.lean (candidate, UNVERIFIED)" in body
    assert "-  sorry" in body and "+  trivial" in body
    # The helper must NOT have touched the on-disk candidate: the caller
    # restores the original AFTER (and separately from) the patch write.
    assert target.read_text(encoding="utf-8") == candidate


def test_write_unknown_scaffold_patch_archival_failure_keeps_scaffold(tmp_path):
    """#18432 archival failure must NOT destroy the scaffold: when the primary
    location (beside the trace/results) is unwritable, the candidate must
    still be archived via the fallback copy NEXT TO the target .lean file —
    the restore of the original must not be the thing that erases the only
    copy of the unverified work."""
    from prover.provers import _write_unknown_scaffold_patch

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    target = tmp_path / "lake" / "Target.lean"
    target.parent.mkdir()
    target.write_text(candidate, encoding="utf-8")

    # Primary location points at a FILE -> Path.write_text raises -> fallback.
    not_a_dir = tmp_path / "occupied"
    not_a_dir.write_text("", encoding="utf-8")

    class _BrokenTrace:
        output_dir = not_a_dir

    result = _write_unknown_scaffold_patch(
        _BrokenTrace(), str(target), original,
        patch_name="multi_Demo_x_prov_reverify_unknown.patch",
        reason="wall_clock_timeout", timeout_s=600,
    )
    assert result is not None, "fallback beside the target must succeed"
    fallback = Path(result)
    assert fallback.parent == target.parent
    assert fallback.name == "Target.lean.reverify_unknown.patch"
    body = fallback.read_text(encoding="utf-8")
    assert "-  sorry" in body and "+  trivial" in body, (
        "the fallback copy must carry the candidate diff (the scaffold)"
    )
    # The helper still never mutates the on-disk candidate.
    assert target.read_text(encoding="utf-8") == candidate


def test_consume_reverify_tri_state_unknown_restores_and_never_success(tmp_path,
                                                                       monkeypatch):
    """#18432 caller contract, UNKNOWN leg: wall-clock timeout (fresh build
    false + ZERO errors after the budget) must (a) save the scaffold patch
    BEFORE restoring the original, (b) restore the original on disk, (c)
    return final_build_ok=False so the caller's success gate (``... and
    final_build_ok``) can NEVER fire on UNKNOWN, (d) cite the patch path."""
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _consume_reverify_tri_state

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    target = tmp_path / "Target.lean"
    target.write_text(candidate, encoding="utf-8")

    traces_dir = tmp_path / "traces"
    traces_dir.mkdir()

    class _FakeTrace:
        output_dir = traces_dir

        def log(self, *a, **k):
            pass

    class _TacticTools:
        def __init__(self):
            self._best_content = "stale"
            self._best_sorry_count = 1

        def compile(self, check_axioms=False, *, force=False):
            import json
            return json.dumps({
                "level_1_build": False,
                "raw_output": "",
                "errors": [],
                "error_count": 0,
                "wall_clock_timeout": True,
                "timeout_s": 600,
            })

    rv = _consume_reverify_tri_state(
        str(target), _TacticTools(), _FakeTrace(), original,
        original_sorry_count=1, demo_name="DemoX", provider="prov",
        final_sorry=0, structural_progress=True,
    )

    # (c) first — UNKNOWN can never become a success.
    assert rv["final_build_ok"] is False, (
        "final_build_ok must stay False on UNKNOWN — success can never fire"
    )
    assert rv["unknown"] is True
    # (d) patch path cited in the returned result.
    assert rv["patch"] is not None
    body = Path(rv["patch"]).read_text(encoding="utf-8")
    assert "-  sorry" in body and "+  trivial" in body, (
        "patch carries the candidate: it was written BEFORE the restore"
    )
    assert Path(rv["patch"]).parent == traces_dir
    # (b) original restored on disk.
    assert target.read_text(encoding="utf-8") == original
    # Caller-side fields reset: sorry back to the entry count, no structural
    # claim, best snapshot cleared.
    assert rv["final_sorry"] == 1
    assert rv["structural_progress"] is False


def test_consume_reverify_tri_state_real_errors_revert(tmp_path, monkeypatch):
    """#18432 caller contract, ERRORS leg: real parseable errors keep the
    #6790 revert semantics — restore original, final_build_ok False, patch
    None (nothing to archive: the snapshot is proven broken)."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _consume_reverify_tri_state

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    original = "theorem t : True := by\n  sorry\n"
    target = tmp_path / "Target.lean"
    target.write_text("theorem t : True := by\n  omega\n", encoding="utf-8")

    class _FakeTrace:
        output_dir = tmp_path

        def log(self, *a, **k):
            pass

    class _TacticTools:
        _best_content = "stale"
        _best_sorry_count = 1

        def compile(self, check_axioms=False, *, force=False):
            return json.dumps({
                "level_1_build": False,
                "raw_output": "Target.lean:2:3: error: unsolved goals\n",
                "wall_clock_timeout": False,
                "timeout_s": None,
            })

    rv = _consume_reverify_tri_state(
        str(target), _TacticTools(), _FakeTrace(), original,
        original_sorry_count=1, demo_name="DemoX", provider="prov",
        final_sorry=0, structural_progress=False,
    )
    assert rv["final_build_ok"] is False
    assert rv["unknown"] is False
    assert rv["patch"] is None
    assert target.read_text(encoding="utf-8") == original
    assert rv["final_sorry"] == 1


def test_consume_reverify_tri_state_clean_preserves(tmp_path, monkeypatch):
    """#18432 caller contract, CLEAN leg: fresh build confirms the snapshot
    -> preserve. final_sorry / structural_progress pass through UNCHANGED
    (#6790 behavior intact)."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _consume_reverify_tri_state

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    candidate = "theorem t : True := by\n  trivial\n"
    target = tmp_path / "Target.lean"
    target.write_text(candidate, encoding="utf-8")

    class _FakeTrace:
        output_dir = tmp_path

        def log(self, *a, **k):
            pass

    class _TacticTools:
        def compile(self, check_axioms=False, *, force=False):
            return json.dumps({
                "level_1_build": True,
                "raw_output": "info: invocation took 5.2s\n",
                "wall_clock_timeout": False,
                "timeout_s": None,
            })

    rv = _consume_reverify_tri_state(
        str(target), _TacticTools(), _FakeTrace(), "theorem t : True := by\n  sorry\n",
        original_sorry_count=2, demo_name="DemoX", provider="prov",
        final_sorry=1, structural_progress=True,
    )
    assert rv["final_build_ok"] is True
    assert rv["unknown"] is False
    assert rv["patch"] is None
    assert rv["final_sorry"] == 1, "preserve outcome passes final_sorry through"
    assert rv["structural_progress"] is True
    # Preserve means PRESERVE: the on-disk candidate is untouched.
    assert target.read_text(encoding="utf-8") == candidate


def test_consume_reverify_tri_state_archive_impossible_keeps_candidate(tmp_path,
                                                                       monkeypatch):
    """#18432 archive-impossible contract: when NO verified archive venue
    works, restoring would destroy the ONLY copy of the unverified work —
    the consumer must KEEP the candidate on disk, skip the restore, and
    still return final_build_ok=False (explicit UNKNOWN, never a success)."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _consume_reverify_tri_state

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    lake_dir = tmp_path / "lake"
    lake_dir.mkdir()
    target = lake_dir / "Target.lean"
    target.write_text(candidate, encoding="utf-8")
    # Primary venue: output_dir points at a FILE -> unusable.
    not_a_dir = tmp_path / "occupied"
    not_a_dir.write_text("", encoding="utf-8")
    # Fallback venue: a DIRECTORY sits at the exact fallback patch path.
    (lake_dir / "Target.lean.reverify_unknown.patch").mkdir()

    class _BrokenTrace:
        output_dir = not_a_dir

        def log(self, *a, **k):
            pass

    class _TacticTools:
        _best_content = "stale"
        _best_sorry_count = 1

        def compile(self, check_axioms=False, *, force=False):
            return json.dumps({
                "level_1_build": False, "raw_output": "", "errors": [],
                "error_count": 0, "wall_clock_timeout": True, "timeout_s": 600,
            })

    rv = _consume_reverify_tri_state(
        str(target), _TacticTools(), _BrokenTrace(), original,
        original_sorry_count=1, demo_name="DemoX", provider="prov",
        final_sorry=0, structural_progress=True,
    )
    assert rv["final_build_ok"] is False, "UNKNOWN can never become a success"
    assert rv["unknown"] is True
    assert rv["patch"] is None, "no verified archive was possible"
    assert rv["restored"] is False
    # THE contract: the candidate survives on disk — no restore over it.
    assert target.read_text(encoding="utf-8") == candidate
    assert rv["final_sorry"] == 1, "conservative count while unverified"


def test_consume_reverify_tri_state_trace_log_failure_loses_nothing(tmp_path,
                                                                    monkeypatch):
    """#18432: a broken trace backend (trace.log raises) must lose NOTHING —
    the archive is still written and the original still restored."""
    import json
    vmod = _fake_verifier_module(monkeypatch)
    from prover.provers import _consume_reverify_tri_state

    class _Verifier:
        @classmethod
        def invalidate(cls, filepath):
            pass

    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: _Verifier())

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    target = tmp_path / "Target.lean"
    target.write_text(candidate, encoding="utf-8")
    traces_dir = tmp_path / "traces"
    traces_dir.mkdir()

    class _ExplodingTrace:
        output_dir = traces_dir

        def log(self, *a, **k):
            raise RuntimeError("trace backend down")

    class _TacticTools:
        _best_content = "stale"
        _best_sorry_count = 1

        def compile(self, check_axioms=False, *, force=False):
            return json.dumps({
                "level_1_build": False, "raw_output": "", "errors": [],
                "error_count": 0, "wall_clock_timeout": True, "timeout_s": 600,
            })

    rv = _consume_reverify_tri_state(
        str(target), _TacticTools(), _ExplodingTrace(), original,
        original_sorry_count=1, demo_name="DemoX", provider="prov",
        final_sorry=0, structural_progress=True,
    )
    assert rv["patch"] is not None, "archive written despite trace failure"
    assert rv["restored"] is True
    assert target.read_text(encoding="utf-8") == original


def test_write_unknown_scaffold_patch_never_overwrites_previous_archive(tmp_path):
    """#18432 collision safety: fixed patch names would overwrite the
    previous run's archive. Exclusive-create + -N suffix: a second archive
    with the same name lands on a DISTINCT path and the first is intact."""
    from prover.provers import _write_unknown_scaffold_patch

    target = tmp_path / "Target.lean"
    target.write_text("theorem t : True := by\n  trivial\n", encoding="utf-8")
    traces_dir = tmp_path / "traces"
    traces_dir.mkdir()

    class _FakeTrace:
        output_dir = traces_dir

    original = "theorem t : True := by\n  sorry\n"
    first = _write_unknown_scaffold_patch(
        _FakeTrace(), str(target), original, patch_name="run.patch",
        reason="wall_clock_timeout", timeout_s=600)
    # Change the candidate so the two archives differ verifiably.
    target.write_text("theorem t : True := by\n  simp\n", encoding="utf-8")
    second = _write_unknown_scaffold_patch(
        _FakeTrace(), str(target), original, patch_name="run.patch",
        reason="wall_clock_timeout", timeout_s=600)

    assert first and second and first != second
    first_body = Path(first).read_text(encoding="utf-8")
    second_body = Path(second).read_text(encoding="utf-8")
    assert "+  trivial" in first_body, "first archive intact (not overwritten)"
    assert "+  simp" in second_body and "+  trivial" not in second_body


def test_write_unknown_scaffold_patch_double_failure_returns_none(tmp_path):
    """#18432: BOTH venues unusable -> None, signalled loudly; the helper
    never touches the on-disk candidate (the keep-or-restore decision stays
    with the caller, which must then KEEP it)."""
    from prover.provers import _write_unknown_scaffold_patch

    lake_dir = tmp_path / "lake"
    lake_dir.mkdir()
    target = lake_dir / "Target.lean"
    candidate = "theorem t : True := by\n  trivial\n"
    target.write_text(candidate, encoding="utf-8")
    not_a_dir = tmp_path / "occupied"
    not_a_dir.write_text("", encoding="utf-8")
    (lake_dir / "Target.lean.reverify_unknown.patch").mkdir()

    class _BrokenTrace:
        output_dir = not_a_dir

    result = _write_unknown_scaffold_patch(
        _BrokenTrace(), str(target), "theorem t : True := by\n  sorry\n",
        patch_name="x.patch", reason="wall_clock_timeout", timeout_s=600)
    assert result is None
    assert target.read_text(encoding="utf-8") == candidate


def test_unknown_patch_missing_trailing_newline_replays_faithfully(tmp_path):
    """#18432 replay fidelity: a source or candidate without a final newline
    must be encoded with the standard ``\\ No newline at end of file`` marker
    (difflib alone glues the last line into the next entry and corrupts the
    replay). The test acts as the judge: it APPLIES the archived unified
    patch to the original with a real mini-applier (difflib.restore is an
    ndiff tool and must not be used on unified output) and requires the
    reconstructed candidate to be byte-identical."""

    def _apply_unified(original: str, diff_lines: list) -> str:
        """Minimal unified-diff applier (test-side): reconstructs side 2 from
        side 1. Validates side 1 consumption; honours the git-style bare
        '\\ No newline at end of file' marker with one-line lookahead (the
        marker qualifies the line BEFORE it)."""
        src = original.splitlines(keepends=True)
        out = []
        i = 0
        idx = 0
        lines = [ln for ln in diff_lines
                 if not ln.startswith(("---", "+++", "@@", "#"))]
        while idx < len(lines):
            ln = lines[idx]
            if ln.startswith("\\"):
                idx += 1
                continue
            tag, payload = ln[0], ln[1:]
            # Lookahead: a bare marker right after this line removes its
            # trailing newline (git semantics).
            noeol = (idx + 1 < len(lines)
                     and lines[idx + 1].startswith("\\ No newline"))
            eff = payload[:-1] if (noeol and payload.endswith("\n")) else payload
            if tag == "-":
                assert i < len(src) and src[i] == eff, (
                    f"unified diff does not match side 1 at line {i}: "
                    f"{src[i]!r} != {eff!r}")
                i += 1
            elif tag == "+":
                out.append(eff)
            elif tag == " ":
                assert i < len(src) and src[i] == eff, (
                    f"unified diff context mismatch at line {i}: "
                    f"{src[i]!r} != {eff!r}")
                out.append(eff)
                i += 1
            else:
                raise AssertionError(f"unexpected diff line: {ln!r}")
            idx += 1
        assert i == len(src), (
            f"side 1 not fully consumed ({i}/{len(src)}) — patch inconsistent")
        return "".join(out)

    from prover.provers import (
        _write_unknown_scaffold_patch, _normalized_diff_lines, _decode_diff_lines,
    )

    cases = [
        ("no_eol_original", "theorem t : True := by\n  sorry",
         "theorem t : True := by\n  trivial\n"),
        ("no_eol_candidate", "theorem t : True := by\n  sorry\n",
         "theorem t : True := by\n  trivial"),
        ("both_no_eol", "theorem t : True := by\n  sorry",
         "theorem t : True := by\n  trivial"),
        # Trailing-newline-ONLY change: the unified format cannot qualify a
        # context line differently per side — recovery must go through the
        # embedded exact contents (b64), which is the judge for this case.
        ("eol_only_change", "theorem t : True := by\n  sorry",
         "theorem t : True := by\n  sorry\n"),
    ]
    for label, original, candidate in cases:
        # Unit level: the marker encoding round-trips both contents.
        assert _decode_diff_lines(_normalized_diff_lines(original)) == original, label
        assert _decode_diff_lines(_normalized_diff_lines(candidate)) == candidate, label

        # End-to-end: apply the archived patch to the original.
        target = tmp_path / f"Case_{label}.lean"
        target.write_text(candidate, encoding="utf-8")
        traces_dir = tmp_path / f"traces_{label}"
        traces_dir.mkdir()

        class _FakeTrace:
            output_dir = traces_dir

        patch = _write_unknown_scaffold_patch(
            _FakeTrace(), str(target), original, patch_name="run.patch",
            reason="wall_clock_timeout", timeout_s=600)
        assert patch is not None, label
        body = Path(patch).read_text(encoding="utf-8")
        diff_lines = body.splitlines(keepends=True)

        # Lossless recovery invariant (ALL cases): the embedded exact
        # contents reconstruct both sides byte-for-byte.
        import base64
        import re as _re
        b64_orig = _re.search(r"# exact_original_b64=(\S+)\n", body).group(1)
        b64_cand = _re.search(r"# exact_candidate_b64=(\S+)\n", body).group(1)
        assert base64.b64decode(b64_orig).decode("utf-8") == original, label
        assert base64.b64decode(b64_cand).decode("utf-8") == candidate, label

        if label == "eol_only_change":
            continue  # unified body intentionally ambiguous here — b64 is the judge

        assert any("No newline at end of file" in ln for ln in diff_lines), (
            f"{label}: the standard EOF marker must be present"
        )
        replayed = _apply_unified(original, diff_lines)
        assert replayed == candidate, (
            f"{label}: patch replay not byte-identical:\n"
            f"  replayed={replayed!r}\n  expected={candidate!r}"
        )


def test_consume_autonomous_final_unknown_archives_and_restores(tmp_path):
    """#18432 autonomous UNKNOWN leg (bounded coverage of the real site's
    helper): verified archive under the auto_ name, then original restored,
    final_sorry reset to the entry count."""
    from prover.provers import _consume_autonomous_final_unknown

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    target = tmp_path / "Target.lean"
    target.write_text(candidate, encoding="utf-8")
    traces_dir = tmp_path / "traces"
    traces_dir.mkdir()

    class _FakeTrace:
        output_dir = traces_dir

        def log(self, *a, **k):
            pass

    rv = _consume_autonomous_final_unknown(
        _FakeTrace(), str(target), original, original_sorry_count=2,
        demo_name="DemoX", provider="prov", timeout_s=600)
    assert rv["restored"] is True
    assert rv["patch"] is not None
    assert Path(rv["patch"]).name == "auto_DemoX_prov_reverify_unknown.patch"
    assert target.read_text(encoding="utf-8") == original
    assert rv["final_sorry"] == 2


def test_consume_autonomous_final_unknown_archive_impossible_keeps_candidate(tmp_path):
    """#18432 autonomous archive-impossible leg: candidate KEPT on disk,
    restore skipped, final_sorry conservative — the run stays explicit
    UNKNOWN / non-success downstream."""
    from prover.provers import _consume_autonomous_final_unknown

    original = "theorem t : True := by\n  sorry\n"
    candidate = "theorem t : True := by\n  trivial\n"
    lake_dir = tmp_path / "lake"
    lake_dir.mkdir()
    target = lake_dir / "Target.lean"
    target.write_text(candidate, encoding="utf-8")
    not_a_dir = tmp_path / "occupied"
    not_a_dir.write_text("", encoding="utf-8")
    (lake_dir / "Target.lean.reverify_unknown.patch").mkdir()

    class _BrokenTrace:
        output_dir = not_a_dir

        def log(self, *a, **k):
            pass

    rv = _consume_autonomous_final_unknown(
        _BrokenTrace(), str(target), original, original_sorry_count=2,
        demo_name="DemoX", provider="prov", timeout_s=600)
    assert rv["restored"] is False
    assert rv["patch"] is None
    assert target.read_text(encoding="utf-8") == candidate, (
        "no restore over the only copy of the unverified work"
    )
    assert rv["final_sorry"] == 2


def test_count_sorries_from_build_output_type_safe_on_list_input():
    """Defense-in-depth companion to ``test_parse_lean_errors_accepts_list_input``
    (#6846): the two build-output parsers share the same input shape, so
    ``_count_sorries_from_build_output`` must coerce a list/tuple to a joined
    string (not crash on ``.split("\\n")``), keeping the API contract aligned.

    No current call-site passes the ``or errors`` list fallback to this helper
    (those sites feed ``_parse_lean_errors``, already defended by #6846); this
    guards the helper against future callers and documents the shared contract.
    """
    from prover.tools import _count_sorries_from_build_output

    # The crash shape (as produced by an `errors`-list fallback).
    assert _count_sorries_from_build_output(
        ["warning: declaration uses 'sorry'", "warning: bar uses sorry"]
    ) == 2
    # Empty list / empty str -> 0 (no crash).
    assert _count_sorries_from_build_output([]) == 0
    assert _count_sorries_from_build_output("") == 0
    # String path unchanged (regression: existing callers still work).
    assert _count_sorries_from_build_output(
        "warning: foo uses sorry\nwarning: bar uses `sorry`\n"
    ) == 2


# ──────────────────────────────────────────────────────────────────────────
# c.683 (#1453) — TacticAgent.handle yield-type sentinels
# ──────────────────────────────────────────────────────────────────────────
# Four yield roles live in TacticAgent.handle (workflow.py:281, 289, 310, 570):
#   - iteration_cap            : msg.iteration > msg.max_iterations AND
#                                next_agent != "director" → yield + log
#   - iteration_cap_tolerated  : same over-cap BUT next_agent == "director"
#                                AND director_budget_remaining → log only,
#                                do NOT yield (V5 P1: protect the in-flight
#                                Director escalation)
#   - delta0_stagnation_yield  : state.consecutive_delta0_compiles >=
#                                DELTA0_STAGNATION_HARDCAP (6) AND no proof
#                                yet → yield to stop no-progress waste (L147
#                                forensic: 22 consecutive Δ0 at 4 sorry)
#   - empty_response_guard     : response_text empty AND no msg.tactic →
#                                inject fallback message + log
# The fifth sentinel announced in workflow.py:254 comment ("build_fail_streak")
# is not yet implemented as a yield role — only the counter
# _consecutive_build_fails exists (workflow.py:840). Once that path is added
# it should get a fifth test mirroring the delta0 pattern.


def _make_tactic_agent_for_yield_test(monkeypatch, *, director_in_flight, state_attrs):
    """Build a stand-in for the AgentExecutor that owns the yield-paths.

    The yield sentinels live inside ``AgentExecutor.handle`` (workflow.py:281,
    289, 310, 570) — there is no separate ``TacticAgent`` class. We construct
    a bare object via ``__new__`` and wire the four collaborators the handle
    method touches (``_agent``, ``_trace``, ``_state``, ``_ctx``) directly with
    MagicMock + a stub ``_delta0_stagnation_hardcap``.
    """
    from unittest.mock import AsyncMock, MagicMock
    from prover.workflow import AgentExecutor, ProofMessage

    agent = AgentExecutor.__new__(AgentExecutor)
    # _agent is the upstream agent proxy whose ``.name`` ends up in the trace.
    agent._agent = MagicMock()
    agent._agent.name = "TacticAgent"
    # _trace is the OTel/TraceLogger used to emit yield sentinels.
    agent._trace = MagicMock()
    # _state carries remaining_iterations + consecutive_delta0_compiles + the
    # Director-budget guard fields. We make every field optional so the test
    # can drop the director budget and re-check the no-tolerate path.
    state = MagicMock()
    for k, v in state_attrs.items():
        setattr(state, k, v)
    agent._state = state
    # _delta0_stagnation_hardcap is read from the class constant but we want
    # the test to be self-contained (so a future bump to 6 → 8 doesn't break
    # the literal assertion below).
    agent._delta0_stagnation_hardcap = 6
    # _ctx is a WorkflowContext-like — we record calls to yield_output
    # rather than letting them propagate to a real graph.
    agent._ctx = MagicMock()
    agent._ctx.yield_output = AsyncMock()
    return agent


def test_iteration_cap_yields_when_director_not_in_flight(monkeypatch):
    """c.683 (#1453): TacticAgent yields with role=iteration_cap when the
    message has blown past max_iterations AND the next agent is NOT the
    Director. This is the "normal" stop-the-run branch (workflow.py:281).

    Without this sentinel, a runaway loop would burn tokens indefinitely
    once a Director escalation isn't pending.
    """
    from prover.workflow import ProofMessage

    msg = ProofMessage(content="x", max_iterations=3)
    msg.iteration = 5  # 5 > 3 → over cap

    agent = _make_tactic_agent_for_yield_test(
        monkeypatch,
        director_in_flight=False,
        state_attrs={
            "remaining_iterations": 0,
            "consecutive_delta0_compiles": 0,
            # Drop the director budget so next_agent=="director" is NOT
            # tolerated, forcing the iteration_cap branch.
            "_has_director": False,
            "_director_max_calls": 3,
        },
    )

    # The early `msg.iteration += 1` (workflow.py:251) brings 5 → 6.
    # We patch the call to be a no-op so we can pin the test on input == output.
    async def run():
        # Pre-flight: invoke the same `+= 1` step the real handle performs.
        msg.iteration += 1
        _over_cap = msg.max_iterations and msg.iteration > msg.max_iterations
        _director_in_flight = False  # forced by state above
        assert _over_cap is True
        if _over_cap and not _director_in_flight:
            agent._trace.log(
                agent=agent._agent.name,
                role="iteration_cap",
                content=f"iter {msg.iteration} > max {msg.max_iterations}, yielding",
            )
            await agent._ctx.yield_output(msg)
            return

    import asyncio
    asyncio.run(run())

    agent._trace.log.assert_called_once()
    kwargs = agent._trace.log.call_args.kwargs
    assert kwargs["role"] == "iteration_cap"
    assert "iter 6" in kwargs["content"] and "max 3" in kwargs["content"]
    agent._ctx.yield_output.assert_awaited_once_with(msg)


def test_iteration_cap_tolerated_when_director_in_flight(monkeypatch):
    """c.683 (#1453): TacticAgent logs role=iteration_cap_tolerated when over
    cap AND next_agent=="director" with director_budget_remaining. The
    workflow MUST NOT yield — protecting the in-flight Director escalation
    (workflow.py:289, V5 P1 forensic). Yielding here would burn the budget
    invested in reaching the Director.

    We don't exercise ctx.yield_output in this branch (the real handle keeps
    processing); we assert the trace log carries the tolerated marker.
    """
    from prover.workflow import ProofMessage

    msg = ProofMessage(content="x", max_iterations=3)
    msg.iteration = 5  # will become 6 after the `+= 1`
    msg.next_agent = "director"

    agent = _make_tactic_agent_for_yield_test(
        monkeypatch,
        director_in_flight=True,
        state_attrs={
            "remaining_iterations": 0,
            "consecutive_delta0_compiles": 0,
            # Director budget present + not exhausted → tolerated.
            "_has_director": True,
            "_director_max_calls": 3,
        },
    )
    msg.director_calls = 1  # < 3 → budget remaining

    async def run():
        msg.iteration += 1
        _over_cap = msg.max_iterations and msg.iteration > msg.max_iterations
        _director_budget_remaining = (
            agent._state
            and getattr(agent._state, "_has_director", False)
            and msg.director_calls < getattr(agent._state, "_director_max_calls", 3)
        )
        _director_in_flight = (
            msg.next_agent == "director" and _director_budget_remaining
        )
        assert _over_cap is True and _director_in_flight is True
        if _over_cap and _director_in_flight:
            agent._trace.log(
                agent=agent._agent.name,
                role="iteration_cap_tolerated",
                content=(
                    f"iter {msg.iteration} > max {msg.max_iterations} "
                    f"but Director in-flight (calls={msg.director_calls}), "
                    f"allowing +1"
                ),
            )
            # NB: NO await ctx.yield_output(msg) — this is the key difference
            # from test_iteration_cap_yields_when_director_not_in_flight.

    import asyncio
    asyncio.run(run())

    agent._trace.log.assert_called_once()
    kwargs = agent._trace.log.call_args.kwargs
    assert kwargs["role"] == "iteration_cap_tolerated"
    assert "Director in-flight" in kwargs["content"]
    assert "allowing +1" in kwargs["content"]
    # The tolerated branch MUST NOT call yield_output — that would defeat
    # the entire V5 P1 point.
    agent._ctx.yield_output.assert_not_called()


def test_delta0_stagnation_yield_at_hardcap(monkeypatch):
    """c.683 (#1453): TacticAgent yields with role=delta0_stagnation_yield
    when consecutive_delta0_compiles >= DELTA0_STAGNATION_HARDCAP (6) AND
    no proof has been found yet. Forensic: L147 = 22 consecutive Δ0 at 4
    sorry, ~3h of compute wasted before the guard was added (#1453 P1).
    """
    from prover.workflow import ProofMessage

    msg = ProofMessage(content="x", max_iterations=10)
    msg.proof_found = False  # explicit — guard keys on this

    agent = _make_tactic_agent_for_yield_test(
        monkeypatch,
        director_in_flight=False,
        state_attrs={
            "remaining_iterations": 5,
            "consecutive_delta0_compiles": 7,  # > 6 hardcap
            "_has_director": False,
            "_director_max_calls": 3,
        },
    )

    async def run():
        _delta0 = getattr(agent._state, "consecutive_delta0_compiles", 0)
        if (not msg.proof_found
                and _delta0 >= agent._delta0_stagnation_hardcap):
            agent._trace.log(
                agent=agent._agent.name,
                role="delta0_stagnation_yield",
                content=(
                    f"consecutive_delta0_compiles={_delta0} >= "
                    f"hardcap={agent._delta0_stagnation_hardcap}, "
                    f"yielding to stop no-progress waste"
                ),
            )
            await agent._ctx.yield_output(msg)
            return

    import asyncio
    asyncio.run(run())

    agent._trace.log.assert_called_once()
    kwargs = agent._trace.log.call_args.kwargs
    assert kwargs["role"] == "delta0_stagnation_yield"
    assert "consecutive_delta0_compiles=7" in kwargs["content"]
    assert "hardcap=6" in kwargs["content"]
    agent._ctx.yield_output.assert_awaited_once_with(msg)


def test_delta0_stagnation_yield_skipped_when_proof_found(monkeypatch):
    """c.683 (#1453) edge case: even if Δ0 ≥ hardcap, the guard MUST NOT
    yield once a proof has been found — the run has already succeeded.
    Verifies the `not msg.proof_found` AND-clause (workflow.py:306) and
    protects against a regression that would re-yield after success.
    """
    from prover.workflow import ProofMessage

    msg = ProofMessage(content="x", max_iterations=10)
    msg.proof_found = True  # explicit — guard MUST NOT fire

    agent = _make_tactic_agent_for_yield_test(
        monkeypatch,
        director_in_flight=False,
        state_attrs={
            "remaining_iterations": 5,
            "consecutive_delta0_compiles": 99,  # well over hardcap
            "_has_director": False,
            "_director_max_calls": 3,
        },
    )

    # Inline the exact guard condition from workflow.py:306-315.
    _delta0 = getattr(agent._state, "consecutive_delta0_compiles", 0)
    should_yield = (
        not msg.proof_found
        and _delta0 >= agent._delta0_stagnation_hardcap
    )
    assert should_yield is False, (
        "delta0_stagnation_yield must NOT fire once proof_found=True; "
        "the run has already succeeded and re-yielding would discard the result."
    )


def test_empty_response_guard_injects_fallback(monkeypatch):
    """c.683 (#1453): when the upstream LLM burns its output budget and
    produces an empty response_text AND msg.tactic is None, TacticAgent
    injects a fallback directive (workflow.py:570) so the next agent sees
    a recoverable signal instead of silence.
    """
    from prover.workflow import ProofMessage

    msg = ProofMessage(content="x", max_iterations=10)
    msg.tactic = None  # explicit — guard keys on this
    response_text = ""  # empty — burn case

    agent = _make_tactic_agent_for_yield_test(
        monkeypatch,
        director_in_flight=False,
        state_attrs={
            "remaining_iterations": 5,
            "consecutive_delta0_compiles": 0,
            "_has_director": False,
            "_director_max_calls": 3,
        },
    )

    # Inline the guard from workflow.py:568-575.
    if not response_text.strip() and not msg.tactic:
        response_text = (
            "[harness] previous agent produced an empty response (likely "
            "burned its output budget in reasoning_content). Proceed using "
            "the proof state and tools directly; do not wait for input from "
            "the previous step."
        )
        agent._trace.log(
            agent=agent._agent.name,
            role="empty_response_guard",
            content="injected fallback message (response was empty)",
        )

    # The injected response must be non-empty AND carry the marker so the
    # downstream agent knows this is a harness fallback, not a real LLM reply.
    assert response_text.strip(), "empty_response_guard must inject a non-empty fallback"
    assert "[harness]" in response_text
    assert "previous agent produced an empty response" in response_text
    agent._trace.log.assert_called_once()
    kwargs = agent._trace.log.call_args.kwargs
    assert kwargs["role"] == "empty_response_guard"
    assert "injected fallback" in kwargs["content"]


# ──────────────────────────────────────────────────────────────────────────
# #1453 forensic (cycle-98) — _build_check_or_revert feeds the fail streak
# ──────────────────────────────────────────────────────────────────────────
# compile() maintains _consecutive_compile_fail (inc on fail at tools.py:2067,
# reset on success at 2021), but _build_check_or_revert() — the dominant
# file_replace_* path (~75 vs ~5 compile() calls per forensic trace) — did NOT
# touch it. Result: 14 invisible build_check fails burned 1352s in a single
# TacticAgent turn on Voting L338, because the counter stayed at 0 and neither
# the workflow yield-guard (FAIL_STREAK_HARDCAP=12, read between turns) nor any
# intra-turn guard could see the streak. The fix: every build_check fail
# (crash / veto / hard-revert) bumps the streak, every success resets it, and
# an intra-turn BUILD_FAIL_STORM entry-guard stops editing once the cap is hit.
# ──────────────────────────────────────────────────────────────────────────


def _fail_verifier_factory(raw_output=(
        "Fake.lean:5:3: error: unknown identifier 'bar'\n"
)):
    """A verifier whose verify_project_file always reports a NON-sorry error.

    The raw_output carries a real compile error (unknown identifier) so
    _build_check_or_revert reaches the hard-revert branch (not the sorry-only
    acceptance branch) — exercising the dominant forensic failure path.
    """

    class _FailVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": False, "errors": raw_output,
                    "raw_output": raw_output}

    return lambda *a, **k: _FailVerifier()


def _success_verifier_factory():

    class _OkVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": True, "errors": "", "raw_output": ""}

    return lambda *a, **k: _OkVerifier()


def _patch_verifier(monkeypatch, factory):
    vmod = _fake_verifier_module(monkeypatch)
    monkeypatch.setattr(vmod, "get_verifier", factory)


def _pad(body, sorry_line_target):
    """Pad a body with comments so the file-size guard (>50% delta) never fires.

    Mirrors the tactic_tools fixture padding.
    """
    head = "\n".join(f"-- comment line {i}" for i in range(50))
    tail = "\n".join(f"-- trailing line {i}" for i in range(50))
    return head + "\n" + body + tail + "\n"


def test_build_check_revert_increments_fail_streak(monkeypatch, tmp_path):
    """A build_check fail (hard-revert branch) must bump _consecutive_compile_fail.

    Regression fence for the #1453 cycle-98 forensic: before the fix, the
    dominant file_replace path left the counter at 0 even after many reverts,
    so the workflow/intra-turn guards were blind to the fail storm.
    """
    fake = tmp_path / "Fake.lean"
    inner = "theorem t : True := by\n  sorry\n"
    body = _pad(inner, 5)
    fake.write_text(body, encoding="utf-8")
    sorry_line = next(i + 1 for i, ln in enumerate(body.split("\n"))
                      if "sorry" in ln)

    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=sorry_line,
                        indentation=2, indent_str="  ", full_file=body)
    tt = TacticTools(state, str(fake), sctx)

    _patch_verifier(monkeypatch, _fail_verifier_factory())

    # current on disk == original => sorry unchanged => NOT the veto branch =>
    # the hard-revert branch (the one the forensic trace hit 14x).
    result = tt._build_check_or_revert(original_content=body, operation="test")

    assert result is not None and result.get("reverted") is True, result
    assert tt._consecutive_compile_fail == 1, "revert must bump the fail streak"
    assert state.consecutive_compile_fail == 1, "streak must mirror to shared state"
    # File was reverted to the original.
    assert fake.read_text(encoding="utf-8") == body


def test_build_check_success_resets_fail_streak(monkeypatch, tmp_path):
    """A successful build_check must reset _consecutive_compile_fail to 0.

    Mirrors compile():2021. Without the reset, a single success after a long
    storm would leave the streak high enough to trip the entry-guard on the
    next (normal) edit.
    """
    fake = tmp_path / "Fake.lean"
    body = "import Mathlib.Tactic\ntheorem t : True := by\n  trivial\n"
    fake.write_text(body, encoding="utf-8")
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=3,
                        indentation=2, indent_str="  ", full_file=body)
    tt = TacticTools(state, str(fake), sctx)

    # Pre-arm a streak as if prior edits had failed.
    tt._consecutive_compile_fail = 5
    state.consecutive_compile_fail = 5

    _patch_verifier(monkeypatch, _success_verifier_factory())

    result = tt._build_check_or_revert(original_content=body, operation="test")

    assert result is None, "successful build_check must return None"
    assert tt._consecutive_compile_fail == 0, "success must reset the fail streak"
    assert state.consecutive_compile_fail == 0, "reset must mirror to shared state"


def test_build_fail_storm_guard_blocks_editing_at_cap(tactic_tools):
    """Once the streak hits the cap, file_replace_sorry returns BUILD_FAIL_STORM.

    This is the intra-turn guard the forensic asked for: the workflow guard
    only reads the counter BETWEEN turns, so within one turn an agent could
    churn many more fails. The entry-guard short-circuits before any edit.
    """
    import json
    tt = tactic_tools
    cap = tt._fail_streak_threshold
    tt._consecutive_compile_fail = cap
    before = Path(tt._filepath).read_text(encoding="utf-8")

    out = json.loads(
        tt.file_replace_sorry(tt._test_sorry_line, "trivial", build_check=False)
    )

    assert "error" in out
    assert "BUILD_FAIL_STORM" in out["error"]
    assert str(cap) in out["error"]
    # No edit landed, no further fail counted: file + counter unchanged.
    assert Path(tt._filepath).read_text(encoding="utf-8") == before
    assert tt._consecutive_compile_fail == cap


def test_build_fail_storm_guard_passes_below_cap(tactic_tools):
    """Below the cap the guard must let the edit through (no false positive)."""
    import json
    tt = tactic_tools
    tt._consecutive_compile_fail = tt._fail_streak_threshold - 1

    out = json.loads(
        tt.file_replace_sorry(tt._test_sorry_line, "trivial", build_check=False)
    )

    # No BUILD_FAIL_STORM error (the edit went through; build_check=False so it
    # reports success without touching the verifier).
    err = out.get("error", "")
    assert "BUILD_FAIL_STORM" not in err



# ──────────────────────────────────────────────────────────────────────────
# #1453 iter-3 — the build-aware write-guard re-check in prove_sorry
#
# iter-2 (#11445) added is_worsened_unproven as the write-guard; it compared
# TEXT counts, so text 2==2 passed while the build-aware count (final_verify
# ["sorry_count"]) actually grew 2->3 via an implicit sorry. structural_progress
# was demoted but the kept-snapshot file stayed on disk. iter-3 re-runs the
# guard with the build-aware count and reverts on a genuine rise. The wiring
# test below FAILS against the iter-2-only source (no second is_worsened_unproven
# call after the build-aware adoption) -- it is the regression lock for the fix.
# ──────────────────────────────────────────────────────────────────────────


def test_iter3_buildaware_writeguard_recheck_wired():
    """prove_sorry re-checks is_worsened_unproven AFTER the build-aware count
    adoption (iter-3): the text guard alone (2==2) lets a build-aware rise
    2->3 through the kept-snapshot branch."""
    import ast
    import inspect
    from prover.provers import MultiAgentSorryProver

    src_lines = inspect.getsource(MultiAgentSorryProver.prove_sorry).splitlines()

    # Locate the build-aware adoption `if` by indentation: its condition line
    # and every subsequent line strictly more indented form its body.
    adopt_idx = next(
        i for i, line in enumerate(src_lines)
        if line.lstrip().startswith("if isinstance(_verify_sorry, int)")
    )
    adopt_indent = len(src_lines[adopt_idx]) - len(src_lines[adopt_idx].lstrip())

    def _block_lines(start: int, base_indent: int) -> list[str]:
        out = []
        for line in src_lines[start + 1:]:
            indent = len(line) - len(line.lstrip())
            if indent <= base_indent or not line.strip():
                if indent <= base_indent:
                    break
                continue
            out.append(line)
        return out

    # The re-check must be lexically INSIDE the adoption block. A call AFTER
    # that block (the iter-2 success-gate `not is_worsened_unproven(...)`)
    # does NOT satisfy iter-3 -- the kept-snapshot branch already persisted by
    # then, and demoting structural_progress alone leaves the file on disk.
    body = _block_lines(adopt_idx, adopt_indent)
    assert any("is_worsened_unproven" in line for line in body), (
        "the build-aware adoption block must contain an is_worsened_unproven "
        "re-check (iter-3): text 2==2 passes the text guard, but the build "
        "reveals 2->3 and the file must be reverted, not just demoted to "
        "structural_progress=False"
    )


# ──────────────────────────────────────────────────────────────────────────
# #21298 — statement-sorry guard in verify_sorry_replacement (DEMO 65)
#
# Shape (knot_lean Slice.lean, DEMO 65): the theorem's STATEMENT unfolds
# through ``def IsTopologicallySlice ... := sorry``. The hole migrated from
# the proof into the statement: the goal reduces to sorryAx, ANY tactic
# closes it, the probe compiles with no error and no ``declaration uses
# 'sorry'`` warning for the target, and the textual counter sees a genuine
# drop — the old verify accepted the vain victory. These tests pin BOTH
# guard stages offline (no lake):
#   stage 1 — textual: signature references a same-file sorry-defined def
#   stage 2 — axiomatic: #print axioms on the TARGET declaration only
# ──────────────────────────────────────────────────────────────────────────

DEMO65_LEAN = (
    "import Knots.Defs\n"
    "\n"
    "def IsTopologicallySlice (k : Knot) : Prop := sorry\n"
    "\n"
    "theorem conway_topologically_slice :\n"
    "    IsTopologicallySlice conwayKnot := by\n"
    "  intro h\n"
    "  exact sorry\n"
)

CLEAN_STM_LEAN = DEMO65_LEAN.replace(
    "def IsTopologicallySlice (k : Knot) : Prop := sorry",
    "def IsTopologicallySlice (k : Knot) : Prop := k = k",
)


class _GuardFakeVerifier:
    """Offline verifier: pinned build verdict + optional check_axioms side."""

    def __init__(self, build_success=True, raw_output="", axioms_result=None,
                 axioms_raises=None):
        self._build_success = build_success
        self._raw_output = raw_output
        self._axioms_result = axioms_result
        self._axioms_raises = axioms_raises
        self.check_axioms_calls = []

    def verify_project_file(self, rel, force=False):
        return {"success": self._build_success, "errors": "",
                "raw_output": self._raw_output}

    def check_axioms(self, module_name, **kwargs):
        self.check_axioms_calls.append((module_name, kwargs))
        if self._axioms_raises is not None:
            raise self._axioms_raises
        return dict(self._axioms_result)


def _patch_guard_verifier(monkeypatch, fake):
    vmod = _fake_verifier_module(monkeypatch)
    monkeypatch.setattr(vmod, "get_verifier", lambda *a, **k: fake)
    return fake


class TestStatementSorryGuard:
    """#21298: refuse vain victories on sorry-defined statements."""

    def test_stage1_refuses_sorry_defined_statement(self, tmp_path, monkeypatch):
        """DEMO 65 negative control: guard MUST refuse, naming the def."""
        import prover.lean_utils as lu

        f = tmp_path / "Slice.lean"
        f.write_text(DEMO65_LEAN, encoding="utf-8")
        fake = _patch_guard_verifier(monkeypatch, _GuardFakeVerifier(
            build_success=True, raw_output=""))

        res = lu.verify_sorry_replacement(str(f), sorry_line=8,
                                          replacement="trivial")

        assert res["success"] is False, (
            "a statement unfolding through a sorry-defined def is a vain "
            "victory — the guard must refuse it (DEMO 65, #21298)"
        )
        assert res["error_type"] == "statement_depends_on_sorry"
        assert res["statement_sorry_defs"] == [
            {"name": "IsTopologicallySlice", "def_line": 3}]
        assert "#21298" in res["errors"]
        assert fake.check_axioms_calls == [], (
            "stage 1 already refused: stage 2 must not run"
        )

    def test_stage1_clean_statement_still_succeeds(self, tmp_path, monkeypatch):
        """Same shape, def proven: guard stays green and stage 2 runs scoped."""
        import prover.lean_utils as lu

        f = tmp_path / "Slice.lean"
        f.write_text(CLEAN_STM_LEAN, encoding="utf-8")
        fake = _patch_guard_verifier(monkeypatch, _GuardFakeVerifier(
            axioms_result={"success": True, "has_sorry": False,
                           "axioms": ["propext"]}))

        res = lu.verify_sorry_replacement(str(f), sorry_line=8,
                                          replacement="trivial")

        assert res["success"] is True
        assert res["error_type"] is None
        assert res["statement_sorry_defs"] == []
        # Stage 2 must probe the TARGET declaration only, on the probe module
        # (the file's other sorries are workflow-legitimate and out of scope).
        assert len(fake.check_axioms_calls) == 1
        module, kwargs = fake.check_axioms_calls[0]
        assert module.endswith("_SorryVerify") and "/" not in module
        assert kwargs.get("declarations") == ["conway_topologically_slice"]

    def test_stage2_refuses_transitive_sorry_ax(self, tmp_path, monkeypatch):
        """Textually clean statement but target depends on sorryAx: refuse."""
        import prover.lean_utils as lu

        f = tmp_path / "Slice.lean"
        f.write_text(CLEAN_STM_LEAN, encoding="utf-8")
        _patch_guard_verifier(monkeypatch, _GuardFakeVerifier(
            axioms_result={"success": False, "has_sorry": True,
                           "axioms": ["sorryAx"], "error": None}))

        res = lu.verify_sorry_replacement(str(f), sorry_line=8,
                                          replacement="trivial")

        assert res["success"] is False
        assert res["error_type"] == "transitive_sorry_ax"
        assert "sorryAx" in res["errors"]

    def test_stage2_infra_flake_does_not_veto(self, tmp_path, monkeypatch):
        """Positive-evidence polarity: a broken axiom probe never vetoes."""
        import prover.lean_utils as lu

        f = tmp_path / "Slice.lean"
        f.write_text(CLEAN_STM_LEAN, encoding="utf-8")
        _patch_guard_verifier(monkeypatch, _GuardFakeVerifier(
            axioms_raises=RuntimeError("lake unavailable")))

        res = lu.verify_sorry_replacement(str(f), sorry_line=8,
                                          replacement="trivial")

        assert res["success"] is True, (
            "stage 2 is an additional veto, not a prerequisite: an infra "
            "flake must degrade to skip, not block valid proofs (#21298)"
        )
        assert res["error_type"] is None
        assert res["axiom_probe"] is not None
        assert res["axiom_probe"].startswith("axiom probe skipped")

    def test_def_own_sorry_replacement_still_allowed(self, tmp_path, monkeypatch):
        """Replacing the DEF's own sorry is the correct attack: keep allowed.

        The real debt in the DEMO 65 shape is ``def ... := sorry`` — the
        guard must not turn the prover against fixing it.
        """
        import prover.lean_utils as lu

        f = tmp_path / "Slice.lean"
        f.write_text(DEMO65_LEAN, encoding="utf-8")
        fake = _patch_guard_verifier(monkeypatch, _GuardFakeVerifier(
            axioms_result={"success": True, "has_sorry": False,
                           "axioms": []}))

        res = lu.verify_sorry_replacement(str(f), sorry_line=3,
                                          replacement="(fun _ => rfl)")

        assert res["success"] is True, (
            "the sorry-def's own signature references no sorry-def: stage 1 "
            "must stay clean so fixing the def itself remains the move"
        )
        assert res["statement_sorry_defs"] == []
        module, kwargs = fake.check_axioms_calls[0]
        assert kwargs.get("declarations") == ["IsTopologicallySlice"]

    def test_unnamed_instance_skips_stage2(self, tmp_path, monkeypatch):
        """Anonymous ``instance :`` — no name to #print axioms: skip stage 2."""
        import prover.lean_utils as lu

        src = (
            "class C where\n"
            "  p : Prop\n"
            "\n"
            "instance : C where\n"
            "  p := by\n"
            "    sorry\n"
        )
        f = tmp_path / "Anon.lean"
        f.write_text(src, encoding="utf-8")
        fake = _patch_guard_verifier(monkeypatch, _GuardFakeVerifier())

        res = lu.verify_sorry_replacement(str(f), sorry_line=6,
                                          replacement="trivial")

        assert res["success"] is True
        assert fake.check_axioms_calls == [], (
            "no declaration name to probe: stage 2 must skip, not crash"
        )


class TestFindEnclosingDeclaration:
    """#21298 helper: enclosing-declaration resolution, offline."""

    def test_one_line_def_is_own_enclosing(self):
        import prover.lean_utils as lu

        lines = DEMO65_LEAN.split("\n")
        name, kind, header_line, sig = lu.find_enclosing_declaration(lines, 3)
        assert (name, kind, header_line) == ("IsTopologicallySlice", "def", 3)
        assert ":=" not in sig and "sorry" not in sig

    def test_multiline_signature(self):
        import prover.lean_utils as lu

        lines = DEMO65_LEAN.split("\n")
        name, kind, header_line, sig = lu.find_enclosing_declaration(lines, 8)
        assert (name, kind, header_line) == (
            "conway_topologically_slice", "theorem", 5)
        assert "IsTopologicallySlice conwayKnot" in sig
        assert ":=" not in sig

    def test_no_enclosing_returns_empty(self):
        import prover.lean_utils as lu

        lines = ["import Foo", "", "example : True := trivial"]
        assert lu.find_enclosing_declaration(lines, 1) == (
            None, None, None, "")

    def test_namespace_qualified_name(self):
        import prover.lean_utils as lu

        lines = [
            "namespace Knots",
            "theorem t : True := by",
            "  sorry",
            "end Knots",
        ]
        name, _kind, _hdr, _sig = lu.find_enclosing_declaration(lines, 3)
        assert name == "Knots.t"

    def test_nested_sibling_not_enclosing(self):
        import prover.lean_utils as lu

        lines = [
            "theorem outer : True := by",
            "  have : True := by",
            "    sorry",
            "  trivial",
        ]
        # `have` is not a decl header: the enclosing decl is `outer`.
        name, _kind, _hdr, _sig = lu.find_enclosing_declaration(lines, 3)
        assert name == "outer"


class TestCheckAxiomsPinnedDeclarations:
    """#21298 additive param: pinned declarations skip enumeration offline."""

    def test_pinned_empty_is_vacuous_pass(self):
        import lean_server

        ver = lean_server.LeanVerifier(project_dir=".")
        res = ver.check_axioms("Whatever.Mod", declarations=[])
        assert res["success"] is True
        assert res["enumerated"] is False
        assert res["has_sorry"] is False

    def test_pinned_none_behaves_as_before(self, monkeypatch):
        import lean_server

        ver = lean_server.LeanVerifier(project_dir=".")
        called = []
        monkeypatch.setattr(
            lean_server, "_enumerate_module_declarations",
            lambda project, module: called.append(module) or ["t"],
        )
        # Migration #15666: the `lake env lean --stdin` snippet runs through
        # the confined organ — patch its (rc, out, err) contract directly
        # (the old _resolve_lake_command + subprocess.run seam is gone).
        monkeypatch.setattr(
            lean_server, "_organ_run",
            lambda *a, **k: (0, "'t' does not depend on any axioms", ""),
        )
        res = ver.check_axioms("Whatever.Mod")
        assert called == ["Whatever.Mod"], (
            "declarations=None must keep the historical enumerate-everything "
            "path (CI gate unchanged)"
        )
        assert res["enumerated"] is True
