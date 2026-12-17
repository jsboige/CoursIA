"""Integration hors ligne du verdict T3 dans le parcours multi-agent.

La compilation et les axiomes sont simules : ce test verifie le cablage,
non la validite d'une preuve Lean ni l'execution d'un modele de langage.
"""

import asyncio
import json
from types import SimpleNamespace

import pytest

@pytest.mark.parametrize("scenario", ["no_latch", "stale_latch", "valid_latch"])
def test_claim_crosses_the_real_multi_agent_guard(tmp_path, monkeypatch, scenario):
    from prover import provers, verifier
    from prover.verdicts import derive_result_kind

    target = tmp_path / "Target.lean"
    target.write_text("theorem t : 1 = 1 := by\n  sorry\n", encoding="utf-8")
    events = []
    calls = []

    class Trace:
        def log(self, *args, **kwargs):
            events.append((args, kwargs))

        def start_session_span(self, *args):
            pass

        def end_session_span(self, *args):
            pass

        def save(self, *args):
            pass

    class FakeTactics:
        def __init__(self, state, filepath, *args):
            self._filepath = filepath
            self.proof_latched = False
            self.proof_latched_for_line = None
            self.best_content = None
            self.best_sorry_count = 999

        def compile(self):
            calls.append("compile")
            return json.dumps({"overall": True, "level_1_build": True, "errors": []})

    class FakeBuilder:
        def __init__(self, *args, **kwargs):
            self.tools = kwargs["tactic_tools"]

        def build(self):
            return self

        async def run(self, initial):
            calls.append("workflow")
            if scenario != "no_latch":
                target.write_text("theorem t : 1 = 1 := by\n  rfl\n", encoding="utf-8")
                self.tools.proof_latched = True
                self.tools.proof_latched_for_line = 2
                if scenario == "stale_latch":
                    target.write_text("theorem t : 1 = 1 := by\n  sorry\n", encoding="utf-8")
            return SimpleNamespace(output=SimpleNamespace(proof_found=True))

    monkeypatch.setattr(provers, "enable_prover_otel", lambda *a: "disabled")
    for name in ("_refuse_honest_sorry", "_refuse_intractable",
                 "_refuse_in_statement_sorry", "_refuse_def_body_sorry",
                 "_refuse_true_placeholder_goal"):
        monkeypatch.setattr(provers, name, lambda *a, **k: None)
    monkeypatch.setattr(provers, "extract_sorry_block", lambda *a: {})
    monkeypatch.setattr(provers, "ProofKnowledgeBase", lambda: SimpleNamespace(search_similar=lambda *a, **k: []))
    monkeypatch.setattr(provers, "TacticTools", FakeTactics)
    for name in ("SearchTools", "CriticTools", "CoordinatorTools"):
        monkeypatch.setattr(provers, name, lambda *a, **k: object())
    for name in ("create_search_agent", "create_tactic_agent", "create_critic_agent", "create_coordinator_agent"):
        monkeypatch.setattr(provers, name, lambda *a, **k: object())
    monkeypatch.setattr(provers, "ProofWorkflowBuilder", FakeBuilder)
    monkeypatch.setattr(verifier, "_load_lean_verifier_class", lambda: SimpleNamespace(_total_build_seconds=0))
    monkeypatch.setattr(verifier, "get_verifier", lambda: None)
    monkeypatch.setattr(provers, "_structural_proof_verdict", lambda *a, **k: {"status": "NOT_PROVED"})
    monkeypatch.setattr(provers, "_proved_axiom_verdict", lambda *a, **k: {"status": "CLEAN"})

    prover = provers.MultiAgentSorryProver(Trace())
    result = asyncio.run(prover.prove_sorry(
        {"name": "t3_integration", "file": str(target), "line": 2, "goal": "1 = 1"},
        max_iterations=1, workflow_timeout_s=5,
    ))

    assert calls == ["workflow", "compile"]
    guard_events = [args for args, _ in events if args and args[0] == "guard-t3"]
    if scenario == "valid_latch":
        assert result["success"] is True
        assert not guard_events
        assert "sorry" not in target.read_text(encoding="utf-8")
    else:
        assert result["success"] is False
        assert derive_result_kind(result, 1, 1) == "no_progress"
        assert len(guard_events) == 1
        assert "claim_without_disk_evidence" in guard_events[0][2]
