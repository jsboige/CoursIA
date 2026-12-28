"""Plafond de recherches par compilation (#1453, passe 34).

Trace de la passe 34 (``Panel.lean`` L88, seat ``9c7fa75c11``) : 18 appels
``search_mathlib_lemmas`` + 14 ``add_discovered_lemma`` pour un seul
``compile()``. Les gardes de stagnation sont indexes sur ``compile()``
(``consecutive_delta0_compiles`` / ``consecutive_compile_fail`` restent a 0) et
ne s'armaient jamais : chaque verification en echec renvoyait le Critic vers
SearchAgent, qui relancait 4, 6 puis 8 recherches Mathlib, jusqu'au cap
d'iterations (~2447 s, 0 progression).

Le correctif, en trois pieces :

* ``ProofState.searches_since_compile`` compte les appels
  ``SearchTools.search_mathlib_lemmas`` depuis la derniere tentative de
  compilation (plafond ``SEARCH_CAP_PER_COMPILE``) ;
* l'outil refuse la recherche au-dela du plafond (``SEARCH_BUDGET_EXHAUSTED``,
  trace ``search_cap_refused``) ;
* le workflow (``AgentExecutor``, sorties de CriticAgent et CoordinatorAgent)
  refuse de router vers search quand le budget est epuise et force
  ``next_agent=tactic`` (trace ``search_cap_escalation``). Toute tentative de
  compilation (``compile``, build-check, ``reset_stagnation``, build de
  ``VerifyExecutor``) remet le budget a zero.

Tout est hors ligne : KB temporaire, pas de reseau, pas de lake.
"""
from __future__ import annotations

import asyncio
import json
import sys
from pathlib import Path
from unittest.mock import AsyncMock, MagicMock

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from prover.knowledge import ProofKnowledgeBase  # noqa: E402
from prover.state import (  # noqa: E402
    ProofState,
    SEARCH_CAP_PER_COMPILE,
    SorryContext,
)
from prover.tools import CoordinatorTools, SearchTools, TacticTools  # noqa: E402
from prover.workflow import (  # noqa: E402
    AgentExecutor,
    ProofMessage,
    VerifyExecutor,
)


# --- helpers ---------------------------------------------------------------


class _Trace:
    """Minimal TraceLogger stand-in — records every `.log()` call."""

    def __init__(self):
        self.events = []

    def log(self, agent=None, role=None, content=None, **kwargs):
        self.events.append({"agent": agent, "role": role, "content": content,
                            **kwargs})

    def roles(self):
        return [e["role"] for e in self.events]


def _search_tools(tmp_path, state):
    trace = _Trace()
    st = SearchTools(state, "", trace=trace,
                     kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))
    st.search_leanexplore = lambda *a, **k: "[]"
    st._search_leanexplore_impl = lambda *a, **k: "[]"
    return st, trace


def _bare_tactic_tools(state):
    """TacticTools without __init__ (no lake, no sorry context needed)."""
    tools = TacticTools.__new__(TacticTools)
    tools._state = state
    tools._consecutive_compile_fail = 0
    tools._consecutive_delta0 = 0
    tools._consecutive_regressions = 0
    tools._min_compile_sorry_count = None
    return tools


def _executor(name, reply, state, designate=None, trace=None):
    """AgentExecutor on a mocked agent; the mock may set a designation."""
    async def _run(content):
        if designate:
            state.designate_next_agent(designate)
        return MagicMock(messages=[MagicMock(text=reply)])

    agent = MagicMock()
    agent.name = name
    agent.run = AsyncMock(side_effect=_run)
    return AgentExecutor(agent, state=state, trace=trace or _Trace())


def _run_handle(executor, msg):
    ctx = AsyncMock()
    ctx.send_message = AsyncMock()
    ctx.yield_output = AsyncMock()
    asyncio.run(executor.handle(msg, ctx))
    return ctx.send_message.await_args.args[0]


# --- SearchTools : le compteur et le refus ---------------------------------


def test_three_searches_are_counted_until_the_cap(tmp_path):
    state = ProofState(theorem_statement="t")
    st, trace = _search_tools(tmp_path, state)

    for i in range(SEARCH_CAP_PER_COMPILE):
        out = st.search_mathlib_lemmas(f"goal number {i}", use_lsp=False)
        json.loads(out)

    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE
    assert "search_cap_refused" not in trace.roles()


def test_search_is_refused_beyond_the_cap(tmp_path):
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    st, trace = _search_tools(tmp_path, state)

    out = st.search_mathlib_lemmas("one more goal", use_lsp=False)

    assert out.startswith("SEARCH_BUDGET_EXHAUSTED")
    assert "STOP searching" in out
    assert str(SEARCH_CAP_PER_COMPILE) in out
    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE, (
        "un refus ne consomme pas de credit supplementaire"
    )
    assert "search_cap_refused" in trace.roles()


def test_loop_detected_does_not_consume_the_budget(tmp_path):
    state = ProofState(theorem_statement="t")
    st, _ = _search_tools(tmp_path, state)
    st._search_history = [("q", 0), ("q", 0)]

    out = st.search_mathlib_lemmas("q", use_lsp=False)

    assert out.startswith("LOOP_DETECTED")
    assert state.searches_since_compile == 0


# --- les tentatives de compilation rouvrent le budget ----------------------


@pytest.mark.parametrize("site", ["reset_stagnation", "_record_sorry_count",
                                  "_bump_compile_fail"])
def test_compile_sites_reset_the_budget(site):
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    tools = _bare_tactic_tools(state)

    if site == "reset_stagnation":
        tools.reset_stagnation()
    elif site == "_record_sorry_count":
        tools._record_sorry_count(2)
    else:
        tools._bump_compile_fail()

    assert state.searches_since_compile == 0


def test_verify_build_resets_the_budget(tmp_path, monkeypatch):
    """Un build de verification (succes ou echec) rouvre le budget."""
    import prover.lean_utils as lu

    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE

    source = "theorem t : True := by\n  sorry\n"
    target = tmp_path / "T.lean"
    target.write_text(source, encoding="utf-8")
    ctx_sorry = SorryContext(filepath=str(target), sorry_line=2,
                             indentation=2, indent_str="  ",
                             full_file=source, sorry_count_before=1)

    monkeypatch.setattr(
        lu, "verify_sorry_replacement",
        lambda **kwargs: {"success": False,
                          "errors": "unknown identifier 'foo'",
                          "error_type": "unknown_identifier"},
    )

    verify = VerifyExecutor(
        ctx_sorry, "", trace=_Trace(),
        kb=ProofKnowledgeBase(path=tmp_path / "kb.json"), state=state)

    msg = ProofMessage(content="", tactic="exact foo", sorry_count=1)
    ctx = AsyncMock()
    ctx.send_message = AsyncMock()
    ctx.yield_output = AsyncMock()
    asyncio.run(verify.handle(msg, ctx))

    assert state.searches_since_compile == 0
    sent = ctx.send_message.await_args.args[0]
    assert sent.next_agent == "critic"
    assert sent.error_type == "unknown_identifier"


# --- workflow : le routage vers search est refuse a budget epuise ----------


def test_critic_default_search_route_is_redirected_at_cap():
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("CriticAgent", "il faut chercher", state, trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec", next_agent="critic"))

    assert sent.next_agent == "tactic"
    assert sent.content.startswith("[harness] search budget exhausted")
    assert "il faut chercher" in sent.content
    assert "search_cap_escalation" in trace.roles()


def test_critic_designated_search_is_redirected_at_cap():
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("CriticAgent", "je designe search", state,
                    designate="SearchAgent", trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec", next_agent="critic"))

    assert sent.next_agent == "tactic"
    assert "search_cap_escalation" in trace.roles()


def test_critic_search_route_stays_open_below_the_cap():
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE - 1
    trace = _Trace()
    exe = _executor("CriticAgent", "je cherche", state,
                    designate="SearchAgent", trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec", next_agent="critic"))

    assert sent.next_agent == "search"
    assert sent.content == "je cherche"
    assert "search_cap_escalation" not in trace.roles()


def test_critic_designated_coordinator_is_untouched_at_cap():
    """Designation coordinator depuis Critic : le switch-case l'y laisse
    (hors Default -> search) ; le garde ne la reecrit pas (P3 de la revue)."""
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("CriticAgent", "je passe au coordinateur", state,
                    designate="CoordinatorAgent", trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec", next_agent="critic"))

    assert sent.next_agent == "coordinator"
    assert sent.content == "je passe au coordinateur"
    assert "search_cap_escalation" not in trace.roles()


def test_critic_explicit_tactic_route_is_untouched_at_cap():
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("CriticAgent", "tactique directe", state,
                    designate="TacticAgent", trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec", next_agent="critic"))

    assert sent.next_agent == "tactic"
    assert sent.content == "tactique directe", (
        "aucune note harness quand le routage ne visait pas search"
    )
    assert "search_cap_escalation" not in trace.roles()


def test_coordinator_search_route_is_redirected_at_cap():
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("CoordinatorAgent", "plan revise", state, trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec",
                                         next_agent="coordinator"))

    assert sent.next_agent == "tactic"
    assert sent.content.startswith("[harness] search budget exhausted")
    assert "search_cap_escalation" in trace.roles()


def test_coordinator_director_designation_is_untouched_at_cap():
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    state._has_director = True  # l'arete director existe dans le graphe
    trace = _Trace()
    exe = _executor("CoordinatorAgent", "appel director", state,
                    designate="DirectorAgent", trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec",
                                         next_agent="coordinator"))

    assert sent.next_agent == "director"
    assert "search_cap_escalation" not in trace.roles()


def test_coordinator_director_without_director_wired_falls_to_search():
    """Sans Director cable, la designation director tombe dans le Default du
    switch-case Coordinator (search) : le garde la redirige vers tactic."""
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("CoordinatorAgent", "appel director", state,
                    designate="DirectorAgent", trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec",
                                         next_agent="coordinator"))

    assert sent.next_agent == "tactic"
    assert "search_cap_escalation" in trace.roles()


# --- les trois entrees de recherche partagent le meme budget ---------------


class _FakeLEClient:
    """LeanExplore client hors ligne : rend un resultat et compte ses appels."""

    def __init__(self):
        self.calls = 0

    def search(self, query, limit, packages):
        self.calls += 1
        hit = MagicMock()
        hit.name = "Nat.add_comm"
        hit.source_text = "n + m = m + n"
        hit.docstring = None
        hit.module = "Mathlib"
        hit.source_link = "https://example.invalid/Nat.add_comm"
        resp = MagicMock()
        resp.results = [hit]
        resp.processing_time_ms = 1.0
        return resp


def test_search_leanexplore_consumes_and_refuses_at_cap(tmp_path, monkeypatch):
    """P2 de la revue NanoClaw : search_leanexplore est expose au SearchAgent
    et contournait le compteur ; il consomme et refuse au plafond."""
    fake = _FakeLEClient()
    monkeypatch.setattr("prover.tools._get_leanexplore_client",
                        lambda *_a, **_k: (fake, True))
    state = ProofState(theorem_statement="t")
    trace = _Trace()
    st = SearchTools(state, "", trace=trace,
                     kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))

    for i in range(SEARCH_CAP_PER_COMPILE):
        out = st.search_leanexplore(f"q{i}")
        assert json.loads(out)
    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE
    assert fake.calls == SEARCH_CAP_PER_COMPILE

    refused = st.search_leanexplore("q-final")
    assert refused.startswith("SEARCH_BUDGET_EXHAUSTED")
    assert fake.calls == SEARCH_CAP_PER_COMPILE
    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE
    assert "search_cap_refused" in trace.roles()


def test_search_mathlib_lemmas_counts_leanexplore_once(tmp_path, monkeypatch):
    """L'appel interne a LeanExplore depuis search_mathlib_lemmas ne consomme
    qu'un credit (pas de double comptage)."""
    fake = _FakeLEClient()
    monkeypatch.setattr("prover.tools._get_leanexplore_client",
                        lambda *_a, **_k: (fake, True))
    state = ProofState(theorem_statement="t")
    st = SearchTools(state, "", trace=_Trace(),
                     kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))

    st.search_mathlib_lemmas("goal", use_lsp=False)

    assert state.searches_since_compile == 1
    assert fake.calls == 1


def test_coordinator_search_consumes_and_refuses_at_cap(monkeypatch):
    """P2 de la revue NanoClaw : CoordinatorTools.search_mathlib_lemmas
    partage le budget et refuse au plafond sans rien chercher."""
    fake = _FakeLEClient()
    monkeypatch.setattr("prover.tools._get_leanexplore_client",
                        lambda *_a, **_k: (fake, True))
    state = ProofState(theorem_statement="t")
    trace = _Trace()
    ct = CoordinatorTools(state, "", trace=trace)

    for i in range(SEARCH_CAP_PER_COMPILE):
        out = ct.search_mathlib_lemmas(f"goal {i}")
        json.loads(out)
    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE
    assert fake.calls == SEARCH_CAP_PER_COMPILE

    refused = ct.search_mathlib_lemmas("goal-final")
    assert refused.startswith("SEARCH_BUDGET_EXHAUSTED")
    assert fake.calls == SEARCH_CAP_PER_COMPILE
    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE
    assert "search_cap_refused" in trace.roles()


def test_coordinator_budget_is_shared_with_search_tools(tmp_path, monkeypatch):
    """Coordinator et SearchAgent tirent du meme pot : 3 credits au total
    entre les deux entrees."""
    fake = _FakeLEClient()
    monkeypatch.setattr("prover.tools._get_leanexplore_client",
                        lambda *_a, **_k: (fake, True))
    state = ProofState(theorem_statement="t")
    st = SearchTools(state, "", trace=_Trace(),
                     kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))
    ct = CoordinatorTools(state, "", trace=_Trace())

    st.search_mathlib_lemmas("g1", use_lsp=False)
    ct.search_mathlib_lemmas("g2")
    st.search_leanexplore("g3")
    assert state.searches_since_compile == SEARCH_CAP_PER_COMPILE
    assert ct.search_mathlib_lemmas("g4").startswith("SEARCH_BUDGET_EXHAUSTED")
    assert st.search_mathlib_lemmas("g5", use_lsp=False).startswith(
        "SEARCH_BUDGET_EXHAUSTED")


def test_other_agents_are_not_touched_by_the_guard():
    """Le garde ne vise que les deux agents de routage (Critic, Coordinator)."""
    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    trace = _Trace()
    exe = _executor("TacticAgent", "submit_tactic fait", state, trace=trace)

    sent = _run_handle(exe, ProofMessage(content="echec",
                                         next_agent="tactic"))

    assert sent.next_agent == "tactic"
    assert sent.content == "submit_tactic fait"
    assert "search_cap_escalation" not in trace.roles()


# --- Point 3 (revue NanoClaw, #32761) : le chemin complet compile() -------------


class _FakeVerifier:
    """Verificateur hors ligne : rend le verdict de build demande."""

    def __init__(self, success: bool, raw_output: str = ""):
        self._success = success
        self._raw_output = raw_output
        self.calls = 0

    def verify_project_file(self, relative_path, force=False):
        self.calls += 1
        return {"success": self._success, "raw_output": self._raw_output,
                "cached": False}


@pytest.mark.parametrize("success,raw_output", [
    (True, ""),
    (False, "error: unknown identifier 'foo'"),
])
def test_compile_resets_the_search_budget(tmp_path, monkeypatch, success,
                                          raw_output):
    """TacticTools.compile() rouvre le budget, succes ou echec compris.

    Chemin complet : compile() est appele sur un TacticTools construit
    normalement, avec un verificateur hors ligne ; aucun site interne
    (reset_stagnation, _record_sorry_count, _bump_compile_fail) n'est appele
    directement.
    """
    import prover.tools as tools_mod
    import prover.verifier as verifier_mod

    state = ProofState(theorem_statement="t")
    state.searches_since_compile = SEARCH_CAP_PER_COMPILE
    target = tmp_path / "T.lean"
    target.write_text("theorem t : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(tools_mod, "resolve_lake_module",
                        lambda filepath: (str(tmp_path), "T"))
    fake = _FakeVerifier(success, raw_output)
    monkeypatch.setattr(verifier_mod, "get_verifier",
                        lambda project_dir: fake)

    tools = TacticTools(state, str(target), trace=_Trace())
    payload = json.loads(tools.compile())

    assert fake.calls == 1
    assert payload["level_1_build"] is success
    assert state.searches_since_compile == 0


# --- Point 1 (revue NanoClaw, #32761) : source unique du routage -----------------


@pytest.mark.parametrize("next_agent,expected", [
    ("tactic", "tactic"),
    ("coordinator", "coordinator"),
    ("search", "search"),
    ("director", "search"),  # Critic n'a pas d'arete director -> Default
    ("", "search"),
])
def test_critic_route_is_the_switch_case_table(next_agent, expected):
    from prover.workflow import _critic_route

    msg = ProofMessage(content="x", next_agent=next_agent)

    assert _critic_route(msg) == expected


@pytest.mark.parametrize("has_director,calls,next_agent,expected", [
    (True, 0, "director", "director"),
    (True, 2, "director", "director"),
    (True, 3, "director", "search"),  # budget epuise -> Default
    (False, 0, "director", "search"),  # pas d'arete director -> Default
    (True, 0, "tactic", "tactic"),
    (True, 0, "search", "search"),
])
def test_coordinator_route_is_the_switch_case_table(has_director, calls,
                                                    next_agent, expected):
    from prover.workflow import _coordinator_route

    msg = ProofMessage(content="x", next_agent=next_agent)
    msg.director_calls = calls

    assert _coordinator_route(msg, has_director, 3) == expected
