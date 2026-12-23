"""Sans Director, le garde de non-progression doit consulter le Coordinateur.

Founder trace (2026-12-12, ``multi_custom_Panel_L88_local_pass34``, commit
9c7fa75c11, 67 entrees + 259 spans), relue a froid le 2026-12-21. La
session s'etait installee sur l'ancre ``RepeatedGames/Panel.lean:88``
(``panel_partial_coop_tendsto``, terrain P3), en mode multi, provider
``local``, sans Director (``[DIRECTOR] not wired - F9 gate auto-bypassed``).

===========  =========  ====================================================
t (s)        qui        quoi
===========  =========  ====================================================
   647.686   Tactic    submission 1 (293 caracteres)
   697.804   Verify    ``unsolved_goals`` (echec de compilation)
   779.798   Critic    ``route_designate: next_agent=search`` (depuis l'etat)
  1710.136   Tactic    submission 2 (503 caracteres)
  1828.104   Verify    ``unsolved_goals``
  1914.257   Critic    ``route_designate: next_agent=search`` (depuis l'etat)
  2410.217   Tactic    submission 3 (268 caracteres)
  2435.433   Verify    ``p1_noprogress_yield`` — 2447.1 s, fin de session
===========  =========  ====================================================

Trois echecs de verification d'affilee, aucun plan d'attaque revise : le
plan en quatre etapes du Coordinateur (pris au demarrage de session) n'a
jamais ete reconsulte. La raison est structurelle, pas le fait du modele :
les deux compteurs montent de pair sur le meme echec de verification, et
sur une suite d'echecs de build, le seuil P1 (3) precede F1 (5) — l'escalade
deterministe qui, elle, route vers le Coordinateur. Sans Director, la
session rend donc la main au moment ou le plan n'a jamais ete revise.

Ce que la session doit faire : une revision de plan (une seule par
episode sans progres), puis la main rendue. Ces tests pinnent la decision
hors ligne (verificateur simule, aucun lake, aucun GPU).
"""
from __future__ import annotations

import asyncio
import sys
from pathlib import Path
from unittest.mock import AsyncMock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from prover.knowledge import ProofKnowledgeBase  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.workflow import ProofMessage, VerifyExecutor  # noqa: E402

UNPROVED_FILE = "import Mathlib.Tactic\ntheorem t : True := by\n  sorry\n"
REJECTED_TEXT = (
    "Tactic left UNSOLVED GOALS. The tactic at line 3 executed but did not "
    "close all goals."
)


class _Trace:
    """Une trace qui garde chaque entree en memoire."""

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
    """Se substitue a ``verify_sorry_replacement`` : compte les builds.

    ``script`` permet de scripter la suite des verdicts (une preuve reussie
    au milieu d'echecs) ; ``None`` y signifie l'echec par defaut, et la
    fin de la liste se comporte de meme.
    """

    def __init__(self, script=None):
        self.builds = 0
        self._script = list(script or [])

    def __call__(self, **kwargs):
        self.builds += 1
        if self._script:
            scripted = self._script.pop(0)
            if scripted is not None:
                return scripted
        return {"success": False, "errors": REJECTED_TEXT,
                "error_type": "unsolved_goals"}


def _lake(tmp_path):
    """Un lake ne contenant que le fichier cible."""
    lake = tmp_path / "lake"
    lake.mkdir(exist_ok=True)
    (lake / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\n\npackage "t"\n', encoding="utf-8")
    return lake


def _executor(tmp_path, state, trace=None):
    """Un VerifyExecutor sans Director, seuil F1 ecarte (99)."""
    lake = _lake(tmp_path)
    fake = lake / "Target.lean"
    fake.write_text(UNPROVED_FILE, encoding="utf-8")
    sctx = SorryContext(
        filepath=str(fake), sorry_line=3, indentation=2, indent_str="  ",
        full_file=UNPROVED_FILE, goal_state="True",
    )
    return VerifyExecutor(sorry_context=sctx, imports="", state=state,
                          trace=trace, has_director=False,
                          escalation_threshold=99,
                          kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))


def _submit(executor, state):
    """Une soumission qui echoue : le verificateur rend ``unsolved_goals``."""
    msg = ProofMessage(content="Tactic soumise.", tactic="exact h0",
                       sorry_count=1, next_agent="tactic")
    ctx = AsyncMock()
    ctx.yield_output = AsyncMock()
    ctx.send_message = AsyncMock()
    asyncio.run(executor.handle(msg, ctx))
    return msg, ctx


def _failing_verifier(monkeypatch, script=None):
    """Le verificateur simule, pose sur ``prover.lean_utils``."""
    import prover.lean_utils as lu

    verifier = _Verifier(script)
    monkeypatch.setattr(lu, "verify_sorry_replacement", verifier)
    return verifier


def test_the_two_first_failures_leave_the_critic_in_charge(tmp_path,
                                                           monkeypatch):
    verifier = _failing_verifier(monkeypatch)
    state = ProofState(theorem_statement="test")
    executor = _executor(tmp_path, state)

    for _ in range(2):
        msg, ctx = _submit(executor, state)
        assert msg.next_agent == "critic"
        ctx.send_message.assert_awaited_once()
        ctx.yield_output.assert_not_awaited()

    assert verifier.builds == 2


def test_the_third_failure_asks_the_coordinator_for_a_new_plan(tmp_path,
                                                               monkeypatch):
    """Le seuil P1 (3) declenche : le Coordinateur revise le plan."""
    verifier = _failing_verifier(monkeypatch)
    state = ProofState(theorem_statement="test")
    trace = _Trace()
    executor = _executor(tmp_path, state, trace=trace)

    for _ in range(2):
        _submit(executor, state)
    msg, ctx = _submit(executor, state)

    assert verifier.builds == 3
    assert msg.next_agent == "coordinator"
    assert "[P1 no-progress -> Coordinator]" in msg.error
    ctx.send_message.assert_awaited_once()
    ctx.yield_output.assert_not_awaited()
    entries = trace.of_role("p1_noprogress_coordinator")
    assert len(entries) == 1
    assert "routing to the Coordinator" in entries[0]["content"]


def test_the_coordinator_is_asked_once_per_stall(tmp_path, monkeypatch):
    """Une revision de plan par episode : la deuxieme vague rend la main."""
    _failing_verifier(monkeypatch)
    state = ProofState(theorem_statement="test")
    executor = _executor(tmp_path, state)

    for _ in range(2):
        _submit(executor, state)
    msg, ctx = _submit(executor, state)
    assert "[P1 no-progress -> Coordinator]" in msg.error
    ctx.send_message.assert_awaited_once()

    # Episodes suivants : le compteur repart de zero, le garde rend la main
    # quand le plan a deja ete revise une fois.
    for _ in range(2):
        msg, ctx = _submit(executor, state)
        assert msg.next_agent == "critic"
        ctx.yield_output.assert_not_awaited()

    msg, ctx = _submit(executor, state)
    assert "[P1 no-progress]" in msg.error
    assert "[P1 no-progress -> Coordinator]" not in msg.error
    ctx.yield_output.assert_awaited_once()
    ctx.send_message.assert_not_awaited()


def test_real_progress_gives_the_coordinator_its_right_again(tmp_path,
                                                              monkeypatch):
    """Un progres reel remet le compteur d'episode a zero."""
    proved = {"success": True, "errors": "", "error_type": "",
              "persisted": True, "real_build_ok": True,
              "resolved_sorry_line": 3}
    verifier = _failing_verifier(
        monkeypatch, script=[None, None, None, proved])
    state = ProofState(theorem_statement="test")
    executor = _executor(tmp_path, state)

    for _ in range(2):
        _submit(executor, state)
    msg, ctx = _submit(executor, state)
    assert msg.next_agent == "coordinator"
    assert "[P1 no-progress -> Coordinator]" in msg.error

    # La preuve reussie : le drapeau d'episode est remis a zero.
    msg, ctx = _submit(executor, state)
    assert msg.proof_found is True
    assert verifier.builds == 4

    # Episode suivant : le Coordinateur est de nouveau consulte une fois.
    for _ in range(2):
        msg, ctx = _submit(executor, state)
        assert msg.next_agent == "critic"
        ctx.yield_output.assert_not_awaited()
    msg, ctx = _submit(executor, state)
    assert msg.next_agent == "coordinator"
    assert "[P1 no-progress -> Coordinator]" in msg.error
    ctx.yield_output.assert_not_awaited()
