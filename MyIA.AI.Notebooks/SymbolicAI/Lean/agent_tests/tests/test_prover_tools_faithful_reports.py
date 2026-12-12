"""The agent-facing tools of the prover report what they actually did (#1453).

Measured on the pass-30 replay of ``RepeatedGames/Panel.lean:88`` (five local
roles, 2026-12-06), two tools told the TacticAgent something untrue:

* ``file_find_sorry_lines`` (defaut D10) answered ``sorry_count: 3`` for one
  real ``sorry``: lines 15 and 16 are docstring prose that mentions the word.
  The agent was pointed at prose.
* ``submit_tactic`` (defaut D16) answered ``status: submitted`` in under a
  millisecond while doing nothing but appending to ``tactic_history`` -- no
  edit, no build. The model submitted a complete proof, called ``compile()``
  on the unchanged file, saw one sorry and wrote the same proof again through
  ``file_replace_sorry``: a build and a second generation (41 s) for nothing.

The third defect of that pass (D17, build errors cut to their first line) is
pinned against real Lean output in ``test_error_marker_contract.py``.

Run from ``agent_tests/``::

    python -m pytest tests/test_prover_tools_faithful_reports.py -q
"""

from __future__ import annotations

import json
import sys
import types
from pathlib import Path

# Make the package importable regardless of how pytest is invoked.
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))


def _patch_verifier(monkeypatch, factory):
    """Route le build check a ``factory`` sans importer la stack LLM.

    ``prover/verifier.py`` tire ``prover.config``, qui importe
    ``python-dotenv`` puis ``agent_framework_openai`` : sur un runner sans la
    pile, l'import du module REEL meurt. Le conftest #21331 ne reclasse en
    SKIP que les ``ModuleNotFoundError`` nommant un paquet de la pile, pas
    ``dotenv`` : le test echoue au lieu d'etre saute.

    Le build check resout ``get_verifier`` a l'appel (par
    ``from .verifier import get_verifier``) : un module factice pose dans
    ``sys.modules`` suffit. Meme geste que
    ``test_prover_lost_progress_veto.py`` (#30776).
    """
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = factory
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)

# The shape of Panel.lean on the seat: a docstring whose prose says "sorry",
# then declarations whose proofs hold real tokens.
PANEL_LIKE = '''/-- Trois resultats.

Le premier est demontre, le troisieme garde un `sorry` admis : il se lit
"sorry" dans cette prose, deux fois, sans qu'aucune preuve en depende.
-/
theorem un : True := by trivial

/-- Deuxieme resultat, sans le mot dans son corps. -/
theorem deux : True := by trivial

-- un commentaire qui parle encore de sorry
theorem trois : True := by
  sorry

/- un bloc
   qui parle de sorry
   sur plusieurs lignes -/
theorem quatre : True := by
  exact sorry -- sorry dans un commentaire de fin de ligne
'''

# Lines 13 and 19 hold the two real tokens.
REAL_LINES = [13, 19]
# What the bare substring "sorry" in line used to answer: six lines.
SUBSTRING_LINES = [3, 4, 11, 13, 16, 19]


def _lean_utils():
    from prover import lean_utils
    return lean_utils


def _tactic_tools(tmp_path, content):
    from prover.state import ProofState
    from prover.tools import TacticTools
    target = tmp_path / "RepeatedGames" / "Panel.lean"
    target.parent.mkdir(parents=True)
    target.write_text(content, encoding="utf-8")
    return TacticTools(ProofState(), filepath=str(target))


# --- D10: real sorry lines -------------------------------------------------


def test_find_real_sorry_lines_ignores_prose_and_comments():
    lu = _lean_utils()
    assert lu.find_real_sorry_lines(PANEL_LIKE) == REAL_LINES
    # The fixture still reproduces the over-count the tool used to return.
    naive = [n for n, line in enumerate(PANEL_LIKE.split("\n"), 1) if "sorry" in line]
    assert naive == SUBSTRING_LINES


def test_find_real_sorry_lines_agrees_with_the_canonical_counter():
    """Same scanner, same token as ``count_real_sorries``: at most one entry
    per token, and never a line the counter does not see."""
    lu = _lean_utils()
    assert lu.count_real_sorries(PANEL_LIKE) == 2
    two_on_one_line = (
        "example : True := by sorry\n"
        "example : True := by (sorry; sorry)\n"
    )
    assert lu.count_real_sorries(two_on_one_line) == 3
    assert lu.find_real_sorry_lines(two_on_one_line) == [1, 2]
    for content in (PANEL_LIKE, two_on_one_line, "", "-- sorry\n/- sorry -/"):
        assert len(lu.find_real_sorry_lines(content)) <= lu.count_real_sorries(content)
    assert lu.find_real_sorry_lines("") == []


def test_find_real_sorry_lines_keep_line_numbers_across_block_comments():
    """A block comment eats characters, not lines: the numbers are those of
    the source the agent will edit."""
    lu = _lean_utils()
    src = "/- a\nb\nc -/\ntheorem t : True := by\n  sorry\n"
    assert lu.find_real_sorry_lines(src) == [5]


def test_file_find_sorry_lines_reports_real_tokens_only(tmp_path):
    tools = _tactic_tools(tmp_path, PANEL_LIKE)
    answer = json.loads(tools.file_find_sorry_lines())
    assert answer["sorry_count"] == 2
    assert [entry["line"] for entry in answer["sorry_lines"]] == REAL_LINES
    assert answer["sorry_lines"][0]["content"] == "sorry"
    # The context block still quotes the neighbouring lines, prose included.
    assert "12: theorem trois : True := by" in answer["sorry_lines"][0]["context"]


def test_file_find_sorry_lines_without_file_says_so():
    from prover.state import ProofState
    from prover.tools import TacticTools
    answer = json.loads(TacticTools(ProofState()).file_find_sorry_lines())
    assert answer == {"error": "No file configured"}


# --- D16: submit_tactic records, it does not edit ---------------------------


def test_submit_tactic_says_it_did_not_edit(tmp_path, monkeypatch):
    def _no_build(_project_dir):
        raise AssertionError("submit_tactic must not reach the verifier")

    _patch_verifier(monkeypatch, _no_build)
    tools = _tactic_tools(tmp_path, PANEL_LIKE)
    answer = json.loads(tools.submit_tactic("trivial"))
    assert answer["status"] == "submitted"
    assert answer["file_modified"] is False
    assert "did not edit the file" in answer["note"]
    assert "End your turn" in answer["note"]
    assert "compile()" in answer["note"]
    # And it is true: the file is byte-identical, the attempt is recorded.
    assert (tmp_path / "RepeatedGames" / "Panel.lean").read_text(encoding="utf-8") == PANEL_LIKE
    assert [attempt.tactic for attempt in tools._state.tactic_history] == ["trivial"]


def test_submit_tactic_description_states_the_contract():
    """The description is what the agent reads before calling the tool."""
    from prover.tools import TacticTools
    description = TacticTools.submit_tactic.__doc__
    assert "does not edit the file" in description
    assert "runs no build" in description


def test_tactic_instructions_do_not_promise_an_edit():
    """The instruction list used to say the call ``fait l'edit + lake
    build``; the agent then called compile() as the ``check apres edit``."""
    from prover.instructions import TACTIC_AGENT_INSTRUCTIONS
    assert "ne modifie PAS le fichier" in TACTIC_AGENT_INSTRUCTIONS
    assert "(fait l'edit + lake build)" not in TACTIC_AGENT_INSTRUCTIONS
    assert "termine ton tour" in TACTIC_AGENT_INSTRUCTIONS
