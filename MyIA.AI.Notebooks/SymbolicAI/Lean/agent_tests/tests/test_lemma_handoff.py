"""Search -> Tactic handoff: a name Lean's environment does not hold must not
travel as a usable candidate (#31855).

Measured on the pass 34 trace (12/12, ``Panel.lean`` L88, seat ``9c7fa75c11``).
The exact oracle was on the seat, and it refused ``tendsto_coe_tsum`` twice
and ``tendsto_summable`` once -- yet each SearchAgent summary still put the
refused name forward as the lemma to use: the second came back as "the
correct lemma name" and the Critic read "Unknown identifier" after the
tactic that followed; the third tactic named the refused name as its key
correction. Three measured holes, three contracts:

* the oracle's cache published "loaded, no oracle" BEFORE the dump was read,
  so of a concurrent batch of admissions some saw no oracle and stored the
  name as ``unconfirmed``: the state is now written once, complete, and a
  refusal holds under concurrency;
* a refusal said "absent" and nothing else: it now carries the real names
  nearest to the refused name, in an order that depends on nothing but the
  oracle;
* the summary reached the TacticAgent as written, and the search tool
  answered "Found N lemmas" for a name nobody holds: the absent names are
  now announced at both places.

All offline: the oracle is a stand-in, the agents are mocks, no lake runs.
"""
from __future__ import annotations

import asyncio
import json
import sys
import threading
import time
from pathlib import Path
from unittest.mock import AsyncMock, MagicMock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import prover.lean_environment_index as environment_index  # noqa: E402
import prover.lemma_admission as admission  # noqa: E402
from prover.knowledge import ProofKnowledgeBase  # noqa: E402
from prover.lemma_admission import (  # noqa: E402
    EXISTENCE_CHECK_MARKER,
    absent_names_in_text,
    absent_names_sentence,
    absent_search_entries,
    admit_discovered_lemma,
    existence_check_header,
    oracle_neighbors,
)
from prover.state import ProofState  # noqa: E402
from prover.tools import SearchTools  # noqa: E402
from prover.workflow import AgentExecutor, ProofMessage  # noqa: E402

ORACLE_KEY = "leanprover-lean4-v4.33.0__db584cd6d46c"

#: Names the stand-in oracle holds: the three the pass admits, and the
#: nearest real names its dump holds for the refused ones.
HELD = {
    "tsum_mul_left", "summable_geometric_of_lt_one",
    "tsum_geometric_of_lt_one", "tendsto_sum_nat_add",
    "Summable.tendsto_alternating_series_tsum", "Summable.tendsto_coe_tsum",
    "Nat.add_zero",
}
#: The names the oracle refused on the pass 34 trace.
ABSENT = {"tendsto_summable", "summable_mul_left", "tendsto_coe_tsum"}

#: The three summary shapes of the trace, one per iteration, plus what a
#: summary quotes without putting it forward as a lemma.
SUMMARY = (
    "Candidats pour le TacticAgent (preuve de convergence serie geometrique) :\n\n"
    "- **tendsto_summable**\n"
    "- **`summable_geometric_of_lt_one`**: reel, admis\n"
    "- `tsum_mul_left` (trouve par search_mathlib, cf. state.unsolved_goals)\n"
    "- `Mathlib.geom_sum_range` et Panel.lean : pointes, non ecremees\n"
)


class _Oracle:
    """Stand-in for ``lean_environment_index.EnvironmentIndex``."""

    key = ORACLE_KEY

    def __init__(self, names):
        self.names = set(names)

    def contains(self, name):
        return name in self.names

    def __len__(self):
        return len(self.names)


def _lake(tmp_path):
    """A target file in a lake of its own; returns the file's path."""
    lake = tmp_path / "lake"
    (lake / "GameTheory").mkdir(parents=True, exist_ok=True)
    (lake / "lakefile.lean").write_text("-- lake\n", encoding="utf-8")
    target = lake / "GameTheory" / "Panel.lean"
    target.write_text("theorem live : True := trivial\n", encoding="utf-8")
    return str(target)


def _fresh_oracle_state(monkeypatch):
    """The module-level state of the oracle, empty and restored on exit."""
    monkeypatch.setattr(admission, "ENVIRONMENT_INDEX_STATE",
                        {"loaded": False, "index": None, "error": None,
                         "lake_root": None})


def _search_tools(tmp_path, monkeypatch, oracle):
    """Search tools on the lake, with the given oracle and no network."""
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: oracle)
    state = ProofState(theorem_statement="trivial_true")
    st = SearchTools(state, target, kb=ProofKnowledgeBase(path=tmp_path / "kb.json"))
    st.search_leanexplore = lambda *args, **kwargs: "[]"
    st._search_leanexplore_impl = lambda *args, **kwargs: "[]"
    return st


def _run_handle(executor, msg):
    """Drive one ``handle`` call with a mock workflow context."""
    ctx = AsyncMock()
    ctx.yield_output = AsyncMock()
    ctx.send_message = AsyncMock()
    asyncio.run(executor.handle(msg, ctx))
    return ctx


def _executor(name, reply, state=None):
    agent = MagicMock()
    agent.name = name
    agent.run = AsyncMock(return_value=MagicMock(
        messages=[MagicMock(text=reply)]
    ))
    return agent, AgentExecutor(agent, state=state)


def _sent_message(ctx):
    return ctx.send_message.await_args.args[0]


# ── the oracle's state is written once, complete ─────────────────────────────

def test_oracle_state_is_not_published_before_the_dump_is_read(
        tmp_path, monkeypatch):
    """A loader that finds the state already marked "loaded" is the defect:
    whatever reads the state during the load must not see an oracle-less
    "loaded" entry for this lake."""
    _lake(tmp_path)
    _fresh_oracle_state(monkeypatch)
    seen = {}

    def slow_load(lake_root=None, path=None):
        seen["during_load"] = dict(admission.ENVIRONMENT_INDEX_STATE)
        time.sleep(0.05)
        return _Oracle(HELD)

    monkeypatch.setattr(environment_index, "load_index", slow_load)
    oracle = admission.environment_index_or_none(str(tmp_path / "lake"))

    assert oracle is not None and oracle.contains("Nat.add_zero")
    state = seen["during_load"]
    assert not (state["loaded"] and state["index"] is None), state
    assert admission.ENVIRONMENT_INDEX_STATE["error"] is None


def test_failed_load_keeps_its_reason_and_no_oracle(tmp_path, monkeypatch):
    """Absent, empty or stale dump: one named state, no oracle, no crash --
    and no half-published entry either."""
    _lake(tmp_path)
    _fresh_oracle_state(monkeypatch)

    def missing(lake_root=None, path=None):
        raise environment_index.EnvironmentIndexError(
            "environment index not found at <path>")

    monkeypatch.setattr(environment_index, "load_index", missing)
    root = str(tmp_path / "lake")

    assert admission.environment_index_or_none(root) is None
    assert admission.environment_index_or_none(root) is None
    assert admission.ENVIRONMENT_INDEX_STATE == {
        "loaded": True, "index": None, "error":
        "EnvironmentIndexError: environment index not found at <path>",
        "lake_root": root}


def test_refusal_holds_when_a_batch_of_admissions_runs_concurrently(
        tmp_path, monkeypatch):
    """The measured course: a batch of tool calls runs concurrently, the
    first reads the dump while the others arrive. Every call must see the
    same oracle -- the pass stored ``tendsto_summable`` as unconfirmed."""
    target = _lake(tmp_path)
    _fresh_oracle_state(monkeypatch)
    monkeypatch.setattr(admission, "mathlib_index_or_none", lambda: None)

    def slow_load(lake_root=None, path=None):
        time.sleep(0.2)  # the real dump takes seconds to read
        return _Oracle(HELD)

    monkeypatch.setattr(environment_index, "load_index", slow_load)
    names = sorted(ABSENT) + ["tsum_mul_left", "summable_geometric_of_lt_one",
                              "tsum_geometric_of_lt_one"]
    verdicts = {}
    errors = []
    barrier = threading.Barrier(len(names))

    def admit(name):
        try:
            barrier.wait(timeout=10)
            decision = admit_discovered_lemma(name, target)
            verdicts[name] = decision.get("reason") or decision.get("source")
        except Exception as exc:  # reported by the assertion below
            errors.append(f"{name}: {exc!r}")

    threads = [threading.Thread(target=admit, args=(name,)) for name in names]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join(timeout=30)

    assert errors == []
    assert len(verdicts) == len(names)
    for name in ABSENT:
        assert verdicts[name] == "not_in_environment", verdicts
    for name in ("tsum_mul_left", "summable_geometric_of_lt_one",
                 "tsum_geometric_of_lt_one"):
        assert verdicts[name] == "lean-environment", verdicts


# ── a refusal carries the real names nearest to the refused one ──────────────

def test_nearest_names_are_real_bounded_and_deterministic():
    oracle_a = _Oracle(sorted(HELD))
    near = oracle_neighbors("tendsto_summable", oracle_a)

    assert 0 < len(near) <= 5
    assert len(set(near)) == len(near)
    assert "tendsto_summable" not in near
    assert set(near) <= HELD
    # the two names sharing both tokens of the refused one come before the
    # ones sharing one
    assert set(near[:2]) == {"Summable.tendsto_coe_tsum",
                             "Summable.tendsto_alternating_series_tsum"}
    assert "tendsto_sum_nat_add" in near[2:]
    # The order depends on the oracle alone, not on the set's iteration
    # order (str hashing is randomised per process) nor on the call.
    shuffled = list(reversed(sorted(HELD)))
    assert oracle_neighbors("tendsto_summable", _Oracle(shuffled)) == near
    assert oracle_neighbors("tendsto_summable", _Oracle(sorted(HELD))) == near


def test_a_name_sharing_more_tokens_outranks_a_nearer_spelling():
    """Measured 13/12 on the real dump: by edit distance alone
    ``summable_mul_left`` was answered ``summable_mul_left_iff``,
    ``antitone_mul_left``, ``isometry_mul_left``, ``List.mem_dite_nil_left``
    -- while the oracle held ``Summable.mul_left``, the name the agent was
    after, under two shared tokens."""
    oracle = _Oracle({"summable_mul_left_iff", "antitone_mul_left",
                      "isometry_mul_left", "Summable.mul_left"})
    near = oracle_neighbors("summable_mul_left", oracle)

    # two shared tokens first -- an extension of the refused name, then the
    # namespaced form -- then the one-token names, by distance
    assert near[:2] == ["summable_mul_left_iff", "Summable.mul_left"]
    assert sorted(near[2:]) == ["antitone_mul_left", "isometry_mul_left"]


def test_private_and_auxiliary_declarations_are_not_cited():
    """``_private.0.Foo._simp_1_1``, ``Foo.bar._proof_1``: real entries of
    the dump (they came up on the Eisenstein series), never a name to use."""
    oracle = _Oracle({"summable_mul_left_iff", "_private.0.Foo._simp_1_1",
                      "Foo.bar._proof_1"})

    assert oracle_neighbors("summable_mul_left", oracle) == [
        "summable_mul_left_iff"]
    assert oracle_neighbors("_private.0.Foo._simp_1_1", oracle) == []


def test_same_short_name_under_a_namespace_comes_first():
    """``tendsto_coe_tsum`` was refused twice and still put forward as "the
    correct lemma name": the oracle held its short name under a namespace."""
    near = oracle_neighbors("tendsto_coe_tsum", _Oracle(HELD))
    assert near[0] == "Summable.tendsto_coe_tsum"


def test_a_name_the_oracle_extends_is_its_nearest_neighbour():
    near = oracle_neighbors("summable_geometric", _Oracle(HELD))
    assert near[0] == "summable_geometric_of_lt_one"


def test_no_neighbour_is_invented_for_a_name_with_nothing_near():
    assert oracle_neighbors("xyzzy_nothing", _Oracle(HELD)) == []
    assert oracle_neighbors("t_sum", _Oracle(HELD)) == []


def test_refusal_reaching_the_agent_names_the_nearest_real_names(
        tmp_path, monkeypatch):
    st = _search_tools(tmp_path, monkeypatch, _Oracle(HELD))
    payload = json.loads(
        st.add_discovered_lemma("tendsto_coe_tsum", "stmt", "Mathlib"))

    assert payload["admitted"] is False
    assert payload["reason"] == "not_in_environment"
    assert payload["neighbors"][0] == "Summable.tendsto_coe_tsum"
    assert "Lean's environment holds" in payload["error"]
    assert "`Summable.tendsto_coe_tsum`" in payload["error"]
    assert st._state.discovered_lemmas == []


def test_admission_decisions_carry_neighbours_only_on_a_refusal(
        tmp_path, monkeypatch):
    """The decision of an admitted name is unchanged (#31082 pinned it)."""
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))
    monkeypatch.setattr(admission, "mathlib_index_or_none", lambda: None)
    monkeypatch.setattr(admission, "MATHLIB_INDEX_STATE",
                        {"loaded": True, "index": None, "error": None})

    held = admit_discovered_lemma("Nat.add_zero", target)
    assert held == {"admitted": True, "source": "lean-environment",
                    "name": "Nat.add_zero", "oracle": ORACLE_KEY}
    assert "neighbors" in admit_discovered_lemma("summable_mul_left", target)


# ── the screen: what a text puts forward that nobody holds ───────────────────

def test_screen_keeps_only_the_names_the_oracle_does_not_hold(
        tmp_path, monkeypatch):
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))

    assert absent_names_in_text(SUMMARY, target) == {
        "tendsto_summable": oracle_neighbors("tendsto_summable", _Oracle(HELD))}


def test_screen_names_each_absent_name_once_in_order_of_appearance(
        tmp_path, monkeypatch):
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))
    text = ("voir `summable_mul_left`, puis **tendsto_summable** ; "
            "`summable_mul_left` encore, et `tsum_mul_left` (tenu) ; "
            "`add_discovered_lemma` est un outil, state.unsolved_goals un champ")

    assert list(absent_names_in_text(text, target)) == [
        "summable_mul_left", "tendsto_summable"]


def test_screen_does_not_report_a_name_the_project_declares(
        tmp_path, monkeypatch):
    target = _lake(tmp_path)
    Path(target).write_text(
        "theorem summable_mul_left : True := trivial\n", encoding="utf-8")
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))

    assert absent_names_in_text("- **`summable_mul_left`**", target) == {}


def test_screen_stays_silent_without_the_oracle(tmp_path, monkeypatch):
    """No oracle for this lake: a text is passed on exactly as written, as
    before #31855 -- only a complete source may say a name is absent."""
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: None)

    assert absent_names_in_text(SUMMARY, target) == {}
    assert absent_names_in_text(SUMMARY, "") == {}
    assert absent_names_in_text("", target) == {}


def test_screen_does_not_read_a_notice_the_harness_wrote(tmp_path, monkeypatch):
    """The fallback injected for an empty response is the harness's text,
    not the agent's: its words are no candidate (``reasoning_content`` was
    reported as absent by the first run of the screen)."""
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))
    notice = (
        "[harness] previous agent produced an empty response (likely "
        "burned its output budget in reasoning_content). Proceed using "
        "the proof state and tools directly.")

    assert absent_names_in_text(notice, target) == {}
    # the summary of the agent's own tool calls is the agent's: it is read
    assert list(absent_names_in_text(
        '[harness summary] previous agent emitted no final text but invoked '
        'these tools:\n  - search_mathlib_lemmas({"goal": '
        '"tendsto_summable partial sums"})', target)) == ["tendsto_summable"]


def test_screen_reads_a_name_whole_never_a_prefix_of_it(
        tmp_path, monkeypatch):
    """Two false absents, measured on this screen (13/12, PR #31915): it
    took ``mul_left_cancel`` out of ``mul_left_cancel₀`` -- a subscript is
    part of a Lean name -- and ``my_namespace`` out of
    ``my_namespace.valid_lemma``, and asked the oracle about the prefix of
    a name it held. A token is read whole or left alone."""
    target = _lake(tmp_path)
    held = HELD | {"mul_left_cancel₀", "my_namespace.valid_lemma"}
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(held))

    # held under its full name: neither is absent
    assert absent_names_in_text(
        "voir `mul_left_cancel₀` et `my_namespace.valid_lemma`.", target) == {}

    # a dotted token is left alone whole, held or not
    assert absent_names_in_text(
        "voir `my_namespace.valid_lemma`, `Mathlib.geom_sum_range` et "
        "Panel.lean.", target) == {}

    # the subscripted name nobody holds comes out whole
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))
    assert list(absent_names_in_text(
        "voir `mul_left_cancel₀`.", target)) == ["mul_left_cancel₀"]
    # ... under the name it was written with: `tendsto_summable` is absent
    # too, and a prefix of this one
    assert list(absent_names_in_text(
        "`tendsto_summable₀` prolonge un autre nom.", target)) == [
        "tendsto_summable₀"]


def test_screen_ends_a_name_where_a_name_cannot_continue(
        tmp_path, monkeypatch):
    """The marks of a sentence end a name; nothing a name is written with
    does. A token glued to a letter or a digit is not a bare name."""
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))

    for text in (
            "il reste tendsto_summable.",
            "«tendsto_summable»",
            # a narrow no-break space, then a no-break space
            "tendsto_summable" + chr(0x202F) + ":",
            "tendsto_summable" + chr(0xA0) + "est tenu",
            "l'outil laisse l'tendsto_summable entier",
            "tendsto_summable's statement",
            "(tendsto_summable, tendsto_summable)",
    ):
        assert list(absent_names_in_text(text, target)) == [
            "tendsto_summable"], text
    for text in ("πtendsto_summable", "2tendsto_summable"):
        assert list(absent_names_in_text(text, target)) == [], text
    # a name qualified from the root (``.foo`` in Lean) is the bare name
    assert list(absent_names_in_text(".tendsto_sum", target)) == [
        "tendsto_sum"]


def test_header_lists_each_absent_name_with_its_real_neighbours():
    header = existence_check_header(
        {"tendsto_summable": ["tendsto_sum_nat_add"], "summable_mul_left": []},
        ORACLE_KEY)

    assert header.startswith(EXISTENCE_CHECK_MARKER)
    assert ORACLE_KEY in header
    assert "- tendsto_summable" in header and "`tendsto_sum_nat_add`" in header
    assert "- summable_mul_left" in header
    assert "tendsto_coe_tsum" not in header
    assert header.rstrip().endswith("---")


# ── the handoff itself: SearchAgent summary -> TacticAgent ───────────────────

def _search_hop(tmp_path, monkeypatch, oracle, summary=SUMMARY):
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: oracle)
    state = ProofState(theorem_statement="trivial_true")
    state.target_filepath = target
    _agent, executor = _executor("SearchAgent", summary, state=state)
    ctx = _run_handle(executor, ProofMessage(content="diagnostic",
                                             next_agent="search"))
    return state, _sent_message(ctx)


def test_tactician_is_told_which_names_the_summary_invents(
        tmp_path, monkeypatch):
    """The measured defect: the summary said "Candidats pour le TacticAgent"
    with ``tendsto_summable`` first, and the TacticAgent received it as is."""
    state, sent = _search_hop(tmp_path, monkeypatch, _Oracle(HELD))

    assert sent.content.startswith(EXISTENCE_CHECK_MARKER)
    assert sent.content.endswith(SUMMARY)  # the agent's text is kept, whole
    header = sent.content[:-len(SUMMARY)]
    assert "- tendsto_summable" in header
    for near in oracle_neighbors("tendsto_summable", _Oracle(HELD)):
        assert f"`{near}`" in header
    # a real name the summary also cites is not reported as absent (it may
    # stand as a neighbour of the refused one, in backticks)
    assert "- summable_geometric_of_lt_one" not in header
    assert sent.absent_identifiers == ["tendsto_summable"]
    assert state.search_agent_consulted is True

    # The blocklist is the one the TacticAgent already reads (B2a, #1224):
    # it survives the hops, with or without the header in the content.
    sent.content = "retrying"
    tactician, executor = _executor("TacticAgent", "ok", state=state)
    _run_handle(executor, sent)
    shown = tactician.run.call_args.args[0]
    assert "ABSENT IDENTIFIERS" in shown
    assert "- tendsto_summable" in shown


def test_oracle_flagged_names_join_the_director_blocklist(tmp_path, monkeypatch):
    """A Director-confirmed absence and an oracle-confirmed one accumulate:
    neither replaces the other."""
    state, sent = _search_hop(tmp_path, monkeypatch, _Oracle(HELD))
    assert sent.absent_identifiers == ["tendsto_summable"]

    _agent, executor = _executor(
        "DirectorAgent", "identifier foo_bar doesn't exist", state=state)
    _run_handle(executor, sent)

    assert sent.absent_identifiers == ["tendsto_summable", "foo_bar"]


def test_summary_passes_unchanged_when_nothing_is_absent(
        tmp_path, monkeypatch):
    """No oracle, every name held, no name at all, or a text the harness
    wrote: the text as it stood, and no blocklist entry."""
    cases = [
        (None, SUMMARY),
        (_Oracle(HELD | {"tendsto_summable"}), SUMMARY),
        (_Oracle(HELD), "Rien a proposer."),
        (_Oracle(HELD), "[harness] previous agent produced an empty "
                        "response (burned its budget in reasoning_content)."),
    ]
    for oracle, summary in cases:
        state, sent = _search_hop(tmp_path, monkeypatch, oracle, summary)
        assert sent.content == summary, (oracle, summary)
        assert sent.absent_identifiers is None


def test_injected_fallback_for_an_empty_response_is_not_screened(
        tmp_path, monkeypatch):
    """An empty reply gets the harness's fallback text: it reaches the next
    agent as the harness wrote it, with no existence block."""
    _state, sent = _search_hop(tmp_path, monkeypatch, _Oracle(HELD), "")

    assert sent.content.startswith("[harness]")
    assert EXISTENCE_CHECK_MARKER not in sent.content
    assert sent.absent_identifiers is None


def test_search_hop_without_a_state_passes_the_summary_unchanged(
        tmp_path, monkeypatch):
    """No shared state, so no target file: the oracle is keyed by a lake,
    and without a lake there is none to ask."""
    _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: (
                            None if lake_root is None else _Oracle(HELD)))
    _agent, executor = _executor("SearchAgent", SUMMARY)
    ctx = _run_handle(executor, ProofMessage(content="diagnostic"))

    sent = _sent_message(ctx)
    assert sent.content == SUMMARY
    assert sent.absent_identifiers is None


# ── the search tool says the absence ─────────────────────────────────────────

def test_search_says_when_the_name_asked_about_is_absent(
        tmp_path, monkeypatch):
    """18 searches of the pass began with a name; 6 with one nobody holds.
    Each answered "Found N lemmas" without a word on the name itself."""
    st = _search_tools(tmp_path, monkeypatch, _Oracle(HELD))
    results = json.loads(st.search_mathlib_lemmas(
        "tendsto_summable sum comm", max_results=1, use_lsp=False))

    assert results[0]["name"] == "ABSENT:tendsto_summable"
    assert results[0]["neighbors"] == oracle_neighbors(
        "tendsto_summable", _Oracle(HELD))
    assert "do not use" in results[0]["statement"].lower()
    # the absence comes first and does not eat a result slot: one slot was
    # asked for, one keyword result is served after the entry
    assert len(results) == 2
    assert not results[1]["name"].startswith("ABSENT:")
    assert len(json.loads(st.search_mathlib_lemmas(
        "Nat.add_comm sum comm", max_results=1, use_lsp=False))) == 1


def test_search_names_the_absent_name_when_the_query_loops(
        tmp_path, monkeypatch):
    """The third identical empty answer tells the agent to stop searching
    "this term". With the oracle it also says which name of the term nobody
    holds: the fact that ends the loop."""
    st = _search_tools(tmp_path, monkeypatch, _Oracle(HELD))
    st._search_history = [("tendsto_summable sum comm", 0)] * 2

    reply = st.search_mathlib_lemmas("tendsto_summable sum comm")

    assert reply.startswith("LOOP_DETECTED")
    assert "does not hold `tendsto_summable`" in reply
    for near in oracle_neighbors("tendsto_summable", _Oracle(HELD)):
        assert near in reply
    # a query that loops on words alone is answered as before
    st._search_history = [("convergence of a series", 0)] * 2
    assert "does not hold" not in st.search_mathlib_lemmas(
        "convergence of a series")


def test_absent_entries_and_their_sentence_come_from_the_pure_module(
        tmp_path, monkeypatch):
    """The organ concatenates and logs; what it concatenates -- the form of
    an ``ABSENT:`` entry and of the sentence of a plain-text answer -- is
    decided in ``lemma_admission``, next to the oracle's evidence."""
    target = _lake(tmp_path)
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: _Oracle(HELD))
    entries = absent_search_entries("tendsto_summable sum comm", target)

    assert [entry["name"] for entry in entries] == ["ABSENT:tendsto_summable"]
    assert entries[0]["source"] == "lean-environment"
    assert entries[0]["neighbors"] == oracle_neighbors(
        "tendsto_summable", _Oracle(HELD))
    assert "do not use it" in entries[0]["statement"]
    sentence = absent_names_sentence(entries)
    assert "does not hold `tendsto_summable`" in sentence
    assert sentence.rstrip().endswith(".")
    assert absent_names_sentence([]) == ""


def test_search_adds_no_absence_entry_it_cannot_vouch_for(
        tmp_path, monkeypatch):
    """Without the exact oracle a search says nothing on existence; with
    it, a name it holds is not reported."""
    for oracle, goal in (
            (None, "tendsto_summable partial sums"),
            (_Oracle(HELD), "summable_geometric_of_lt_one convergence"),
            (_Oracle(HELD), "Nat.add_zero tsum_mul_left")):
        st = _search_tools(tmp_path, monkeypatch, oracle)
        results = json.loads(st.search_mathlib_lemmas(goal, use_lsp=False))

        flagged = [entry["name"] for entry in results
                   if str(entry["name"]).startswith("ABSENT:")]
        assert flagged == [], (oracle, goal, flagged)


def test_search_reports_a_word_with_underscores_for_what_it_is(
        tmp_path, monkeypatch):
    """The screen reads shapes, not intent: prose written with an
    underscore is not a declaration either, and the oracle says so."""
    st = _search_tools(tmp_path, monkeypatch, _Oracle(HELD))
    results = json.loads(st.search_mathlib_lemmas(
        "Nat.add_zero partial_sums_and_prose", use_lsp=False))

    assert [entry["name"] for entry in results
            if str(entry["name"]).startswith("ABSENT:")] == [
        "ABSENT:partial_sums_and_prose"]
