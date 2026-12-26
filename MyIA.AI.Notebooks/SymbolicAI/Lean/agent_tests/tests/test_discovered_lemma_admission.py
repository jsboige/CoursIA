"""D9 (#1453): what ``add_discovered_lemma`` stores, and on what evidence.

Measured on the pass 30/31 traces (06/12): 17 calls handed the TacticAgent 12
distinct names, and 10 of those are absent from Lean's own environment. Two
were fabricated by ``ProofState.add_lemma`` prefixing the caller's
``namespace`` (a family label, a module path, or ``local``) onto a bare name --
the dotted form is the output, the input was bare, so #30092 (no prefix on an
already dotted name) leaves this path open; one call glued three names with
`` / ``; the others were names of the wrong shape.

The contract pinned here:

* the namespace is a label, never a prefix -- a name is stored as passed;
* a name declared by the project's sources or by the local Mathlib index is
  CONFIRMED;
* a name declared by neither is STILL STORED, labelled ``[unconfirmed name]``.
  Those sources are an under-approximation of what Lean knows: measured on
  07/12 against the 795,212 constants of an environment that imports
  Mathlib, the index confirmed 4 of 22 real names and ``Nat.add_zero``,
  ``Eq.refl`` and ``Finset.mem_univ`` were among the 18 missed. A refusal on
  their silence refuses true names;
* only a name that is not a single Lean identifier is refused.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import prover.lemma_admission as admission  # noqa: E402
from prover.knowledge import ProofKnowledgeBase  # noqa: E402
from prover.state import ProofState  # noqa: E402
from prover.lemma_admission import (  # noqa: E402
    admit_discovered_lemma, blank_comments, own_lean_files,
    scan_local_declarations,
)
from prover.tools import SearchTools  # noqa: E402


class _FakeIndex:
    """Minimal stand-in for ``mathlib_index.MathlibIndex``: short names only,
    as the real organ stores them (``mem_univ``, never ``Finset.mem_univ``)."""

    def __init__(self, names):
        self._names = {n for n in names}
        self.records = [{"name": name} for name in sorted(self._names)]

    def get(self, name):
        return {"name": name} if name in self._names else None

    def __len__(self):
        return len(self._names)


def _search_tools(tmp_path, monkeypatch, index_names=None,
                  declare_local: str = "", oracle=None):
    target_dir = tmp_path / "GameTheory"
    target_dir.mkdir(exist_ok=True)
    target = target_dir / "Fake.lean"
    body = "theorem trivial_true : True := by\n  trivial\n"
    if declare_local:
        body += declare_local + "\n"
    target.write_text(body, encoding="utf-8")

    # Hermetic by default: no exact oracle unless a test supplies one, so a
    # real dump on the machine never leaks into these assertions.
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: oracle)

    if index_names is None:
        monkeypatch.setattr(admission, "mathlib_index_or_none",
                            lambda: None)
        monkeypatch.setattr(admission, "MATHLIB_INDEX_STATE",
                            {"loaded": True, "index": None,
                             "error": "FileNotFoundError: index.jsonl"})
    else:
        fake = _FakeIndex(index_names)
        monkeypatch.setattr(admission, "mathlib_index_or_none", lambda: fake)

    state = ProofState(theorem_statement="trivial_true")
    kb = ProofKnowledgeBase(path=tmp_path / "kb.json")
    return SearchTools(state, str(target), kb=kb), state


# ── refusals: syntax only ────────────────────────────────────────────────────

def test_invalid_identifier_refused(tmp_path, monkeypatch):
    """Three names glued with ' / ' is not one declaration: refuse, mutate
    nothing."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"mul"})
    out = st.add_discovered_lemma(
        "Tendsto.mul / Tendsto.div / Tendsto.const", "algebra of limits",
        "Mathlib")
    payload = json.loads(out)
    assert payload["admitted"] is False
    assert payload["reason"] == "invalid_identifier"
    assert state.discovered_lemmas == []


def test_empty_name_refused(tmp_path, monkeypatch):
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"mul"})
    payload = json.loads(st.add_discovered_lemma("  ", "nothing", "Mathlib"))
    assert payload["admitted"] is False
    assert payload["reason"] == "empty_name"
    assert state.discovered_lemmas == []


# ── the environment's alphabet (#31977) ─────────────────────────────────────

# Witnesses of the issue, each one present verbatim in the dump of Lean's own
# environment (795,211 names): subscripts, Greek letters, '?' and '!' suffixes.
ENVIRONMENT_WITNESSES = [
    "Polynomial.eval₂",
    "AEMeasurable.indicator₀",
    "AbstractCompletion.extend₂",
    "Action.forget_ε",
    "Action.Iso.conj_ρ",
    "Std.ExtTreeSet.get_eq_get!",
    "Lean.AssocList.findEntry?",
    "_private.Lean.Meta.Basic.0.Lean.Meta.mkFreshExprMVarImpl",
    "_private.X._@.Y.123",
    'Dioph.«term_D∨_»',
]


def test_names_the_environment_writes_are_identifiers():
    """A name the environment holds is never 'not a Lean identifier': the
    former ``[À-ʯ]`` range refused 57,885 of the 795,211 names it writes."""
    for name in ENVIRONMENT_WITNESSES:
        assert admission.LEAN_IDENTIFIER_RE.match(name), name


def test_malformed_names_stay_refused():
    """Widening the shape does not admit what is not one declaration name."""
    for name in ("Tendsto.mul / Tendsto.div", "Foo.bar baz", "a,b", "a/b",
                 "2foo", "a..b", "foo@bar", "«»"):
        assert not admission.LEAN_IDENTIFIER_RE.match(name), name
        decision = admit_discovered_lemma(name, "")
        assert decision["admitted"] is False, name
        assert decision["reason"] == "invalid_identifier", name


def test_oracle_authorises_a_subscript_name(monkeypatch):
    """``Polynomial.eval₂`` is held by the environment: admitted by it, not
    refused as a malformed name."""
    oracle = _FakeOracle({"Polynomial.eval₂"})
    monkeypatch.setattr(admission, "environment_index_or_none",
                        lambda lake_root=None: oracle)
    decision = admit_discovered_lemma("Polynomial.eval₂", "")
    assert decision["admitted"] is True
    assert decision["source"] == "lean-environment"


def test_local_scanner_reads_unicode_declarations(tmp_path):
    """``scan_local_declarations`` sees a project declaration whatever its
    spelling: subscripts and Greek letters included."""
    root = tmp_path / "lake"
    root.mkdir()
    (root / "Panel.lean").write_text(
        "theorem foo_π : True := trivial\n"
        "theorem bar₂ : True := trivial\n"
        "theorem qux₀ : True := trivial\n", encoding="utf-8")
    names = scan_local_declarations(root)
    assert {"foo_π", "bar₂", "qux₀"} <= names


def test_private_names_stay_unwritable():
    """The neighbour filter is unchanged: a private or auxiliary name is not
    something an agent writes, even now that the shape reads it."""
    assert admission.writable_name("Polynomial.eval₂") is True
    assert admission.writable_name("_private.Mathlib.Free.0.Foo") is False
    assert admission.writable_name("Foo.bar._proof_1") is False
    assert admission.writable_name("_private.X._@.Y.123") is False


# ── confirmed admissions ─────────────────────────────────────────────────────

def test_index_member_admitted_verbatim(tmp_path, monkeypatch):
    st, state = _search_tools(tmp_path, monkeypatch,
                              index_names={"geom_sum_eq"})
    out = st.add_discovered_lemma("geom_sum_eq", "geometric sum", "Finset")
    assert out == "Added lemma: geom_sum_eq"
    assert state.discovered_lemmas[0].startswith("geom_sum_eq:")


def test_namespace_is_a_label_not_a_prefix(tmp_path, monkeypatch):
    """A bare name stays bare: no Mathlib.Finset./family concatenation."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"add_zero"})
    out = st.add_discovered_lemma("add_zero", "n + 0 = n", "Finset")
    assert out == "Added lemma: add_zero"
    assert state.discovered_lemmas[0].startswith("add_zero:")
    assert "Finset.add_zero" not in state.discovered_lemmas[0]


def test_local_declaration_admitted_verbatim(tmp_path, monkeypatch):
    """coopValue is declared in the sources: confirmed, stored as passed."""
    st, state = _search_tools(
        tmp_path, monkeypatch, index_names={"some.mathlib_lemma"},
        declare_local="noncomputable def coopValue (R d : ℝ) : ℝ := R / "
                       "(1 - d)")
    out = st.add_discovered_lemma("coopValue", "cooperative value", "local")
    assert out == "Added lemma: coopValue"
    assert "[unconfirmed name" not in state.discovered_lemmas[0]


# ── unconfirmed admissions: stored, labelled, never refused ──────────────────

def test_true_name_missed_by_the_index_is_stored_not_refused(tmp_path,
                                                             monkeypatch):
    """The measured false refusals of a static index: real names it cannot
    hold (no namespace, no Lean core) are stored as passed, labelled."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"mem_univ"})
    for name in ("Nat.add_zero", "Eq.refl", "Finset.mem_univ"):
        out = st.add_discovered_lemma(name, "statement", "Mathlib")
        assert out.startswith(f"Added lemma (UNCONFIRMED): {name}")
    assert [entry.split(":")[0] for entry in state.discovered_lemmas] == [
        "Nat.add_zero", "Eq.refl", "Finset.mem_univ"]
    assert all("[unconfirmed name" in entry
               for entry in state.discovered_lemmas)


def test_dotted_name_is_not_confirmed_by_its_short_name(tmp_path, monkeypatch):
    """Finset.geom_sum_eq: the index lists `geom_sum_eq`, which does not make
    the dotted name real. It is stored as passed and the hint names the
    short name -- a hint, never a silent correction."""
    st, state = _search_tools(tmp_path, monkeypatch,
                              index_names={"geom_sum_eq", "mul_le_mul"})
    out = st.add_discovered_lemma(
        "Finset.geom_sum_eq", "sum of a geometric series", "Finset")
    assert out.startswith("Added lemma (UNCONFIRMED): Finset.geom_sum_eq")
    assert "short name `geom_sum_eq`" in out
    assert "`<Namespace>.geom_sum_eq`" in out
    assert state.discovered_lemmas[0].startswith("Finset.geom_sum_eq:")
    assert "[unconfirmed name" in state.discovered_lemmas[0]


def test_fabricated_local_prefix_is_stored_with_the_lake_hint(tmp_path,
                                                              monkeypatch):
    """'local.coopValue' was fabricated by a prefix: stored as passed, and the
    result names the declaration the sources really hold."""
    st, state = _search_tools(
        tmp_path, monkeypatch, index_names={"some.mathlib_lemma"},
        declare_local="noncomputable def coopValue (R d : ℝ) : ℝ := R / "
                       "(1 - d)")
    out = st.add_discovered_lemma(
        "local.coopValue", "cooperative value", "local")
    assert out.startswith("Added lemma (UNCONFIRMED): local.coopValue")
    assert "The project declares: `coopValue`." in out
    assert state.discovered_lemmas[0].startswith("local.coopValue:")


def test_result_names_the_consulted_sources(tmp_path, monkeypatch):
    st, _state = _search_tools(tmp_path, monkeypatch,
                               index_names={"some.mathlib_lemma"})
    out = st.add_discovered_lemma("Mathlib.geom_sum_range", "stmt", "Mathlib")
    assert ("No consulted source declares this exact name (the project's own "
            ".lean files; the local Mathlib index).") in out


def test_missing_index_is_named_in_the_result(tmp_path, monkeypatch):
    """No local index: stored unconfirmed, and the result says the index was
    not read and why -- an explicit state rather than a silent pass."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names=None)
    out = st.add_discovered_lemma("tendsto_pow_atTop_zero", "x^n -> 0",
                                 "Filter")
    assert out.startswith("Added lemma (UNCONFIRMED): tendsto_pow_atTop_zero")
    assert "(the project's own .lean files)" in out
    assert ("The local Mathlib index was not read "
            "(FileNotFoundError: index.jsonl).") in out
    assert "[unconfirmed name" in state.discovered_lemmas[0]


def test_no_consultable_source_is_named_in_the_result(tmp_path, monkeypatch):
    """Neither a project file nor an index: the label still says what was
    consulted, which is nothing."""
    monkeypatch.setattr(admission, "mathlib_index_or_none", lambda: None)
    monkeypatch.setattr(admission, "MATHLIB_INDEX_STATE",
                        {"loaded": True, "index": None,
                         "error": "index absent"})
    decision = admit_discovered_lemma("coopValue", "")
    assert decision["admitted"] is True
    assert decision["source"] == "unconfirmed"
    assert decision["consulted"] == []


def test_decision_of_unconfirmed_name_carries_the_evidence(tmp_path,
                                                            monkeypatch):
    st, _state = _search_tools(tmp_path, monkeypatch, index_names={"mem_univ"})
    decision = admit_discovered_lemma("Set.mem_univ", str(
        tmp_path / "GameTheory" / "Fake.lean"))
    assert decision == {
        "admitted": True, "source": "unconfirmed", "name": "Set.mem_univ",
        "consulted": ["the project's own .lean files",
                      "the local Mathlib index"],
        "suggestions": [], "short_name_declared": "mem_univ",
        "index_error": "",
    }


# ── the scanner is a confirming source: what may vouch for a name ────────────

def test_local_scanner_tracks_namespaces(tmp_path):
    root = tmp_path / "lake"
    (root / "RepeatedGames").mkdir(parents=True)
    (root / "RepeatedGames" / "Panel.lean").write_text(
        "namespace RepeatedGames\n"
        "theorem helper : True := trivial\n"
        "private theorem hidden : True := trivial\n"
        "end RepeatedGames\n"
        "noncomputable def coopValue (R : ℝ) : ℝ := R\n",
        encoding="utf-8")
    names = scan_local_declarations(root)
    assert "RepeatedGames.helper" in names
    assert "coopValue" in names
    assert "RepeatedGames.hidden" not in names
    assert "hidden" not in names


def test_blank_comments_removes_every_comment_form():
    text = (
        "/-- A docstring quoting\n    theorem quoted : True := trivial\n"
        "    with a nested /- theorem inner : True := trivial -/ block -/\n"
        "theorem live : True := trivial -- trailing /- not a block -/\n"
        "  -- theorem lined : True := trivial\n"
        "/- commented /- twice -/ theorem shaded : True := trivial -/\n"
        "theorem last : True := trivial\n"
        "theorem cut : True := trivial /- never closed\n"
        "theorem after_cut : True := trivial\n"
    )
    blanked = blank_comments(text)
    assert "theorem live : True := trivial" in blanked
    assert "theorem last : True := trivial" in blanked
    assert "theorem cut : True := trivial" in blanked
    for absent in ("quoted", "inner", "lined", "shaded", "after_cut"):
        assert absent not in blanked
    # line structure is preserved: a declaration keeps its line number
    assert blanked.splitlines()[3].startswith("theorem live")
    assert len(blanked.splitlines()) == len(text.splitlines())


def test_blank_comments_leaves_an_adjacent_opener_and_closer():
    """'/-/' is an empty block comment; '-' followed by '-' inside a block is
    comment text, not a line comment."""
    text = ("theorem a : True := trivial\n/-/\n"
            "theorem b : True := trivial\n")
    expected = ("theorem a : True := trivial\n\n"
                "theorem b : True := trivial\n")
    assert blank_comments(text) == expected
    assert blank_comments("/-- x -- y -/ theorem c : True := trivial") == (
        " theorem c : True := trivial")
    assert blank_comments("theorem d : True := trivial --- x") == (
        "theorem d : True := trivial ")


def test_local_scanner_ignores_what_comments_quote(tmp_path):
    """A declaration that starts a line INSIDE a multi-line comment, and a
    namespace line written there, do not vouch for a name: the line-anchored
    pattern would read them as live without the blanking."""
    root = tmp_path / "lake"
    root.mkdir()
    (root / "Panel.lean").write_text(
        "/-- A docstring whose quoted declaration starts a line:\n"
        "\n"
        "    theorem quoted : True := trivial\n"
        "\n"
        "    namespace Shadow\n"
        "    theorem nested : True := trivial\n"
        "    end Shadow\n"
        "-/\n"
        "namespace Real\n"
        "/- commented out across lines:\n"
        "   theorem shaded : True := trivial\n"
        "   namespace Deeper\n"
        "-/\n"
        "theorem live : True := trivial\n"
        "end Real\n"
        "-- theorem lined : True := trivial\n",
        encoding="utf-8")
    names = scan_local_declarations(root)
    assert "Real.live" in names
    assert "live" in names
    for absent in ("quoted", "Shadow.nested", "nested", "shaded",
                   "Real.shaded", "Deeper.live", "lined"):
        assert absent not in names


def test_local_scanner_skips_underscore_directories(tmp_path):
    """An archive, scratch or private folder does not vouch for a name."""
    root = tmp_path / "lake"
    (root / "RepeatedGames").mkdir(parents=True)
    (root / "RepeatedGames" / "Panel.lean").write_text(
        "namespace RepeatedGames\n"
        "theorem live : True := trivial\n"
        "end RepeatedGames\n", encoding="utf-8")
    shaded = ["_archive", "_scratch", "_private_"]
    for folder in shaded:
        (root / "RepeatedGames" / folder).mkdir()
        (root / "RepeatedGames" / folder / "Old.lean").write_text(
            "namespace RepeatedGames\n"
            "theorem stale : True := trivial\n"
            "end RepeatedGames\n", encoding="utf-8")
    (root / "_shadeor").mkdir()
    (root / "_shadeor" / "Y.lean").write_text(
        "theorem stale : True := trivial\n", encoding="utf-8")
    names = scan_local_declarations(root)
    assert "RepeatedGames.live" in names
    assert "live" in names
    assert "stale" not in names
    assert "RepeatedGames.stale" not in names


def test_local_scanner_exclusions_are_relative_to_the_root(tmp_path):
    """A lake checked out under ``_work/`` or below a ``.lake`` directory is
    read in full; ``.lake`` below the root (packages) is not read."""
    for parents in (("_work", "lake"), (".lake", "packages", "pkg")):
        root = tmp_path.joinpath(*parents)
        root.mkdir(parents=True)
        (root / "Panel.lean").write_text(
            "theorem live : True := trivial\n", encoding="utf-8")
        assert "live" in scan_local_declarations(root), parents
    inside = tmp_path / "lake"
    (inside / ".lake" / "packages" / "mathlib").mkdir(parents=True)
    (inside / ".lake" / "packages" / "mathlib" / "M.lean").write_text(
        "theorem vendored : True := trivial\n", encoding="utf-8")
    assert "vendored" not in scan_local_declarations(inside)


def test_own_lean_files_prune_without_walking_excluded_dirs(tmp_path):
    """Only what the project declares is returned; the walk never enters
    ``.lake`` or an underscored directory, at any depth."""
    root = tmp_path / "lake"
    (root / "A" / "B").mkdir(parents=True)
    (root / "A" / "B" / "Deep.lean").write_text("-- deep\n", encoding="utf-8")
    (root / "A" / "_scratch").mkdir()
    (root / "A" / "_scratch" / "Note.lean").write_text(
        "-- note\n", encoding="utf-8")
    (root / "_Shade.lean").write_text("-- shade\n", encoding="utf-8")
    (root / ".lake" / "pkg").mkdir(parents=True)
    (root / ".lake" / "pkg" / "M.lean").write_text("-- m\n", encoding="utf-8")
    assert own_lean_files(root) == [root / "A" / "B" / "Deep.lean"]
    assert own_lean_files(tmp_path / "absent") == []


def test_declaration_of_underscored_folder_is_not_lake_confirmed(tmp_path,
                                                                 monkeypatch):
    """End to end: a name declared only under an underscored folder is not
    confirmed by the sources -- stored, with the label."""
    lake = tmp_path / "lake"
    (lake / "GameTheory" / "_archive").mkdir(parents=True)
    (lake / "lakefile.lean").write_text("-- lake\n", encoding="utf-8")
    (lake / "GameTheory" / "_archive" / "Old.lean").write_text(
        "theorem coopValue : True := trivial\n", encoding="utf-8")
    state = ProofState(theorem_statement="trivial_true")
    kb = ProofKnowledgeBase(path=tmp_path / "kb.json")
    st = SearchTools(state, str(lake / "GameTheory" / "Fake.lean"), kb=kb)
    monkeypatch.setattr(admission, "mathlib_index_or_none",
                        lambda: _FakeIndex({"some.mathlib_lemma"}))
    out = st.add_discovered_lemma("coopValue", "value", "GT")
    assert out.startswith("Added lemma (UNCONFIRMED): coopValue")
    assert "The project declares" not in out
    assert state.discovered_lemmas[0].startswith("coopValue:")
    assert "[unconfirmed name" in state.discovered_lemmas[0]


# ── the exact oracle: Lean's own environment authorises a refusal (#31082) ──

class _FakeOracle:
    """Stand-in for ``lean_environment_index.EnvironmentIndex``."""

    key = "leanprover-lean4-v4.33.0__aaaaaaaaaaaa"

    def __init__(self, names):
        self.names = set(names)

    def contains(self, name):
        return name in self.names

    def __len__(self):
        return len(self.names)


def test_exact_oracle_confirms_a_name_the_static_index_misses(tmp_path,
                                                              monkeypatch):
    """``Nat.add_zero`` is in Lean's environment and not in the static index:
    the oracle confirms it, so the name enters without the label."""
    oracle = _FakeOracle({"Nat.add_zero"})
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"mem_univ"},
                              oracle=oracle)
    out = st.add_discovered_lemma("Nat.add_zero", "n + 0 = n", "Nat")
    assert out == "Added lemma: Nat.add_zero"
    assert "[unconfirmed name" not in state.discovered_lemmas[0]


def test_exact_oracle_refuses_an_absent_name_with_a_json_error(tmp_path,
                                                               monkeypatch):
    """The one source that may refute is Lean's environment: a name it does
    not hold is refused, and the state is not mutated."""
    oracle = _FakeOracle({"Nat.add_zero", "Eq.refl"})
    st, state = _search_tools(tmp_path, monkeypatch,
                              index_names={"geom_sum_range"}, oracle=oracle)
    out = st.add_discovered_lemma("Mathlib.geom_sum_range_fake", "statement",
                                  "Mathlib")
    payload = json.loads(out)
    assert payload["admitted"] is False
    assert payload["reason"] == "not_in_environment"
    assert "exact oracle" in payload["error"]
    assert payload["suggestions"] == []
    assert state.discovered_lemmas == []


def test_exact_oracle_short_name_suggestion_reaches_the_refusal(tmp_path,
                                                               monkeypatch):
    """A refusal still carries what the project declares, so the agent can
    correct itself in one turn (the suggestion shares the short name)."""
    oracle = _FakeOracle({"Nat.add_zero"})
    st, state = _search_tools(
        tmp_path, monkeypatch, index_names={"mem_univ"},
        declare_local="theorem coopValue : True := trivial", oracle=oracle)
    payload = json.loads(st.add_discovered_lemma("Finset.coopValue", "s", "GT"))
    assert payload["reason"] == "not_in_environment"
    assert payload["suggestions"] == ["coopValue"]
    assert state.discovered_lemmas == []


def test_no_oracle_keeps_the_unconfirmed_label_on_a_real_name(tmp_path,
                                                              monkeypatch):
    """Oracle absent (absent, empty or stale all land here): the measured
    false refusals stay impossible -- a true name is stored, labelled."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"mem_univ"},
                              oracle=None)
    out = st.add_discovered_lemma("Nat.add_zero", "n + 0 = n", "Nat")
    assert out.startswith("Added lemma (UNCONFIRMED): Nat.add_zero")
    assert "No consulted source declares this exact name" in out
    assert "[unconfirmed name" in state.discovered_lemmas[0]


def test_local_declaration_wins_before_the_oracle(tmp_path, monkeypatch):
    """A name the project declares is confirmed by the sources even when the
    oracle does not hold it (a freshly written declaration is not in a dump
    built before it)."""
    oracle = _FakeOracle({"Nat.add_zero"})
    st, state = _search_tools(
        tmp_path, monkeypatch, index_names={"mem_univ"},
        declare_local="noncomputable def coopValue (R d : ℝ) : ℝ := R / (1 - d)",
        oracle=oracle)
    out = st.add_discovered_lemma("coopValue", "cooperative value", "local")
    assert out == "Added lemma: coopValue"
    assert state.discovered_lemmas[0].startswith("coopValue:")
