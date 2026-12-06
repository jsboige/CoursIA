"""D9 (#1453): ``add_discovered_lemma`` admits only names a source confirms.

Measured on the pass 30/31 traces (06/12): 15 of 17 calls handed the
TacticAgent a name Lean does not know --

* ``Finset.sum_range_geometric`` and ``tendsto_pow_atTop_zero`` are absent
  from Mathlib's 239k declarations (checked against the offline index);
* ``Nat.div_le_div_iff``, ``Mathlib.geom_sum_range``, ``local.coopValue``
  were fabricated by ``ProofState.add_lemma`` prefixing the caller's
  ``namespace`` (a family label, a module path, or ``local``) onto a bare
  name;
* one call glued three names with `` / ``.

The contract pinned here: invalid identifiers are refused, unknown names are
refused with near matches, known names are admitted VERBATIM (the namespace
is a label, never a prefix), lake declarations are admitted, and a machine
without the local index admits UNVERIFIED -- labelled, never silent.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import prover.tools as tools_mod  # noqa: E402
from prover.knowledge import ProofKnowledgeBase  # noqa: E402
from prover.state import ProofState  # noqa: E402
from prover.tools import SearchTools, _scan_local_declarations  # noqa: E402


class _FakeIndex:
    """Minimal stand-in for ``mathlib_index.MathlibIndex``."""

    def __init__(self, names):
        self._names = {n for n in names}
        self.records = [{"name": name} for name in sorted(self._names)]

    def get(self, name):
        return {"name": name} if name in self._names else None

    def __len__(self):
        return len(self._names)


def _search_tools(tmp_path, monkeypatch, index_names=None,
                  declare_local: str = ""):
    target_dir = tmp_path / "GameTheory"
    target_dir.mkdir(exist_ok=True)
    target = target_dir / "Fake.lean"
    body = "theorem trivial_true : True := by\n  trivial\n"
    if declare_local:
        body += declare_local + "\n"
    target.write_text(body, encoding="utf-8")

    if index_names is None:
        monkeypatch.setattr(tools_mod, "_mathlib_index_or_none", lambda: None)
    else:
        fake = _FakeIndex(index_names)
        monkeypatch.setattr(tools_mod, "_mathlib_index_or_none", lambda: fake)

    state = ProofState(theorem_statement="trivial_true")
    kb = ProofKnowledgeBase(path=tmp_path / "kb.json")
    return SearchTools(state, str(target), kb=kb), state


def test_invalid_identifier_refused(tmp_path, monkeypatch):
    """Three names glued with ' / ' is not one declaration: refuse, mutate nothing."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"mul"})
    out = st.add_discovered_lemma(
        "Tendsto.mul / Tendsto.div / Tendsto.const", "algebra of limits",
        "Mathlib")
    payload = json.loads(out)
    assert payload["admitted"] is False
    assert payload["reason"] == "invalid_identifier"
    assert state.discovered_lemmas == []


def test_invented_name_refused_with_near_match(tmp_path, monkeypatch):
    """Finset.geom_sum_eq does not exist; the real name is root geom_sum_eq."""
    st, state = _search_tools(tmp_path, monkeypatch,
                              index_names={"geom_sum_eq", "mul_le_mul"})
    payload = json.loads(st.add_discovered_lemma(
        "Finset.geom_sum_eq", "sum of a geometric series", "Finset"))
    assert payload["admitted"] is False
    assert payload["reason"] == "unknown_declaration"
    assert "geom_sum_eq" in payload["suggestions"]
    assert "Did you mean" in payload["error"]
    assert state.discovered_lemmas == []


def test_index_member_admitted_verbatim(tmp_path, monkeypatch):
    st, state = _search_tools(tmp_path, monkeypatch, index_names={"geom_sum_eq"})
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


def test_local_declaration_admitted_and_local_prefix_refused(tmp_path, monkeypatch):
    """coopValue is declared in the lake; 'local.coopValue' is not."""
    st, state = _search_tools(
        tmp_path, monkeypatch, index_names={"some.mathlib_lemma"},
        declare_local="noncomputable def coopValue (R d : ℝ) : ℝ := R / (1 - d)")
    out = st.add_discovered_lemma("coopValue", "cooperative value", "local")
    assert out == "Added lemma: coopValue"

    payload = json.loads(st.add_discovered_lemma(
        "local.coopValue", "cooperative value", "local"))
    assert payload["admitted"] is False
    assert "coopValue" in payload["suggestions"]


def test_missing_index_admits_unverified_and_labels(tmp_path, monkeypatch):
    """No local index: admit, but the shared context and the result say so."""
    st, state = _search_tools(tmp_path, monkeypatch, index_names=None)
    out = st.add_discovered_lemma("tendsto_pow_atTop_zero", "x^n -> 0", "Filter")
    assert out.startswith("Added lemma: tendsto_pow_atTop_zero")
    assert "UNVERIFIED" in out
    assert "[unverified name" in state.discovered_lemmas[0]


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
    names = _scan_local_declarations(root)
    assert "RepeatedGames.helper" in names
    assert "coopValue" in names
    assert "RepeatedGames.hidden" not in names
    assert "hidden" not in names
