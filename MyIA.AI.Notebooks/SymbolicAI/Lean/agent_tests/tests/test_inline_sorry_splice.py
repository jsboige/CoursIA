"""Tests for #24469: splicing a replacement over an INLINE ``by sorry``.

Forensic (smoke ``zero_add_smoke``, 2026-11-03): the calibration stub writes
``theorem t : P := by sorry`` on ONE line (``stub_theorem_proof``). The verify
step replaced that whole line with the candidate tactic, dropping the
declaration signature, so every probe -- the approved proof included -- came
back ``tactic_failed``. These tests lock the pure splice: no Lean, no I/O.
"""

import sys
import types

import pytest

from prover.lean_utils import (
    _opens_indented_block,
    splice_sorry_replacement,
    stub_theorem_proof,
)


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


def _lines(text):
    return text.split("\n")


def test_whole_line_sorry_keeps_previous_behaviour():
    src = _lines("theorem t (n : Nat) : n + 0 = n := by\n  sorry\n\nend")
    new, n_rep, shift = splice_sorry_replacement(src, 2, "simp")
    assert new == _lines("theorem t (n : Nat) : n + 0 = n := by\n  simp\n\nend")
    assert (n_rep, shift) == (1, 0)


def test_inline_by_sorry_keeps_the_signature():
    src = _lines("theorem t (n : Nat) : 0 + n = n := by sorry\n\nend")
    new, n_rep, shift = splice_sorry_replacement(src, 1, "omega")
    assert new == _lines("theorem t (n : Nat) : 0 + n = n := by\n  omega\n\nend")
    assert (n_rep, shift) == (1, 1)


def test_inline_by_sorry_indented_declaration():
    src = _lines("  lemma l : True := by sorry  -- calibration")
    new, _, _ = splice_sorry_replacement(src, 1, "trivial")
    assert new == ["  lemma l : True := by", "    trivial"]


def test_multiline_replacement_shift():
    src = _lines("theorem t : P := by sorry\nend")
    new, n_rep, shift = splice_sorry_replacement(src, 1, "intro h\n\n  exact h\n")
    assert new == ["theorem t : P := by", "  intro h", "  exact h", "end"]
    assert (n_rep, shift) == (2, 2)


def test_round_trip_with_calibration_stub():
    original = (
        "namespace Demo\n"
        "theorem zero_add_smoke (n : Nat) : 0 + n = n := by\n"
        "  simp\n"
        "end Demo\n"
    )
    stubbed = stub_theorem_proof(original, "zero_add_smoke")
    assert stubbed is not None
    lines = stubbed.split("\n")
    sorry_line = next(i for i, ln in enumerate(lines, 1) if "sorry" in ln)
    new, _, _ = splice_sorry_replacement(lines, sorry_line, "simp")
    assert "\n".join(new) == original


# --- #1453 (pass 29): a block body keeps its nesting ------------------------
#
# Forensic (RepeatedGames/Panel.lean:67, replay of the run of 2026-12-06): the
# splice wrote every replacement line at the sorry's column, so the body of a
# ``have ... := by`` landed OUTSIDE the ``by`` and the verify probe answered
# ``unsolved goals`` then ``Type mismatch`` for a harness reason, not a model
# one. The model's shape: first line at column 0, siblings two columns in,
# the body of a ``by`` four columns in.


def test_nested_by_block_keeps_its_body():
    src = _lines("theorem t : True := by\n  sorry\n\nend")
    new, n_rep, shift = splice_sorry_replacement(src, 2, (
        "have h1 : True := trivial\n"
        "  have h2 : True ∧ True := by\n"
        "    refine ⟨trivial, ?_⟩\n"
        "    exact h1\n"
        "  exact h2.2"))
    assert new == _lines(
        "theorem t : True := by\n"
        "  have h1 : True := trivial\n"
        "  have h2 : True ∧ True := by\n"
        "    refine ⟨trivial, ?_⟩\n"
        "    exact h1\n"
        "  exact h2.2\n"
        "\nend")
    assert (n_rep, shift) == (5, 4)


def test_nested_block_on_uniformly_indented_replacement():
    new, _, _ = splice_sorry_replacement(
        _lines("theorem t : True := by\n  sorry"), 2,
        "  have h : True ∧ True := by\n    exact ⟨trivial, trivial⟩\n"
        "  exact h.1")
    assert new == ["theorem t : True := by",
                   "  have h : True ∧ True := by",
                   "    exact ⟨trivial, trivial⟩",
                   "  exact h.1"]


def test_two_nesting_levels_then_back_to_top():
    new, _, _ = splice_sorry_replacement(
        _lines("theorem t : True := by\n  sorry"), 2,
        "have a : True := by\n  have b : True := by\n    trivial\n  exact b\n"
        "exact a")
    assert new == ["theorem t : True := by",
                   "  have a : True := by",
                   "    have b : True := by",
                   "      trivial",
                   "    exact b",
                   "  exact a"]


def test_case_with_calc_and_bullets():
    src = _lines("theorem t (n : Nat) : True := by\n  sorry")
    new, _, _ = splice_sorry_replacement(src, 2, (
        "induction n with\n"
        "  | zero => trivial\n"
        "  | succ n ih => trivial\n"
        "constructor\n"
        "  · trivial\n"
        "  ·\n"
        "    trivial"))
    assert new == [
        "theorem t (n : Nat) : True := by",
        "  induction n with",
        "    | zero => trivial",
        "    | succ n ih => trivial",
        "  constructor",
        "  · trivial",
        "  ·",
        "    trivial",
    ]


def test_trailing_comment_neither_hides_nor_creates_an_opener():
    new, _, _ = splice_sorry_replacement(
        _lines("theorem t : True := by\n  sorry"), 2,
        "have h : True ∧ True := by -- easy\n"
        "  constructor <;> trivial\n"
        "rw [show (h.1 : True) = True from rfl] -- rewritten by rfl\n"
        "  trivial")
    assert new == ["theorem t : True := by",
                   "  have h : True ∧ True := by -- easy",
                   "    constructor <;> trivial",
                   "  rw [show (h.1 : True) = True from rfl] -- rewritten by rfl",
                   "  trivial"]


def test_inline_by_sorry_with_nested_block():
    new, n_rep, shift = splice_sorry_replacement(
        _lines("theorem t : True := by sorry\nend"), 1,
        "have h : True ∧ True := by\n  exact ⟨trivial, trivial⟩\nexact h.2")
    assert new == ["theorem t : True := by",
                   "  have h : True ∧ True := by",
                   "    exact ⟨trivial, trivial⟩",
                   "  exact h.2",
                   "end"]
    assert (n_rep, shift) == (3, 3)


@pytest.mark.parametrize("line, expected", [
    ("have h : T := by", True),
    ("have h : T := by -- easy", True),
    ("have h : T :=", True),
    ("case h =>", True),
    ("induction n with", True),
    ("calc a = b := hb", True),
    ("conv => congr", True),
    ("calc_a = 1 := rfl", False),
    ("·", True),
    ("intro h", False),
    ("constructor", False),
    ("exact h -- proved by", False),
    ("apply Nat.le_trans.mpr", False),
    ("simp only [Nat.add_zero] at h", False),
    ("exact fun x => x", False),
])
def test_block_opener_predicate(line, expected):
    assert _opens_indented_block(line) is expected


def test_probe_handed_to_the_verifier_keeps_the_nesting(tmp_path, monkeypatch):
    """Wiring: the probe file read by the verifier is the spliced text."""
    import prover.lean_utils as lu

    target = tmp_path / "RepeatedGames" / "Panel.lean"
    target.parent.mkdir()
    target.write_text("theorem t : True := by\n  sorry\n\nend\n", encoding="utf-8")
    seen = {}

    class _FakeVerifier:
        def verify_project_file(self, relative_path, force=False):
            probe = target.parent / "_SorryVerify.lean"
            seen["probe"] = probe.read_text(encoding="utf-8")
            seen["relative_path"] = relative_path
            return {"raw_output": "900:0: error: far away", "success": False}

    monkeypatch.setattr(lu, "resolve_lake_module", lambda _fp: (str(tmp_path), "Panel"))
    _patch_verifier(monkeypatch, lambda _pd: _FakeVerifier())
    res = lu.verify_sorry_replacement(
        str(target), 2,
        "have h : True ∧ True := by\n  exact ⟨trivial, trivial⟩\nexact h.1")
    assert seen["probe"] == (
        "theorem t : True := by\n"
        "  have h : True ∧ True := by\n"
        "    exact ⟨trivial, trivial⟩\n"
        "  exact h.1\n"
        "\n"
        "end\n")
    assert res["success"] is False
    assert not (target.parent / "_SorryVerify.lean").exists()
