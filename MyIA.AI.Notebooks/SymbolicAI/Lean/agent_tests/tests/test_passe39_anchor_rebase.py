"""#1453 passe 40 : l'ancre du trou suit une edition acceptee AU-DESSUS d'elle.

Mesure de la passe 39 (trace folk discounted) : une insertion de 58 lignes
acceptee apres la ligne 732 (build vert) deplace le ``sorry`` cible de la
ligne 797 a la ligne 855. ``SorryContext.sorry_line`` restait a 797 :

* ``file_replace_sorry(855)`` etait refuse par ``context_boundary_refusal``
  (« is too far from target sorry at line 797 ») -- le prouveur ne pouvait
  plus travailler le trou qu'il venait de decaler ;
* la branche ``submit_tactic`` (VerifyExecutor lit le MEME objet
  SorryContext, partage avec TacticTools) sondait la ligne 797, desormais
  occupee par d'autres lignes.

Le correctif deplace l'ancre partagee quand une edition acceptee (build
verifie) touche uniquement des lignes situees au-dessus d'elle, et fait
suivre le verrou ``proof_latched_for_line``. Ces tests rejouent le cas
hors ligne : seule la compilation est simulee.
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from prover.lean_utils import find_real_sorry_lines  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402

THEOREM_BODY = "theorem t : True := by\n  sorry\n"


def _pass_verifier_factory():
    class _PassVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": True, "errors": "", "raw_output": ""}

    return lambda *a, **k: _PassVerifier()


def _patch_verifier(monkeypatch, factory):
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = factory
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)


def _pad(body: str) -> str:
    head = "\n".join(f"-- comment line {i}" for i in range(50))
    tail = "\n".join(f"-- trailing line {i}" for i in range(50))
    return head + "\n" + body + tail + "\n"


def _tools_on_disk(tmp_path, body: str):
    fake = tmp_path / "Fake.lean"
    fake.write_text(body, encoding="utf-8")
    sorry_line = find_real_sorry_lines(body)[0]
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=sorry_line,
                        indentation=2, indent_str="  ", full_file=body)
    return fake, state, sctx, TacticTools(state, str(fake), sctx)


def test_insertion_accepted_above_the_hole_shifts_the_shared_anchor(
        monkeypatch, tmp_path):
    """Passe 39 : insertion de N lignes au-dessus -> l'ancre partagee suit."""
    original = _pad(THEOREM_BODY)
    fake, _state, sctx, tt = _tools_on_disk(tmp_path, original)
    anchor_before = sctx.sorry_line
    assert find_real_sorry_lines(original) == [anchor_before]
    tt.latch_proof(anchor_before)
    _patch_verifier(monkeypatch, _pass_verifier_factory())

    # 58 nouvelles lignes apres la ligne 10 (au-dessus du trou).
    inserted = ("lemma helper : True := by\n  trivial\n"
                + "\n".join(f"-- filler {i}" for i in range(56)))
    expected_shift = len(inserted.split("\n"))
    result = tt.file_insert_lines(after_line=10, content=inserted,
                                  build_check=True)

    assert "error" not in result.lower()[:200]
    assert sctx.sorry_line == anchor_before + expected_shift
    # Le verrou de preuve vise le trou : il suit la meme translation.
    assert tt.proof_latched_for_line == anchor_before + expected_shift
    # Le fichier sur disque est d'accord avec l'ancre partagee.
    on_disk = find_real_sorry_lines(fake.read_text(encoding="utf-8"))
    assert on_disk == [sctx.sorry_line]


def test_replace_lines_accepted_above_the_hole_shifts_the_anchor(
        monkeypatch, tmp_path):
    """file_replace_lines au-dessus du trou : l'ancre partagee translate."""
    original = _pad(THEOREM_BODY)
    fake, _state, sctx, tt = _tools_on_disk(tmp_path, original)
    anchor_before = sctx.sorry_line
    _patch_verifier(monkeypatch, _pass_verifier_factory())

    result = tt.file_replace_lines(10, 10, "-- c1\n-- c2\n-- c3",
                                   build_check=True)

    assert "BLOCKED" not in result and "error" not in result.lower()[:80]
    assert sctx.sorry_line == anchor_before + 2
    assert find_real_sorry_lines(fake.read_text(encoding="utf-8")) == [
        sctx.sorry_line]


def test_replace_lines_after_the_hole_moves_nothing(monkeypatch, tmp_path):
    """Une edition acceptee apres le trou ne deplace pas l'ancre."""
    original = _pad(THEOREM_BODY)
    _fake, _state, sctx, tt = _tools_on_disk(tmp_path, original)
    anchor_before = sctx.sorry_line
    _patch_verifier(monkeypatch, _pass_verifier_factory())

    result = tt.file_replace_lines(anchor_before + 2, anchor_before + 2,
                                   "-- below one\n-- below two",
                                   build_check=True)

    assert "BLOCKED" not in result
    assert sctx.sorry_line == anchor_before


def test_replace_sorry_at_the_new_anchor_is_not_refused_after_insertion(
        monkeypatch, tmp_path):
    """Passe 39 rejouee : apres l'insertion, file_replace_sorry vise 855-shaped."""
    original = _pad(THEOREM_BODY)
    fake, _state, sctx, tt = _tools_on_disk(tmp_path, original)
    anchor_before = sctx.sorry_line
    _patch_verifier(monkeypatch, _pass_verifier_factory())

    inserted = ("lemma helper : True := by\n  trivial\n"
                + "\n".join(f"-- filler {i}" for i in range(56)))
    tt.file_insert_lines(after_line=10, content=inserted, build_check=True)
    new_anchor = sctx.sorry_line
    assert new_anchor > anchor_before

    # Sans le correctif, l'ancre restait a 797-shaped et ce refus tombait.
    result = tt.file_replace_sorry(new_anchor, "trivial", build_check=True)

    assert "too far from target sorry" not in result
    assert "BLOCKED" not in result
    assert find_real_sorry_lines(fake.read_text(encoding="utf-8")) == []


def test_anchor_rebase_ignores_edits_that_touch_the_anchor_line(tmp_path):
    """L'ancre n'est deplacee que si l'edition est STRICTEMENT au-dessus."""
    original = _pad(THEOREM_BODY)
    _fake, _state, sctx, tt = _tools_on_disk(tmp_path, original)
    anchor_before = sctx.sorry_line

    tt._rebase_sorry_anchor(above_end=anchor_before, line_delta=5)
    assert sctx.sorry_line == anchor_before

    tt._rebase_sorry_anchor(above_end=anchor_before - 1, line_delta=3)
    assert sctx.sorry_line == anchor_before + 3


def test_anchor_rebase_is_a_noop_without_shared_context(tmp_path):
    """Sans SorryContext (outil nu), aucun deplacement n'est tente."""
    fake = tmp_path / "Fake.lean"
    fake.write_text(_pad(THEOREM_BODY), encoding="utf-8")
    state = ProofState(theorem_statement="t")
    tt = TacticTools(state, str(fake), None)

    tt._rebase_sorry_anchor(above_end=10, line_delta=7)  # must not raise
