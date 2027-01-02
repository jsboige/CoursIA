"""#1453 passe 40 : le veto LOST_PROGRESS ne jette pas une preuve complete.

Mesure de la passe 39 : une edition qui retire le DERNIER ``sorry`` (preuve
complete) etait jetee par ``is_lost_progress_veto`` des que le build en
place rendait une erreur non-sorry -- alors que l'organe canonique de
verification (``lean_utils.verify_sorry_replacement`` : sonde isolee, garde
du sorry implicite, garde de l'enonce, sonde d'axiomes, rebuild du module
reel, persistance) n'avait jamais ete consulté.

Le correctif : quand l'edition est une preuve complete (``complete_proof``
fourni par ``file_replace_sorry`` / ``file_replace_lines`` et compte courant
a zero), le veto compile d'abord par l'organe (``_keep_complete_proof``).
Confirmee ET persistee -> la preuve reste, pas de veto. Sinon le veto
s'applique et le verdict court de la sonde est attache au payload
(``complete_proof_probe``). Ces tests rejouent le cas hors ligne, la
compilation et l'organe etant simules.
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from prover import lean_utils  # noqa: E402
from prover.lean_utils import count_real_sorries, find_real_sorry_lines  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402

NON_SORRY_OUTPUT = "Fake.lean:5:3: error: unknown identifier 'bar'\n"

ONE_SORRY = "theorem t : True := by\n  sorry\n"
PROOF = "theorem t : True := by\n  trivial\n"


def _fail_verifier_factory(raw_output: str = NON_SORRY_OUTPUT):
    class _FailVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": False, "errors": raw_output,
                    "raw_output": raw_output}

    return lambda *a, **k: _FailVerifier()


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
    anchor = find_real_sorry_lines(body)[0]
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=anchor,
                        indentation=2, indent_str="  ", full_file=body)
    return fake, anchor, TacticTools(state, str(fake), sctx)


def _fake_organ(monkeypatch, *, verdict: dict, write: str | None):
    """Remplace l'organe canonique : enregistre l'appel, ecrit la preuve si demandee."""
    calls: list[dict] = []

    def _verify(filepath, sorry_line, replacement, imports=None,
                persist_on_success=False):
        calls.append({
            "filepath": filepath,
            "sorry_line": sorry_line,
            "replacement": replacement,
            "persist_on_success": persist_on_success,
            "content_when_called": Path(filepath).read_text(encoding="utf-8"),
        })
        if write is not None:
            Path(filepath).write_text(write, encoding="utf-8")
        return dict(verdict)

    monkeypatch.setattr(lean_utils, "verify_sorry_replacement", _verify)
    return calls


def test_veto_compiles_a_complete_proof_before_discarding_it(
        monkeypatch, tmp_path):
    """Preuve complete (sorry 1 -> 0) + build en place en echec : l'organe tranche."""
    original = _pad(ONE_SORRY)
    proof = _pad(PROOF)
    fake, anchor, tt = _tools_on_disk(tmp_path, original)
    fake.write_text(proof, encoding="utf-8")  # l'edition que le build en place a refusee
    _patch_verifier(monkeypatch, _fail_verifier_factory())
    calls = _fake_organ(
        monkeypatch,
        verdict={"success": True, "persisted": True,
                 "resolved_sorry_line": anchor},
        write=proof,
    )
    structural_before = tt._structural_edits_verified

    result = tt._build_check_or_revert(
        original_content=original, operation="test",
        complete_proof={"sorry_line": anchor, "replacement": "trivial"},
    )

    assert result is None  # pas de veto : la preuve est gardee
    assert fake.read_text(encoding="utf-8") == proof
    assert count_real_sorries(fake.read_text(encoding="utf-8")) == 0
    assert tt._last_build_ok_content == proof
    assert tt._consecutive_compile_fail == 0
    assert tt._structural_edits_verified == structural_before + 1
    # L'organe a splie sur la ligne d'ORIGINE, fichier remis a l'original.
    assert len(calls) == 1
    assert calls[0]["content_when_called"] == original
    assert calls[0]["sorry_line"] == anchor
    assert calls[0]["replacement"] == "trivial"
    assert calls[0]["persist_on_success"] is True


def test_complete_proof_refused_by_the_organ_keeps_the_veto(monkeypatch, tmp_path):
    """L'organe refuse : le veto s'applique, fichier restaure, verdict joint."""
    original = _pad(ONE_SORRY)
    proof = _pad(PROOF)
    fake, anchor, tt = _tools_on_disk(tmp_path, original)
    fake.write_text(proof, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())
    _fake_organ(
        monkeypatch,
        verdict={"success": False, "persisted": False,
                 "error_type": "tactic_failed",
                 "errors": "tactic 'trivial' failed"},
        write=None,
    )

    result = tt._build_check_or_revert(
        original_content=original, operation="test",
        complete_proof={"sorry_line": anchor, "replacement": "trivial"},
    )

    assert result is not None
    assert result["reverted"] is True
    probe = result["complete_proof_probe"]
    assert probe["kept"] is False
    assert probe["error_type"] == "tactic_failed"
    assert fake.read_text(encoding="utf-8") == original
    assert tt._last_build_ok_content is None
    # #1453 passe 40 (trace du 30/12) : l'instantane « Progress preserved »
    # doit garder l'edition rejetee, pas l'etat d'entree laisse par la sonde.
    assert Path(result["preserved_path"]).read_text(
        encoding="utf-8") == proof


def test_complete_proof_probe_raising_restores_and_keeps_the_veto(
        monkeypatch, tmp_path):
    """L'organe plante : l'exception ne fuit pas, l'original est restaure."""
    original = _pad(ONE_SORRY)
    proof = _pad(PROOF)
    fake, anchor, tt = _tools_on_disk(tmp_path, original)
    fake.write_text(proof, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())

    def _boom(*args, **kwargs):
        raise RuntimeError("probe exploded")

    monkeypatch.setattr(lean_utils, "verify_sorry_replacement", _boom)

    result = tt._build_check_or_revert(
        original_content=original, operation="test",
        complete_proof={"sorry_line": anchor, "replacement": "trivial"},
    )

    assert result is not None
    assert result["reverted"] is True
    assert result["complete_proof_probe"]["error_type"] == (
        "complete_proof_probe_raised")
    assert "probe exploded" in result["complete_proof_probe"]["errors"]
    assert fake.read_text(encoding="utf-8") == original


def test_without_complete_proof_the_veto_is_unchanged(monkeypatch, tmp_path):
    """Appelant sans ``complete_proof`` : l'organe n'est jamais consulte."""
    original = _pad(ONE_SORRY)
    proof = _pad(PROOF)
    fake, _anchor, tt = _tools_on_disk(tmp_path, original)
    fake.write_text(proof, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())
    calls = _fake_organ(
        monkeypatch,
        verdict={"success": True, "persisted": True},
        write=proof,
    )

    result = tt._build_check_or_revert(original_content=original,
                                       operation="test")

    assert result is not None
    assert result["reverted"] is True
    assert "complete_proof_probe" not in result
    assert calls == []
    assert fake.read_text(encoding="utf-8") == original


def test_a_partial_sorry_drop_never_consults_the_organ(monkeypatch, tmp_path):
    """Sorries 2 -> 1 (pas une preuve complete) : le veto reste sec, sans sonde."""
    original = _pad("theorem t : True := by\n  sorry\n  sorry\n")
    partial = _pad("theorem t : True := by\n  exact foo\n  sorry\n")
    fake = tmp_path / "Fake.lean"
    fake.write_text(original, encoding="utf-8")
    anchor = find_real_sorry_lines(original)[0]
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=anchor,
                        indentation=2, indent_str="  ", full_file=original)
    tt = TacticTools(state, str(fake), sctx)
    fake.write_text(partial, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())
    calls = _fake_organ(
        monkeypatch,
        verdict={"success": True, "persisted": True},
        write=partial,
    )

    result = tt._build_check_or_revert(
        original_content=original, operation="test",
        complete_proof={"sorry_line": anchor, "replacement": "exact foo"},
    )

    assert result is not None
    assert result["reverted"] is True
    assert "complete_proof_probe" not in result
    assert calls == []


def test_file_replace_sorry_on_the_last_sorry_keeps_a_confirmed_proof(
        monkeypatch, tmp_path):
    """Passe 39 rejouee par l'outil public : le dernier sorry tombe, la preuve reste."""
    original = _pad(ONE_SORRY)
    proof = _pad(PROOF)
    fake, anchor, tt = _tools_on_disk(tmp_path, original)
    _patch_verifier(monkeypatch, _fail_verifier_factory())
    calls = _fake_organ(
        monkeypatch,
        verdict={"success": True, "persisted": True,
                 "resolved_sorry_line": anchor},
        write=proof,
    )

    result = tt.file_replace_sorry(anchor, "trivial", build_check=True)

    assert len(calls) == 1
    assert calls[0]["replacement"] == "trivial"
    assert find_real_sorry_lines(fake.read_text(encoding="utf-8")) == []
    assert "LOST_PROGRESS" not in result and "veto" not in result.lower()
