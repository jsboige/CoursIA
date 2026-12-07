"""D13 (#1453): the LOST_PROGRESS veto must leave a compiling file behind.

Measured defect (pass 30/31 traces, 06/12): an edit that lowered the real
sorry count but introduced a non-sorry error was kept on disk under the
"Preserving progress, not reverting" branch. Two consequences:

* the run could end with a target that does NOT build -- the RUNBOOK calls
  that "should be impossible";
* the non-compiling content landed in ``_best_content``, and ``compile()``'s
  regression auto-restore writes that snapshot BACK to the file
  (tools.py:2662-2664) -- a delayed corruption long after the veto.

The fix keeps the progress retrievable without holding it in the tree:

* the progress is snapshotted OUTSIDE the lake, and the path is returned;
* the target is restored to its last build-verified content
  (``_last_build_ok_content``), or to the entry state when none is known;
* ``_best_content`` stays build-verified only;
* the failed edit still counts toward the fail streak.
"""
from __future__ import annotations

import json
import sys
import types
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402


NON_SORRY_OUTPUT = "Fake.lean:5:3: error: unknown identifier 'bar'\n"


def _fail_verifier_factory(raw_output: str = NON_SORRY_OUTPUT):
    """Verifier whose build reports a NON-sorry error (unknown identifier)."""

    class _FailVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": False, "errors": raw_output,
                    "raw_output": raw_output}

    return lambda *a, **k: _FailVerifier()


def _pass_verifier_factory():
    """Verifier whose build always succeeds."""

    class _PassVerifier:
        def verify_project_file(self, rel, force=False):
            return {"success": True, "errors": "", "raw_output": ""}

    return lambda *a, **k: _PassVerifier()


def _patch_verifier(monkeypatch, factory):
    """Route the build check to ``factory`` without importing the LLM stack.

    ``TacticTools._build_check_or_revert`` resolves ``get_verifier`` at call
    time through ``sys.modules['prover.verifier']``, so a stub module is
    enough. Importing the real ``prover.verifier`` drags ``prover.config``,
    which needs ``python-dotenv`` and ``agent_framework_openai``: on a runner
    without the stack the conftest turned that into a SKIP (measured in CI
    run 47643868367 -- review 6213767495), so nothing here was ever asserted
    there, and without ``python-dotenv`` the tests were outright RED.
    """
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = factory
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)


def _pad(body: str) -> str:
    """Pad so the file-size guard (>50% delta) never interferes."""
    head = "\n".join(f"-- comment line {i}" for i in range(50))
    tail = "\n".join(f"-- trailing line {i}" for i in range(50))
    return head + "\n" + body + tail + "\n"


TWO_SORRY = "theorem t : True := by\n  sorry\n  sorry\n"
ONE_SORRY_BROKEN = "theorem t : True := by\n  exact foo\n  sorry\n"


def _tools_on_disk(tmp_path, body: str):
    fake = tmp_path / "Fake.lean"
    fake.write_text(body, encoding="utf-8")
    sorry_line = next(i + 1 for i, ln in enumerate(body.split("\n"))
                      if "sorry" in ln)
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=sorry_line,
                        indentation=2, indent_str="  ", full_file=body)
    return fake, state, TacticTools(state, str(fake), sctx)


def test_veto_restores_last_build_ok_and_snapshots_progress_out_of_tree(
        monkeypatch, tmp_path):
    """Sorry count dropped, build broke -> restore verified content, keep a snapshot."""
    original = _pad(TWO_SORRY)
    fake, state, tt = _tools_on_disk(tmp_path, original)

    last_ok = _pad(TWO_SORRY)
    tt._last_build_ok_content = last_ok
    broken = _pad(ONE_SORRY_BROKEN)
    fake.write_text(broken, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())

    result = tt._build_check_or_revert(original_content=original,
                                       operation="test")

    assert result is not None
    assert result["reverted"] is True
    assert result["sorry_progress"] is True
    assert result["restored_from"] == "last_build_ok"

    # The target is back to the compile-green state, never the broken edit.
    assert fake.read_text(encoding="utf-8") == last_ok

    # The lost progress is retrievable, byte-identical, and OUTSIDE the tree.
    preserved = Path(result["preserved_path"])
    assert preserved.exists(), "the veto must leave the progress retrievable"
    assert preserved.read_text(encoding="utf-8") == broken
    assert preserved.parent != fake.parent
    assert Path(tmp_path) not in preserved.parents

    # _best_content stays build-verified only: compile()'s regression
    # auto-restore writes it back to the file, so a broken snapshot here
    # would later overwrite the good content on disk.
    assert tt._best_content is None

    # The failed edit still counts toward the fail streak.
    assert tt._consecutive_compile_fail == 1
    assert state.consecutive_compile_fail == 1

    # The entry state IS the verified content here: nothing else was dropped.
    assert "entry_state_path" not in result


def test_veto_keeps_the_unverified_entry_state_retrievable(
        monkeypatch, tmp_path):
    """An edit accepted without a build check must not vanish with the veto.

    Review 6213767495: ``file_replace_lines(build_check=False)`` writes
    unverified content on disk and leaves ``_last_build_ok_content`` where it
    was. The next edit starts from that unverified content; when it trips the
    veto, restoring the verified content dropped it without a snapshot.
    """
    last_ok = _pad(TWO_SORRY)
    # Unverified edit made since the last verified build: a probe line.
    unverified = last_ok.replace("-- comment line 49\n",
                                 "-- comment line 49 PROBE\n")
    broken = unverified.replace("  sorry\n  sorry", "  exact foo\n  sorry")
    fake, state, tt = _tools_on_disk(tmp_path, broken)
    tt._last_build_ok_content = last_ok
    _patch_verifier(monkeypatch, _fail_verifier_factory())

    result = tt._build_check_or_revert(original_content=unverified,
                                       operation="test")

    # D13 holds: the target is the verified content, never the unverified one.
    assert result["restored_from"] == "last_build_ok"
    assert fake.read_text(encoding="utf-8") == last_ok
    # Nothing is lost: the rejected edit AND the entry state are retrievable.
    preserved = Path(result["preserved_path"])
    assert preserved.read_text(encoding="utf-8") == broken
    entry = Path(result["entry_state_path"])
    assert entry.read_text(encoding="utf-8") == unverified
    assert entry.parent == preserved.parent
    assert Path(tmp_path) not in entry.parents
    assert result["entry_state_path"] in result["error"]


def test_veto_falls_back_to_entry_state_without_verified_content(
        monkeypatch, tmp_path):
    """No verified snapshot known yet -> restore the entry state, not the bad edit."""
    original = _pad(TWO_SORRY)
    fake, state, tt = _tools_on_disk(tmp_path, original)
    assert tt._last_build_ok_content is None

    broken = _pad(ONE_SORRY_BROKEN)
    fake.write_text(broken, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())

    result = tt._build_check_or_revert(original_content=original,
                                       operation="test")

    assert result is not None
    assert result["reverted"] is True
    assert result["restored_from"] == "entry_state"
    assert fake.read_text(encoding="utf-8") == original
    assert Path(result["preserved_path"]).read_text(encoding="utf-8") == broken
    assert tt._best_content is None


def test_no_veto_when_sorry_count_did_not_drop(monkeypatch, tmp_path):
    """Same sorry count + non-sorry error -> hard revert, no snapshot branch."""
    original = _pad(TWO_SORRY)
    fake, state, tt = _tools_on_disk(tmp_path, original)

    # Still two sorries, and an invalid tactic added on top.
    same_count_broken = _pad(
        "theorem t : True := by\n  exact foo\n  sorry\n  sorry\n")
    fake.write_text(same_count_broken, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())

    result = tt._build_check_or_revert(original_content=original,
                                       operation="test")

    assert result is not None
    assert result["reverted"] is True
    assert "preserved_path" not in result
    assert "sorry_progress" not in result
    assert fake.read_text(encoding="utf-8") == original
    assert tt._consecutive_compile_fail == 1


def test_veto_result_carries_actionable_message(monkeypatch, tmp_path):
    """The agent must be told where its progress went and why the edit was undone."""
    original = _pad(TWO_SORRY)
    fake, state, tt = _tools_on_disk(tmp_path, original)

    broken = _pad(ONE_SORRY_BROKEN)
    fake.write_text(broken, encoding="utf-8")
    _patch_verifier(monkeypatch, _fail_verifier_factory())

    result = tt._build_check_or_revert(original_content=original,
                                       operation="test")

    error = result["error"]
    assert "non-sorry errors" in error
    assert "2->1" in error
    assert result["preserved_path"] in error
    assert "keep the build green" in error
    assert result["errors"], "the non-sorry errors must be surfaced"


def test_unverified_probe_edit_survives_the_veto(monkeypatch, tmp_path):
    """The review's exact sequence, through ``file_replace_lines``.

    A build-verified edit, then a probe accepted WITHOUT a build check, then
    an edit that lowers the sorry count and breaks the build: the veto used
    to restore the verified content and leave no trace of the probe.
    """
    original = _pad(TWO_SORRY)
    fake, state, tt = _tools_on_disk(tmp_path, original)

    _patch_verifier(monkeypatch, _pass_verifier_factory())
    verified = json.loads(tt.file_replace_lines(52, 52, "  sorry"))
    assert verified["build_check"] == "passed"

    probe = json.loads(tt.file_replace_lines(
        50, 50, "-- comment line 49 PROBE", build_check=False))
    assert probe["build_check"] == "skipped"

    _patch_verifier(monkeypatch, _fail_verifier_factory())
    veto = json.loads(tt.file_replace_lines(
        52, 53, "  exact foo\n  sorry"))

    assert veto["restored_from"] == "last_build_ok"
    # The target is the build-verified content.
    assert fake.read_text(encoding="utf-8") == original
    # Both the rejected edit and the unverified probe are retrievable.
    probed = original.replace("-- comment line 49\n",
                              "-- comment line 49 PROBE\n")
    rejected = probed.replace("  sorry\n  sorry", "  exact foo\n  sorry")
    assert Path(veto["preserved_path"]).read_text(
        encoding="utf-8") == rejected
    assert Path(veto["entry_state_path"]).read_text(
        encoding="utf-8") == probed
