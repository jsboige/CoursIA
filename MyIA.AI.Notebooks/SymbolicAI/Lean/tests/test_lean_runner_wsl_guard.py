"""Regression tests for the WSL guard of the organ `lean_runner.py`.

Founder case, measured 2026-12-29 on `myia-ai-01`: the default lake
`~/lean-projects/notebook_context` does not exist on that seat (and rule
#16181 forbids that stub). The `cd` failed, `lean` never ran, stdout stayed
empty — and the parser, which only reads stdout, returned `success=True`. A
proof that never ran must not read as a proof.

The counter-proof is part of the same file: `lean --json` emits NOTHING when
a proof compiles silently, so the guard must key on the process exit code,
never on an empty stdout — otherwise every successful proof would be turned
into a failure.

These tests live under `SymbolicAI/Lean/tests/` (a pytest target of
`scripts-tests.yml`): the sibling `SymbolicAI/Lean/scripts/tests/` carries a
`CI-EXCLUDED` marker, and growing an excluded population trips the cliquet
of `check_testpaths_coverage.py`.
"""

import sys
from pathlib import Path
from unittest.mock import patch

LEAN_DIR = Path(__file__).resolve().parents[1]
if str(LEAN_DIR) not in sys.path:
    sys.path.insert(0, str(LEAN_DIR))

from lean_runner import Backend, LeanRunner  # noqa: E402


def _completed(stdout: str = "", stderr: str = "", returncode: int = 0):
    """Build a CompletedProcess for mocking `subprocess.run`."""
    import subprocess as _subprocess

    return _subprocess.CompletedProcess(
        args=["wsl"], returncode=returncode, stdout=stdout, stderr=stderr
    )


def _make_runner_with_wsl():
    """Construct a LeanRunner pinned to the WSL backend without running
    the WSL availability check (which would slow unit tests)."""
    runner = LeanRunner.__new__(LeanRunner)
    runner.timeout = 30
    runner.backend = Backend.WSL
    runner.wsl_project_dir = "~/lean-projects/notebook_context"
    runner._temp_dir = None
    runner._wsl_kernel = None
    runner._leandojo_repo = None
    return runner


def test_run_wsl_missing_lake_project_fails_instead_of_reporting_success():
    runner = _make_runner_with_wsl()
    stderr = "LEANRUNNER_WSL_LAKE_MISSING: ~/lean-projects/notebook_context\n"
    with patch("lean_runner.subprocess.run", return_value=_completed(stderr=stderr, returncode=3)):
        result = runner.run("theorem t : True := trivial")

    assert result.success is False
    assert result.exit_code == -1
    assert "Lac Lean introuvable" in result.errors
    assert "notebook_context" in result.errors


def test_run_wsl_silent_successful_compilation_stays_successful():
    """Counter-proof of the guard above: `lean --json` emits NOTHING when a
    proof compiles silently (measured 2026-12-29: `theorem t1 : 2 + 2 = 4
    := by omega` yields an empty stdout with rc 0). The guard must key on
    the process exit code, never on an empty stdout — otherwise every
    successful proof would be turned into a failure."""
    runner = _make_runner_with_wsl()
    with patch("lean_runner.subprocess.run", return_value=_completed(stdout="", returncode=0)):
        result = runner.run("theorem t1 : 2 + 2 = 4 := by omega")

    assert result.success is True
    assert result.errors == ""
    assert result.exit_code == 0
