"""Hermetic tests for the LeanRunner subprocess backend."""

import subprocess
import sys
from pathlib import Path

import pytest

LEAN_DIR = Path(__file__).resolve().parents[2]
if str(LEAN_DIR) not in sys.path:
    sys.path.insert(0, str(LEAN_DIR))

import lean_runner as lr  # noqa: E402


def _lake_project(tmp_path: Path) -> Path:
    project = tmp_path / "mathlib_project"
    project.mkdir()
    (project / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    return project


def test_project_subprocess_uses_lake_stdin(tmp_path, monkeypatch):
    project = _lake_project(tmp_path)
    calls = []

    def fake_run(command, **kwargs):
        calls.append((command, kwargs))
        return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

    monkeypatch.setattr(lr.subprocess, "run", fake_run)

    runner = lr.LeanRunner(
        lean_path="lean",
        backend="subprocess",
        project_dir=str(project),
    )
    result = runner.run("import Mathlib.Tactic.Ring\nexample : 1 = 1 := by rfl")

    assert result.success is True
    assert calls == [
        (
            ["lake", "env", "lean", "--stdin"],
            {
                "input": "import Mathlib.Tactic.Ring\nexample : 1 = 1 := by rfl",
                "capture_output": True,
                "text": True,
                "encoding": "utf-8",
                "errors": "replace",
                "timeout": 30,
                "cwd": project.resolve(),
            },
        )
    ]
    assert runner._temp_dir is None


def test_project_subprocess_reports_stdin_error_without_temp_path(tmp_path, monkeypatch):
    project = _lake_project(tmp_path)

    def fake_run(command, **kwargs):
        return subprocess.CompletedProcess(
            command,
            1,
            stdout="<stdin>:2:0: error: unsolved goals\n",
            stderr="",
        )

    monkeypatch.setattr(lr.subprocess, "run", fake_run)
    runner = lr.LeanRunner(
        lean_path="lean",
        backend="subprocess",
        project_dir=str(project),
    )

    result = runner.run("example : False := by simp")

    assert result.success is False
    assert "<stdin>:2:0: error: unsolved goals" in result.errors
    assert "lean_runner_" not in result.errors


def test_subprocess_without_project_preserves_file_execution(tmp_path, monkeypatch):
    temp_dir = tmp_path / "standalone"
    calls = []

    def fake_mkdtemp(prefix):
        assert prefix == "lean_runner_"
        temp_dir.mkdir()
        return str(temp_dir)

    def fake_run(command, **kwargs):
        calls.append((command, kwargs))
        return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

    monkeypatch.setattr(lr.tempfile, "mkdtemp", fake_mkdtemp)
    monkeypatch.setattr(lr.subprocess, "run", fake_run)

    runner = lr.LeanRunner(lean_path="lean", backend="subprocess")
    result = runner.run("#eval 2 + 2", filename="Demo.lean")

    assert result.success is True
    assert calls[0][0] == ["lean", str(temp_dir / "Demo.lean")]
    assert calls[0][1]["input"] is None
    assert calls[0][1]["cwd"] == str(temp_dir)
    assert (temp_dir / "Demo.lean").read_text(encoding="utf-8") == "#eval 2 + 2"


def test_project_dir_must_be_a_lake_project(tmp_path):
    with pytest.raises(FileNotFoundError, match="Lake project not found"):
        lr.LeanRunner(
            lean_path="lean",
            backend="subprocess",
            project_dir=str(tmp_path),
        )


def test_proof_verifier_forwards_project_dir(tmp_path, monkeypatch):
    project = _lake_project(tmp_path)
    captured = {}

    class FakeRunner:
        backend = lr.Backend.SUBPROCESS

        def __init__(self, **kwargs):
            captured.update(kwargs)

    monkeypatch.setattr(lr, "LeanRunner", FakeRunner)

    verifier = lr.ProofVerifier(
        backend="subprocess",
        timeout=17,
        project_dir=str(project),
    )

    assert verifier.available is True
    assert captured == {
        "backend": "subprocess",
        "timeout": 17,
        "project_dir": str(project),
    }
