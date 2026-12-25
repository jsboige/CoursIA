"""Le backend natif doit refuser les preuves contenant un sorry."""

import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lean_runner import LeanRunner  # noqa: E402


@pytest.mark.parametrize("opening, closing", [("'", "'"), ("`", "`"), ("‘", "’")])
def test_avertissement_sorry_est_un_echec(monkeypatch, tmp_path, opening, closing):
    warning = f"Main.lean:1:8: warning: declaration uses {opening}sorry{closing}"
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *args, **kwargs: SimpleNamespace(stdout=warning, stderr="", returncode=0),
    )
    runner = LeanRunner(lean_path="lean", backend="subprocess")
    runner._temp_dir = str(tmp_path)

    result = runner.run("theorem t : False := by sorry")

    assert not result.success
    assert result.exit_code == 1
    assert "sorry" in result.errors


def test_avertissement_ordinaire_reste_non_fatal(monkeypatch, tmp_path):
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *args, **kwargs: SimpleNamespace(
            stdout="Main.lean:1:1: warning: unused variable", stderr="", returncode=0
        ),
    )
    runner = LeanRunner(lean_path="lean", backend="subprocess")
    runner._temp_dir = str(tmp_path)

    assert runner.run("theorem t : True := by trivial").success


def test_sortie_compilateur_non_nulle_est_un_echec(monkeypatch, tmp_path):
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda *args, **kwargs: SimpleNamespace(stdout="", stderr="failure", returncode=2),
    )
    runner = LeanRunner(lean_path="lean", backend="subprocess")
    runner._temp_dir = str(tmp_path)

    result = runner.run("theorem t : True := by trivial")

    assert not result.success
    assert result.exit_code == 1
