"""Real Git pathname records for the Papermill metadata check (#28809)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))
from check_papermill_machine_paths import changed_notebooks, rename_sources  # noqa: E402


def git(*args: str) -> None:
    subprocess.run(["git", *args], check=True, capture_output=True)


@pytest.fixture
def repo(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    git("init", "--quiet")
    git("config", "user.name", "Fixture")
    git("config", "user.email", "fixture@example.org")
    git("config", "commit.gpgSign", "false")
    git("config", "core.quotePath", "true")
    git("config", "diff.renames", "true")
    return tmp_path


def commit(label: str) -> None:
    git("add", "-A")
    git("commit", "--quiet", "-m", label)


def test_changes_and_renames_in_a_mixed_diff(repo):
    old = "Créateur de mail personnalisé.ipynb"
    new = "Éditeur de mail personnalisé.ipynb"
    existing = "Exercice.ipynb"
    removed = "Ancien.ipynb"
    added = "Addition.ipynb"
    for name in [old, existing, removed]:
        (repo / name).write_text(json.dumps({"metadata": {"title": name}}))
    commit("base")
    (repo / old).rename(repo / new)
    (repo / existing).write_text('{"metadata": {"title": "Révision"}}', encoding="utf-8")
    (repo / removed).unlink()
    (repo / added).write_text('{"metadata": {"title": "Addition"}}')
    (repo / "mode d’emploi.md").write_text("Exercices", encoding="utf-8")
    commit("head")

    assert set(changed_notebooks("HEAD^", "HEAD")) == {new, existing, added, removed}
    assert rename_sources("HEAD^", "HEAD") == {new: old}
    assert changed_notebooks("HEAD", "HEAD") == []
    assert rename_sources("HEAD", "HEAD") == {}


@pytest.mark.skipif(os.name != "posix", reason="POSIX control characters in filenames")
def test_rename_preserves_whitespace_and_filesystem_bytes(repo):
    old = " essai\tA.ipynb"
    new = os.fsdecode(b" essai\r\nB-\xff.ipynb")
    (repo / old).write_text('{"metadata": {}}')
    commit("base")
    (repo / old).rename(repo / new)
    commit("head")

    assert changed_notebooks("HEAD^", "HEAD") == [new]
    assert rename_sources("HEAD^", "HEAD") == {new: old}


@pytest.mark.skipif(os.name != "posix", reason="POSIX byte filenames")
def test_cli_report_round_trips_a_non_utf8_name(repo):
    git("commit", "--quiet", "--allow-empty", "-m", "base")
    name = os.fsdecode(b"exercice-\xff.ipynb")
    example = {"metadata": {"papermill": {"input_path": "/example/cours.ipynb"}}}
    (repo / name).write_text(json.dumps(example), encoding="utf-8")
    commit("head")

    result = subprocess.run(
        [sys.executable, str(CI_DIR / "check_papermill_machine_paths.py"),
         "--base-ref", "HEAD^", "--json"],
        capture_output=True,
        encoding="utf-8",
    )
    assert result.returncode == 1
    report = json.loads(next(line for line in result.stdout.splitlines() if line.startswith("{")))
    assert report == {"changed": 1, "introduced": [
        {"file": name, "base": 0, "head": 1, "new": ["input_path: /example/cours.ipynb"]},
    ]}
