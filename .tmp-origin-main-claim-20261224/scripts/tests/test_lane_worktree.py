"""Tests d'intégration de l'attribution de lane à la création d'un worktree."""
from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

import pytest


REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT = REPO_ROOT / "scripts" / "coordination" / "lane_worktree.py"
sys.path.insert(0, str(REPO_ROOT / "scripts" / "audit"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import census_worktree_farm  # noqa: E402
import prune_merged_worktrees  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", *args],
        cwd=repo,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return result.stdout.strip()


def _repository(tmp_path: Path, *, tracked_owner: str | None = None) -> Path:
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, "config", "user.name", "Worktree Test")
    _git(repo, "config", "user.email", "worktree-test@example.invalid")
    shutil.copyfile(REPO_ROOT / ".gitignore", repo / ".gitignore")
    (repo / "tracked.txt").write_text("base\n", encoding="utf-8")
    if tracked_owner is not None:
        (repo / ".lane-owner").write_text(tracked_owner, encoding="utf-8")
        _git(repo, "add", "-f", ".lane-owner")
    _git(repo, "add", ".")
    _git(repo, "commit", "-q", "-m", "initial")
    return repo


def _run_add(
    repo: Path, path: Path, lane: str, *extra: str
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), "add", str(path), "HEAD", "--lane", lane, *extra],
        cwd=repo,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


def test_add_creates_marker_read_by_both_worktree_organs(tmp_path: Path) -> None:
    repo = _repository(tmp_path)
    target = tmp_path / "created"

    result = _run_add(
        repo, target, "myia-po-2026:CoursIA-3", "-b", "feature/owner-test"
    )

    assert result.returncode == 0, result.stderr
    assert (target / ".lane-owner").read_text(encoding="utf-8") == (
        "myia-po-2026:CoursIA-3\n"
    )
    assert _git(target, "check-ignore", "--no-index", ".lane-owner") == ".lane-owner"
    assert census_worktree_farm.read_lane_owner(str(target)) == "myia-po-2026:CoursIA-3"
    assert prune_merged_worktrees.read_lane_owner(str(target)) == (
        "myia-po-2026:CoursIA-3"
    )
    assert _git(repo, "branch", "--show-current") == "main"


@pytest.mark.parametrize(
    "lane",
    [
        "",
        "machine",
        ":workspace",
        "machine:",
        "machine:workspace:extra",
        "machine:space work",
        "machine:workspace\nother",
    ],
)
def test_malformed_lane_is_refused_without_creating_worktree(
    tmp_path: Path, lane: str
) -> None:
    repo = _repository(tmp_path)
    target = tmp_path / "not-created"

    result = _run_add(repo, target, lane)

    assert result.returncode == 2
    assert "lane malformée" in result.stderr
    assert not target.exists()
    assert str(target) not in _git(repo, "worktree", "list", "--porcelain")


def test_existing_path_is_refused_without_changing_contents_or_registering_worktree(
    tmp_path: Path,
) -> None:
    repo = _repository(tmp_path)
    target = tmp_path / "existing"
    target.mkdir()
    sentinel = target / "keep.txt"
    sentinel.write_text("preserve me\n", encoding="utf-8")

    result = _run_add(repo, target, "myia-po-2026:CoursIA-3")

    assert result.returncode == 2
    assert "chemin existe déjà" in result.stderr
    assert sentinel.read_text(encoding="utf-8") == "preserve me\n"
    assert str(target) not in _git(repo, "worktree", "list", "--porcelain")


def test_existing_lane_owner_file_is_not_overwritten(tmp_path: Path) -> None:
    repo = _repository(tmp_path, tracked_owner="tracked content\n")
    target = tmp_path / "tracked-marker"

    result = _run_add(repo, target, "myia-po-2026:CoursIA-3")

    assert result.returncode == 2
    assert "référence contient déjà" in result.stderr
    assert not target.exists()
    assert str(target) not in _git(repo, "worktree", "list", "--porcelain")
    assert _git(repo, "show", "HEAD:.lane-owner") == "tracked content"
