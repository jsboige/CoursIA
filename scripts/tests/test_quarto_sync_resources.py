"""Prove the resource sync keeps a scoped-rendered site current.

A modified linked ``.lean`` and an added ``.png`` must land in ``_site``
with their new content without a full render; the witness without the
copy keeps the old version / lacks the file, which is the reserve raised
on PR #34283. Uses a real temporary git repository.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import quarto_sync_resources as qsr


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=repo, check=True, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    ).stdout.strip()


@pytest.fixture()
def repo(tmp_path: Path) -> Path:
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "test@example.com")
    _git(tmp_path, "config", "user.name", "Test")
    _git(tmp_path, "config", "commit.gpgsign", "false")
    return tmp_path


def _commit(repo: Path, message: str) -> str:
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", message)
    return _git(repo, "rev-parse", "HEAD")


def test_modified_lean_and_added_png_land_in_site_with_new_content(repo: Path) -> None:
    lean = repo / "SocialChoice" / "Arrow.lean"
    lean.parent.mkdir(parents=True)
    lean.write_text("theorem old : True := trivial\n", encoding="utf-8")
    (repo / "README.md").write_text("# Index\n", encoding="utf-8")
    base = _commit(repo, "base")

    lean.write_text("theorem new : True := trivial\n", encoding="utf-8")
    png = repo / "figures" / "plot.png"
    png.parent.mkdir()
    png.write_bytes(b"\x89PNG-new")
    head = _commit(repo, "delta")

    # Cached site still holds the base version (witness: no sync).
    site = repo / "_site"
    (site / "SocialChoice").mkdir(parents=True)
    (site / "SocialChoice" / "Arrow.lean").write_text(
        "theorem old : True := trivial\n", encoding="utf-8"
    )
    assert not (site / "figures" / "plot.png").exists()

    copied = qsr.sync_resources(base, head, repo, site)

    assert copied == [
        "SocialChoice/Arrow.lean",
        "figures/plot.png",
    ]
    assert (site / "SocialChoice" / "Arrow.lean").read_text(encoding="utf-8") == (
        "theorem new : True := trivial\n"
    )
    assert (site / "figures" / "plot.png").read_bytes() == b"\x89PNG-new"


def test_render_documents_and_slides_are_not_copied(repo: Path) -> None:
    (repo / "page.md").write_text("old\n", encoding="utf-8")
    (repo / "slides" / "deck.md").parent.mkdir(parents=True)
    (repo / "slides" / "deck.md").write_text("old\n", encoding="utf-8")
    base = _commit(repo, "base")
    (repo / "page.md").write_text("new\n", encoding="utf-8")
    (repo / "slides" / "deck.md").write_text("new\n", encoding="utf-8")
    head = _commit(repo, "delta")

    site = repo / "_site"
    site.mkdir()
    assert qsr.sync_resources(base, head, repo, site) == []
    assert not (site / "page.md").exists()


def test_missing_delta_file_fails_loudly(repo: Path) -> None:
    (repo / "a.txt").write_text("one\n", encoding="utf-8")
    base = _commit(repo, "base")
    (repo / "a.txt").write_text("two\n", encoding="utf-8")
    head = _commit(repo, "delta")
    (repo / "a.txt").unlink()  # checkout no longer holds the file

    with pytest.raises(FileNotFoundError):
        qsr.sync_resources(base, head, repo, repo / "_site")
