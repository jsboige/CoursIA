"""Recherche d'elan par ``install_lean4game`` quand le shell ne le voit pas."""

import os
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import install_lean4game  # noqa: E402

LAKE = "lake.exe" if os.name == "nt" else "lake"


@pytest.fixture
def empty_path(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """PATH reduit a un dossier vide, donc sans elan."""
    empty = tmp_path / "vide"
    empty.mkdir()
    monkeypatch.setenv("PATH", str(empty))


@pytest.mark.parametrize("elan_home_set", [True, False])
def test_lake_found_outside_path(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, empty_path: None, elan_home_set: bool
) -> None:
    """lake est trouve par ELAN_HOME, ou a defaut dans ~/.elan."""
    lake = tmp_path / ".elan" / "bin" / LAKE
    lake.parent.mkdir(parents=True)
    lake.write_text("")
    lake.chmod(0o755)
    monkeypatch.setattr(Path, "home", lambda: tmp_path / ("ailleurs" if elan_home_set else ""))
    if elan_home_set:
        monkeypatch.setenv("ELAN_HOME", str(tmp_path / ".elan"))
    else:
        monkeypatch.delenv("ELAN_HOME", raising=False)

    assert shutil.which("lake") is None
    install_lean4game.add_elan_to_path()
    assert shutil.which("lake") == str(lake)


def test_path_unchanged_without_elan(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, empty_path: None
) -> None:
    """Sans elan installe, le PATH reste tel quel."""
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "absent"))
    before = os.environ["PATH"]
    install_lean4game.add_elan_to_path()
    assert os.environ["PATH"] == before
