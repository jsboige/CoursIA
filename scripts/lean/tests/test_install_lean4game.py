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
    # Sous Windows, which rend l'extension en majuscules (lake.EXE) : comparer par Path.
    assert Path(shutil.which("lake") or "") == lake


def test_path_unchanged_without_elan(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, empty_path: None
) -> None:
    """Sans elan installe, le PATH reste tel quel."""
    monkeypatch.setenv("ELAN_HOME", str(tmp_path / "absent"))
    before = os.environ["PATH"]
    install_lean4game.add_elan_to_path()
    assert os.environ["PATH"] == before


def test_resolve_executable_resolves_npm_shim(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """npm est resolu par le PATH (npm.CMD sous Windows) ; le reste des arguments suit."""
    npm = tmp_path / ("npm.cmd" if os.name == "nt" else "npm")
    npm.write_text("")
    npm.chmod(0o755)
    monkeypatch.setenv("PATH", str(tmp_path))
    resolved = install_lean4game.resolve_executable(["npm", "install", "--no-audit"])
    assert Path(resolved[0]) == npm
    assert resolved[1:] == ["install", "--no-audit"]


def test_resolve_executable_leaves_unknown_name(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Un nom introuvable n'est pas invente : la commande part telle quelle (l'echec le dira)."""
    monkeypatch.setenv("PATH", str(tmp_path))
    assert install_lean4game.resolve_executable(["outil-absent", "x"]) == [
        "outil-absent",
        "x",
    ]


def test_client_port_read_from_vite_log(tmp_path: Path) -> None:
    """Le port reel du client se lit dans la ligne Local, couleurs du terminal effacees."""
    journal = tmp_path / install_lean4game.CLIENT_LOG_NAME
    journal.write_text(
        "[client] Port 3000 is in use, trying another one...\n"
        "[client]   \x1b[1mLocal\x1b[22m:   \x1b[36mhttp://localhost:\x1b[1m3001\x1b[22m/\n",
        encoding="utf-8",
    )
    assert install_lean4game.client_port_from_log(tmp_path, 3000) == 3001


def test_client_port_default_when_log_silent(tmp_path: Path) -> None:
    """Sans ligne Local, le port demande est rendu (delai nul : pas d'attente)."""
    (tmp_path / install_lean4game.CLIENT_LOG_NAME).write_text(
        "(rien)\n", encoding="utf-8"
    )
    assert install_lean4game.client_port_from_log(tmp_path, 3000, timeout=0.0) == 3000
