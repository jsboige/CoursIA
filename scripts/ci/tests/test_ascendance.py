"""Le tirage de l'ascendance (#25510) survit a une panne de reseau passagere."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "ascendance.sh"
BASH = shutil.which("bash")
pytestmark = pytest.mark.skipif(BASH is None, reason="bash absent")


def _git(depot: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(depot), *args], check=True, capture_output=True,
                          text=True, encoding="utf-8").stdout.strip()


@pytest.fixture()
def clone(tmp_path: Path) -> Path:
    """Un clone de profondeur 1 d'une source a trois commits, plus une branche etrangere."""
    source = tmp_path / "source"
    source.mkdir()
    _git(source, "init", "-q", "-b", "main")
    for cle, valeur in (("user.email", "t@example.invalid"), ("user.name", "t"),
                        ("uploadpack.allowFilter", "true"),
                        ("uploadpack.allowAnySHA1InWant", "true")):
        _git(source, "config", cle, valeur)
    for i in range(3):
        _git(source, "commit", "-q", "--allow-empty", "-m", f"c{i}")
    _git(source, "branch", "etrangere")
    depot = tmp_path / "clone"
    _git(tmp_path, "clone", "-q", "--depth=1", "--single-branch", source.as_uri(), str(depot))
    return depot


def _jouer(clone: Path, tmp_path: Path, pannes: int) -> subprocess.CompletedProcess:
    """Joue le script avec un `git` dont les `pannes` premiers `fetch` echouent."""
    faux = tmp_path / "bin"
    faux.mkdir()
    compteur = tmp_path / "compteur"
    vrai = Path(shutil.which("git")).as_posix()
    (faux / "git").write_text(
        "#!/bin/sh\n"
        'if [ "$1" = fetch ]; then\n'
        f'  echo x >> "{compteur.as_posix()}"\n'
        f'  if [ "$(wc -l < "{compteur.as_posix()}")" -le {pannes} ]; then exit 128; fi\n'
        "fi\n"
        f'exec "{vrai}" "$@"\n', encoding="utf-8", newline="\n")
    (faux / "git").chmod(0o755)
    env = {**os.environ, "GITHUB_SHA": _git(clone, "rev-parse", "HEAD"),
           "PATH": f"{faux}{os.pathsep}{os.environ['PATH']}", "ASCENDANCE_PAUSE_S": "0"}
    return subprocess.run([BASH, str(SCRIPT)], cwd=clone, env=env, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")


@pytest.mark.parametrize("pannes", [0, 1, 2])
def test_l_ascendance_est_tiree_malgre_les_pannes(clone, tmp_path, pannes) -> None:
    assert _git(clone, "rev-list", "--count", "HEAD") == "1", "temoin : clone superficiel"
    res = _jouer(clone, tmp_path, pannes)
    assert res.returncode == 0, res.stderr
    assert _git(clone, "rev-list", "--count", "origin/tete") == "3"
    assert _git(clone, "rev-list", "--count", "origin/main") == "3"
    assert "etrangere" not in _git(clone, "for-each-ref"), "aucune autre branche"
    assert res.stdout.count("::warning::") == pannes


def test_une_panne_durable_rougit_et_se_nomme(clone, tmp_path) -> None:
    res = _jouer(clone, tmp_path, pannes=9)
    assert res.returncode == 1
    assert "panne de reseau du runner" in res.stdout
