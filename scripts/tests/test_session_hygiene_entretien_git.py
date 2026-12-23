"""L'entretien automatique de git, vu par l'organe d'hygiene de session (#25510).

Le cas fondateur (2026-12-22, clone principal d'ai-01) : un `maintenance.lock`
du 19 aout faisait sortir `git maintenance run --auto` en rc 0 sans un mot.
34 700 packs plus tard, un push prenait 18 minutes.

Le premier test rejoue ce silence avec un VRAI git : si une version de git se
met a denoncer elle-meme le verrou perime, il rougit et le constat devient
inutile.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import session_hygiene  # noqa: E402
import session_hygiene_entretien as shc  # noqa: E402

HEURE = 3600.0


def _git(*args: str, cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True,
                          text=True, encoding="utf-8", errors="replace", timeout=60)


@pytest.fixture
def depot(tmp_path: Path) -> Path:
    racine = tmp_path / "depot"
    racine.mkdir()
    assert _git("init", "-q", "-b", "main", cwd=racine).returncode == 0
    _git("config", "user.name", "t", cwd=racine)
    _git("config", "user.email", "t@example.invalid", cwd=racine)
    _git("config", "gc.autoDetach", "false", cwd=racine)
    for i in range(6):
        (racine / "f").write_text(f"{i}\n", encoding="utf-8")
        _git("add", "f", cwd=racine)
        assert _git("commit", "-qm", f"c{i}", cwd=racine).returncode == 0
        assert _git("repack", "-q", "-d", cwd=racine).returncode == 0
    assert _packs(racine) == 6
    # Le seuil vient APRES : `git commit` lance lui aussi l'entretien.
    _git("config", "gc.autoPackLimit", "3", cwd=racine)
    return racine


def _packs(racine: Path) -> int:
    return len(list((racine / ".git" / "objects" / "pack").glob("*.pack")))


def _poser_verrou(racine: Path, age_h: float, now: float) -> Path:
    verrou = racine / ".git" / "objects" / "maintenance.lock"
    verrou.touch()
    os.utime(verrou, (now - age_h * HEURE,) * 2)
    return verrou


def test_un_verrou_perime_rend_git_muet_et_l_organe_le_dit(depot: Path) -> None:
    now = 1_800_000_000.0
    verrou = _poser_verrou(depot, 125 * 24, now)
    passe = _git("maintenance", "run", "--auto", cwd=depot)
    assert (passe.returncode, passe.stdout, passe.stderr) == (0, "", "")
    assert _packs(depot) == 6, "git a entretenu malgre le verrou"

    [constat] = session_hygiene.check_entretien_git(depot, now=now)
    assert constat.level == shc.AMBER
    assert "125 jour(s)" in constat.detail and "6 pack(s)" in constat.detail
    assert constat.data["packs"] == 6

    verrou.unlink()
    assert _git("maintenance", "run", "--auto", cwd=depot).returncode == 0
    assert _packs(depot) == 1
    assert session_hygiene.check_entretien_git(depot, now=now)[0].level == shc.GREEN


def test_un_entretien_en_cours_n_est_pas_un_residu(depot: Path) -> None:
    now = 1_800_000_000.0
    _poser_verrou(depot, 0.5, now)
    assert session_hygiene.check_entretien_git(depot, now=now)[0].level == shc.GREEN


def test_la_mesure_vaut_aussi_depuis_un_worktree(depot: Path, tmp_path: Path) -> None:
    """Le verrou vit dans le depot COMMUN : un worktree doit le voir."""
    now = 1_800_000_000.0
    _poser_verrou(depot, 48, now)
    annexe = tmp_path / "annexe"
    assert _git("worktree", "add", "-q", "-b", "x", str(annexe), cwd=depot).returncode == 0
    [constat] = session_hygiene.check_entretien_git(annexe, now=now)
    assert constat.level == shc.AMBER and constat.data["packs"] == 6


def test_un_git_en_panne_n_est_pas_un_depot_sain(depot: Path, monkeypatch) -> None:
    """Sans cette branche, un `git rev-parse` en echec rendait un vert « 0 pack(s) »."""
    monkeypatch.setenv("GIT_DIR", str(depot / "absent"))
    [constat] = session_hygiene.check_entretien_git(depot)
    assert constat.level == shc.AMBER and constat.fix
    assert "non mesurable" in constat.detail and "rc=128" in constat.detail


@pytest.mark.parametrize("packs,age,niveau", [
    (50, None, shc.GREEN),
    (shc.PACKS_TROP_NOMBREUX - 1, None, shc.GREEN),
    (shc.PACKS_TROP_NOMBREUX, None, shc.AMBER),
    (3, shc.VERROU_ENTRETIEN_PERIME_H - 0.1, shc.GREEN),
    (3, shc.VERROU_ENTRETIEN_PERIME_H, shc.AMBER),
])
def test_les_bords_de_la_decision(packs: int, age: float | None, niveau: str) -> None:
    [constat] = shc.entretien_git_findings(
        shc.EntretienGitMesure(packs=packs, verrou="v", verrou_age_h=age))
    assert constat.level == niveau
    assert bool(constat.fix) == (niveau != shc.GREEN)
