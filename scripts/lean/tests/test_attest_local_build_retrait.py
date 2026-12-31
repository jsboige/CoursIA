"""Tests du RETRAIT des worktrees par `scripts/lean/attest_local_build.py`.

Le 31/12, l'organe a trouve a son propre chemin un worktree pose a la main,
dont le `.lake/packages` etait une jonction. `git worktree remove` a suivi le
lien, puis celui qu'il contenait, et a vide le cache Mathlib partage par les
projets Lean du poste.

Quatre regles sont tenues ici :
- un lien est reconnu comme un lien, jonction NTFS comprise ;
- tout retrait detache les liens d'abord, et leur cible survit ;
- un worktree qui porte le travail de quelqu'un n'est pas retire ;
- l'organe ne pose pas ses worktrees sous le nom que les lanes emploient.

De vrais depots git et de vrais liens sous `tmp_path`. Aucun lake, aucun reseau.
"""

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as organ  # noqa: E402


def _git(cwd: Path, *args: str) -> None:
    proc = subprocess.run(
        ["git", "-C", str(cwd), "-c", "user.email=tests@example.invalid",
         "-c", "user.name=tests", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 0, (proc.stderr or proc.stdout).strip()


@pytest.fixture
def lac(tmp_path, monkeypatch):
    """Un worktree lie dont `.lake/packages` mene, de lien en lien, au cache.

    La chaine est celle du poste : `packages` relie le dossier du clone
    principal, ou `mathlib` relie lui-meme le cache partage.
    """
    clone = tmp_path / "clone"
    clone.mkdir()
    _git(clone, "init")
    (clone / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    (clone / "Lac.lean").write_text("-- lac\n", encoding="utf-8")
    _git(clone, "add", ".")
    _git(clone, "commit", "-m", "init")
    monkeypatch.setattr(organ, "REPO_ROOT", clone)

    partage = tmp_path / "partage" / "mathlib"
    partage.mkdir(parents=True)
    (partage / "Mathlib.olean").write_text("olean", encoding="utf-8")
    paquets = tmp_path / "paquets"
    (paquets / "batteries").mkdir(parents=True)
    (paquets / "batteries" / "Batteries.olean").write_text("olean", encoding="utf-8")
    organ._make_junction(paquets / "mathlib", partage)

    worktree = tmp_path / "at-1"
    _git(clone, "worktree", "add", "--detach", str(worktree), "HEAD")
    organ._make_junction(worktree / ".lake" / "packages", paquets)
    return worktree


def _cache_intact(worktree: Path) -> bool:
    racine = worktree.parent
    return (racine / "partage" / "mathlib" / "Mathlib.olean").is_file() and (
        racine / "paquets" / "batteries" / "Batteries.olean"
    ).is_file()


def test_un_lien_est_reconnu_et_un_dossier_ne_l_est_pas(tmp_path):
    cible = tmp_path / "cible"
    cible.mkdir()
    lien = tmp_path / "lien"
    organ._make_junction(lien, cible)
    assert organ._is_junction(lien)
    assert not organ._is_junction(cible)
    assert not organ._is_junction(tmp_path / "absent")


@pytest.mark.parametrize("retrait", ["_clear_stale_worktree", "cleanup_worktree"])
def test_le_retrait_ne_touche_pas_la_cible_des_liens(lac, retrait):
    getattr(organ, retrait)(lac)
    assert not lac.exists()
    assert _cache_intact(lac)


def test_seul_le_premier_lien_est_detache(lac):
    """Le parcours s'arrete au lien : il ne detache rien derriere lui."""
    assert organ._unlink_links(lac) == [str(lac / ".lake" / "packages")]
    assert organ._is_junction(lac.parent / "paquets" / "mathlib")


def test_une_modification_non_commitee_arrete_l_organe(lac):
    (lac / "Lac.lean").write_text("-- travail en cours\n", encoding="utf-8")
    with pytest.raises(organ.OrganError, match="travail en cours"):
        organ._clear_stale_worktree(lac)
    assert (lac / "Lac.lean").read_text(encoding="utf-8") == "-- travail en cours\n"
    assert _cache_intact(lac)


def test_un_worktree_de_branche_arrete_l_organe(lac):
    """L'organe ne cree que des worktrees detaches : une branche est a une lane."""
    _git(lac, "checkout", "-b", "feature/en-cours")
    with pytest.raises(organ.OrganError, match="feature/en-cours"):
        organ._clear_stale_worktree(lac)
    assert lac.is_dir() and _cache_intact(lac)


def test_un_dossier_etranger_arrete_l_organe(tmp_path):
    etranger = tmp_path / "at-2"
    etranger.mkdir()
    (etranger / "notes.txt").write_text("x", encoding="utf-8")
    with pytest.raises(organ.OrganError, match="autre chose"):
        organ._clear_stale_worktree(etranger)
    assert (etranger / "notes.txt").is_file()


def test_le_nom_n_est_pas_celui_des_worktrees_poses_a_la_main():
    assert organ._worktree_path(36172).name == "at-36172"
