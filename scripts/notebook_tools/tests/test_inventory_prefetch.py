"""Tests du prefetch groupe des blobs de l'inventaire (#32221).

Sur un clone PARTIEL (`blob:none`), `git cat-file --batch` demande au
distant chaque blob manquant **un par un** : une requete HTTP par carnet.
Mesure du 2026-12-15 : 40 blobs = 41 s et 40 requetes ; la jambe de CI
`Naming canon advisory` depasse alors son plafond de 1800 s sur 2 615
carnets, pour une mesure qui prend 10 s sur un clone complet.

`git fetch --stdin` accepte une liste d'OIDs et les rapatrie dans UN
pack : 200 OIDs = 5 s, puis la lecture est locale.

Ces tests couvrent le mecanisme (UNE requete, tous les OIDs) et les
garde-fous (depot complet -> aucun fetch ; fetch refuse -> la mesure
continue).
"""

import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import inventory_notebook_names as organ  # noqa: E402


def _repo(tmp_path: Path) -> Path:
    """Petit depot git reel (deux commits, deux fichiers)."""
    repo = tmp_path / "repo"
    repo.mkdir()
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "user.email", "t@example.com"], check=True)
    subprocess.run(["git", "-C", str(repo), "config", "user.name", "Test"], check=True)
    (repo / "a.ipynb").write_text('{"cells": []}\n', encoding="utf-8")
    (repo / "b.txt").write_text("x\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(repo), "add", "-A"], check=True)
    subprocess.run(["git", "-C", str(repo), "commit", "-q", "-m", "init"], check=True)
    return repo


def test_les_oids_viennent_de_la_revision_lue(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    monkeypatch.chdir(repo)
    oids = organ._oids_at("HEAD", ["a.ipynb"])
    attendu = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "HEAD:a.ipynb"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=True).stdout.strip()
    assert oids == [attendu]


def test_un_seul_chemin_non_demande_est_ignore(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    monkeypatch.chdir(repo)
    assert organ._oids_at("HEAD", ["b.txt"]) != []
    assert organ._oids_at("HEAD", ["absent.ipynb"]) == []


def test_le_prefetch_passe_tous_les_oids_en_une_requete(monkeypatch):
    appels = []

    class _Faux:
        returncode = 0
        stdout = ""
        stderr = ""

    def _run(args, **kwargs):
        appels.append(args)
        return _Faux()

    monkeypatch.setattr(organ.subprocess, "run", _run)
    n = organ._prefetch_objects(["aaa", "bbb", "ccc"])
    assert n == 3
    assert len(appels) == 1, "le prefetch doit issuing UNE requete"
    assert "--stdin" in appels[0]
    assert appels[0][0] == "git"


def test_un_fetch_refuse_ne_casse_pas_la_mesure(monkeypatch):
    class _Faux:
        returncode = 1
        stdout = ""
        stderr = "refuse"

    monkeypatch.setattr(organ.subprocess, "run", lambda *a, **k: _Faux())
    assert organ._prefetch_objects(["aaa"]) == 0


def test_un_clone_partiel_pose_par_le_workflow_est_reconnu(tmp_path, monkeypatch):
    # La jambe CI pose `remote.origin.promisor=true` SANS
    # `extensions.partialClone` (mesure du 2026-12-15) : c'est ce depot-la
    # qu'il faut savoir detecter.
    repo = _repo(tmp_path)
    subprocess.run(["git", "-C", str(repo), "config", "remote.origin.promisor", "true"], check=True)
    monkeypatch.chdir(repo)
    assert organ._partial_clone_remote() == "origin"


def test_un_depot_complet_nest_pas_un_clone_partiel(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    monkeypatch.chdir(repo)
    assert organ._partial_clone_remote() == ""


def test_un_depot_complet_ne_declenche_aucun_fetch(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    monkeypatch.chdir(repo)
    appele = {"n": 0}
    reel = subprocess.run

    def _run(args, **kwargs):
        if "fetch" in args:
            appele["n"] += 1
            raise AssertionError("aucun fetch ne doit partir d'un depot complet")
        return reel(args, **kwargs)

    monkeypatch.setattr(organ.subprocess, "run", _run)
    assert organ._prefetch_for_ref("HEAD", ["a.ipynb"]) == 0
    assert appele["n"] == 0


def test_le_prefetch_peut_etre_desactive_par_l_environnement(tmp_path, monkeypatch):
    repo = _repo(tmp_path)
    monkeypatch.chdir(repo)
    monkeypatch.setenv(organ.PREFETCH_ENV, "0")
    reel = subprocess.run

    def _run(args, **kwargs):
        if "fetch" in args:
            raise AssertionError("le prefetch desactive ne doit rien lancer")
        return reel(args, **kwargs)

    monkeypatch.setattr(organ.subprocess, "run", _run)
    assert organ._prefetch_for_ref("HEAD", ["a.ipynb"]) == 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-v"]))
