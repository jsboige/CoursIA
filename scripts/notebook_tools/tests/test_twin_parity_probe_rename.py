#!/usr/bin/env python3
"""Contre-epreuve du renommage : le chemin seul perd le blob historique.

La sonde de joignabilite (#32699) est posee d'abord **restreinte au chemin**
du carnet, et ne retombe sur le parcours de tout l'historique que si le
chemin ne voit pas le blob. Ce repli n'est pas une precaution de style : il
est **necessaire**. Un carnet renomme ET modifie porte son ancien blob sous
l'**ancien** chemin -- la sonde du chemin courant ne le voit plus, alors que
le blob est parfaitement joignable depuis HEAD.

Ce test construit ce cas dans un depot **hors branche partagee** (un
`tmp_path` : aucune ecriture sur le depot du cours) et verifie les deux
moities :

- la sonde RESTREINTE AU CHEMIN courant ne voit **pas** le blob historique ;
- l'organe, lui, repond **juste** -- le repli global le retrouve.

Sans ce repli, l'organe declarerait le carnet orphelin : c'est le contrat de
verdicts qui serait casse.

Run:
    pytest scripts/notebook_tools/tests/test_twin_parity_probe_rename.py
"""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import check_twin_parity as ctp  # noqa: E402


def _git(cwd: Path, *args: str) -> str:
    r = subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True,
                       text=True, encoding="utf-8")
    return r.stdout.strip()


def _repo_renomme_et_modifie(tmp_path: Path) -> tuple[Path, str, str]:
    """Un carnet committe, puis renomme ET modifie (contenu identique)."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "t@t")
    _git(repo, "config", "user.name", "t")

    (repo / "nb.ipynb").write_text("v1\n", encoding="utf-8")
    _git(repo, "add", "nb.ipynb")
    _git(repo, "commit", "-qm", "v1")
    blob_v1 = _git(repo, "rev-parse", "HEAD:nb.ipynb")

    # Renommage ET modification : le contenu pedagogique ne bouge pas, le
    # blob, si. L'ancien blob reste joignable, sous l'ancien chemin.
    _git(repo, "mv", "nb.ipynb", "renomme.ipynb")
    (repo / "renomme.ipynb").write_text("v2\n", encoding="utf-8")
    _git(repo, "commit", "-qam", "renomme et modifie")
    blob_v2 = _git(repo, "rev-parse", "HEAD:renomme.ipynb")
    return repo, blob_v1, blob_v2


def test_le_chemin_seul_perd_le_blob_historique(tmp_path):
    """La sonde restreinte au chemin courant ne voit pas l'ancien blob."""
    repo, blob_v1, _ = _repo_renomme_et_modifie(tmp_path)

    sortie = _git(repo, "rev-list", "--objects", "--missing=print", "HEAD",
                  "--", "renomme.ipynb")
    assert blob_v1 not in sortie, (
        "le blob historique est redevenu visible par le chemin courant : "
        "la contre-epreuve ne prouve plus rien")

    # Le chemin ancien, lui, le voit -- c'est bien la que git le range.
    sortie_ancien = _git(repo, "rev-list", "--objects", "--missing=print", "HEAD",
                          "--", "nb.ipynb")
    assert blob_v1 in sortie_ancien


def test_le_repli_global_preserve_le_verdict(tmp_path):
    """L'organe repond juste : le repli global retrouve le blob historique."""
    repo, blob_v1, blob_v2 = _repo_renomme_et_modifie(tmp_path)

    assert ctp._blob_ancestor_in(repo, blob_v1, rel_path="renomme.ipynb"), (
        "le blob historique joignable a ete declare orphelin : le contrat de "
        "verdicts est casse")
    assert ctp._blob_ancestor_in(repo, blob_v2, rel_path="renomme.ipynb")
    assert not ctp._blob_ancestor_in(repo, "0" * 40, rel_path="renomme.ipynb")


def test_le_repli_global_est_bien_pose(tmp_path, monkeypatch):
    """Le repli est pose (et memorise) quand le chemin ne voit pas le blob."""
    repo, blob_v1, _ = _repo_renomme_et_modifie(tmp_path)
    appels: list[list[str]] = []
    vrai_run_git = ctp._run_git

    def faux_run_git(args, **kwargs):
        appels.append(list(args))
        return vrai_run_git(args, **kwargs)

    monkeypatch.setattr(ctp, "_run_git", faux_run_git)

    assert ctp._blob_ancestor_in(repo, blob_v1, rel_path="renomme.ipynb")
    rev_list = [a for a in appels if a[1] == "rev-list"]
    assert len(rev_list) == 2, (
        f"le repli global n'a pas ete pose : {rev_list}")
    assert "--" in rev_list[0], "la sonde restreinte au chemin doit venir en premier"
    assert "--" not in rev_list[1], "le repli est le parcours de tout l'historique"
