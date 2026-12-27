#!/usr/bin/env python3
"""Sonde de joignabilite : sonde RESTREINTE AU CHEMIN, et mesure impossible.

La sonde de joignabilite repond a une question qui porte sur UN chemin :
le blob enregistre du carnet est-il encore joignable depuis le commit
courant ? Repondre en parcourant tout l'historique coutait 144 s sur un
clone partiel la ou le chemin coutait 5 s (issue #32699). Ces tests
verifient :

- la sonde restreinte au chemin est posee EN PREMIER, et suffit quand elle
  voit le blob ;
- quand elle ne le voit pas, la sonde de tout l'historique fait foi (un
  renommage suivi d'une modification porte le blob sous un autre chemin) ;
- une mesure IMPOSSIBLE (git en erreur) leve `MesureIndisponible` au lieu
  de rendre « non joignable » -- un faux MISMATCH serait un rouge de
  l'organe sur une mesure avortee.

Run:
    pytest scripts/notebook_tools/tests/test_twin_parity_probe.py
"""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from jumeaux import twin_parity_probe as probe  # noqa: E402

BLOB = "a" * 40
COMMIT = "b" * 40


class _Organe:
    """Organe de substitution : les appels git sont enregistres, pas joues."""

    def __init__(self, reponses: dict):
        self.reponses = reponses
        self.appels: list[list[str]] = []
        self._REACHABLE_OBJECTS: dict = {}
        self._REACHABLE_PATH_OBJECTS: dict = {}
        self._GIT_HISTORY_TIMEOUT_S = 1800
        self._GIT_PATH_TIMEOUT_S = 300

    def _run_git(self, args, *, cwd=None, timeout=None, **kwargs):
        self.appels.append(list(args))
        if args[1] == "rev-parse":
            return subprocess.CompletedProcess(args, 0, stdout=COMMIT + "\n",
                                              stderr="")
        cle = tuple(args[2:])
        if cle in self.reponses:
            return self.reponses[cle]
        return subprocess.CompletedProcess(args, 0, stdout="", stderr="")


def _rev_list(sortie: str, rc: int = 0) -> subprocess.CompletedProcess:
    args = ["git", "rev-list", "--objects", "--missing=print", COMMIT]
    return subprocess.CompletedProcess(args, rc, stdout=sortie, stderr="")


def test_sonde_restreinte_au_chemin_passe_en_premier():
    """Le blob etant dans le chemin, la sonde de l'historique n'est pas posee."""
    organe = _Organe({})
    organe.reponses[("--objects", "--missing=print", COMMIT,
                     "--", "nb.ipynb")] = _rev_list(f"{BLOB} nb.ipynb\n")

    assert probe.blob_joignable(organe, Path("."), BLOB, rel_path="nb.ipynb")
    assert organe.appels == [
        ["git", "rev-parse", "--verify", "--quiet", "HEAD^{commit}"],
        ["git", "rev-list", "--objects", "--missing=print", COMMIT,
         "--", "nb.ipynb"],
    ], "l'historique entier a ete parcouru alors que le chemin suffisait"


def test_repli_sur_l_historique_quand_le_chemin_ne_voit_pas_le_blob():
    """Un blob porte par un AUTRE chemin (renommage puis modifie) reste vu."""
    organe = _Organe({})
    organe.reponses[("--objects", "--missing=print", COMMIT,
                     "--", "nb.ipynb")] = _rev_list("autre blob\n")
    organe.reponses[("--objects", "--missing=print", COMMIT)] = (
        _rev_list(f"{BLOB} ancien-nom.ipynb\n"))

    assert probe.blob_joignable(organe, Path("."), BLOB, rel_path="nb.ipynb")
    assert ["git", "rev-list", "--objects", "--missing=print", COMMIT] in \
        organe.appels, "la sonde de l'historique n'a pas ete posee en repli"


def test_mesure_impossible_leve_au_lieu_de_rendre_faux():
    """Un git en erreur ne rend pas « non joignable » : il ne rend rien."""
    organe = _Organe({})
    organe.reponses[("--objects", "--missing=print", COMMIT,
                     "--", "nb.ipynb")] = _rev_list("", rc=128)

    try:
        probe.blob_joignable(organe, Path("."), BLOB, rel_path="nb.ipynb")
    except probe.MesureIndisponible as exc:
        assert "Aucun verdict n'est rendu" in str(exc)
    else:
        raise AssertionError("une mesure avortee a rendu un verdict")


def test_memo_par_depot_commit_et_chemin():
    """La sonde restreinte est memorisee : un second appel ne relit pas git."""
    organe = _Organe({})
    organe.reponses[("--objects", "--missing=print", COMMIT,
                     "--", "nb.ipynb")] = _rev_list(f"{BLOB} nb.ipynb\n")

    assert probe.blob_joignable(organe, Path("."), BLOB, rel_path="nb.ipynb")
    avant = len([a for a in organe.appels if a[1] == "rev-list"])
    assert probe.blob_joignable(organe, Path("."), BLOB, rel_path="nb.ipynb")
    apres = len([a for a in organe.appels if a[1] == "rev-list"])
    assert apres == avant, "le memo n'a pas joue son role"


def test_sha_inconnu_ne_pose_aucune_sonde():
    """Une empreinte mal formee est refusee sans appel git."""
    organe = _Organe({})
    assert not probe.blob_joignable(organe, Path("."), "z" * 39,
                                    rel_path="nb.ipynb")
    assert not probe.blob_joignable(organe, Path("."), "")
    assert organe.appels == []
