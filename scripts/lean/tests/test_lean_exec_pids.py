#!/usr/bin/env python3
"""Tests de la preuve d'appartenance d'un pid a un run (#31773, point 3).

Le module `lean_exec_pids.py` repond a une seule question : *ce pid est-il
celui de MON run ?* La reponse n'est pas le pid -- un pid est **recycle**
par le systeme -- mais le couple (pid, **naissance**).

Discriminants :

- ``test_la_naissance_est_reelle_et_descrit_un_processus_vivant`` : la
  mesure est reelle et utilisable (elle sert de preuve) ;
- ``test_une_naissance_differente_refuse_le_pid`` : le cas du pid RECYCLE
  -- la preuve manque, donc le pid n'est pas attribue ;
- ``test_le_mode_strict_refuse_la_mesure_impossible`` : pas de preuve, pas
  d'effet (fail-closed) pour une tuee, alors qu'un FILTRE ne retire
  personne sur une absence de mesure ;
- ``test_attribues_ne_retire_un_pid_sur_une_preuve`` : le filtre ne retire
  que sur une preuve de recyclage.

Ces tests ne dependent ni de Lean, ni du toolchain, ni d'un etat de l'organe.

Execution directe (sans pytest) :
    python scripts/lean/tests/test_lean_exec_pids.py
Ou via pytest :
    pytest scripts/lean/tests/test_lean_exec_pids.py
"""

import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_exec_pids as pids  # noqa: E402


def test_la_naissance_est_reelle_et_descrit_un_processus_vivant():
    """La mesure de la naissance est REELLE : elle est la preuve.

    Sans elle, aucun pid ne pourrait etre attribue a un run, et le
    nettoyage devrait tuer tout ce qu'il trouve.

    Le temoin est un processus JUSTE cree : sa naissance doit tomber dans
    l'intervalle de sa creation. La mesure ne vaut pas « proche de
    maintenant » pour le processus courant -- une session longue l'a lance
    il y a longtemps, et l'ecart ne dirait rien de la qualite de la mesure.
    """
    mesure = pids.birth(os.getpid())
    assert mesure is not None, (
        "la naissance du processus courant n'est pas mesurable : la preuve "
        "d'appartenance des pid ne peut pas etre etablie")
    assert mesure <= time.time() + pids.TOLERANCE_S, (
        "la naissance mesuree est dans le futur : la mesure ne decrit pas "
        "ce processus")

    avant = time.time()
    enfant = subprocess.Popen(
        [sys.executable, "-c", "import time; time.sleep(30)"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        **({"start_new_session": True} if os.name != "nt"
           else {"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP}),
    )
    try:
        naissance_enfant = pids.birth(enfant.pid)
        assert naissance_enfant is not None, (
            "la naissance d'un processus vivant n'est pas mesurable : la "
            "preuve d'appartenance des pid ne peut pas etre etablie")
        assert avant - pids.TOLERANCE_S <= naissance_enfant <= time.time() + pids.TOLERANCE_S, (
            f"naissance de l'enfant ({naissance_enfant}) hors de l'intervalle "
            "de sa creation : la mesure ne decrit pas le processus")
    finally:
        enfant.terminate()
        try:
            enfant.wait(timeout=10)
        except subprocess.TimeoutExpired:  # pragma: no cover
            enfant.kill()


def test_la_naissance_d_un_pid_inexistant_rend_none():
    """Un pid qui n'existe pas n'a pas de naissance : aucune preuve."""
    assert pids.birth(999_999_999) is None
    assert pids.birth(0) is None
    assert pids.birth(-1) is None


def test_sans_reference_de_naissance_le_pid_est_accepte():
    """Aucun record ne porte de naissance (run ancien) : rien n'est exclu."""
    assert pids.meme_processus(os.getpid(), None) is True
    assert pids.posterieur(os.getpid(), None) is True
    assert pids.attribues({1234, 5678}, None) == {1234, 5678}


def test_une_naissance_differente_refuse_le_pid():
    """LE pid RECYCLE : la naissance ne correspond plus, le pid n'est pas
    attribue a ce run."""
    mesure = pids.birth(os.getpid())
    assert mesure is not None
    assert pids.meme_processus(os.getpid(), mesure) is True
    assert pids.meme_processus(os.getpid(), mesure - 3600.0) is False
    assert pids.posterieur(os.getpid(), mesure + 3600.0) is False
    assert pids.posterieur(os.getpid(), mesure - 3600.0) is True


def test_le_mode_strict_refuse_la_mesure_impossible(monkeypatch):
    """Pas de preuve, pas d'effet : une tuee exige la preuve.

    En mode lax (un filtre de descendants), l'absence de mesure ne retire
    personne -- on ne retire un pid que sur une PREUVE de recyclage.
    """
    monkeypatch.setattr(pids, "birth", lambda pid: None)
    assert pids.meme_processus(os.getpid(), 1_000.0, strict=True) is False
    assert pids.meme_processus(os.getpid(), 1_000.0, strict=False) is True
    assert pids.posterieur(os.getpid(), 1_000.0) is True


def test_attribues_ne_retire_un_pid_sur_une_preuve():
    """Le filtre des descendants ne retire que les pids nes AVANT la
    racine -- le signe d'un recyclage."""
    mesure = pids.birth(os.getpid())
    assert mesure is not None
    assert pids.attribues({os.getpid()}, mesure - 1.0) == {os.getpid()}
    assert pids.attribues({os.getpid()}, mesure + 3600.0) == set()


def test_le_pid_du_courant_est_toujours_posterieur_a_sa_naissance():
    """Un processus est posterieur a sa propre naissance (garde-fou du
    filtre : un pid ne peut pas s'exclure lui-meme)."""
    mesure = pids.birth(os.getpid())
    assert mesure is not None
    assert pids.posterieur(os.getpid(), mesure) is True


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
