#!/usr/bin/env python3
"""Le grain du CHECK-RUN dans la couche de DECISION du plancher (#32470).

`scripts/ci/merge_dwell_decision.py` decide, sans lire quoi que ce soit, de
la couleur de `main` au grain du CHECK-RUN : le grain que la sentinelle
`main-red` (`merge_ready._scripts_tests_check`) lit deja. Ce fichier teste
cette decision seule -- les faits etant des MESURES que l'organe lui passe
(les check-runs d'un commit, lus par `merge_dwell._latest_check_runs`).

Fichier distinct de `test_merge_dwell_decision.py` : la suite de ce
dernier portait deja 794 lignes, et le cliquet de taille (`#26364`, plafond
des scripts neufs : 800 lignes) refuse qu'un fichier de test le franchisse.
La scission est donc un fait de cliquet, pas un gout : le grain du
check-run a son fichier, comme le grain des runs a le sien.

Voir aussi : `scripts/tests/test_merge_dwell.py` (l'organe et la porte bout
en bout), `scripts/tests/test_pick_idle_grain.py` (la propagation du motif
vers le picker).
"""

from __future__ import annotations

import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1]
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import merge_dwell_decision as md  # noqa: E402


#: Une jambe de matrice porte son nom observe (`Scripts Tests (CPU) (3)`)
#: et son etat : `status` (termine ou en cours) et `conclusion`.
def _leg(name, conclusion, status="completed",
         started_at="2026-12-16T10:12:00Z"):
    return {"name": name, "conclusion": conclusion, "status": status,
            "started_at": started_at, "id": 42}


def _runs(*legs):
    """Le dict des check-runs d'un commit, tel que l'organe le mesure."""
    return {leg["name"]: leg for leg in legs}


def test_le_grain_du_check_run_ouvre_sur_une_jambe_rouge():
    """Une jambe TERMINEE en `failure` est un rouge de `main`, meme si le
    run qui la porte n'est pas encore conclu (mesure du 16/12 : le job
    `Scripts Tests (CPU) (3)` etait termine en `failure` dans un run encore
    `queued`)."""
    motif = md.main_red_checkrun_motif(
        "main",
        [
            ("58c7838e1", _runs(_leg("Scripts Tests (CPU) (1)", "",
                                     status="in_progress"))),
            ("b0584ae3f", _runs(_leg("Scripts Tests (CPU) (3)", "failure"))),
        ],
    )
    assert motif is not None
    assert "Scripts Tests (CPU) (3)" in motif
    assert "b0584ae3f" in motif


def test_le_grain_du_check_run_ignore_une_jambe_non_terminee():
    """`conclusion: failure` sans `status: completed` est un etat
    transitoire, pas un verdict : la lecture remonte au commit precedent."""
    assert md.main_red_checkrun_motif(
        "main",
        [("58c7838e1", _runs(_leg("Scripts Tests (CPU) (1)", "failure",
                                   status="in_progress")))],
    ) is None


def test_le_grain_du_check_run_remonte_une_jambe_cancelled():
    """Une jambe terminee SANS verdict de code est de l'INFRA (runner perdu,
    annulation en rafale) : le verdict remonte au commit precedent, comme
    dans la sentinelle."""
    assert md.main_red_checkrun_motif(
        "main",
        [
            ("58c7838e1", _runs(_leg("Scripts Tests (CPU) (1)", "cancelled"))),
            ("0f1e2d3c4", _runs(_leg("Scripts Tests (CPU) (1)", "success"))),
        ],
    ) is None


def test_le_grain_du_check_run_ferme_sur_une_jambe_verte():
    """Le verdict le plus frais l'emporte : une jambe verte sur le commit
    juge ferme la lecture, un rouge plus ancien n'est pas un rouge."""
    assert md.main_red_checkrun_motif(
        "main",
        [
            ("0f1e2d3c4", _runs(_leg("Scripts Tests (CPU) (1)", "success"))),
            ("b0584ae3f", _runs(_leg("Scripts Tests (CPU) (3)", "failure"))),
        ],
    ) is None


def test_le_grain_du_check_run_ferme_sur_une_lecture_impossible():
    """Une lecture IMPOSSIBLE du commit recent n'ouvre pas la derogation :
    on ne remonte pas vers un commit plus ancien, sinon un VIEUX rouge
    ouvrirait la porte sur une lecture perdue."""
    assert md.main_red_checkrun_motif(
        "main",
        [
            ("58c7838e1", None),
            ("b0584ae3f", _runs(_leg("Scripts Tests (CPU) (3)", "failure"))),
        ],
    ) is None


def test_le_grain_du_check_run_ignore_un_commit_sans_le_check():
    """Un commit qui ne porte pas le check (poussee hors paths) n'est pas
    un signal : la lecture remonte au commit suivant."""
    motif = md.main_red_checkrun_motif(
        "main",
        [
            ("58c7838e1", _runs(_leg("Quarto Pages", "failure"))),
            ("b0584ae3f", _runs(_leg("Scripts Tests (CPU) (3)", "failure"))),
        ],
    )
    assert motif is not None
    assert "Scripts Tests (CPU) (3)" in motif


def test_le_grain_du_check_run_sur_un_historique_vide():
    """Aucun commit juge : la lecture ne prouve rien, elle ne rend pas de
    rouge."""
    assert md.main_red_checkrun_motif("main", []) is None


def test_le_motif_nomme_le_check_declare():
    """Le motif nomme le CHECK observe ; le module rend le nom DECLARE du
    job, pour qu'un consommateur puisse propager le rouge a ce check sans
    recopier le format du motif."""
    motif = md.main_red_checkrun_motif(
        "main",
        [("b0584ae3f", _runs(_leg("Scripts Tests (CPU) (3)", "failure")))],
    )
    assert md.main_red_declared_check(motif) == "Scripts Tests (CPU)"


def test_le_motif_d_un_autre_grain_ne_nomme_aucun_check():
    """Le motif du grain des RUNS nomme le `display_name` du workflow, pas
    un check : il ne designe aucune jambe. Un motif illisible non plus."""
    assert md.main_red_declared_check(None) is None
    assert md.main_red_declared_check(
        "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec"
    ) is None
    assert md.main_red_declared_check(
        "main rouge: check `Quarto Pages` en echec"
    ) is None
