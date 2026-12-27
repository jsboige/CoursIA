#!/usr/bin/env python3
"""Politique de lecture du log d'un job — module de test dedie (#30734, R1).

`test_classify_job_deaths.py` couvre la CLASSIFICATION d'un job et de ses
annotations ; ce module couvre la seule POLITIQUE de lecture du log : le
drapeau `--allow-escape-sequences` d'abord (#19095), puis la tentative sans
drapeau pour les `gh` anterieurs qui rejettent le drapeau inconnu.

Module separe pour le cliquet de taille (#26364) : un module de test sous
`scripts/` ne peut pas depasser 800 lignes.

Aucun appel reseau : `subprocess.run` est remplace par un faux.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import classify_job_deaths as mod  # noqa: E402


def test_job_log_api_commands_porte_le_drapeau_puis_le_repli():
    """#30734 (R1) : la POLITIQUE de lecture du log vit dans le classifieur --
    le drapeau `--allow-escape-sequences` d'abord (#19095), puis la tentative
    sans drapeau pour les `gh` anterieurs qui rejettent le drapeau inconnu.

    La sentinelle main-red importe ces ARGV au lieu d'en ecrire une copie :
    une copie divergerait en silence et rendrait le geste inerte sur les
    `gh` qui refusent les sequences ANSI.
    """
    commands = mod.job_log_api_commands(145896940945)
    assert commands == [
        [
            "api",
            "--allow-escape-sequences",
            "repos/jsboige/CoursIA/actions/jobs/145896940945/logs",
        ],
        ["api", "repos/jsboige/CoursIA/actions/jobs/145896940945/logs"],
    ]
    assert mod.JOB_LOG_ESCAPE_FLAG == "--allow-escape-sequences"


def test_is_unknown_flag_error_reconnait_le_message_reel_de_gh():
    """Message mesure sur `gh api` 2.91.0 (2026-12-06) : « unknown flag:
    --allow-escape-sequences » -- c'est ce message qui declenche le repli."""
    assert mod.is_unknown_flag_error(
        "unknown flag: --allow-escape-sequences"
    ) is True
    assert mod.is_unknown_flag_error("gh: HTTP 401: Bad credentials") is False
    assert mod.is_unknown_flag_error("") is False


def test_fetch_job_log_relit_sans_drapeau_quand_gh_le_rejette():
    """Le repli est branche sur `fetch_job_log` lui-meme : un `gh` qui
    rejette le drapeau inconnu (rc 1, « unknown flag ») declenche la seconde
    tentative, et le log est lu quand meme (#19095, #30734 R1)."""
    import subprocess

    class _R:
        def __init__(self, rc, out, err):
            self.returncode, self.stdout, self.stderr = rc, out, err

    appels: list[list[str]] = []

    def _run(cmd, *a, **k):
        appels.append(list(cmd))
        if "--allow-escape-sequences" in cmd:
            return _R(1, "", "unknown flag: --allow-escape-sequences")
        return _R(0, "some log text", "")

    orig = mod.subprocess.run
    try:
        mod.subprocess.run = _run
        assert mod.fetch_job_log(7) == "some log text"
    finally:
        mod.subprocess.run = orig
    assert appels == [
        ["gh", "api", "--allow-escape-sequences",
         "repos/jsboige/CoursIA/actions/jobs/7/logs"],
        ["gh", "api", "repos/jsboige/CoursIA/actions/jobs/7/logs"],
    ]


def test_fetch_job_log_ne_relit_pas_sur_une_autre_erreur():
    """Une panne qui n'est pas le drapeau inconnu (401) ne declenche PAS le
    repli : une seconde tentative ne servirait a rien, et l'echec remonte."""
    import subprocess

    class _R:
        def __init__(self, rc, out, err):
            self.returncode, self.stdout, self.stderr = rc, out, err

    appels: list[list[str]] = []

    def _run(cmd, *a, **k):
        appels.append(list(cmd))
        return _R(1, "", "gh: HTTP 401: Bad credentials")

    orig = mod.subprocess.run
    try:
        mod.subprocess.run = _run
        try:
            mod.fetch_job_log(8)
            raise AssertionError("401 doit propager, pas rendre \"\"")
        except RuntimeError:
            pass
    finally:
        mod.subprocess.run = orig
    assert len(appels) == 1, appels
