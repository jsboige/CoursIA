#!/usr/bin/env python3
"""`scripts/ci/wait_quota_reset.py` -- la reprise du televersement SARIF (#30383).

Ce que ces tests verrouillent, et pourquoi chacun correspond a un vrai mode
d'echec :

1. quota **epuise** et reset **proche** : on attend jusqu'au reset, puis on
   rejoue. C'est l'episode 1 de #30383 (job 143981271769, 03:48:50Z) : reset a
   ~11 min, analyse de 5 min deja payee, tentative 2 qui a rejoue l'analyse
   entiere parce que rien n'attendait ;
2. quota **epuise** et reset **hors borne** : on ne rejoue pas. Attendre une
   heure immobilise un runner pour un resultat deja perdu ;
3. quota **libre** (ou revenue entre l'echec et la mesure) : on rejoue **sans**
   attendre -- le reset est passe, un essai suffit ;
4. quota **illisible** : on rejoue sans attendre et on ne pretend rien. Un
   `retente=0` serait la seule reponse fausse : il transformerait un
   televersement rejouable en echec definitif ;
5. reset **deja passe** ou **inconnu** avec `remaining=0` : on rejoue tout de
   suite ;
6. la borne est inclusive : un reset pile a la borne s'attend, il ne se saute
   pas pour un arrondi ;
7. la lecture passe par un **argv fixe** (`gh api rate_limit`) et ne consomme
   pas de quota ; un rc non nul rend une raison lisible, jamais une exception.

Aucun test ne touche le reseau : `lire` et `dormir` sont injectes, et la
lecture reelle se teste sur un fichier `--from-json`.

Run: python -m pytest scripts/tests/test_wait_quota_reset.py
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import wait_quota_reset as wqr  # noqa: E402

MAINTENANT = 1_796_000_000.0


def _lecture(restant: int, reset: float) -> wqr.Lecture:
    return wqr.Lecture(ok=True, restant=restant, reset=reset)


# --- la decision, sans effet de bord ---------------------------------------


def test_epuise_reset_proche_attend_puis_rejoue():
    verdict = wqr.decision(
        _lecture(0, MAINTENANT + 120), MAINTENANT, cap_seconds=900.0
    )
    assert verdict.retente is True
    assert verdict.attendre == pytest.approx(125.0)  # 120 s + 5 s de marge
    assert "quota=EPUISE" in verdict.ligne
    assert "attends=125s" in verdict.ligne


def test_epuise_reset_loin_ne_rejoue_pas():
    verdict = wqr.decision(
        _lecture(0, MAINTENANT + 3600), MAINTENANT, cap_seconds=900.0
    )
    assert verdict.retente is False
    assert verdict.attendre == 0.0
    assert "cap=900s" in verdict.ligne


def test_quota_libre_rejoue_sans_attendre():
    verdict = wqr.decision(_lecture(4123, MAINTENANT + 30), MAINTENANT)
    assert verdict.retente is True
    assert verdict.attendre == 0.0
    assert "quota=LIBRE restant=4123" in verdict.ligne


def test_lecture_illisible_rejoue_sans_attendre():
    verdict = wqr.decision(wqr.Lecture(ok=False, raison="gh_rc_1: boom"), MAINTENANT)
    assert verdict.retente is True
    assert verdict.attendre == 0.0
    assert "quota=ILLISIBLE" in verdict.ligne
    assert "boom" in verdict.ligne


def test_reset_deja_passe_rejoue_sans_attendre():
    verdict = wqr.decision(_lecture(0, MAINTENANT - 10), MAINTENANT)
    assert verdict.retente is True
    assert verdict.attendre == 0.0
    assert "deja_passe=1" in verdict.ligne


def test_reset_inconnu_avec_quota_epuise_rejoue_sans_attendre():
    verdict = wqr.decision(wqr.Lecture(ok=True, restant=0, reset=None), MAINTENANT)
    assert verdict.retente is True
    assert verdict.attendre == 0.0
    assert "reset=inconnu" in verdict.ligne


def test_borne_inclusive_le_reset_pile_a_la_borne_s_attend():
    verdict = wqr.decision(
        _lecture(0, MAINTENANT + 900), MAINTENANT, cap_seconds=900.0
    )
    assert verdict.retente is True
    assert verdict.attendre == pytest.approx(905.0)


# --- la lecture du payload --------------------------------------------------


def _payload(restant: int, reset: int) -> str:
    return json.dumps(
        {
            "resources": {
                "core": {"limit": 5000, "used": 5000 - restant, "remaining": restant, "reset": reset},
                "graphql": {"limit": 5000, "used": 700, "remaining": 4300, "reset": reset},
            },
            "rate": {"limit": 5000, "used": 5000 - restant, "remaining": restant, "reset": reset},
        }
    )


def test_payload_reel_lit_la_ressource_demandee():
    lecture = wqr.lecture_depuis_payload(_payload(0, 1796000600), ressource="core")
    assert lecture.ok is True
    assert lecture.restant == 0
    assert lecture.reset == pytest.approx(1796000600.0)


def test_payload_sans_resources_retombe_sur_rate():
    texte = json.dumps({"rate": {"remaining": 7, "reset": 1796000600}})
    lecture = wqr.lecture_depuis_payload(texte, ressource="core")
    assert lecture.ok is True
    assert lecture.restant == 7


def test_payload_json_invalide_est_une_lecture_illisible():
    lecture = wqr.lecture_depuis_payload("<html>proxy</html>")
    assert lecture.ok is False
    assert "json_invalide" in lecture.raison


def test_payload_sans_champs_utiles_est_une_lecture_illisible():
    lecture = wqr.lecture_depuis_payload(json.dumps({"resources": {"core": {}}}))
    assert lecture.ok is False
    assert "champs_remaining_reset_absents" in lecture.raison


# --- la couche sous-processus ----------------------------------------------


def test_la_lecture_passe_un_argv_fixe(monkeypatch):
    vus: list[list[str]] = []

    def faux_run(argv, **kwargs):  # noqa: ANN001, ANN003
        vus.append(list(argv))
        return subprocess.CompletedProcess(
            argv, 0, stdout=_payload(9, 1796000600), stderr=""
        )

    monkeypatch.setattr(wqr.subprocess, "run", faux_run)
    lecture = wqr.lire_rate_limit()
    assert vus == [["gh", "api", "rate_limit"]]
    assert lecture.ok is True and lecture.restant == 9


def test_un_rc_non_nul_donne_une_raison_lisible(monkeypatch):
    def faux_run(argv, **kwargs):  # noqa: ANN001, ANN003
        return subprocess.CompletedProcess(
            argv, 1, stdout="", stderr="gh: HTTP 403\nAPI rate limit exceeded"
        )

    monkeypatch.setattr(wqr.subprocess, "run", faux_run)
    lecture = wqr.lire_rate_limit()
    assert lecture.ok is False
    assert "gh_rc_1" in lecture.raison
    assert "API rate limit exceeded" in lecture.raison


# --- la ligne de commande ---------------------------------------------------


def test_cli_dry_run_decide_sans_dormir(tmp_path, capsys):
    fixture = tmp_path / "rate_limit.json"
    fixture.write_text(_payload(0, int(MAINTENANT) + 60), encoding="utf-8")
    dormis: list[float] = []
    code = wqr.main(
        ["--from-json", str(fixture), "--dry-run"],
        maintenant=lambda: MAINTENANT,
        dormir=dormis.append,
    )
    assert code == 0
    assert dormis == []
    lignes = capsys.readouterr().out.strip().splitlines()
    assert lignes[-1] == "retente=1"
    assert "quota=EPUISE" in lignes[0]


def test_cli_reset_hors_borne_ne_rejoue_pas(tmp_path, capsys):
    fixture = tmp_path / "rate_limit.json"
    fixture.write_text(_payload(0, int(MAINTENANT) + 7200), encoding="utf-8")
    code = wqr.main(
        ["--from-json", str(fixture), "--dry-run", "--cap-seconds", "600"],
        maintenant=lambda: MAINTENANT,
        dormir=lambda _s: pytest.fail("aucune attente attendue hors borne"),
    )
    assert code == 0
    assert capsys.readouterr().out.strip().splitlines()[-1] == "retente=0"


def test_cli_attend_la_duree_decidee(tmp_path, capsys):
    fixture = tmp_path / "rate_limit.json"
    fixture.write_text(_payload(0, int(MAINTENANT) + 30), encoding="utf-8")
    dormis: list[float] = []
    wqr.main(
        ["--from-json", str(fixture)],
        maintenant=lambda: MAINTENANT,
        dormir=dormis.append,
    )
    assert dormis == [pytest.approx(35.0)]
    assert capsys.readouterr().out.strip().splitlines()[-1] == "retente=1"


def test_cli_fichier_absent_rejoue(tmp_path, capsys):
    code = wqr.main(
        ["--from-json", str(tmp_path / "absent.json"), "--dry-run"],
        maintenant=lambda: MAINTENANT,
    )
    assert code == 0
    sortie = capsys.readouterr().out.strip().splitlines()
    assert "quota=ILLISIBLE" in sortie[0]
    assert sortie[-1] == "retente=1"
