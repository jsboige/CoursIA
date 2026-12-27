#!/usr/bin/env python3
"""Temoin de l'OCCURRENCE de la garde runner-variance (#34131).

CE QUE LE TEMOIN PROUVE
----------------------
La preuve publiee par la garde (le corps de l'issue de signal, le commentaire
de croissance) doit pouvoir etre RELISE A LA SOURCE : chaque occurrence citee
porte le run lent, sa fenetre de debut/fin, et l'heure du passage de mesure
separement.

AVANT LE CORRECTIF, le corps de l'issue citait l'heure du PASSAGE DE MESURE
pour chaque instance lente : sur le signal reel de #34070, les deux
occurrences s'affichaient

    - 2026-12-23T08:51:53.253043Z -- Notebook Execution Required :: Detect
      notebook changes : 6.23 min vs mediane 1.18 min (x5.27, ...)
    - 2026-12-23T08:51:53.253043Z -- Notebook Execution Required :: Detect
      notebook changes : 5.65 min vs mediane 1.18 min (x4.77, ...)

-- deux lignes au meme horodatage, sans identifiant de run : ni localisables
dans l'UI Actions, ni distinguables l'une de l'autre. Le contrat « 2 fois
sur 24 h sur un MEME job » devenait inverifiable sur la preuve elle-meme.

Ce fichier est le temoin ROUGE/VERT du correctif : il echoue sur `main` et
passe apres. Il ne teste pas le seuil (le seuil est couvert, fige, par
`test_runner_variance_equivalence.py`) -- il teste la PREUVE.
"""

from __future__ import annotations

import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import runner_variance_decision as decision  # noqa: E402

NOW = datetime(2026, 12, 23, 8, 51, 53, tzinfo=timezone.utc)
BASE = datetime(2026, 12, 23, 6, 30, 0, tzinfo=timezone.utc)
JOB = "Notebook Execution Required :: Detect notebook changes"


def _job(runner: str, minutes: float, started: datetime,
         job_id: int) -> dict:
    return {
        "id": job_id,
        "name": "Detect notebook changes",
        "status": "completed",
        "conclusion": "success",
        "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "completed_at": (started + timedelta(minutes=minutes)).strftime(
            "%Y-%m-%dT%H:%M:%SZ"),
        "runner_name": runner,
    }


def _run(run_id: int, jobs: list[dict]) -> dict:
    return {"id": run_id, "name": "Notebook Execution Required", "jobs": jobs}


def _pool(runner: str, minutes: float, started: datetime, run_id: int,
          job_id: int, lent: bool) -> dict:
    """Un run du job : `lent` porte le runner lent, les autres le pool."""
    jobs = []
    for index in range(4):
        if lent and index == 0:
            jobs.append(_job(runner, minutes, started, job_id))
        else:
            jobs.append(_job(f"pool-{index}", 0.5, started, job_id + index + 1))
    return _run(run_id, jobs)


def _host_of(runner: str) -> str:
    return "hote-de-test"


def _deux_passages() -> list[dict]:
    """Deux passages de mesure, chacun avec UN run lent du MEME job.

    Les deux runs lents ont des heures DIFFERENTES : c'est exactement ce que
    la preuve doit rendre visible.
    """
    log: list[dict] = []
    passages = (
        (NOW - timedelta(hours=2), 29779532011, 88541200331),
        (NOW, 29779990002, 88541999002),
    )
    for passage, run_id, job_id in passages:
        started = BASE + (timedelta(hours=2) if passage == NOW else timedelta())
        lent = _pool("myia-po-2026-wsl-2", 6.23, started, run_id, job_id, True)
        entries = decision.merge_log(
            log, decision.find_slow_instances([lent]), passage, _host_of)
        log = entries
    return log


def _signal() -> dict:
    log = _deux_passages()
    signaux = decision.evaluate_signals(log, min_hits=2)
    assert len(signaux) == 1, f"un seul signal attendu, obtenu {len(signaux)}"
    return signaux[0]


def test_le_log_glissant_porte_l_occurrence_du_run_lent():
    """L'instance lente conserve le run, le job et la fenetre de debut/fin."""
    instances = decision.find_slow_instances([
        _pool("myia-po-2026-wsl-2", 6.23, BASE, 29779532011, 88541200331, True),
    ])
    lentes = instances["myia-po-2026-wsl-2"]
    assert len(lentes) == 1
    instance = lentes[0]
    assert instance.get("run_id") == 29779532011
    assert instance.get("job_id") == 88541200331
    assert instance.get("started_at") == "2026-12-23T06:30:00Z"
    assert instance.get("completed_at") == "2026-12-23T06:36:13Z"


def test_le_signal_cite_deux_occurrences_differentes():
    """Les deux occurrences ont des heures ET des runs distincts."""
    signal = _signal()
    assert signal["hit_count"] == 2
    occurrences = {
        (hit.get("started_at"), hit.get("run_id")) for hit in signal["hits"]
    }
    assert len(occurrences) == 2, (
        "les deux occurrences doivent etre distinguables : "
        f"{sorted(occurrences)}")


def test_le_corps_de_lissue_cite_l_occurrence_localisable():
    """Le corps cite la fenetre de l'occurrence et le run, pas l'heure de mesure."""
    corps = decision.render_issue_body(_signal(), "jsboige/CoursIA")
    lignes = [ligne for ligne in corps.splitlines() if ligne.startswith("- occurrence")]
    assert len(lignes) == 2, corps
    for ligne in lignes:
        assert "run" in ligne, ligne
        assert "/actions/runs/" in ligne, ligne
        assert "mesuree a" in ligne, ligne
    # Les deux occurrences ne peuvent pas porter la meme heure de debut.
    debut = {ligne.split()[2] for ligne in lignes}
    assert len(debut) == 2, lignes


def test_le_commentaire_de_croissance_cite_l_occurrence():
    """Le commentaire de croissance cite la meme occurrence que l'issue."""
    corps = decision.render_comment_body(_signal(), 1, "jsboige/CoursIA")
    lignes = [ligne for ligne in corps.splitlines() if ligne.startswith("- occurrence")]
    assert len(lignes) == 2, corps
    assert all("/actions/runs/" in ligne for ligne in lignes), lignes


def test_sans_repo_le_run_est_cite_sans_lien():
    """Sans depot connu, le run reste cite : la preuve ne perd pas son id."""
    corps = decision.render_issue_body(_signal())
    lignes = [ligne for ligne in corps.splitlines() if ligne.startswith("- occurrence")]
    assert len(lignes) == 2, corps
    assert all("run " in ligne for ligne in lignes), lignes
    assert not any("/actions/runs/" in ligne for ligne in lignes), lignes


def test_une_entree_de_log_anterieure_ne_casse_pas_le_rendu():
    """Une entree ecrite avant le deploiement se rend SANS occurrence.

    Le log glissant contient des entrees de 24 h : celles ecrites avant le
    deploiement ne portent pas les champs d'occurrence. Le rendu doit le dire,
    pas inventer une heure, et pas lever.
    """
    signal = {
        "runner": "myia-po-2026-wsl-2",
        "host": "hote-de-test",
        "hit_count": 2,
        "hits": [
            {"ts": "2026-12-23T08:51:53.253043Z", "job": JOB,
             "duration_minutes": 6.23, "pool_median_minutes": 1.18,
             "ratio": 5.27, "conclusion": "success"},
            {"ts": "2026-12-23T08:51:53.253043Z", "job": JOB,
             "duration_minutes": 5.65, "pool_median_minutes": 1.18,
             "ratio": 4.77, "conclusion": "success"},
        ],
    }
    corps = decision.render_issue_body(signal, "jsboige/CoursIA")
    lignes = [ligne for ligne in corps.splitlines() if ligne.startswith("- occurrence")]
    assert len(lignes) == 2, corps
    assert all("occurrence inconnue" in ligne for ligne in lignes), lignes
