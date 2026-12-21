#!/usr/bin/env python3
"""Tests for classify_job_deaths.py — les tentatives remplacees.

Mesure fondatrice (2026-12-20, run `50514352763`, PR #33013) :
`actions/runs/<id>/jobs` rend par defaut la DERNIERE tentative seule
(`filter=latest`) -- 5 jobs, 0 echec -- alors que `filter=all` rend les 15
jobs des 3 tentatives, dont 2 echecs (morts de worker xdist sur
`myia-po-2024-linux-docker-1`). Un run rejoue cachait sa propre mort.

Ces tests ne touchent pas le reseau : les fetches sont monkeypatchees.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import classify_job_deaths as mod  # noqa: E402


def _job(job_id: int, attempt: int, conclusion: str, name: str = "leg (1)") -> dict:
    return {
        "id": job_id,
        "name": name,
        "conclusion": conclusion,
        "run_attempt": attempt,
        "runner_name": "runner-1",
        "started_at": "2026-12-20T16:46:05Z",
        "completed_at": "2026-12-20T17:02:15Z",
        "steps": [
            {"name": "Set up job", "conclusion": "success"},
            {"name": "Run tests", "conclusion": (
                "failure" if conclusion == "failure" else "success"
            )},
        ],
    }


def _run(run_id: int = 50514352763) -> dict:
    return {
        "id": run_id,
        "name": "Scripts & Notebook-Tools Tests",
        "conclusion": "failure",
        "created_at": "2026-12-19T16:59:48Z",
        "updated_at": "2026-12-20T17:02:15Z",
        "head_sha": "1" * 40,
    }


def _rows(jobs: list[dict]) -> list[dict]:
    orig = (mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log)
    mod.fetch_run_jobs = lambda run_id: jobs
    mod.fetch_annotations = lambda job_id: []
    mod.fetch_job_log = lambda job_id: ""
    try:
        payload = mod.analyse_runs([_run()])
    finally:
        mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log = orig
    return payload["rows"]


def test_fetch_run_jobs_demande_toutes_les_tentatives():
    """Le defaut doit porter `filter=all` (sinon la mort d'un run rejoue
    reste invisible), et `all_attempts=False` doit rendre `filter=latest`."""
    seen: list[str] = []

    def fake_gh_api(path: str, params: str = "") -> dict:
        seen.append(params)
        return {"jobs": []}

    orig = mod.gh_api
    mod.gh_api = fake_gh_api
    try:
        mod.fetch_run_jobs(123)
        mod.fetch_run_jobs(123, all_attempts=False)
    finally:
        mod.gh_api = orig
    assert "filter=all" in seen[0], seen
    assert "filter=latest" in seen[1], seen


def test_une_mort_anterieure_vient_en_superseded_death():
    """Un job mort puis rejoue VERT : la mort doit etre visible, et neutre
    (ni infra ni contenu) -- avant le correctif, elle sortait en
    REAL_STEP_FAILURE, c'est-a-dire en faux rouge de contenu."""
    jobs = [
        _job(156294036666, attempt=2, conclusion="failure"),
        _job(156303257143, attempt=3, conclusion="success"),
    ]
    rows = _rows(jobs)
    classes = [r["class"] for r in rows]
    assert "SUPERSEDED_DEATH" in classes, classes
    assert "REAL_STEP_FAILURE" not in classes, classes
    row = next(r for r in rows if r["class"] == "SUPERSEDED_DEATH")
    assert row["job_id"] == 156294036666, row
    assert row["attempt"] == 2, row
    assert row["resolved"] is True, row


def test_la_tentative_courante_garde_son_verdict():
    """Quand la reprise echoue aussi, la ligne courante reste un vrai
    verdict de contenu et la ligne anterieure est une mort remplacee
    NON resolue."""
    jobs = [
        _job(155865438126, attempt=1, conclusion="failure"),
        _job(156294036666, attempt=2, conclusion="failure"),
    ]
    rows = _rows(jobs)
    classes = [r["class"] for r in rows]
    assert "REAL_STEP_FAILURE" in classes, classes
    assert "SUPERSEDED_DEATH" in classes, classes
    superseded = next(r for r in rows if r["class"] == "SUPERSEDED_DEATH")
    current = next(r for r in rows if r["class"] == "REAL_STEP_FAILURE")
    assert superseded["attempt"] == 1, superseded
    assert superseded["resolved"] is False, superseded
    assert current["attempt"] == 2, current


def test_le_compte_ne_melange_pas_les_deux_familles():
    """SUPERSEDED_DEATH reste une classe a part : ni infra ni contenu."""
    jobs = [
        _job(1, attempt=1, conclusion="failure"),
        _job(2, attempt=2, conclusion="success"),
    ]
    rows = _rows(jobs)
    counts: dict[str, int] = {}
    for row in rows:
        counts[row["class"]] = counts.get(row["class"], 0) + 1
    assert counts.get("SUPERSEDED_DEATH") == 1, counts
    assert counts.get("REAL_STEP_FAILURE", 0) == 0, counts
    assert "SUPERSEDED_DEATH" not in mod.INFRA_DEATH_CLASSES


def test_le_watchdog_du_depot_est_lu_comme_une_mort_de_parc():
    """Le garde-fou xdist du depot (`scripts/ci/xdist_watchdog.py`) tue un
    groupe rendu muet : le job echoue SANS nommer aucun test. Sans sa
    signature dans la liste, le classifieur rendait un faux rouge de
    contenu (mesure : job 156294036666, PR #33013)."""
    log = (
        "2026-12-20T17:01:48Z ##[error]XDIST-WATCHDOG: BLOQUE -- silence de "
        "sortie depuis 480 s (limite 480 s), mur du job non atteint\n"
        "2026-12-20T17:01:48Z ##[error]XDIST-WATCHDOG: workers morts : gw0\n"
    )
    assert mod.worker_death_from_log(log) is True
    assert "short test summary" not in log
