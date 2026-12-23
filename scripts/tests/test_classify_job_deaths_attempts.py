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

import json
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


def test_cli_sha_pagine_et_analyse_le_succes_rejoue(monkeypatch, capsys):
    sha = "a750815c4b95a0a44e75657f64e9a429dabf3314"
    calls = []
    replay = dict(_run(50641666315), conclusion="success", run_attempt=2)

    def fake_api(path, params=""):
        calls.append(params)
        if params.endswith("&page=1"):
            return {"workflow_runs": [dict(_run(i), conclusion="success") for i in range(100)]}
        return {"workflow_runs": [replay, replay, dict(_run(999), conclusion="skipped")]}

    monkeypatch.setattr(mod, "gh_api", fake_api)
    monkeypatch.setattr(mod, "fetch_run_jobs", lambda run_id: [
        _job(1, 1, "failure"), _job(2, 2, "success")
    ])
    monkeypatch.setattr(mod, "fetch_annotations", lambda job_id: [])
    monkeypatch.setattr(mod, "fetch_job_log", lambda job_id: "")
    monkeypatch.setattr(sys, "argv", ["classify", "--sha", sha, "--json"])
    assert mod.main() == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["runs_scanned"] == 1
    assert any(row["class"] == "SUPERSEDED_DEATH" for row in payload["rows"])
    assert len(calls) == 2
    assert all(f"head_sha={sha}" in call for call in calls)
    assert payload["rows"][0]["resolved"] is True


def test_cli_hours_selection_et_priorite(monkeypatch, capsys):
    calls = []

    def fake_api(path, params=""):
        calls.append(params)
        if "status=failure" in params:
            return {"workflow_runs": [_run(1)]}
        if "status=cancelled" in params:
            return {"workflow_runs": [dict(_run(1), conclusion="cancelled")]}
        return {"workflow_runs": [dict(_run(2), conclusion="success", run_attempt="2"),
                                  dict(_run(3), conclusion="success", run_attempt=1)]}

    scanned = []
    monkeypatch.setattr(mod, "gh_api", fake_api)
    monkeypatch.setattr(mod, "fetch_run_jobs", lambda run_id: scanned.append(run_id) or [])
    monkeypatch.setattr(sys, "argv", ["classify", "--hours", "24", "--json"])
    assert mod.main() == 0
    assert json.loads(capsys.readouterr().out)["runs_scanned"] == 2
    assert scanned == [1, 2]
    assert len(calls) == 3
    assert all("created=" in call for call in calls)


def test_succes_pagination_brute_et_plafond(monkeypatch, capsys):
    calls = []

    def fake_api(path, params=""):
        calls.append(params)
        if "status=success" not in params:
            return {"workflow_runs": [_run(1)] if "status=failure" in params else []}
        if params.endswith("&page=1"):
            return {"workflow_runs": [dict(_run(i + 10), conclusion="success", run_attempt=1)
                                      for i in range(100)]}
        return {"workflow_runs": [dict(_run(2), conclusion="success", run_attempt=2)]}

    monkeypatch.setattr(mod, "gh_api", fake_api)
    assert [r["id"] for r in mod.iter_red_runs("main", "push", "a..b", 2)] == [1, 2]
    assert any("status=success" in call and "page=2" in call for call in calls)
    assert "cap --max-runs=2" in capsys.readouterr().err


def test_limite_api_et_candidats_sha_historiques(monkeypatch, capsys):
    def fake_api(path, params=""):
        page = int(params.rsplit("=", 1)[1])
        return {"workflow_runs": [dict(_run(page * 100 + i), conclusion=None)
                                  for i in range(100)]}

    monkeypatch.setattr(mod, "gh_api", fake_api)
    monkeypatch.setattr(mod, "analyse_runs", lambda runs: {"rows": [], "counts": {}, "selected": len(runs)})
    monkeypatch.setattr(mod, "render_markdown", lambda payload: "")
    monkeypatch.setattr(sys, "argv", ["classify", "--sha", "a" * 40, "--json"])
    assert mod.main() == 0
    output = capsys.readouterr()
    assert json.loads(output.out)["selected"] == 1000
    assert "1000" in output.err


def test_succes_et_skipped_sans_annotations_mais_resolution_conservee(monkeypatch):
    jobs = [_job(1, 1, "failure"), _job(2, 2, "success"),
            _job(3, 1, "skipped", name="autre")]
    seen = []
    monkeypatch.setattr(mod, "fetch_run_jobs", lambda run_id: jobs)
    monkeypatch.setattr(mod, "fetch_annotations", lambda job_id: seen.append(job_id) or [])
    monkeypatch.setattr(mod, "fetch_job_log", lambda job_id: "")
    rows = mod.analyse_runs([_run()])["rows"]
    assert seen == [1]
    assert len(rows) == 1
    assert rows[0]["class"] == "SUPERSEDED_DEATH"
    assert rows[0]["resolved"] is True


def test_cli_created_cap_priorite_rouge(monkeypatch, capsys):
    calls = []

    def fake_api(path, params=""):
        calls.append(params)
        return {"workflow_runs": [_run(1), _run(2)]}

    monkeypatch.setattr(mod, "gh_api", fake_api)
    monkeypatch.setattr(mod, "fetch_run_jobs", lambda run_id: [])
    monkeypatch.setattr(sys, "argv", ["classify", "--created", "2026-12-19..2026-12-20",
                                      "--max-runs", "1", "--json"])
    assert mod.main() == 0
    output = capsys.readouterr()
    assert json.loads(output.out)["runs_scanned"] == 1
    assert len(calls) == 1 and "status=failure" in calls[0]
    assert "cap --max-runs=1" in output.err
