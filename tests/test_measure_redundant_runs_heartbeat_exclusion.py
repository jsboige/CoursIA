#!/usr/bin/env python3
"""Exclusion du heartbeat des deux advisories de famine (#22467, option (a)).

Decision du coordinateur `myia-ai-01` du 2026-12-05T15:05Z : les runs
`workflow_run` de `.github/workflows/coursia-waiter-starvation-advisory.yml`
et `.github/workflows/linux-runner-starvation-advisory.yml` sortent du compte
des premieres tentatives redondantes.

Ce que ces tests verrouillent :

  - le predicat est **etroit** : meme workflow ET evenement `workflow_run` ;
  - les runs `schedule` des memes workflows restent comptes ;
  - `runner-starvation-advisory.yml` n'est pas exclu (il n'est pas nomme) ;
  - le compte **litteral** survit dans `totals_before_exclusion`, et le bloc
    `exclusion` dit ce qui a ete retire ;
  - `exclude_heartbeat=False` rend le compte litteral seul.

Usage :
    pytest tests/test_measure_redundant_runs_heartbeat_exclusion.py -v
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts" / "ci"))

import measure_redundant_runs as mrr  # noqa: E402

WAITER = ".github/workflows/coursia-waiter-starvation-advisory.yml"
LINUX = ".github/workflows/linux-runner-starvation-advisory.yml"
OTHER_STARVATION = ".github/workflows/runner-starvation-advisory.yml"
PR_WORKFLOW = ".github/workflows/pr-gate.yml"

SHA = "a" * 40


def _run(
    path: str,
    event: str,
    idx: int,
    sha: str = SHA,
    pr: int | None = None,
    attempt: int = 1,
) -> dict:
    return {
        "id": idx,
        "path": path,
        "name": Path(path).stem,
        "head_sha": sha,
        "run_attempt": attempt,
        "created_at": f"2026-12-04T10:{idx:02d}:00Z",
        "event": event,
        "head_branch": "main",
        "pull_requests": [{"number": pr}] if pr else [],
    }


def test_predicat_etroit_workflow_et_evenement() -> None:
    assert mrr.is_excluded_heartbeat(_run(WAITER, "workflow_run", 1)) is True
    assert mrr.is_excluded_heartbeat(_run(LINUX, "workflow_run", 2)) is True
    # meme workflow, autre evenement : compte
    assert mrr.is_excluded_heartbeat(_run(WAITER, "schedule", 3)) is False
    assert mrr.is_excluded_heartbeat(_run(LINUX, "push", 4)) is False
    # meme evenement, workflow non nomme : compte
    assert mrr.is_excluded_heartbeat(_run(OTHER_STARVATION, "workflow_run", 5)) is False
    assert mrr.is_excluded_heartbeat(_run(PR_WORKFLOW, "workflow_run", 6)) is False


def test_heartbeat_retire_du_compte_et_litteral_conserve() -> None:
    """4 runs heartbeat = 2 redondantes exclues (un groupe par workflow) ; 1 reelle compte."""
    runs = [
        _run(WAITER, "workflow_run", 1),
        _run(WAITER, "workflow_run", 2),
        _run(LINUX, "workflow_run", 3),
        _run(LINUX, "workflow_run", 4),
        _run(PR_WORKFLOW, "pull_request", 5, pr=4242),
        _run(PR_WORKFLOW, "pull_request", 6, pr=4242),
    ]
    report = mrr.analyze(runs, {})

    assert report["totals"]["redundant_first_attempts"] == 1
    assert report["totals_before_exclusion"]["redundant_first_attempts"] == 3
    assert report["exclusion"]["redundant_first_attempts"] == 2
    assert report["exclusion"]["runs"] == 4
    assert report["exclusion"]["event"] == "workflow_run"
    assert set(report["exclusion"]["workflows"]) == {WAITER, LINUX}


def test_runs_schedule_des_advisories_restent_comptes() -> None:
    """Le heartbeat est le `workflow_run` ; une cadence `schedule` reste une redondance."""
    runs = [
        _run(WAITER, "schedule", 1),
        _run(WAITER, "schedule", 2),
    ]
    report = mrr.analyze(runs, {})

    assert report["totals"]["redundant_first_attempts"] == 1
    assert report["exclusion"]["redundant_first_attempts"] == 0
    assert report["exclusion"]["runs"] == 0


def test_runner_starvation_advisory_non_nomme_est_compte() -> None:
    """Le troisieme workflow de famine n'est pas exclu : la decision en nomme deux."""
    runs = [
        _run(OTHER_STARVATION, "workflow_run", 1),
        _run(OTHER_STARVATION, "workflow_run", 2),
    ]
    report = mrr.analyze(runs, {})

    assert report["totals"]["redundant_first_attempts"] == 1
    assert report["exclusion"]["runs"] == 0


def test_include_heartbeat_rend_le_litteral() -> None:
    runs = [
        _run(WAITER, "workflow_run", 1),
        _run(WAITER, "workflow_run", 2),
        _run(WAITER, "workflow_run", 3),
    ]
    literal = mrr.analyze(runs, {}, exclude_heartbeat=False)

    assert literal["totals"]["redundant_first_attempts"] == 2
    assert "exclusion" not in literal
    assert "totals_before_exclusion" not in literal


def test_render_publie_les_deux_comptes() -> None:
    runs = [
        _run(WAITER, "workflow_run", 1),
        _run(WAITER, "workflow_run", 2),
        _run(WAITER, "workflow_run", 3),
        _run(PR_WORKFLOW, "pull_request", 4, pr=99),
        _run(PR_WORKFLOW, "pull_request", 5, pr=99),
    ]
    text = mrr.render(mrr.analyze(runs, {}))

    assert "exclusion du heartbeat (#22467" in text
    assert "compte litteral AVANT exclusion : 3" in text
    assert "1 premieres tentatives redondantes" in text


def test_main_accepte_le_drapeau_include_heartbeat(tmp_path, capsys) -> None:
    """Le drapeau traverse le mode --input (rejeu d'un snapshot)."""
    import json

    snapshot = tmp_path / "snapshot.json"
    snapshot.write_text(
        json.dumps(
            {
                "runs": [
                    _run(WAITER, "workflow_run", 1),
                    _run(WAITER, "workflow_run", 2),
                ],
                "base_changes": {},
                "sample_truncated": False,
            }
        ),
        encoding="utf-8",
    )

    assert mrr.main(["--input", str(snapshot)]) == 0
    governing = capsys.readouterr().out
    assert "exclusion du heartbeat" in governing

    assert mrr.main(["--input", str(snapshot), "--include-heartbeat"]) == 0
    literal = capsys.readouterr().out
    assert "exclusion du heartbeat" not in literal
    assert "1 premieres tentatives redondantes" in literal
