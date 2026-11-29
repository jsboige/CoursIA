#!/usr/bin/env python3
"""test_measure_checkout_p90.py — un job annule avec etape de checkout present
est compte comme « sans duree mesurable », jamais lu comme une part nulle.

Covers scripts/ci/measure_checkout_p90.py (issue #26468). L'hypothese du fil
c0185 : un checkout qui accroche jusqu'au timeout laisse un job `cancelled`
dont l'etape de checkout a un `started_at` mais PAS de `completed_at`. Le job
n'a donc aucune duree mesurable et l'organe l'exclut du p90 par construction —
il DOIT le compter dans `part_du_checkout.jobs_avec_checkout_sans_duree_de_job`
pour que la taille des populations ne se devine pas. Le test montre la classe
ET le contraste : un job normal, lui, est mesure (pas compte comme sans duree).

Usage :
    pytest tests/test_measure_checkout_p90.py -v
"""

from __future__ import annotations

import importlib.util
import json
import sys
import types
from datetime import datetime, timedelta, timezone
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "ci" / "measure_checkout_p90.py"
FMT = "%Y-%m-%dT%H:%M:%SZ"


def _load(monkeypatch, runs, jobs_by_run):
    """Charge l'organe et remplace SON `subprocess` (pas le singleton global)."""
    spec = importlib.util.spec_from_file_location("mcp90", SCRIPT)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)

    def fake_run(cmd, capture_output=True, text=True, **kw):
        assert cmd[:2] == ["gh", "api"]
        path = cmd[2]
        if "/actions/runs?" in path:
            payload = {"total_count": len(runs), "workflow_runs": runs}
        elif "/actions/runs/" in path and "/jobs" in path:
            run_id = int(path.split("/actions/runs/")[1].split("/")[0])
            jobs = jobs_by_run.get(run_id, [])
            payload = {"total_count": len(jobs), "jobs": jobs}
        else:
            raise AssertionError(f"chemin inattendu : {path}")
        return types.SimpleNamespace(returncode=0, stdout=json.dumps(payload), stderr="")

    # stubs sur l'INSTANCE du module uniquement : muters `m.subprocess` /
    # `m.time` direct ne pollue pas les singletons globaux que les tests
    # voisins partagent (raisonnement identique a test_release_parked_runs.py).
    m.subprocess = types.SimpleNamespace(run=fake_run)
    m.time = types.SimpleNamespace(sleep=lambda s: None)
    return m


def _hung_checkout_job(job_id: int) -> dict:
    """Job annule : le checkout a un started_at mais PAS de completed_at."""
    return {
        "id": job_id,
        "status": "completed",
        "conclusion": "cancelled",
        "started_at": "2026-11-28T14:00:00Z",
        "completed_at": None,  # annule au timeout -> aucune duree mesurable
        "steps": [
            {
                "name": "actions/checkout",
                "started_at": "2026-11-28T14:00:05Z",
                "completed_at": None,  # accroche : demarre, ne termine jamais
            },
        ],
    }


def _measured_job(job_id: int) -> dict:
    """Job normal : checkout complete (1 min) dans un job de 5 min."""
    return {
        "id": job_id,
        "status": "completed",
        "conclusion": "success",
        "started_at": "2026-11-28T14:00:00Z",
        "completed_at": "2026-11-28T14:05:00Z",
        "steps": [
            {
                "name": "actions/checkout",
                "started_at": "2026-11-28T14:00:05Z",
                "completed_at": "2026-11-28T14:01:05Z",
            },
        ],
    }


def test_job_annule_checkout_present_compte_sans_duree(monkeypatch, capsys):
    """La classe de #26468 : 1 run, un job annule (checkout present) + 1 mesure.
    Le job annule est exclu du p90 (aucune duree) mais compte dans le compteur
    dedie ; le job normal, lui, est mesure et PAS compte comme sans duree."""
    now = datetime.now(timezone.utc).replace(microsecond=0)
    created = (now - timedelta(minutes=10)).strftime(FMT)
    runs = [{"id": 1001, "name": "Validation Matrix", "created_at": created}]
    jobs_by_run = {1001: [_hung_checkout_job(501), _measured_job(502)]}
    m = _load(monkeypatch, runs, jobs_by_run)

    monkeypatch.setattr(sys, "argv", ["measure_checkout_p90.py", "--hours", "1"])
    rc = m.main()
    report = json.loads(capsys.readouterr().out)

    assert rc == 0
    part = report["part_du_checkout"]
    # LA classe de #26468 : le job annule avec checkout present, sans duree
    assert part["jobs_avec_checkout_sans_duree_de_job"] == 1
    assert part["jobs_sans_duree_par_etat"] == {"completed:cancelled": 1}
    assert part["jobs_sans_duree_valide"] == 1
    # le job normal, lui, est mesure (pas compte comme sans duree)
    assert part["jobs_mesures_par_conclusion"] == {"success": 1}
