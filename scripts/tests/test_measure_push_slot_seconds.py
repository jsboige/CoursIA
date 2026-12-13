"""Tests de l'organe de mesure de la charge runner d'un push (#22209).

Le contrat verifie ici est le critere 1 de #22209 : un push donne un nombre
de jobs `self-hosted` et une somme de secondes-slot. Les tests sont
hermetiques : aucun appel reseau, la collecte est simulee par un `fetch`
faux, et le rejeu passe par un instantane ecrit sur disque.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import measure_push_slot_seconds as mpss  # noqa: E402


def _job(**kwargs) -> dict:
    base = {
        "id": 1,
        "name": "garde",
        "status": "completed",
        "conclusion": "success",
        "created_at": "2026-12-13T10:00:00Z",
        "started_at": "2026-12-13T10:00:10Z",
        "completed_at": "2026-12-13T10:01:10Z",
        "labels": ["self-hosted", "coursia-ephemeral"],
        "runner_name": "myia-ai-01-wsl-3",
        "runner_group_name": "self-hosted",
    }
    base.update(kwargs)
    return base


def _snapshot(runs: list[dict], **kwargs) -> dict:
    base = {
        "repo": "jsboige/CoursIA",
        "head_sha": "abc1234def567",
        "collected_at": "2026-12-13T12:00:00Z",
        "runs_total": len(runs),
        "runs_collected": len(runs),
        "jobs_total": sum(len(run["jobs"]) for run in runs),
        "jobs_collected": sum(len(run["jobs"]) for run in runs),
        "runs": runs,
    }
    base.update(kwargs)
    return base


class TestAnalyse:
    def test_le_job_self_hosted_compte_une_seconde_slot_par_seconde(self):
        snapshot = _snapshot([
            {"id": 1, "name": "Always-on guards", "jobs": [_job()]},
        ])
        analyse = mpss.analyze(snapshot)
        assert analyse["self_hosted_jobs"] == 1
        assert analyse["slot_seconds"] == 60
        assert analyse["wait_seconds"] == 10
        assert analyse["complete"] is True

    def test_un_job_heberge_ne_compte_pas_de_slot(self):
        heberge = _job(labels=["ubuntu-latest"], runner_name="GitHub Actions 7")
        snapshot = _snapshot([{"id": 1, "name": "CodeQL", "jobs": [heberge]}])
        analyse = mpss.analyze(snapshot)
        assert analyse["self_hosted_jobs"] == 0
        assert analyse["hosted_jobs"] == 1
        assert analyse["slot_seconds"] == 0

    def test_un_job_incomplet_n_est_pas_un_job_de_zero_seconde(self):
        annule = _job(completed_at=None, status="cancelled", conclusion="cancelled")
        snapshot = _snapshot([{"id": 1, "name": "PR gate", "jobs": [annule]}])
        analyse = mpss.analyze(snapshot)
        assert analyse["incomplete_jobs"] == 1
        assert analyse["complete"] is False
        assert any("sans horodatage de fin" in probleme for probleme in analyse["problems"])

    def test_une_collecte_tronquee_rend_la_mesure_incomplete(self):
        snapshot = _snapshot(
            [{"id": 1, "name": "PR gate", "jobs": [_job()]}],
            runs_total=4,
            jobs_total=9,
            jobs_collected=1,
        )
        analyse = mpss.analyze(snapshot)
        assert analyse["complete"] is False
        assert any("runs tronques" in probleme for probleme in analyse["problems"])
        assert any("jobs tronques" in probleme for probleme in analyse["problems"])

    def test_la_ventilation_par_workflow_somme_les_secondes(self):
        snapshot = _snapshot([
            {"id": 1, "name": "Always-on guards", "jobs": [_job()]},
            {"id": 2, "name": "PR gate", "jobs": [_job(id=2), _job(id=3)]},
        ])
        analyse = mpss.analyze(snapshot)
        assert analyse["slot_seconds_by_workflow"]["Always-on guards"] == 60
        assert analyse["slot_seconds_by_workflow"]["PR gate"] == 120
        assert analyse["self_hosted_jobs_by_workflow"]["PR gate"] == 2
        assert sum(analyse["slot_seconds_by_workflow"].values()) == analyse["slot_seconds"]


class TestCollecte:
    def test_la_collecte_aggrege_runs_et_jobs(self):
        pages = {
            "repos/o/r/actions/runs?head_sha=abc&per_page=100&page=1": {
                "total_count": 1,
                "workflow_runs": [{"id": 7, "name": "PR gate", "event": "pull_request"}],
            },
            "repos/o/r/actions/runs/7/jobs?per_page=100&page=1": {
                "total_count": 2,
                "jobs": [_job(id=1), _job(id=2)],
            },
        }

        def fetch(endpoint: str):
            return pages[endpoint]

        snapshot = mpss.collect_snapshot("o/r", "abc", fetch=fetch)
        assert snapshot["runs_total"] == 1
        assert snapshot["runs_collected"] == 1
        assert snapshot["jobs_collected"] == 2
        assert snapshot["runs"][0]["name"] == "PR gate"
        assert snapshot["runs"][0]["jobs"][0]["labels"] == ["self-hosted", "coursia-ephemeral"]

    def test_une_reponse_inattendue_leve_une_erreur_de_mesure(self):
        def fetch(endpoint: str):
            return {"total_count": 0}

        with pytest.raises(mpss.MeasurementError):
            mpss.collect_snapshot("o/r", "abc", fetch=fetch)


class TestRendu:
    def test_le_tableau_markdown_porte_les_deux_mesures_du_critere_1(self):
        snapshot = _snapshot([{"id": 1, "name": "Always-on guards", "jobs": [_job()]}])
        rendu = mpss.render_markdown(mpss.analyze(snapshot))
        assert "Jobs `self-hosted`" in rendu
        assert "Secondes-slot" in rendu
        assert "**60**" in rendu

    def test_le_rejeu_depuis_un_fichier_rend_le_meme_verdict(self, tmp_path, capsys):
        snapshot = _snapshot([{"id": 1, "name": "PR gate", "jobs": [_job()]}])
        chemin = tmp_path / "instantane.json"
        chemin.write_text(json.dumps(snapshot), encoding="utf-8")
        code = mpss.main(["--input", str(chemin), "--markdown"])
        sortie = capsys.readouterr().out
        assert code == mpss.EXIT_OK
        assert "Secondes-slot" in sortie

    def test_un_rejeu_incomplet_sort_en_code_2(self, tmp_path):
        snapshot = _snapshot(
            [{"id": 1, "name": "PR gate", "jobs": [_job(completed_at=None)]}],
            runs_total=2,
        )
        chemin = tmp_path / "instantane.json"
        chemin.write_text(json.dumps(snapshot), encoding="utf-8")
        code = mpss.main(["--input", str(chemin)])
        assert code == mpss.EXIT_INCOMPLETE
