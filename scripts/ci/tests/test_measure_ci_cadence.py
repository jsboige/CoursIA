"""Tests de `measure_ci_cadence` (issue #32975).

Ce que la suite verrouille, dans l'ordre :

1. **la grandeur des 42,6 min** : population push/main de scripts-tests.yml,
   runs sans verdict exclus du dénominateur, p90 au rang le plus proche
   (`int(n * 0,9)`) comme `main_red_sentinel.measure_latency` ;
2. **la ventilation par réserve** : étiquettes hébergée, `coursia-linux`,
   `coursia-waiter`, inconnue ; jamais de déduction silencieuse ;
3. **les trois temps séparés** : attente avant admission, durée d'exécution,
   intervalle entre terminaisons, avec exclusions comptées (censurés,
   jamais démarrés, horodatages inversés) ;
4. **la cadence déclarée** : lecture des crons testée, couverture sur la
   fenêtre réellement lue, troncature distinguée d'une vraie lacune ;
5. **les modes** : hors ligne sans réseau, en ligne avec `fetch` injecté,
   instrument cassé en sortie 2.
"""
import importlib.util
import json
import sys
from pathlib import Path

import pytest

_ROOT = Path(__file__).resolve().parents[3]
_SPEC = importlib.util.spec_from_file_location(
    "measure_ci_cadence",
    Path(__file__).resolve().parents[1] / "measure_ci_cadence.py",
)
mod = importlib.util.module_from_spec(_SPEC)
sys.modules["measure_ci_cadence"] = mod
_SPEC.loader.exec_module(mod)

PUSH_PATH = ".github/workflows/scripts-tests.yml"


def _run(run_id=1, created="2026-12-19T10:00:00Z", updated="2026-12-19T10:30:00Z",
         conclusion="success", status="completed", event="push", branch="main",
         path=PUSH_PATH, run_started_at=None):
    return {
        "id": run_id, "path": path, "event": event, "head_branch": branch,
        "status": status, "conclusion": conclusion, "created_at": created,
        "updated_at": updated, "run_started_at": run_started_at or created,
    }


def _job(job_id=1, labels=("ubuntu-latest",), created="2026-12-19T10:00:00Z",
         started="2026-12-19T10:00:00Z", completed="2026-12-19T10:01:00Z",
         status="completed", conclusion="success", runner_name="GitHub Actions 1"):
    return {
        "id": job_id, "run_id": 1, "name": f"job-{job_id}", "status": status,
        "conclusion": conclusion, "labels": list(labels),
        "runner_name": runner_name, "created_at": created,
        "started_at": started, "completed_at": completed,
    }


# --- 1. grandeur « 42,6 min » ------------------------------------------------

def test_sentinel_exclut_les_runs_sans_verdict_du_denominateur():
    runs = [
        _run(1, updated="2026-12-19T10:30:00Z"),                    # success, 30 min
        _run(2, updated="2026-12-19T11:00:00Z", conclusion="failure"),  # 60 min
        _run(3, updated="2026-12-19T11:30:00Z", conclusion="timed_out"),  # 90 min
        _run(4, updated="2026-12-19T10:05:00Z", conclusion="cancelled"),
    ]
    out = mod.sentinel_latency(runs, latest=None)
    assert out["n_selected"] == 4
    assert out["n_verdict"] == 3
    assert out["exclusions"]["sans_verdict"] == 1
    assert out["mediane"] == 60.0
    assert out["p90"] == 90.0
    assert out["min"] == 30.0
    assert out["max"] == 90.0
    assert out["taux_annules_pct"] == 25.0


def test_sentinel_p90_au_rang_le_plus_proche_pas_interpole():
    runs = [
        _run(i, created="2026-12-19T10:00:00Z",
             updated=f"2026-12-19T{10 + i // 60:02d}:{i % 60:02d}:00Z")
        for i in range(1, 11)
    ]
    out = mod.sentinel_latency(runs, latest=None)
    assert out["n_verdict"] == 10
    # int(10 * 0.9) = 9 -> 10e valeur = 10 min. Une interpolation donnerait 9,1.
    assert out["p90"] == 10.0


def test_sentinel_p90_quinze_valeurs_tronque_sans_arrondir():
    runs = [
        _run(i, created="2026-12-19T10:00:00Z",
             updated=f"2026-12-19T10:{i:02d}:00Z")
        for i in range(1, 16)
    ]
    out = mod.sentinel_latency(runs, latest=None)
    # int(15 * 0.9) = 13 : index 13, donc quatorzième valeur.
    # round(15 * 0.9) = 14 donnerait au contraire la quinzième.
    assert out["n_verdict"] == 15
    assert out["p90"] == 14.0


def test_sentinel_filtre_push_main_et_prend_les_plus_recents():
    runs = [
        _run(1, created="2026-12-19T10:00:00Z", event="pull_request"),
        _run(2, created="2026-12-19T11:00:00Z", branch="feature/x"),
        _run(3, created="2026-12-19T12:00:00Z"),
        _run(4, created="2026-12-19T13:00:00Z"),
    ]
    out = mod.sentinel_latency(runs, latest=1)
    assert out["n_selected"] == 1
    assert out["span"]["plus_recent_created_at"] == "2026-12-19T13:00:00Z"


def test_une_annulation_ne_change_pas_la_mediane_de_la_sentinelle():
    """Témoin : la grandeur des 42,6 min est aveugle à la cadence de runners.

    Ajouter des runs annulés (qui ont pourtant consommé/file d'attente) ne
    déplace ni la médiane ni le dénominateur : ce n'est pas une cadence.
    """
    base = [_run(1, updated="2026-12-19T10:30:00Z")]
    with_cancelled = base + [
        _run(2, updated="2026-12-19T10:01:00Z", conclusion="cancelled"),
        _run(3, updated="2026-12-19T10:02:00Z", conclusion="cancelled"),
    ]
    assert mod.sentinel_latency(base, latest=None)["mediane"] == 30.0
    assert mod.sentinel_latency(with_cancelled, latest=None)["mediane"] == 30.0
    assert mod.sentinel_latency(with_cancelled, latest=None)["n_verdict"] == 1


# --- 2. réserves -------------------------------------------------------------

@pytest.mark.parametrize("labels,runner,expected", [
    (["ubuntu-latest"], "GitHub Actions 12", mod.RESERVE_HOSTED),
    (["self-hosted", "coursia-ephemeral", "coursia-linux"],
     "myia-po-2023-linux-docker-1", mod.RESERVE_LINUX),
    (["self-hosted", "coursia-waiter"], "myia-ai-01-linux-waiter-6", mod.RESERVE_WAITER),
    (["self-hosted", "coursia-linux", "coursia-waiter"], None, mod.RESERVE_WAITER),
    (["self-hosted", "coursia-fast-guards"], "hote-slot-1", mod.RESERVE_SELF_OTHER),
    ([], "", mod.RESERVE_UNKNOWN),
    ([], "GitHub Actions 7", mod.RESERVE_HOSTED),
    (["Self-Hosted", "COURSIA-LINUX"], None, mod.RESERVE_LINUX),
])
def test_reserve_lue_depuis_les_etiquettes(labels, runner, expected):
    job = {"labels": labels, "runner_name": runner}
    assert mod.reserve_of_job(job) == expected


# --- 3. attente, exécution, terminaisons ------------------------------------

def test_attente_et_execution_par_reserve():
    jobs = [
        _job(1, labels=["ubuntu-latest"], created="2026-12-19T10:00:00Z",
             started="2026-12-19T10:10:00Z", completed="2026-12-19T10:30:00Z"),
        _job(2, labels=["self-hosted", "coursia-linux"],
             created="2026-12-19T10:00:00Z", started="2026-12-19T10:30:00Z",
             completed="2026-12-19T11:10:00Z", runner_name="myia-x-linux-docker-1"),
        _job(3, labels=["self-hosted", "coursia-waiter"],
             created="2026-12-19T10:00:00Z", started="2026-12-19T10:00:30Z",
             completed="2026-12-19T10:02:30Z", runner_name="myia-x-waiter-1"),
    ]
    out = mod.analyze_jobs(jobs)
    assert out[mod.RESERVE_HOSTED]["queue_wait_minutes"]["p50"] == 10.0
    assert out[mod.RESERVE_HOSTED]["runtime_minutes"]["p50"] == 20.0
    assert out[mod.RESERVE_LINUX]["queue_wait_minutes"]["p50"] == 30.0
    assert out[mod.RESERVE_LINUX]["runtime_minutes"]["p50"] == 40.0
    assert out[mod.RESERVE_WAITER]["queue_wait_minutes"]["p50"] == 0.5
    assert out[mod.RESERVE_WAITER]["runtime_minutes"]["p50"] == 2.0
    assert out[mod.RESERVE_UNKNOWN]["jobs"] == 0


def test_exclusions_comptees_et_jamais_converties_en_duree_nulle():
    jobs = [
        _job(1, status="in_progress", started=None, completed=None),
        _job(2, started=None, completed=None),  # jamais démarré
        _job(3, started="2026-12-19T10:05:00Z", completed="2026-12-19T10:04:00Z"),
        _job(4, created="2026-12-19T10:00:00Z",
             started="2026-12-19T10:01:00Z", completed="2026-12-19T10:03:00Z"),
    ]
    out = mod.analyze_jobs(jobs)[mod.RESERVE_HOSTED]
    assert out["jobs"] == 4
    assert out["timed_jobs"] == 1
    assert out["exclusions"] == {
        "incomplete_or_running": 1, "never_started": 1,
        "missing_timestamps": 0, "timestamp_skew": 1,
    }
    assert out["queue_wait_minutes"]["n"] == 1
    assert out["runtime_minutes"]["n"] == 1


def test_intervalle_entre_deux_terminaisons_successives():
    jobs = [
        _job(1, labels=["self-hosted", "coursia-linux"],
             completed="2026-12-19T10:00:00Z"),
        _job(2, labels=["self-hosted", "coursia-linux"],
             completed="2026-12-19T10:30:00Z"),
        _job(3, labels=["self-hosted", "coursia-linux"],
             completed="2026-12-19T11:00:00Z"),
    ]
    for job in jobs:
        job["started_at"] = job["created_at"] = "2026-12-19T09:59:00Z"
    term = mod.analyze_jobs(jobs)[mod.RESERVE_LINUX]["terminations"]
    assert term["n"] == 3
    assert term["interval_minutes"]["p50"] == 30.0
    assert term["span_minutes"] == 60.0
    assert term["per_hour"] == 2.0


# --- 4. crons et cadence déclarée --------------------------------------------

@pytest.mark.parametrize("cron,per_day,interval", [
    ("31 * * * *", 24, 60.0),
    ("11,41 * * * *", 48, 30.0),
    ("23,53 * * * *", 48, 30.0),
    ("4-59/12 * * * *", 120, 12.0),
])
def test_lecture_des_crons_observes(cron, per_day, interval):
    parsed = mod.cron_minutes(cron)
    assert parsed is not None
    assert parsed["per_day"] == per_day
    assert parsed["interval_minutes"] == interval


def test_cron_restreint_ou_illisible_rend_none():
    assert mod.cron_minutes("17 5 * * 1") is None
    assert mod.cron_minutes("61 * * * *") is None
    assert mod.cron_minutes("pas un cron") is None


def test_comparaison_ordonnanceur_compte_les_schedule_et_la_couverture():
    runs = [
        _run(i, path=".github/workflows/ci-overflow-probe.yml",
             event="schedule", created=f"2026-12-19T{10 + i:02d}:00:00Z")
        for i in range(3)
    ] + [
        _run(10 + i, path=".github/workflows/ci-overflow-probe.yml",
             event="workflow_run", created=f"2026-12-19T{10 + i:02d}:30:00Z")
        for i in range(2)
    ]
    since = mod.parse_time("2026-12-19T00:00:00Z")
    until = mod.parse_time("2026-12-20T00:00:00Z")
    declared = {"ci-overflow-probe.yml": {
        "cron": ["4-59/12 * * * *"], "source": "x"}}
    rows = mod.scheduler_comparison(
        runs, declared, since, until, collection={"scheduled_runs": {
            "ci-overflow-probe.yml": {"pages": 1, "kept": 5}}})
    row = rows[0]
    assert row["expected_per_day"] == 120
    assert row["observed_runs_window"] == 5
    assert row["observed_by_event"] == {"schedule": 3, "workflow_run": 2}
    assert row["observed_schedule_per_day"] == 3.0
    assert row["coverage_pct"] == 2.5
    assert row["declared_interval_minutes"] == 12.0
    assert row["fenetre_couverte"]["tronquee"] is False


def test_collecte_tronquee_restreint_la_fenetre_couverte():
    runs = [
        _run(i, path=".github/workflows/linux-runner-starvation-advisory.yml",
             event="schedule", created="2026-12-18T00:00:00Z")
        for i in range(2)
    ]
    since = mod.parse_time("2026-12-12T00:00:00Z")
    until = mod.parse_time("2026-12-19T12:00:00Z")
    declared = {"linux-runner-starvation-advisory.yml": {
        "cron": ["19,49 * * * *"], "source": "x"}}
    rows = mod.scheduler_comparison(
        runs, declared, since, until, collection={"scheduled_runs": {
            "linux-runner-starvation-advisory.yml": {"pages": 25, "kept": 2500}}})
    row = rows[0]
    assert row["fenetre_couverte"]["tronquee"] is True
    # 2 runs sur 1,5 jour réellement lus (18/12 00:00 -> 19/12 12:00) :
    # attendus 48 * 1,5 = 72 ticks, et non 48 * 7,5 = 360.
    assert row["observed_schedule_per_day"] == 1.333
    assert row["expected_ticks_window"] == 72.0


# --- 5. cadence des runs ------------------------------------------------------

def test_cadence_des_runs_distingue_duree_et_intervalle():
    runs = [
        _run(1, created="2026-12-19T10:00:00Z", updated="2026-12-19T10:10:00Z"),
        _run(2, created="2026-12-19T10:05:00Z", updated="2026-12-19T10:25:00Z"),
        _run(3, created="2026-12-19T10:10:00Z", updated="2026-12-19T10:11:00Z",
             status="in_progress", conclusion=None),
    ]
    since = mod.parse_time("2026-12-19T10:00:00Z")
    until = mod.parse_time("2026-12-19T11:00:00Z")
    out = mod.analyze_runs(runs, since, until, by_workflow=False)["global"]
    assert out["runs"] == 3
    assert out["completed"] == 2
    assert out["exclusions"]["incomplete_or_running"] == 1
    assert out["duration_minutes"]["p50"] == 15.0
    assert out["inter_completion_minutes"]["p50"] == 15.0
    assert out["runs_par_heure"] == 3.0


# --- 6. assemblage et CLI ------------------------------------------------------

def _snapshot():
    return {
        "schema": 1,
        "repo": "jsboige/CoursIA",
        "source": "test",
        "collected_at": "2026-12-19T12:00:00Z",
        "windows": {
            "recent": {"since": "2026-12-19T11:00:00Z",
                       "until": "2026-12-19T12:00:00Z"},
            "week": {"since": "2026-12-12T12:00:00Z",
                     "until": "2026-12-19T12:00:00Z"},
        },
        "declared_schedules": {"ci-overflow-controller.yml": {
            "cron": ["31 * * * *"], "source": "workflow:73,120"}},
        "collection": {"scheduled_runs": {
            "ci-overflow-controller.yml": {"pages": 1, "kept": 1}}},
        "runs": [
            _run(1, created="2026-12-19T11:10:00Z",
                 updated="2026-12-19T11:40:00Z"),
            _run(2, created="2026-12-19T11:50:00Z",
                 updated="2026-12-19T11:55:00Z", conclusion="cancelled"),
        ],
        "jobs": [
            _job(1, labels=["self-hosted", "coursia-linux"]),
            _job(2, labels=["self-hosted", "coursia-waiter"]),
        ],
    }


def test_analyze_snapshot_rend_les_sections_attendues():
    report = mod.analyze_snapshot(_snapshot())
    sentinel = report["sentinel_reproduction"]["grandeur_42_6_min"]
    assert sentinel["n_selected"] == 2
    assert sentinel["n_verdict"] == 1
    assert sentinel["mediane"] == 30.0
    assert report["reserves"][mod.RESERVE_LINUX]["timed_jobs"] == 1
    assert report["reserves"][mod.RESERVE_WAITER]["timed_jobs"] == 1
    assert report["limites"]
    assert report["comparaison_ordonnanceurs"][0]["expected_per_day"] == 24


def test_instantané_sans_runs_leve_une_mesure_cassee():
    with pytest.raises(mod.MeasurementError):
        mod.analyze_snapshot({"jobs": []})


def test_cli_hors_ligne_rend_le_json_sans_appel_reseau(tmp_path, capsys, monkeypatch):
    def interdit(_endpoint):
        raise AssertionError("le mode hors ligne ne doit pas appeler le réseau")

    monkeypatch.setattr(mod, "_gh_api", interdit)
    path = tmp_path / "snapshot.json"
    path.write_text(json.dumps(_snapshot()), encoding="utf-8")
    assert mod.main(["--runs-json", str(path), "--json"]) == 0
    charge = json.loads(capsys.readouterr().out)
    assert charge["sentinel_reproduction"]["grandeur_42_6_min"]["mediane"] == 30.0


def test_cli_instantané_illisible_sort_2(tmp_path, capsys):
    path = tmp_path / "casse.json"
    path.write_text("{pas du json", encoding="utf-8")
    assert mod.main(["--runs-json", str(path)]) == 2
    assert "INSTRUMENT CASSE" in capsys.readouterr().err


def test_cli_sans_fenetre_en_mode_reseau_sort_2(capsys):
    assert mod.main([]) == 2
    assert "INSTRUMENT CASSE" in capsys.readouterr().err


def test_rendu_texte_nomme_la_grandeur_et_les_reserves():
    report = mod.analyze_snapshot(_snapshot())
    text = mod.render_text(report)
    assert "42,6 min" in text
    assert mod.RESERVE_LINUX in text
    assert "Ordonnanceurs" in text


# --- 7. collecte en ligne avec fetch injecté ----------------------------------

def _fake_fetch(endpoints):
    def fetch(endpoint):
        for marker, payload in endpoints:
            if marker in endpoint:
                return payload
        raise AssertionError(f"endpoint inattendu: {endpoint}")
    return fetch


def test_collect_live_pagine_et_dedoublonne_par_run():
    since = mod.parse_time("2026-12-18T12:00:00Z")
    until = mod.parse_time("2026-12-19T12:00:00Z")
    run = _run(42, created="2026-12-19T11:30:00Z", updated="2026-12-19T11:40:00Z")
    page_runs = {"workflow_runs": [run], "total_count": 1}
    page_jobs = {"jobs": [
        _job(1, labels=["self-hosted", "coursia-linux"]),
        _job(2, labels=["ubuntu-latest"]),
    ], "total_count": 2}
    fetch = _fake_fetch([
        ("/actions/runs?", {"workflow_runs": [], "total_count": 0}),
        ("/workflows/ci-overflow-controller.yml/runs?",
         {"workflow_runs": [], "total_count": 0}),
        ("/workflows/scripts-tests.yml/runs?", page_runs),
        ("/jobs?", page_jobs),
    ])
    snapshot = mod.collect_live(
        "jsboige/CoursIA", since, until,
        workflows=["ci-overflow-controller.yml"],
        job_sources={"scripts-tests.yml": 2},
        fetch=fetch,
    )
    assert len(snapshot["runs"]) == 1
    assert snapshot["runs"][0]["id"] == 42
    assert len(snapshot["jobs"]) == 2
    assert snapshot["windows"]["week"]["since"].startswith("2026-12-18T12:00:00")


def test_collect_live_erreur_api_leve_une_mesure_cassee():
    def casse(endpoint):
        return {"inattendu": True}

    since = mod.parse_time("2026-12-18T12:00:00Z")
    until = mod.parse_time("2026-12-19T12:00:00Z")
    with pytest.raises(mod.MeasurementError):
        mod.collect_live("jsboige/CoursIA", since, until, [], {}, fetch=casse)


def test_gh_absent_ou_en_echec_rend_une_mesure_cassee(monkeypatch):
    class Resultat:
        returncode = 127
        stdout = ""
        stderr = "gh: not found"

    monkeypatch.setattr(mod.subprocess, "run", lambda *a, **k: Resultat())
    with pytest.raises(mod.MeasurementError):
        mod._gh_api("repos/x/y/actions/runs")
