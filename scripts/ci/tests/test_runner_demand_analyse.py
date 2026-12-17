"""Tests du module NEUF et PUR `scripts/ci/runner_demand_analyse.py`
(#26364, tranche T7).

La couche d'analyse de la demande de runners sort de l'organe
`scripts/ci/measure_runner_demand.py` vers ce module : l'organe garde la
collecte (reseau, fichiers, horloge, sortie), le module decide.

Trois contrats sont verifies ici :

1. la PURETE, sur l'arbre syntaxique du module : aucun acces au disque, au
   reseau, a l'horloge, a la sortie, ni import de l'organe ;
2. le COMPORTEMENT du module sur des structures figees ;
3. le COUPLAGE : l'organe reexporte les noms extraits et ne les redefinit
   plus (une redefinition casserait l'identite de `MeasurementError` et
   masquerait le module).
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "runner_demand_analyse.py"
ORGAN_PATH = HERE.parent / "measure_runner_demand.py"

#: Le module est charge par chemin, comme les modules de `scripts/ci/`.
spec = importlib.util.spec_from_file_location(
    "runner_demand_analyse", MODULE_PATH)
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)

spec_organe = importlib.util.spec_from_file_location(
    "measure_runner_demand_t7_118", ORGAN_PATH)
organe = importlib.util.module_from_spec(spec_organe)
sys.modules[spec_organe.name] = organe
spec_organe.loader.exec_module(organe)

ARBRE = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))

#: Les fonctions et la classe sortis de l'organe vers le module.
NOMS_DEPLACES = (
    "analyze",
    "_coresidence",
    "_runners_inventory",
    "_render_timing_groups",
    "_ratio_by_quantile",
    "host_of",
    "parse_time",
    "_timing_group",
    "_record_job",
    "_duration_minutes",
    "_runtime_percentiles",
    "_percentile",
    "iso_z",
)

BIBLIOTHEQUES_PURES = {"__future__", "re", "collections", "datetime",
                       "typing"}

APPELS_INTERDITS = {"open", "print", "input", "exec", "eval", "compile",
                    "__import__", "breakpoint", "globals", "locals", "vars",
                    "help", "exit", "quit"}

RACINES_INTERDITES = {"os", "sys", "subprocess", "socket", "time", "random",
                      "logging", "urllib", "requests", "httpx", "pathlib",
                      "shutil", "tempfile", "io", "asyncio", "threading",
                      "multiprocessing", "pickle", "sqlite3", "platform",
                      "getpass", "webbrowser", "ssl", "secrets", "uuid",
                      "importlib", "json"}

#: Lectures d'horloge. `strftime` n'y est PAS : formater un horodatage deja
#: recu dans le snapshot est une operation pure, pas une lecture d'horloge.
HORLOGE = {"now", "today", "utcnow", "fromtimestamp", "time", "monotonic",
           "perf_counter", "gmtime", "localtime"}

UTC = timezone.utc


# ---------------------------------------------------------------------------
# La purete, sur l'arbre syntaxique
# ---------------------------------------------------------------------------

def test_le_module_n_importe_que_des_bibliotheques_standard_pures():
    importes = set()
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            importes.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            assert noeud.module, "import relatif interdit dans le module pur"
            importes.add(noeud.module.split(".")[0])
    assert importes <= BIBLIOTHEQUES_PURES, importes - BIBLIOTHEQUES_PURES
    assert "measure_runner_demand" not in importes


def test_le_module_ne_touche_ni_au_disque_ni_au_reseau_ni_a_l_horloge():
    fautes = []
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Call):
            fonction = noeud.func
            if isinstance(fonction, ast.Name) and fonction.id in APPELS_INTERDITS:
                fautes.append(f"appel interdit {fonction.id} ligne {noeud.lineno}")
            if isinstance(fonction, ast.Attribute) and fonction.attr in HORLOGE:
                fautes.append(
                    f"lecture d'horloge {fonction.attr} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Attribute):
            if isinstance(noeud.value, ast.Name) and noeud.value.id in RACINES_INTERDITES:
                fautes.append(
                    f"racine interdite {noeud.value.id}.{noeud.attr} "
                    f"ligne {noeud.lineno}")
        if isinstance(noeud, ast.Name) and isinstance(noeud.ctx, ast.Load):
            if noeud.id in RACINES_INTERDITES:
                fautes.append(f"nom interdit {noeud.id} ligne {noeud.lineno}")
    assert not fautes, "\n".join(fautes)


def test_le_module_ne_contient_aucun_print_ni_aucun_code_de_sortie():
    interdits = {"print", "SystemExit", "exit"}
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Name):
            assert noeud.id not in interdits, (
                f"{noeud.id} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Attribute):
            assert noeud.attr not in {"write", "write_text", "write_bytes"}, (
                f"{noeud.attr} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name):
            assert noeud.func.id != "print", f"ligne {noeud.lineno}"


# ---------------------------------------------------------------------------
# Le comportement du module
# ---------------------------------------------------------------------------

def dt(hour=0, minute=0, second=0):
    return datetime(2026, 8, 24, hour, minute, second, tzinfo=UTC)


def job(job_id, created, started, completed, conclusion="success",
        runner_name=None, labels=None):
    return {
        "id": job_id,
        "name": f"job-{job_id}",
        "status": "completed" if completed else "queued",
        "conclusion": conclusion,
        "created_at": module.iso_z(created) if created else None,
        "started_at": module.iso_z(started) if started else None,
        "completed_at": module.iso_z(completed) if completed else None,
        "runner_name": runner_name,
        "labels": ["ubuntu-latest"] if labels is None else labels,
    }


def run(run_id, created, jobs, conclusion="success"):
    return {
        "id": run_id,
        "name": "Build",
        "event": "pull_request",
        "status": "completed",
        "conclusion": conclusion,
        "created_at": module.iso_z(created),
        "run_started_at": module.iso_z(created),
        "updated_at": module.iso_z(created),
        "head_repository": {"full_name": "jsboige/CoursIA"},
        "pull_requests": [{"number": 12}],
        "jobs": jobs,
    }


def snapshot(runs, runners=None, since=None, until=None):
    value = {
        "schema_version": 1,
        "repo": "jsboige/CoursIA",
        "since": module.iso_z(since or dt(0)),
        "until": module.iso_z(until or dt(1)),
        "runs": runs,
    }
    if runners is not None:
        value["runners"] = runners
    return value


def test_parse_time_et_iso_z_acceptent_z_et_exigent_le_fuseau():
    moment = module.parse_time("2026-08-24T09:30:00Z")
    assert moment == datetime(2026, 8, 24, 9, 30, tzinfo=UTC)
    assert module.iso_z(moment) == "2026-08-24T09:30:00Z"
    with pytest.raises(module.MeasurementError, match="timezone"):
        module.parse_time("2026-08-24T09:30:00")
    with pytest.raises(module.MeasurementError, match="ISO-8601"):
        module.parse_time("pas une date")


def test_host_of_regroupe_les_slots_et_refuse_les_noms_sans_suffixe():
    assert module.host_of("myia-po-2024-linux-docker-1") == "myia-po-2024-linux-docker"
    assert module.host_of("myia-po-2024-linux-docker-12") == "myia-po-2024-linux-docker"
    assert module.host_of("GitHub Actions 1") is None
    assert module.host_of("myia-po-2024-linux-docker") is None
    assert module.host_of("<unassigned>") is None
    assert module.host_of(None) is None


def test_percentile_et_ratio_by_quantile_rendent_les_extremites():
    assert module._percentile([], 0.5) is None
    assert module._percentile([1.0, 3.0], 0.5) == 2.0
    assert module._percentile([1.0, 2.0, 4.0], 0.9) == pytest.approx(3.6)
    assert module._ratio_by_quantile([], [1.0]) == {
        "p50": None, "p90": None, "max": None}
    assert module._ratio_by_quantile([2.0, 4.0], [1.0, 8.0]) == {
        "p50": 1.5, "p90": 1.921, "max": 2.0}


def test_timing_group_et_record_job_comptent_chaque_etat():
    groupe = module._timing_group()
    module._record_job(groupe, "timed", 1.0, 5.0)
    module._record_job(groupe, "incomplete", None, None)
    module._record_job(groupe, "skew", None, None)
    assert groupe["jobs"] == 3
    assert groupe["timed_jobs"] == 1
    assert groupe["incomplete_or_untimed_jobs"] == 1
    assert groupe["timestamp_skew_jobs"] == 1
    rendu = module._render_timing_groups({"z": groupe}, "label")
    assert rendu[0]["label"] == "z"
    assert rendu[0]["queue_wait_minutes"]["max"] == 1.0
    assert rendu[0]["runtime_minutes"]["p50"] == 5.0
    assert module._runtime_percentiles([]) == {"p50": None, "p90": None, "max": None}


def test_coresidence_croise_la_duree_avec_la_concurrence_par_hote():
    records = [
        {"host": "hote", "runner": "hote-1", "start": dt(0), "end": dt(0, 30),
         "work": 30.0},
        {"host": "hote", "runner": "hote-2", "start": dt(0, 15), "end": dt(0, 45),
         "work": 30.0},
        {"host": None, "runner": "<unassigned>", "start": dt(0), "end": dt(0, 10),
         "work": 10.0},
    ]
    bloc = module._coresidence(records)
    assert bloc["summary"]["hosts"] == 1
    assert bloc["summary"]["jobs_placed"] == 2
    assert bloc["summary"]["jobs_unplaced"] == 1
    assert bloc["summary"]["solo_jobs"] == 0
    assert bloc["summary"]["shared_jobs"] == 2
    assert records[0]["mean_concurrency"] > 1.0
    assert bloc["hosts"][0]["max_concurrency_observed"] == 2
    assert bloc["hosts"][0]["slots_observed"] == 2
    assert bloc["method"].startswith("hote prefixe")


def test_runners_inventory_distingue_mesure_indisponible_et_non_demande():
    mesure = module._runners_inventory([
        {"name": "hote-1", "status": "online", "busy": True,
         "labels": ["linux", "docker"]},
        {"name": "hote-2", "status": "offline", "busy": False,
         "labels": ["linux"]},
        {"name": "sans-suffixe", "status": "online", "busy": False, "labels": []},
    ])
    assert mesure["availability"] == "measured"
    assert mesure["total_runners"] == 3
    assert mesure["unplaced_runners"] == 1
    assert mesure["hosts"][0] == {
        "host": "hote", "slots": 2, "online": 1, "busy": 1,
        "labels": ["docker", "linux"]}
    assert module._runners_inventory({"error": "403"}) == {
        "availability": "unavailable", "detail": "403"}
    assert module._runners_inventory(None)["availability"] == "not_collected"


def test_analyze_rend_les_denominateurs_et_les_deux_mesures_de_coresidence():
    jobs = [
        job(1, dt(0), dt(0, 1), dt(0, 21), runner_name="hote-1"),
        job(2, dt(0), dt(0, 11), dt(0, 31), runner_name="hote-2"),
        job(3, dt(0), None, None, conclusion="skipped", runner_name=None),
    ]
    resultat = module.analyze(snapshot(
        [run(10, dt(0), jobs)],
        runners=[{"name": "hote-1", "status": "online", "busy": False,
                  "labels": ["linux"]}],
    ))
    assert resultat["denominators"]["jobs"] == 3
    assert resultat["denominators"]["timed_jobs"] == 2
    assert resultat["denominators"]["skipped_jobs"] == 1
    assert resultat["runner"]["runner_minutes"] == 40.0
    assert resultat["co_residence"]["summary"]["jobs_placed"] == 2
    assert resultat["runners_inventory"]["availability"] == "measured"
    assert resultat["by_workflow"][0]["workflow"] == "Build"
    assert set(resultat["by_label"][0]) >= {
        "label", "jobs", "timed_jobs", "queue_wait_minutes", "runtime_minutes"}


def test_analyze_refuse_un_snapshot_invalide_avec_la_classe_du_module():
    with pytest.raises(module.MeasurementError, match="schema_version"):
        module.analyze({"schema_version": 2, "runs": []})
    with pytest.raises(module.MeasurementError, match="positive duration"):
        module.analyze(snapshot([], since=dt(1), until=dt(0)))
    doublon = [run(10, dt(0), []), run(10, dt(0), [])]
    with pytest.raises(module.MeasurementError, match="duplicate run id"):
        module.analyze(snapshot(doublon))


def test_analyze_classe_un_job_annule_sans_runner_hors_des_quantiles():
    jobs = [
        job(1, dt(0), dt(0), dt(0), conclusion="cancelled", runner_name=None),
        job(2, dt(0), dt(0, 1), dt(0, 11), runner_name="hote-1"),
    ]
    resultat = module.analyze(snapshot([run(10, dt(0), jobs)]))
    assert resultat["denominators"]["cancelled_without_runner"] == 1
    assert resultat["denominators"]["timed_jobs"] == 1
    assert resultat["unrun_jobs"]["cancelled_without_runner_sojourn_minutes"]["p50"] == 0.0


# ---------------------------------------------------------------------------
# Le couplage organe / module
# ---------------------------------------------------------------------------

def test_l_organe_reexpose_les_noms_du_module_sans_les_redefinir():
    redefinis = [
        noeud.name for noeud in ast.walk(ast.parse(
            ORGAN_PATH.read_text(encoding="utf-8")))
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in NOMS_DEPLACES
    ]
    assert not redefinis, (
        "l'organe redefinit une fonction deplacee dans le module : "
        + ", ".join(sorted(redefinis)))
    classes = [
        noeud.name for noeud in ast.parse(
            ORGAN_PATH.read_text(encoding="utf-8")).body
        if isinstance(noeud, ast.ClassDef)
    ]
    assert "MeasurementError" not in classes, (
        "l'organe redefinit MeasurementError : l'identite de la classe "
        "entre l'organe et le module serait perdue")
    for nom in NOMS_DEPLACES:
        assert hasattr(organe, nom), nom
        assert getattr(organe, nom) is getattr(module, nom), nom
    assert organe.MeasurementError is module.MeasurementError


def test_l_organe_leve_toujours_sa_propre_classe_d_erreur():
    with pytest.raises(organe.MeasurementError):
        organe.analyze({"schema_version": 99, "runs": []})
    assert issubclass(organe.RateLimitError, organe.MeasurementError)
