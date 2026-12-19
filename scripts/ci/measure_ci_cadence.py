#!/usr/bin/env python3
"""Mesure la cadence réelle de production des runners CI (issue #32975).

Le chiffre rapporté « médiane 42,6 min » est la **latence des runs rendus** de
`main_red_sentinel.py` (PR #29819 : 100 derniers runs push de `main` sur
`scripts-tests.yml`, 31 runs avec verdict). Elle mesure `created -> updated`
d'un run complet : la borne de détection d'un `main` rouge, pas une cadence
de runners. Cet organe la reproduit puis sépare trois temps :

  - **cadence planifiée** : crons déclarés contre passages réellement observés ;
  - **mise en route** : `job.created_at -> job.started_at` (attente avant
    admission sur la réserve du job) ;
  - **exécution** : `job.started_at -> job.completed_at`, plus l'intervalle
    entre deux terminaisons successives.

La ventilation distingue la réserve hébergée (`ubuntu-latest` /
`GitHub Actions N`), `coursia-linux` et `coursia-waiter`, lues depuis les
étiquettes de chaque job. Chaque grandeur porte son dénominateur et ses
exclusions : un job jamais démarré n'est jamais une durée nulle.

Modes : hors ligne `--runs-json <fichier>` ; en ligne (optionnel)
`--repo owner/repo --since ... --until ...` via `gh api`. Sorties : 0 =
mesure rendue ; 2 = instrument cassé (jamais un zéro propre).
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Callable

sys.path.insert(0, str(Path(__file__).resolve().parent))

from runner_demand_analyse import (  # noqa: E402
    MeasurementError,
    _percentile,
    iso_z,
    parse_time,
)

EXIT_OK = 0
EXIT_BROKEN = 2

DEFAULT_REPO = "jsboige/CoursIA"
SENTINEL_WORKFLOW = "scripts-tests.yml"
SENTINEL_BRANCH = "main"
SENTINEL_EVENT = "push"
SENTINEL_LATEST = 100
SENTINEL_VERDICT_CONCLUSIONS = ("success", "failure", "timed_out", "startup_failure")

RESERVE_HOSTED = "hebergee"
RESERVE_LINUX = "coursia-linux"
RESERVE_WAITER = "coursia-waiter"
RESERVE_SELF_OTHER = "auto-heberge-autre"
RESERVE_UNKNOWN = "inconnue"
RESERVE_ORDER = (
    RESERVE_HOSTED,
    RESERVE_LINUX,
    RESERVE_WAITER,
    RESERVE_SELF_OTHER,
    RESERVE_UNKNOWN,
)

PER_PAGE = 100
MAX_PAGES = 50

SENTINEL_DEFINITION = (
    "durée created_at -> updated_at des runs push de main de scripts-tests.yml "
    "qui rendent un verdict (success, failure, timed_out, startup_failure) ; "
    "p90 au rang le plus proche int(n * 0,9), comme measure_latency."
)


# --- lecture des horodatages -------------------------------------------------

def _optional_time(value: object) -> datetime | None:
    if not isinstance(value, str) or not value.strip():
        return None
    try:
        return parse_time(value)
    except MeasurementError:
        return None


def _gap_minutes(start: datetime | None, end: datetime | None) -> float | None:
    if start is None or end is None or end < start:
        return None
    return (end - start).total_seconds() / 60.0


def _rounded(value: float | None, digits: int = 3) -> float | None:
    return round(value, digits) if value is not None else None


def _quantiles(values: list[float], digits: int = 3) -> dict[str, Any]:
    if not values:
        return {"n": 0, "p50": None, "p90": None, "max": None, "min": None}
    return {"n": len(values), "p50": _rounded(_percentile(values, 0.5), digits),
            "p90": _rounded(_percentile(values, 0.9), digits),
            "max": _rounded(max(values), digits), "min": _rounded(min(values), digits)}


# --- 1. reproduction de la grandeur « 42,6 min » -----------------------------

def _workflow_matches(path: object, workflow: str) -> bool:
    if not isinstance(path, str) or not path:
        return False
    name = path.rsplit("/", 1)[-1]
    return name == workflow or path == workflow


def sentinel_population(
    runs: list[dict],
    workflow: str = SENTINEL_WORKFLOW,
    branch: str = SENTINEL_BRANCH,
    event: str = SENTINEL_EVENT,
    latest: int | None = SENTINEL_LATEST,
) -> list[dict]:
    """Runs que la sentinelle lit : push de main sur scripts-tests.yml.

    `latest` reproduit la page unique `per_page=100` de fetch_runs ; `None`
    garde toute la fenêtre collectée, triée sur `created_at` décroissant.
    """
    selected = [
        run for run in runs
        if _workflow_matches(run.get("path"), workflow)
        and (run.get("event") or "") == event
        and (run.get("head_branch") or "") == branch
    ]
    selected.sort(key=lambda run: run.get("created_at") or "", reverse=True)
    if latest is not None:
        selected = selected[:latest]
    return selected


def sentinel_latency(
    runs: list[dict],
    workflow: str = SENTINEL_WORKFLOW,
    branch: str = SENTINEL_BRANCH,
    event: str = SENTINEL_EVENT,
    latest: int | None = SENTINEL_LATEST,
) -> dict[str, Any]:
    """Reproduit `measure_latency` de main_red_sentinel (médiane et p90).

    La grandeur est la borne de détection d'un `main` rouge, pas une cadence
    de runners : la rapporter comme cadence de production confond attente,
    démarrage et exécution dans un seul intervalle `created -> updated`.
    """
    selected = sentinel_population(runs, workflow, branch, event, latest)
    conclusions = Counter(
        (run.get("conclusion") or "none").lower() for run in selected
    )
    durations: list[float] = []
    missing_ts = 0
    for run in selected:
        conclusion = (run.get("conclusion") or "").lower()
        if conclusion not in SENTINEL_VERDICT_CONCLUSIONS:
            continue
        start = _optional_time(run.get("created_at"))
        end = _optional_time(run.get("updated_at"))
        if start is None or end is None or end < start:
            missing_ts += 1
            continue
        durations.append((end - start).total_seconds() / 60.0)
    ordered = sorted(durations)
    n_verdict = len(ordered)
    if n_verdict:
        # Rang le plus proche, identique à measure_latency (et non interpolé) :
        # c'est ce qui reproduit le 71,2 min publié dans #29819.
        p90 = ordered[min(n_verdict - 1, int(n_verdict * 0.9))]
        median = ordered[n_verdict // 2] if n_verdict % 2 else (
            ordered[n_verdict // 2 - 1] + ordered[n_verdict // 2]
        ) / 2.0
        stats = {"mediane": round(median, 1), "p90": round(p90, 1),
                 "max": round(ordered[-1], 1), "min": round(ordered[0], 1)}
    else:
        stats = {"mediane": None, "p90": None, "max": None, "min": None}
    created = [run.get("created_at") or "" for run in selected if run.get("created_at")]
    return {
        "definition": SENTINEL_DEFINITION,
        "workflow": workflow,
        "branch": branch,
        "event": event,
        "latest": latest,
        "n_selected": len(selected),
        "n_verdict": n_verdict,
        "exclusions": {
            "sans_verdict": len(selected) - n_verdict - missing_ts,
            "horodatage_absent_ou_inverse": missing_ts,
        },
        "conclusions": dict(sorted(conclusions.items())),
        "taux_annules_pct": round(
            100.0 * conclusions.get("cancelled", 0) / len(selected), 1
        ) if selected else None,
        **stats,
        "span": {
            "plus_recent_created_at": max(created) if created else None,
            "plus_ancien_created_at": min(created) if created else None,
            "heures": round(
                (_optional_time(max(created)) - _optional_time(min(created)))
                .total_seconds() / 3600.0, 2
            ) if created and len(selected) > 1 else None,
        },
    }


# --- 2. réserves et ventilation par job --------------------------------------

def reserve_of_job(job: dict) -> str:
    """Réserve d'un job lue depuis ses étiquettes, jamais devinée.

    Une étiquette inconnue sur un job auto-hébergé reste `auto-heberge-autre` ;
    un job sans étiquette ni runner est `inconnue`.
    """
    raw_labels = job.get("labels") or []
    labels = {str(label).strip().lower() for label in raw_labels if str(label).strip()}
    if "coursia-waiter" in labels:
        return RESERVE_WAITER
    if "coursia-linux" in labels:
        return RESERVE_LINUX
    if "self-hosted" in labels:
        return RESERVE_SELF_OTHER
    runner = str(job.get("runner_name") or "")
    if labels or runner.startswith("GitHub Actions"):
        return RESERVE_HOSTED
    return RESERVE_UNKNOWN


def analyze_jobs(jobs: list[dict]) -> dict[str, Any]:
    """Attente avant admission, durée d'exécution et terminaisons par réserve.

    Chaque job est compté une fois : dans `timed_jobs` s'il est mesurable,
    sinon dans exactement une exclusion. Un job en file ou en cours est
    **censuré à droite** et n'entre dans aucune durée.
    """
    buckets: dict[str, dict[str, Any]] = {
        name: {
            "jobs": 0,
            "timed_jobs": 0,
            "exclusions": {"incomplete_or_running": 0, "never_started": 0,
                           "missing_timestamps": 0, "timestamp_skew": 0},
            "queue_waits": [],
            "runtimes": [],
            "completions": [],
        }
        for name in RESERVE_ORDER
    }
    for job in jobs:
        reserve = reserve_of_job(job)
        bucket = buckets[reserve]
        bucket["jobs"] += 1
        if (job.get("status") or "") != "completed":
            bucket["exclusions"]["incomplete_or_running"] += 1
            continue
        created = _optional_time(job.get("created_at"))
        started = _optional_time(job.get("started_at"))
        completed = _optional_time(job.get("completed_at"))
        if started is None:
            bucket["exclusions"]["never_started"] += 1
            continue
        if created is None or completed is None:
            bucket["exclusions"]["missing_timestamps"] += 1
            continue
        wait = _gap_minutes(created, started)
        work = _gap_minutes(started, completed)
        if wait is None or work is None:
            bucket["exclusions"]["timestamp_skew"] += 1
            continue
        bucket["timed_jobs"] += 1
        bucket["queue_waits"].append(wait)
        bucket["runtimes"].append(work)
        bucket["completions"].append(completed)

    result: dict[str, Any] = {}
    for name in RESERVE_ORDER:
        bucket = buckets[name]
        completions = sorted(bucket["completions"])
        gaps = [
            (b - a).total_seconds() / 60.0
            for a, b in zip(completions, completions[1:])
        ]
        span_min = (
            (completions[-1] - completions[0]).total_seconds() / 60.0
            if len(completions) > 1 else 0.0
        )
        per_hour = (
            round((len(completions) - 1) / (span_min / 60.0), 3)
            if span_min > 0 else None
        )
        result[name] = {
            "reserve": name,
            "jobs": bucket["jobs"],
            "timed_jobs": bucket["timed_jobs"],
            "exclusions": bucket["exclusions"],
            "queue_wait_minutes": _quantiles(bucket["queue_waits"]),
            "runtime_minutes": _quantiles(bucket["runtimes"]),
            "terminations": {
                "n": len(completions),
                "span_minutes": round(span_min, 3),
                "per_hour": per_hour,
                "interval_minutes": _quantiles(gaps),
            },
        }
    return result


# --- 3. cadence des runs et des ordonnanceurs --------------------------------

def _in_window(value: object, since: datetime | None, until: datetime | None) -> bool:
    moment = _optional_time(value)
    if moment is None:
        return False
    if since is not None and moment < since:
        return False
    if until is not None and moment > until:
        return False
    return True


def _run_metrics(runs: list[dict]) -> dict[str, Any]:
    durations: list[float] = []
    startups: list[float] = []
    completions: list[datetime] = []
    exclusions = {"incomplete_or_running": 0, "missing_timestamps": 0, "timestamp_skew": 0}
    conclusions = Counter((run.get("conclusion") or "none").lower()
                          for run in runs if (run.get("status") or "") == "completed")
    for run in runs:
        if (run.get("status") or "") != "completed":
            exclusions["incomplete_or_running"] += 1
            continue
        created = _optional_time(run.get("created_at"))
        started = _optional_time(run.get("run_started_at")) or created
        updated = _optional_time(run.get("updated_at"))
        if created is None or updated is None:
            exclusions["missing_timestamps"] += 1
            continue
        duration = _gap_minutes(created, updated)
        if duration is None:
            exclusions["timestamp_skew"] += 1
            continue
        durations.append(duration)
        startup = _gap_minutes(created, started)
        if startup is not None:
            startups.append(startup)
        completions.append(updated)
    completions.sort()
    gaps = [(b - a).total_seconds() / 60.0 for a, b in zip(completions, completions[1:])]
    return {
        "runs": len(runs),
        "completed": len(durations),
        "conclusions": dict(sorted(conclusions.items())),
        "exclusions": exclusions,
        "duration_minutes": _quantiles(durations),
        "startup_minutes": _quantiles(startups),
        "inter_completion_minutes": _quantiles(gaps),
    }


def analyze_runs(
    runs: list[dict],
    since: datetime | None,
    until: datetime | None,
    by_workflow: bool = True,
) -> dict[str, Any]:
    """Cadence des runs : mise en route, durée, intervalle entre terminaisons.

    `run_started_at` de GitHub vaut presque toujours `created_at` : la mesure
    de mise en route fiable reste `job.created_at -> job.started_at`.
    """
    window_runs = [run for run in runs if _in_window(run.get("created_at"), since, until)]
    overall = _run_metrics(window_runs)
    hours = None
    if since is not None and until is not None and until > since:
        hours = (until - since).total_seconds() / 3600.0
    if hours:
        overall["fenetre_heures"] = round(hours, 3)
        overall["runs_par_heure"] = round(len(window_runs) / hours, 3)
    report: dict[str, Any] = {"global": overall}
    if by_workflow:
        grouped: dict[str, list[dict]] = {}
        for run in window_runs:
            grouped.setdefault(run.get("path") or "inconnu", []).append(run)
        report["par_workflow"] = [
            {"workflow": path, **_run_metrics(items)}
            for path, items in sorted(grouped.items())
        ]
    return report


def cron_minutes(cron: str) -> dict[str, Any] | None:
    """Minutes d'une heure décrites par un cron à heure non restreinte.

    Seules les formes `*`, `N`, `N,M`, `A-B/S` et `*/S` sont lues, avec un
    champ heure valant `*` ; toute autre forme rend `None`.
    """
    fields = cron.split()
    if len(fields) != 5:
        return None
    minute_field, hour_field, day, month, weekday = fields
    if hour_field != "*" or day != "*" or month != "*" or weekday != "*":
        return None
    minutes: set[int] = set()
    for token in minute_field.split(","):
        token = token.strip()
        if not token:
            return None
        step = 1
        if "/" in token:
            base, step_text = token.split("/", 1)
            if not step_text.isdigit() or int(step_text) <= 0:
                return None
            step = int(step_text)
        else:
            base = token
        if base == "*":
            start, end = 0, 59
        elif "-" in base:
            bounds = base.split("-", 1)
            if not all(part.isdigit() for part in bounds):
                return None
            start, end = int(bounds[0]), int(bounds[1])
        elif base.isdigit():
            start = end = int(base)
        else:
            return None
        if not (0 <= start <= end <= 59):
            return None
        minutes.update(range(start, end + 1, step))
    if not minutes:
        return None
    ordered = sorted(minutes)
    gaps = [b - a for a, b in zip(ordered, ordered[1:])]
    gaps.append(ordered[0] + 60 - ordered[-1])
    per_hour = len(ordered)
    return {
        "minutes": ordered,
        "per_hour": per_hour,
        "per_day": per_hour * 24,
        "interval_minutes": round(sum(gaps) / len(gaps), 3),
        "min_interval_minutes": min(gaps),
        "max_interval_minutes": max(gaps),
    }


def scheduler_comparison(
    runs: list[dict],
    declared: dict[str, dict],
    since: datetime,
    until: datetime,
    collection: dict | None = None,
) -> list[dict[str, Any]]:
    """Compare la cadence déclarée des crons aux passages réellement observés."""
    rows: list[dict[str, Any]] = []
    for workflow, spec in sorted(declared.items()):
        cron_list = spec.get("cron") or []
        parsed = [cron_minutes(cron) for cron in cron_list]
        parsed = [entry for entry in parsed if entry is not None]
        expected_per_day = (
            sum(entry["per_day"] for entry in parsed) if parsed else None
        )
        selected = [
            run for run in runs
            if _workflow_matches(run.get("path"), workflow)
            and _in_window(run.get("created_at"), since, until)
        ]
        by_event = Counter(run.get("event") or "inconnu" for run in selected)
        scheduled = [run for run in selected if (run.get("event") or "") == "schedule"]
        created = sorted(
            moment for moment in (_optional_time(run.get("created_at")) for run in scheduled)
            if moment is not None
        )
        gaps = [(b - a).total_seconds() / 60.0 for a, b in zip(created, created[1:])]
        # La couverture se juge sur la fenêtre RÉELLEMENT couverte : une collecte
        # plafonnée ne prouve rien sur les jours qu'elle n'a pas lus ; une
        # absence de runs dans une fenêtre lue en entier est une vraie lacune.
        meta = ((collection or {}).get("scheduled_runs") or {}).get(workflow) or {}
        tronque = bool(meta.get("pages", 0) >= 25 and meta.get("kept", 0) >= 2400)
        all_created = sorted(
            moment for moment in (_optional_time(r.get("created_at")) for r in selected)
            if moment is not None
        )
        effective_since = (
            all_created[0] if tronque and all_created else since
        )
        effective_days = max((until - effective_since).total_seconds() / 86400.0, 0.0)
        observed_per_day = round(len(selected) / effective_days, 3) if effective_days else None
        observed_schedule_per_day = (
            round(len(scheduled) / effective_days, 3) if effective_days else None
        )
        expected_ticks = (
            round(expected_per_day * effective_days, 1)
            if expected_per_day is not None else None
        )
        missed = (
            round(max(0.0, expected_ticks - len(scheduled)), 1)
            if expected_ticks is not None else None
        )
        rows.append({
            "workflow": workflow,
            "declared_cron": cron_list,
            "declared_source": spec.get("source"),
            "declared_runs_on": spec.get("runs_on"),
            "expected_per_day": expected_per_day,
            "expected_ticks_window": expected_ticks,
            "observed_runs_window": len(selected),
            "observed_by_event": dict(sorted(by_event.items())),
            "observed_per_day": observed_per_day,
            "observed_schedule_per_day": observed_schedule_per_day,
            "missed_ticks_window": missed,
            "coverage_pct": (
                round(100.0 * len(scheduled) / expected_ticks, 1)
                if expected_ticks else None
            ),
            "observed_interval_minutes": _quantiles(gaps),
            "fenetre_couverte": {
                "depuis": iso_z(effective_since), "jours": round(effective_days, 3),
                "tronquee": tronque,
            },
            "declared_interval_minutes": (
                round(parsed[0]["interval_minutes"], 3) if len(parsed) == 1 else None),
        })
    return rows


# --- 4. assemblage, collecte et sortie ---------------------------------------

def analyze_snapshot(snapshot: dict,
                    sentinel_latest: int | None = SENTINEL_LATEST) -> dict[str, Any]:
    """Produit le relevé complet depuis un instantané déjà lu."""
    if not isinstance(snapshot, dict):
        raise MeasurementError("instantané non objet")
    runs = snapshot.get("runs")
    jobs = snapshot.get("jobs")
    if not isinstance(runs, list):
        raise MeasurementError("instantané sans liste `runs`")
    if not isinstance(jobs, list):
        raise MeasurementError("instantané sans liste `jobs`")
    windows = snapshot.get("windows") or {}
    week = windows.get("week") or {}
    recent = windows.get("recent") or {}
    week_since = _optional_time(week.get("since"))
    week_until = _optional_time(week.get("until"))
    recent_since = _optional_time(recent.get("since"))
    recent_until = _optional_time(recent.get("until"))

    sentinel_week = (sentinel_latency(runs, latest=None)
                     if week_since or week_until else None)
    sentinel_page = sentinel_latency(runs, latest=sentinel_latest)

    reserves = analyze_jobs(jobs)
    cadence = analyze_runs(runs, recent_since, recent_until)
    if week_since and week_until:
        cadence["semaine"] = analyze_runs(runs, week_since, week_until, by_workflow=False)
    declared = snapshot.get("declared_schedules") or {}
    comparison = (scheduler_comparison(runs, declared, week_since, week_until,
                                       snapshot.get("collection"))
                  if week_since and week_until else [])

    limits = [
        "Fenêtre bornée : runs hors fenêtre et runs en file ou en cours à la "
        "collecte censurés à droite et exclus des durées.",
        "Un job jamais démarré n'est jamais converti en durée nulle : il est "
        "compté dans les exclusions.",
        "La latence de la sentinelle agrège attente, démarrage et exécution : "
        "ce n'est pas une cadence de runners.",
        "La réserve est lue depuis les étiquettes du job ; sans étiquette ni "
        "runner le job reste dans la réserve inconnue.",
        "Le mode réseau dépend de `gh api`, plafonné à 1 000 requêtes par "
        "heure et par dépôt : fenêtre et volume lus sont bornés.",
    ]
    return {
        "schema": 1,
        "repo": snapshot.get("repo"),
        "source": snapshot.get("source"),
        "collected_at": snapshot.get("collected_at"),
        "fenetres": windows,
        "sentinel_reproduction": {
            "grandeur_42_6_min": sentinel_page,
            "fenetre_semaine": sentinel_week,
        },
        "reserves": reserves,
        "cadence_runs": cadence,
        "comparaison_ordonnanceurs": comparison,
        "limites": limits,
        "collection": snapshot.get("collection"),
    }


def _gh_api(endpoint: str) -> object:
    completed = subprocess.run(
        ["gh", "api", endpoint],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )
    if completed.returncode != 0:
        detail = (completed.stderr or completed.stdout).strip()[:300]
        raise MeasurementError(f"gh api failed for {endpoint}: {detail}")
    try:
        return json.loads(completed.stdout)
    except json.JSONDecodeError as exc:
        raise MeasurementError(f"gh api returned invalid JSON for {endpoint}") from exc


def _list_workflow_runs(
    repo: str,
    workflow: str | None,
    since: datetime,
    until: datetime,
    fetch: Callable[[str], object],
    branch: str | None = None,
    event: str | None = None,
    max_pages: int = MAX_PAGES,
) -> list[dict]:
    base = (
        f"repos/{repo}/actions/workflows/{workflow}/runs"
        if workflow else f"repos/{repo}/actions/runs"
    )
    query = [f"per_page={PER_PAGE}"]
    if branch:
        query.append(f"branch={branch}")
    if event:
        query.append(f"event={event}")
    else:
        query.append(f"created={iso_z(since)}..{iso_z(until)}")
    rows: list[dict] = []
    for page in range(1, max_pages + 1):
        payload = fetch(f"{base}?{'&'.join(query)}&page={page}")
        if not isinstance(payload, dict) or not isinstance(payload.get("workflow_runs"), list):
            raise MeasurementError("réponse actions/runs sans liste workflow_runs")
        batch = payload["workflow_runs"]
        rows.extend(batch)
        if len(batch) < PER_PAGE:
            break
        if branch and event:
            oldest = batch[-1].get("created_at") or ""
            if oldest and oldest < iso_z(since):
                break
        elif batch and (batch[-1].get("created_at") or "") < iso_z(since):
            break
    return rows


def _list_jobs(
    repo: str, run_id: object, fetch: Callable[[str], object]
) -> list[dict]:
    jobs: list[dict] = []
    for page in range(1, MAX_PAGES + 1):
        payload = fetch(
            f"repos/{repo}/actions/runs/{run_id}/jobs?per_page={PER_PAGE}&page={page}"
        )
        if not isinstance(payload, dict) or not isinstance(payload.get("jobs"), list):
            raise MeasurementError("réponse jobs sans liste jobs")
        batch = payload["jobs"]
        jobs.extend(batch)
        if len(batch) < PER_PAGE:
            break
    return jobs


def collect_live(
    repo: str,
    since: datetime,
    until: datetime,
    workflows: list[str],
    job_sources: dict[str, int],
    fetch: Callable[[str], object] = _gh_api,
) -> dict[str, Any]:
    """Collecte en ligne (optionnelle) via `gh api`, même forme d'instantané
    que le mode hors ligne."""
    recent_since = until - timedelta(minutes=60)
    runs: list[dict] = []
    runs.extend(_list_workflow_runs(repo, None, recent_since, until, fetch))
    runs.extend(_list_workflow_runs(
        repo, SENTINEL_WORKFLOW, since, until, fetch,
        branch=SENTINEL_BRANCH, event=SENTINEL_EVENT,
    ))
    for workflow in workflows:
        runs.extend(_list_workflow_runs(repo, workflow, since, until, fetch))
    dedup: dict[object, dict] = {}
    for run in runs:
        if run.get("id") is not None:
            dedup[run["id"]] = run
    jobs: list[dict] = []
    for workflow, wanted in job_sources.items():
        candidates = [
            run for run in dedup.values()
            if _workflow_matches(run.get("path"), workflow)
            and (run.get("status") or "") == "completed"
            and _in_window(run.get("created_at"), since, until)]
        candidates.sort(key=lambda run: run.get("created_at") or "", reverse=True)
        for run in candidates[:wanted]:
            jobs.extend(_list_jobs(repo, run["id"], fetch))
    return {
        "schema": 1,
        "repo": repo,
        "collected_at": iso_z(until),
        "source": "gh api (mesure en ligne)",
        "windows": {
            "recent": {"since": iso_z(recent_since), "until": iso_z(until)},
            "week": {"since": iso_z(since), "until": iso_z(until)},
        },
        "declared_schedules": {},
        "runs": sorted(dedup.values(), key=lambda r: r.get("created_at") or "", reverse=True),
        "jobs": jobs,
    }


def _format_minutes(block: dict[str, Any]) -> str:
    if not block.get("n"):
        return "n=0"
    return (f"n={block['n']} p50={block.get('p50')} min "
            f"p90={block.get('p90')} min max={block.get('max')} min")


def render_text(report: dict[str, Any]) -> str:
    s = report["sentinel_reproduction"]["grandeur_42_6_min"]
    lines = [
        "Cadence CI — reproduction de la grandeur « 42,6 min »",
        f"  population : {s['n_selected']} runs ({s['latest']} derniers push de "
        f"{s['branch']}), {s['n_verdict']} avec verdict, {s['taux_annules_pct']} % annules",
        f"  latence created -> updated : mediane={s['mediane']} min "
        f"p90={s['p90']} min max={s['max']} min",
        "",
        "Réserves (jobs) — attente avant admission / durée d'exécution",
    ]
    for name in RESERVE_ORDER:
        r = report["reserves"][name]
        if r["jobs"]:
            lines.append(
                f"  {name} : jobs={r['jobs']} retenus={r['timed_jobs']} | "
                f"attente {_format_minutes(r['queue_wait_minutes'])} | "
                f"execution {_format_minutes(r['runtime_minutes'])} | "
                f"terminaisons {r['terminations']['n']} ({r['terminations']['per_hour']}/h)")
    lines += ["", "Ordonnanceurs déclarés contre passages observés"]
    for row in report["comparaison_ordonnanceurs"]:
        lines.append(
            f"  {row['workflow']} : declare {row['expected_per_day']}/j, "
            f"observe {row['observed_schedule_per_day']}/j (schedule), "
            f"couverture {row['coverage_pct']} %"
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--runs-json", type=Path, default=None,
                        help="instantané local en JSON (mode hors ligne)")
    parser.add_argument("--repo", default=DEFAULT_REPO)
    parser.add_argument("--since", default=None)
    parser.add_argument("--until", default=None)
    parser.add_argument("--sentinel-latest", type=int, default=SENTINEL_LATEST)
    parser.add_argument("--workflows", default="",
                        help="workflows ordonnancés en mode en ligne (csv)")
    parser.add_argument("--output", type=Path, default=None)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    try:
        if args.runs_json is not None:
            try:
                snapshot = json.loads(args.runs_json.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                raise MeasurementError(f"instantané illisible : {exc}") from exc
        else:
            if not args.since or not args.until:
                raise MeasurementError(
                    "--since et --until sont requis hors mode --runs-json"
                )
            since, until = parse_time(args.since), parse_time(args.until)
            if until <= since:
                raise MeasurementError("--until doit être postérieur à --since")
            workflows = [w.strip() for w in args.workflows.split(",") if w.strip()]
            snapshot = collect_live(
                args.repo, since, until, workflows,
                job_sources={w: 5 for w in workflows},
            )
        report = analyze_snapshot(snapshot, sentinel_latest=args.sentinel_latest)
    except MeasurementError as exc:
        print(f"INSTRUMENT CASSE: {exc}", file=sys.stderr)
        return EXIT_BROKEN

    if args.output is not None:
        args.output.write_text(json.dumps(report, ensure_ascii=False, indent=1),
                               encoding="utf-8")
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=1))
    else:
        print(render_text(report))
    return EXIT_OK


if __name__ == "__main__":
    raise SystemExit(main())
