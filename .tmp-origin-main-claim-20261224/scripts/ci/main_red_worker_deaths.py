"""Collecte conservatrice des preuves de mort xdist pour main-red."""
from __future__ import annotations

from collections.abc import Callable

import classify_job_deaths as job_deaths


def mark_verified_worker_deaths(
    runs: list, run_state: Callable[[dict], str]
) -> None:
    """Marque un run rouge si tous ses jobs en echec prouvent une mort xdist.

    En mode fail-closed, un run sans job en echec, un job sans identifiant,
    un journal illisible ou un job sans signature connue reste un echec de code.
    Les jobs reussis ou annules ne masquent jamais un autre job en echec.
    """
    selected = {}
    for run in runs:
        sha = run.get("head_sha") or ""
        if not sha or run_state(run) == "unknown":
            continue
        prior = selected.get(sha)
        if prior is None or (run.get("updated_at") or "") > (
            prior.get("updated_at") or ""
        ):
            selected[sha] = run

    for run in selected.values():
        if (
            str(run.get("conclusion") or "").lower() != "failure"
            or run.get("_worker_death_verified") is True
        ):
            continue
        run_id = run.get("id")
        if not run_id:
            continue
        try:
            # `all_attempts=False` : la sentinelle mesure l'etat COURANT de
            # main. Inclure les tentatives remplacees ferait entrer dans le
            # "tous les jobs en echec" des morts deja rejouees -- et une
            # seule de ces morts, si elle n'etait pas une mort de worker,
            # ferait echouer le `all(...)` etatcherait le run en rouge de
            # contenu (mesure 2026-12-20 : run `50514352763`).
            jobs = job_deaths.fetch_run_jobs(run_id, all_attempts=False)
            failed_jobs = [
                job for job in jobs
                if str(job.get("conclusion") or "").lower() == "failure"
            ]
            if not failed_jobs:
                continue
            if all(
                job.get("id")
                and job_deaths.worker_death_from_log(
                    job_deaths.fetch_job_log(job["id"])
                )
                for job in failed_jobs
            ):
                run["_worker_death_verified"] = True
        except Exception:
            # Une panne de lecture ne constitue jamais une preuve d'infrastructure.
            continue
