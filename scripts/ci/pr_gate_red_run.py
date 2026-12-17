#!/usr/bin/env python3
"""Le mode « run » de l'organe de classification des rouges (#32169).

Ce module porte **une seule** question : « quels tests ont echoue dans
**ce** shard de la base, et la base les echoue-t-elle aussi ? » — la
question d'une issue de CI, qu'on repondait jusqu'ici en lisant les journaux
a la main.

Il est **separe** de l'organe (`scripts/ci/classify_pr_gate_red.py`) pour une
raison mesuree : les deux modes reunis dans un seul fichier depassaient le
plafond des scripts neufs (800 lignes, `scripts/tests/test_script_size_ratchet.py`).
Le module ne parle ni au reseau, ni au disque : il ** recoit** les lectures
(le module `lectures`) et rend des donnees. Le module pur
(`scripts/ci/pr_gate_red_classify.py`) lui fournit le vocabulaire des
verdicts et le classement — la dependance va dans un seul sens, et ce module
n'importe **jamais** l'organe.

La base est le run du **meme** workflow sur la branche de base, anterieur
au run analyse : l'etat d'avant, pas l'etat d'apres. A defaut de run
anterieur lisible, le run de base le plus recent est retenu et signale
comme posterieur.

Le run **analyse** et les runs de sa **meme tete** ne sont jamais candidats
a la base : sans cette exclusion, le repli « posterieur » retenait le run
analyse lui-meme et le verdict s'annonçait « herite de la base » sans
qu'aucune comparaison n'ait eu lieu (revue NanoClaw de #32409, P2-3).
La raison d'une base illisible est **toujours** rendue : le mode run ne
jette plus la cause que le mode PR rend (P2-2).

Une jambe rouge dont le journal n'a pas pu etre lu sort en `inconnu` : elle
ne peut ni disparaitre ni se lire comme un verdict de contenu (revue Hermes
de #32384, 2026-12-16).
"""
from __future__ import annotations

import os

try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

#: Le vocabulaire des verdicts vient du module pur, jamais d'une copie.
RED = _pur.RED
classify_legs = _pur.classify_legs
classify_unreadable = _pur.classify_unreadable
parse_dwell = _pur.parse_dwell
parse_failing_tests = _pur.parse_failing_tests
parse_gate_checks = _pur.parse_gate_checks
summarize = _pur.summarize


def analyse_run(run_id: int, base_branch: str, lectures) -> dict:
    """Analyse complete d'un **run** de workflow (mode « run »).

    ``lectures`` est le module qui porte les lectures (le reseau). Il est
    recu, pas importe : ce module n'importe jamais l'organe, et les tests
    peuvent brancher un faux reseau sur le module de l'organe.
    """
    run = lectures.read_run(run_id)
    workflow_path = run.get("path") or ""
    workflow = os.path.basename(workflow_path) if workflow_path else ""
    created_at = run.get("created_at") or ""

    legs: list[dict] = []
    run_jobs: list[dict] = []
    for job in lectures.read_run_jobs(run_id):
        if (job.get("conclusion") or "") not in RED:
            continue
        job_id = job.get("id")
        log = ""
        log_error = ""
        if job_id:
            try:
                log = lectures.read_job_log(int(job_id))
            except RuntimeError as exc:
                # Une lecture qui echoue ne se lit pas comme « rien » : la
                # jambe est muette, pas verte (revue Hermes de #32384).
                log = ""
                log_error = str(exc)
        else:
            log_error = "aucun identifiant de job dans le job du run"
        name = job.get("name") or ""
        legs.append({"name": name, "log": log})
        run_jobs.append(
            {
                "name": name,
                "job_id": job_id,
                "failing_tests": parse_failing_tests(log),
                "gate_checks": parse_gate_checks(log),
                "dwell": parse_dwell(log),
                "journal_illisible": bool(log_error),
                "raison_illisible": log_error,
                "url": job.get("html_url") or "",
            }
        )

    base_tests: set[str] = set()
    base_verdict = False
    base_checks: dict[str, list[dict]] = {
        "failing": [],
        "timed_out": [],
        "unconcluded": [],
    }
    base_sources: list[dict] = []
    head_sha = run.get("head_sha") or ""
    if workflow:
        # La raison de base n'est jamais jetee : le mode PR la rend deja
        # (« aucun journal de la base lisible : … »). Sans elle, le mode run
        # rendait un verdict inverse sans dire pourquoi (revue NanoClaw de
        # #32409, P2-2).
        read_errors: list[str] = []
        # Le run analyse, et les runs de sa tete, ne peuvent pas etre la base.
        if created_at:
            used, used_run, tried = lectures.pick_base_run(
                workflow,
                base_branch,
                before=created_at,
                errors=read_errors,
                exclude_run_id=run_id,
                exclude_head_sha=head_sha or None,
            )
            chrono = "anterieur"
            if used is None:
                # Aucun run anterieur lisible : on retient le plus recent de
                # la base et on le dit -- c'est l'etat d'apres, pas l'etat
                # d'avant.
                used, used_run, tried = lectures.pick_base_run(
                    workflow,
                    base_branch,
                    errors=read_errors,
                    exclude_run_id=run_id,
                    exclude_head_sha=head_sha or None,
                )
                chrono = "posterieur"
        else:
            # Pas d'horodatage : le filtre temporel ne peut pas s'appliquer.
            # La base retenue n'est donc **pas** necessairement anterieure,
            # et l'annoncer comme telle serait faux (revue NanoClaw de
            # #32409, P3).
            used, used_run, tried = lectures.pick_base_run(
                workflow,
                base_branch,
                errors=read_errors,
                exclude_run_id=run_id,
                exclude_head_sha=head_sha or None,
            )
            chrono = "sans_horodatage"
        if used is None:
            base_sources.append(
                {"workflow": workflow, "run": None, "verdict": False,
                 "candidates": tried, "chrono": "absente",
                 "raison": lectures.base_reason(read_errors)}
            )
        else:
            tests, verdict, checks = used
            base_tests |= tests
            base_verdict = verdict
            for key in base_checks:
                base_checks[key].extend(checks[key])
            base_sources.append(
                {"workflow": workflow, "run": used_run, "verdict": verdict,
                 "failing_tests": sorted(tests), "gate_checks": checks,
                 "candidates": tried, "chrono": chrono,
                 "raison": lectures.base_reason(read_errors)}
            )
    else:
        base_sources.append({"workflow": "", "run": None, "verdict": False})

    classification = classify_legs(legs, base_tests, base_verdict, base_checks)
    # Une jambe rouge dont le journal n'a pas pu etre lu sort en `inconnu` :
    # elle ne peut ni disparaitre ni se lire comme un verdict de contenu.
    for job in run_jobs:
        if job.get("journal_illisible"):
            classification.insert(
                0, classify_unreadable(job["name"], job["raison_illisible"])
            )

    # Le remede `gh pr update-branch` parle d'une PR : sur un run de `push`
    # sur la base, il ne veut rien dire (revue NanoClaw de #32409, P3).
    if (run.get("event") or "") != "pull_request":
        for row in classification:
            if row.get("verdict") == "herite_de_la_base":
                row["remede"] = (
                    "remede : le rouge est herite de la base -- c'est la "
                    "branche de base qu'il faut corriger ; relancer le meme "
                    "run rejoue le meme commit"
                )

    return {
        "mode": "run",
        "run": run_id,
        "workflow": workflow,
        "head": run.get("head_sha") or "",
        "created_at": created_at,
        "conclusion": run.get("conclusion") or "",
        "event": run.get("event") or "",
        "title": run.get("display_title") or "",
        "base_branch": base_branch,
        "red_jobs": run_jobs,
        "base_sources": base_sources,
        "base_failing_tests": sorted(base_tests),
        "base_verdict": base_verdict,
        "classification": classification,
        "counts": summarize(classification),
    }
