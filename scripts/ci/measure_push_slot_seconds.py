#!/usr/bin/env python3
"""Charge runner d'UN push : nombre de jobs self-hosted et secondes-slot.

Le critere 1 de #22209 (« nombre de jobs `self-hosted` lances par un push sur
une PR carnet type, et somme des secondes-slot, avant et apres ») n'avait pas
d'organe : `measure_runner_demand.py` mesure une COHORTE de runs sur une
fenetre de temps (offre vs demande), pas la charge d'un push precis. La
comparaison avant/apres d'une tranche d'absorption demande la meme poussee
mesuree deux fois -- donc une unite de mesure par push.

Ce que rend l'organe :

- le nombre de jobs `self-hosted` lances par le push ;
- la somme des **secondes-slot** : somme des durees d'EXECUTION des jobs
  self-hosted (le temps pendant lequel un slot du pool est occupe) ;
- la somme des **secondes d'attente** : `created_at -> started_at`, le temps
  ou le job est en file sans tenir de slot ;
- la ventilation par workflow, pour attribuer la charge a un garde.

Trois properties font foi :

1. **Un job incomplet n'est jamais un job de zero seconde.** Un job sans
   `completed_at` (annule, en cours) est compte dans `incomplete_jobs` et
   la mesure sort `complete: false` ; l'appelant decide, l'organe ne
   convertit pas une absence en absence de charge.
2. **Une collecte tronquee se voit.** Le nombre de runs annonces par
   l'API (`total_count`) est compare au nombre de runs collectes, et le
   nombre de jobs annonces par run (`total_count`) au nombre de jobs lus :
   un ecart rend la mesure non complete au lieu de la sous-estimer.
3. **Le rejeu est exact.** `--input` rejoue un instantane et rend le meme
   verdict que la collecte vivante : les tests ne dependent pas du reseau.

Le jeton GitHub n'est jamais dans le code : il vient de l'environnement
(`GH_TOKEN`), comme partout ailleurs dans le depot.

Exemples :

  python scripts/ci/measure_push_slot_seconds.py --repo jsboige/CoursIA \
      --head-sha 3f2c8bbc8dc5 --output push-31911.json --markdown
  python scripts/ci/measure_push_slot_seconds.py --input push-31911.json
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable

EXIT_OK = 0
EXIT_INCOMPLETE = 2
PER_PAGE = 100
GH_API_ATTEMPTS = 3
GH_API_BACKOFF_SECONDS = 2.0
_TRANSIENT_HTTP = re.compile(r"\b(502|503|504)\b")
SELF_HOSTED_LABEL = "self-hosted"

EXIT_MESSAGES = {
    EXIT_OK: "mesure complete",
    EXIT_INCOMPLETE: "mesure INCOMPLETE : la charge reelle est superieure aux chiffres affiches",
}


class MeasurementError(RuntimeError):
    """L'instrument ne peut pas prouver que sa mesure est complete."""


def _now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _parse_time(value: object) -> datetime | None:
    """Parse un horodatage GitHub. None si absent ou illisible."""
    if not isinstance(value, str) or not value:
        return None
    texte = value.replace("Z", "+00:00")
    try:
        moment = datetime.fromisoformat(texte)
    except ValueError:
        return None
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc)


def gh_api(endpoint: str) -> Any:
    """Lit un endpoint de l'API GitHub, en rejouant un 5xx transitoire.

    Un `rate limit` garde son chemin immediat : rejouer un quota epuise le
    consomme. Un 5xx isole ne dit rien des donnees : la page se rejoue.
    """
    detail = ""
    for attempt in range(1, GH_API_ATTEMPTS + 1):
        completed = subprocess.run(
            ["gh", "api", endpoint],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            env=os.environ.copy(),
        )
        if completed.returncode == 0:
            try:
                return json.loads(completed.stdout)
            except json.JSONDecodeError as exc:
                raise MeasurementError(
                    f"gh api returned invalid JSON for {endpoint}"
                ) from exc
        detail = completed.stderr.strip() or completed.stdout.strip()
        if "rate limit" in detail.lower():
            raise MeasurementError(f"gh api rate-limited for {endpoint}: {detail}")
        if attempt < GH_API_ATTEMPTS and _TRANSIENT_HTTP.search(detail):
            time.sleep(GH_API_BACKOFF_SECONDS * attempt)
            continue
        raise MeasurementError(f"gh api failed for {endpoint}: {detail}")
    raise MeasurementError(f"gh api failed for {endpoint}: {detail}")


def _paginate(endpoint: str, fetch: Callable[[str], Any]) -> tuple[list[dict], int]:
    """Lit toutes les pages d'un endpoint et rend (elements, total_annonce)."""
    elements: list[dict] = []
    total = -1
    page = 1
    while True:
        separateur = "&" if "?" in endpoint else "?"
        payload = fetch(f"{endpoint}{separateur}per_page={PER_PAGE}&page={page}")
        if not isinstance(payload, dict):
            raise MeasurementError(f"unexpected payload for {endpoint}")
        if total < 0:
            total = int(payload.get("total_count") or 0)
        tranche = payload.get("jobs")
        if tranche is None:
            tranche = payload.get("workflow_runs")
        if tranche is None:
            tranche = payload.get("workflows")
        if not isinstance(tranche, list):
            raise MeasurementError(f"unexpected collection for {endpoint}")
        elements.extend(item for item in tranche if isinstance(item, dict))
        if len(elements) >= total or not tranche:
            break
        page += 1
    return elements, total


def _job_record(job: dict) -> dict:
    """Reduit un job GitHub aux champs qui portent la mesure."""
    labels = job.get("labels")
    return {
        "id": job.get("id"),
        "name": job.get("name"),
        "status": job.get("status"),
        "conclusion": job.get("conclusion"),
        "created_at": job.get("created_at"),
        "started_at": job.get("started_at"),
        "completed_at": job.get("completed_at"),
        "labels": [str(label) for label in labels] if isinstance(labels, list) else [],
        "runner_name": job.get("runner_name"),
        "runner_group_name": job.get("runner_group_name"),
    }


def collect_snapshot(
    repo: str,
    head_sha: str,
    fetch: Callable[[str], Any] = gh_api,
) -> dict:
    """Collecte les runs d'un push et leurs jobs.

    Rend un instantane JSON serialisable, rejouable par `--input`.
    """
    runs, total = _paginate(f"repos/{repo}/actions/runs?head_sha={head_sha}", fetch)
    snapshot_runs: list[dict] = []
    jobs_lus = 0
    jobs_annonces = 0
    for run in runs:
        run_id = run.get("id")
        jobs, total_jobs = _paginate(f"repos/{repo}/actions/runs/{run_id}/jobs", fetch)
        jobs_annonces += max(total_jobs, 0)
        jobs_lus += len(jobs)
        snapshot_runs.append({
            "id": run_id,
            "name": run.get("name"),
            "event": run.get("event"),
            "status": run.get("status"),
            "conclusion": run.get("conclusion"),
            "created_at": run.get("created_at"),
            "jobs_total": max(total_jobs, 0),
            "jobs": [_job_record(job) for job in jobs],
        })
    return {
        "repo": repo,
        "head_sha": head_sha,
        "collected_at": _now_iso(),
        "runs_total": max(total, 0),
        "runs_collected": len(snapshot_runs),
        "jobs_total": jobs_annonces,
        "jobs_collected": jobs_lus,
        "runs": snapshot_runs,
    }


def _is_self_hosted(job: dict) -> bool:
    return SELF_HOSTED_LABEL in job.get("labels", [])


def analyze(snapshot: dict) -> dict:
    """Analyse un instantane : charge self-hosted d'un push."""
    jobs_total = 0
    self_hosted = 0
    hosted = 0
    incomplete = 0
    slot_seconds = 0
    wait_seconds = 0
    slot_by_workflow: dict[str, int] = {}
    jobs_by_workflow: dict[str, int] = {}
    job_detail: list[dict] = []

    for run in snapshot.get("runs", []):
        workflow = str(run.get("name") or "workflow-inconnu")
        for job in run.get("jobs", []):
            jobs_total += 1
            demarre = _parse_time(job.get("started_at"))
            fini = _parse_time(job.get("completed_at"))
            cree = _parse_time(job.get("created_at"))
            auto_hote = _is_self_hosted(job)
            if auto_hote:
                self_hosted += 1
                jobs_by_workflow[workflow] = jobs_by_workflow.get(workflow, 0) + 1
            else:
                hosted += 1
            execution = None
            if demarre is not None and fini is not None:
                execution = int((fini - demarre).total_seconds())
            else:
                incomplete += 1
            attente = None
            if cree is not None and demarre is not None:
                attente = int((demarre - cree).total_seconds())
            if auto_hote and execution is not None:
                slot_seconds += execution
                slot_by_workflow[workflow] = slot_by_workflow.get(workflow, 0) + execution
                if attente is not None:
                    wait_seconds += attente
            job_detail.append({
                "workflow": workflow,
                "job": job.get("name"),
                "runner": job.get("runner_name"),
                "self_hosted": auto_hote,
                "execution_seconds": execution,
                "wait_seconds": attente,
            })

    runs_total = int(snapshot.get("runs_total") or 0)
    runs_collected = int(snapshot.get("runs_collected") or 0)
    jobs_annonces = int(snapshot.get("jobs_total") or 0)
    jobs_lus = int(snapshot.get("jobs_collected") or 0)

    problems: list[str] = []
    if runs_collected < runs_total:
        problems.append(
            f"runs tronques : {runs_collected} collectes sur {runs_total} annonces")
    if jobs_lus < jobs_annonces:
        problems.append(
            f"jobs tronques : {jobs_lus} lus sur {jobs_annonces} annonces")
    if incomplete:
        problems.append(
            f"{incomplete} job(s) sans horodatage de fin (annule ou en cours)")

    return {
        "repo": snapshot.get("repo"),
        "head_sha": snapshot.get("head_sha"),
        "collected_at": snapshot.get("collected_at"),
        "runs_total": runs_total,
        "runs_collected": runs_collected,
        "jobs_total": jobs_total,
        "jobs_announced": jobs_annonces,
        "self_hosted_jobs": self_hosted,
        "hosted_jobs": hosted,
        "incomplete_jobs": incomplete,
        "slot_seconds": slot_seconds,
        "wait_seconds": wait_seconds,
        "slot_seconds_by_workflow": dict(
            sorted(slot_by_workflow.items(), key=lambda item: -item[1])),
        "self_hosted_jobs_by_workflow": dict(
            sorted(jobs_by_workflow.items(), key=lambda item: -item[1])),
        "jobs": job_detail,
        "problems": problems,
        "complete": not problems,
    }


def render_markdown(analysis: dict) -> str:
    """Rend le tableau markdown du critere 1 de #22209."""
    lignes = [
        f"### Charge runner du push `{str(analysis.get('head_sha'))[:12]}`",
        "",
        "| Mesure | Valeur |",
        "|---|---|",
        f"| Runs du push | {analysis.get('runs_collected')} / {analysis.get('runs_total')} |",
        f"| Jobs `self-hosted` | **{analysis.get('self_hosted_jobs')}** |",
        f"| Jobs heberges | {analysis.get('hosted_jobs')} |",
        f"| **Secondes-slot** (self-hosted) | **{analysis.get('slot_seconds')}** |",
        f"| Secondes d'attente (self-hosted) | {analysis.get('wait_seconds')} |",
        f"| Jobs incomplets | {analysis.get('incomplete_jobs')} |",
        f"| Mesure complete | {'oui' if analysis.get('complete') else 'NON'} |",
        "",
        "| Workflow | Jobs self-hosted | Secondes-slot |",
        "|---|---:|---:|",
    ]
    slots = analysis.get("slot_seconds_by_workflow") or {}
    jobs = analysis.get("self_hosted_jobs_by_workflow") or {}
    for workflow, secondes in slots.items():
        lignes.append(f"| {workflow} | {jobs.get(workflow, 0)} | {secondes} |")
    if not slots:
        lignes.append("| _(aucun job self-hosted)_ | 0 | 0 |")
    lignes.append("")
    for probleme in analysis.get("problems") or []:
        lignes.append(f"- **Attention** : {probleme}")
    return "\n".join(lignes)


def _load_snapshot(path: Path) -> dict:
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise MeasurementError(f"instantane illisible : {path} ({exc})") from exc
    if not isinstance(payload, dict):
        raise MeasurementError(f"instantane mal forme : {path}")
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--input", type=Path, help="rejouer un instantane JSON")
    source.add_argument("--repo", help="owner/repository (collecte vivante)")
    parser.add_argument("--head-sha", help="SHA du push mesure (collecte vivante)")
    parser.add_argument("--output", type=Path, help="ecrire l'instantane JSON")
    parser.add_argument("--markdown", action="store_true",
                        help="afficher le tableau markdown du critere 1")
    args = parser.parse_args(argv)

    try:
        if args.input is not None:
            snapshot = _load_snapshot(args.input)
        else:
            if not args.head_sha:
                parser.error("--head-sha est requis en collecte vivante")
            snapshot = collect_snapshot(args.repo, args.head_sha)
    except MeasurementError as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        return EXIT_INCOMPLETE

    analysis = analyze(snapshot)
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(
            json.dumps(snapshot, ensure_ascii=False, indent=2, sort_keys=True),
            encoding="utf-8",
        )
    if args.markdown:
        print(render_markdown(analysis))
    else:
        print(json.dumps(analysis, ensure_ascii=False, indent=2, sort_keys=True))
    return EXIT_OK if analysis.get("complete") else EXIT_INCOMPLETE


if __name__ == "__main__":
    sys.exit(main())
