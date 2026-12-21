#!/usr/bin/env python3
"""Measure GitHub Actions runner demand without silent API truncation.

The live mode collects a time-bounded cohort of workflow runs and all their
jobs. The offline mode replays the exact same snapshot without network access.
Every metric carries its denominator; an incomplete job is never converted to
zero runtime, and a broken collection exits 2 instead of returning a clean 0.

Examples:
  python scripts/ci/measure_runner_demand.py --repo owner/repo \
      --since 2026-08-24T09:00:00Z --until 2026-08-24T10:00:00Z \
      --output runner-demand.json
  python scripts/ci/measure_runner_demand.py --input runner-demand.json

Co-residence (#15574) : l'analyse croise, par job, sa duree avec le nombre de
jobs qui tournent sur le meme hote physique -- l'hote etant presume du prefixe
du `runner_name` (`<hote>-<n>`). Deux blocs en sortent : `co_residence`, mesure
DYNAMIQUE (par job, pic et moyenne de concurrence sur son hote, borne
inferieure), et `runners_inventory`, mesure STATIQUE des slots enregistres par
hote (avec `--runners`, droit d'administration requis). Les deux sont requis
pour trancher une sur-souscription : la premiere dit ce qui s'est produit, la
seconde dit la capacite qui l'a produit.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Callable
from urllib.parse import urlencode

# La couche d'ANALYSE vit dans le module NEUF et PUR
# `runner_demand_analyse` (#26364, tranche T7) : l'organe garde la COLLECTE
# (reseau, fichiers, horloge, sortie) et reexporte ici les noms extraits,
# pour que son espace de noms et son comportement observable restent intacts.
sys.path.insert(0, str(Path(__file__).resolve().parent))

from runner_demand_analyse import (  # noqa: E402
    MeasurementError,
    _coresidence,
    _duration_minutes,
    _percentile,
    _ratio_by_quantile,
    _record_job,
    _render_timing_groups,
    _runners_inventory,
    _runtime_percentiles,
    _timing_group,
    analyze,
    host_of,
    iso_z,
    parse_time,
)

# L'organe de reprise du quota (#30383). Il est pure et testable : c'est lui
# qui lit le reset annonce et qui dit s'il vaut la peine d'attendre. La
# decision qu'il rend est reprise telle quelle par `gh_api` ci-dessous.
import wait_quota_reset as wqr  # noqa: E402

EXIT_OK = 0
EXIT_BROKEN = 2
PER_PAGE = 100
SEARCH_CAP = 1000
MIN_SLICE = timedelta(seconds=1)


class RateLimitError(MeasurementError):
    """Plateforme rate-limit: le plafond d'API n'est plus joignable, l'instrument
    lui-meme est sain (#18763).

    Sous-classe de MeasurementError : les gestionnaires fail-loud existants
    continuent de l'attraper. Les appelants qui doivent distinguer un etat
    transitoire de la plateforme d'un instrument casse branchent sur cette
    sous-classe (verdict degrade au lieu d'un rouge).
    """


_TRANSIENT_HTTP = re.compile(r"HTTP 5\d\d")
GH_API_ATTEMPTS = 3
GH_API_BACKOFF_SECONDS = 2.0

# Reprise sur quota epuise (#17397, mesure du 20/12). La collecte 24 h est
# morte a 04:19:26Z sur `HTTP 403 -- API rate limit exceeded for user ID`,
# apres ~50 min de collecte, sans rien ecrire : le travail etait perdu et le
# message ne nommait pas l'heure du reset.
#
# Deux bornes, et aucune n'est un duree en dur dans le workflow : la decision
# d'attendre appartient a `wait_quota_reset.decision()`, qui lit le reset
# annonce (l'appel `rate_limit` ne consomme rien) et le comparant a
# l'instant present.
RESET_CAP_SECONDS = 1800.0
# Un seul couple (attente, rejeu) par appel : le seau se recharge, l'appel
# qui suit passe. Au-dela, l'organe abandonne en nommant le reset -- une
# attente sans fin immobiliserait la collecte sur un appel qui ne repassera
# pas.
MAX_RESET_WAITS = 2


def _iso_utc(instant: float | None) -> str:
    """L'instant annonce, en ISO UTC -- le meme format que l'organe de reset.

    L'heure est formatee ici, a partir de la lecture du seau, et non reprise
    d'un champ de `Decision` : les deux tranches restent independantes, et
    l'appelant n'a pas a attendre le contrat d'un autre organe.
    """
    if instant is None:
        return ""
    return datetime.fromtimestamp(instant, tz=timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )


def _gh_api_run(endpoint: str) -> tuple[int, str, str]:
    """Execute l'appel et rend (code, stdout, stderr).

    Point d'injection : les temoins rejouent la logique de reprise sans
    lancer `gh`.

    `--include` est demande : la reponse du serveur porte les en-tetes du
    seau qui a refuse l'appel (`x-ratelimit-remaining`,
    `x-ratelimit-reset`), et c'est la seule source autoritee -- voir
    `_decouper_sortie` et `_lecture_depuis_entetes`.
    """
    completed = subprocess.run(
        ["gh", "api", "--include", endpoint],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    return completed.returncode, completed.stdout, completed.stderr


def _decouper_sortie(sortie: str) -> tuple[dict[str, str], str]:
    """Separe les en-tetes HTTP du corps quand ils sont concatenes.

    `gh api --include` ecrit les en-tetes, une ligne vide, puis le corps.
    Une sortie sans en-tetes (un `gh` qui n'en ecrit pas, une sortie
    capturee autrement) est rendue telle quelle : le corps reste le corps.
    """
    for separateur in ("\r\n\r\n", "\n\n"):
        if separateur in sortie:
            entete, corps = sortie.split(separateur, 1)
            break
    else:
        return {}, sortie
    entetes: dict[str, str] = {}
    for ligne in entete.splitlines():
        if ":" not in ligne:
            # La premiere ligne est le statut ("HTTP/2.0 200 OK").
            continue
        cle, _, valeur = ligne.partition(":")
        entetes[cle.strip().lower()] = valeur.strip()
    return entetes, corps


def _lecture_depuis_entetes(entetes: dict[str, str]) -> wqr.Lecture | None:
    """La lecture du seau portee par la reponse qui a refuse l'appel.

    Source autoritee : les en-tetes de la reponse decrivent le seau qui a
    refuse, donc son instant de reset. La lecture `/rate_limit` est un
    AUTRE seau et ne doit pas la remplacer.

    Mesure du 20/12 a 04:32Z, meme jeton, meme seconde : `gh api user` rend
    403 avec `X-Ratelimit-Remaining: 0` et `X-Ratelimit-Reset` a
    04:43:25Z, pendant que `gh api rate_limit` rend 200 avec
    `core remaining=4380` et un reset a 04:54:47Z. Les deux lectures
    decrivent deux fenetres differentes, ecart de 682 s. Lire le seau
    dans `/rate_limit` revient donc a attendre une fenetre qui n'est pas
    celle qui bloque.
    """
    restant = entetes.get("x-ratelimit-remaining")
    reset = entetes.get("x-ratelimit-reset")
    if restant is None and reset is None:
        return None
    try:
        restant_int = int(restant) if restant is not None else None
    except (TypeError, ValueError):
        restant_int = None
    try:
        reset_f = float(reset) if reset is not None else None
    except (TypeError, ValueError):
        reset_f = None
    return wqr.Lecture(
        ok=True,
        restant=restant_int,
        reset=reset_f,
        raison="en-tetes de la reponse refusee",
    )


def gh_api(
    endpoint: str,
    *,
    executer: Callable[[str], tuple[int, str, str]] | None = None,
    lire: Callable[[], wqr.Lecture] | None = None,
    dormir: Callable[[float], None] | None = None,
    maintenant: Callable[[], float] | None = None,
) -> object:
    """Lit un endpoint de l'API GitHub, en rejouant un 5xx transitoire.

    Mesure fondatrice (04/12) : deux passes consecutives sur une fenetre de
    quatre heures sont mortes sur un ``HTTP 502`` isole, a deux endroits
    differents de la collecte (``runs/47314241541/jobs``, puis
    ``runs/47306386070/jobs``), alors que les deux endpoints repondaient
    normalement deux minutes plus tard. Un 5xx ne dit rien des donnees : la
    page se rejoue, elle ne conclut pas quatre heures de collecte.

    Un ``rate limit`` ne se rejoue pas immediatement -- rejouer un quota
    epuise le consomme, il ne le rend pas -- mais il ne condamne plus la
    collecte : l'organe lit le reset annonce, **attend qu'il passe** quand il
    est proche, et **rejoue le meme appel**. La reprise se fait donc a
    l'endroit exact de l'echec, et les tranches deja collectees ne sont pas
    perdues (mesure du 20/12 : la collecte 24 h rendait `exit 2` et n'ecrivait
    rien apres ~50 min de travail).

    Quand le reset est hors de la borne, l'echec **nomme l'heure du reset** :
    un abandon nomme est rejouable, un abandon nu ne l'est pas.

    L'heure du reset est lue dans les **en-tetes de la reponse qui a
    refuse**, pas dans `/rate_limit` : les deux ne decrivent pas le meme
    seau (mesure du 20/12 a 04:32Z, meme jeton et meme seconde : la
    reponse refusee annonce `remaining=0` et un reset a 04:43:25Z, quand
    `gh api rate_limit` rend `remaining=4380` et un reset a 04:54:47Z).
    `/rate_limit` reste un repli pour un `gh` qui n'ecrirait pas
    d'en-tetes.
    """
    detail = ""
    transients = 0
    reprises = 0
    # Les dependances par defaut sont resolues a l'APPEL, pas a la definition :
    # un temoin qui remplace `time.sleep` doit voir son remplacement.
    if executer is None:
        executer = _gh_api_run
    if lire is None:
        lire = wqr.lire_rate_limit
    if dormir is None:
        dormir = time.sleep
    if maintenant is None:
        maintenant = time.time
    while True:
        code, sortie, erreur = executer(endpoint)
        entetes, corps = _decouper_sortie(sortie)
        if code == 0:
            try:
                return json.loads(corps)
            except json.JSONDecodeError as exc:
                raise MeasurementError(
                    f"gh api returned invalid JSON for {endpoint}"
                ) from exc
        detail = erreur.strip() or corps.strip()
        if "rate limit" in detail.lower():
            # La lecture du seau vient d'abord de la REPONSE qui a refuse :
            # ses en-tetes decrivent le seau qui bloque. `/rate_limit` en
            # decrit un autre (mesure du 20/12, 04:32Z) : c'est un repli,
            # pour un `gh` qui n'ecrirait pas d'en-tetes.
            lecture = _lecture_depuis_entetes(entetes) or lire()
            verdict = wqr.decision(
                lecture, maintenant(), cap_seconds=RESET_CAP_SECONDS
            )
            if verdict.retente and reprises < MAX_RESET_WAITS:
                reprises += 1
                if verdict.attendre > 0:
                    dormir(verdict.attendre)
                continue
            # Le seau n'est epuise que si `remaining` est nul : sinon l'heure
            # du reset ne designe rien et la nommer induirait en erreur.
            reset_annonce = ""
            if lecture.ok and lecture.restant == 0 and lecture.reset is not None:
                reset_annonce = _iso_utc(lecture.reset)
            raise RateLimitError(
                f"gh api rate-limited for {endpoint}: {detail} ; "
                f"reset annonce : {reset_annonce or 'aucun (quota lu comme libre ou illisible)'} ; "
                "rejouer apres ce reset"
            )
        if transients < GH_API_ATTEMPTS - 1 and _TRANSIENT_HTTP.search(detail):
            transients += 1
            dormir(GH_API_BACKOFF_SECONDS * transients)
            continue
        raise MeasurementError(f"gh api failed for {endpoint}: {detail}")


def _run_endpoint(repo: str, start: datetime, end: datetime, page: int) -> str:
    # The API range is inclusive at both ends. Adjacent slices therefore share
    # their boundary; run IDs are de-duplicated after collection.
    query = urlencode({
        "created": f"{iso_z(start)}..{iso_z(end)}",
        "per_page": PER_PAGE,
        "page": page,
    })
    return f"repos/{repo}/actions/runs?{query}"


def _collect_run_slice(
    repo: str,
    start: datetime,
    end: datetime,
    fetch: Callable[[str], object],
) -> list[dict]:
    first = fetch(_run_endpoint(repo, start, end, 1))
    if not isinstance(first, dict) or not isinstance(first.get("workflow_runs"), list):
        raise MeasurementError("actions/runs response has no workflow_runs list")
    total = first.get("total_count")
    if not isinstance(total, int) or total < 0:
        raise MeasurementError("actions/runs response has no valid total_count")

    if total >= SEARCH_CAP:
        if end - start <= MIN_SLICE:
            raise MeasurementError(
                f"actions/runs remains capped at {total} in one-second slice "
                f"{iso_z(start)}..{iso_z(end)}"
            )
        middle = start + (end - start) / 2
        return (
            _collect_run_slice(repo, start, middle, fetch)
            + _collect_run_slice(repo, middle, end, fetch)
        )

    rows = list(first["workflow_runs"])
    page = 2
    while len(rows) < total:
        payload = fetch(_run_endpoint(repo, start, end, page))
        if not isinstance(payload, dict) or not isinstance(payload.get("workflow_runs"), list):
            raise MeasurementError(f"invalid actions/runs page {page}")
        chunk = payload["workflow_runs"]
        if not chunk:
            raise MeasurementError(
                f"actions/runs page {page} empty before total_count={total} "
                f"(collected={len(rows)})"
            )
        rows.extend(chunk)
        page += 1
    # Un sur-ensemble est une derive, pas un defaut : un run cree dans la
    # fenetre pendant la pagination rend le total_count de la PREMIERE page
    # une borne basse stale, tandis que les pages suivantes sont servies sur
    # le jeu grossi (#18763 : total_count=459, collected=460). Les lignes en
    # surplus sont toutes des runs valables de la fenetre ; collect_runs les
    # reborne par created_at. Un deficit est impossible : la boucle s'arrete
    # des que len(rows) >= total.
    return rows


def collect_runs(
    repo: str,
    since: datetime,
    until: datetime,
    fetch: Callable[[str], object] = gh_api,
) -> list[dict]:
    if since >= until:
        raise MeasurementError("--since must be earlier than --until")
    rows = _collect_run_slice(repo, since, until, fetch)
    by_id: dict[int, dict] = {}
    for row in rows:
        if not isinstance(row, dict) or not isinstance(row.get("id"), int):
            raise MeasurementError("workflow run without an integer id")
        created = parse_time(str(row.get("created_at") or ""))
        if since <= created < until:
            by_id[row["id"]] = row
    return sorted(by_id.values(), key=lambda row: (row.get("created_at") or "", row["id"]))


def collect_jobs(
    repo: str,
    run_id: int,
    fetch: Callable[[str], object] = gh_api,
) -> list[dict]:
    rows: list[dict] = []
    page = 1
    total: int | None = None
    while total is None or len(rows) < total:
        endpoint = (
            f"repos/{repo}/actions/runs/{run_id}/jobs?"
            + urlencode({"filter": "all", "per_page": PER_PAGE, "page": page})
        )
        payload = fetch(endpoint)
        if not isinstance(payload, dict) or not isinstance(payload.get("jobs"), list):
            raise MeasurementError(f"invalid jobs response for run {run_id}, page {page}")
        reported = payload.get("total_count")
        if not isinstance(reported, int) or reported < 0:
            raise MeasurementError(f"jobs response for run {run_id} has no valid total_count")
        if total is None:
            total = reported
        elif reported != total:
            raise MeasurementError(f"jobs total_count changed while paging run {run_id}")
        chunk = payload["jobs"]
        if not chunk and len(rows) < total:
            raise MeasurementError(
                f"jobs page {page} empty before total_count={total} for run {run_id}"
            )
        rows.extend(chunk)
        page += 1
    if len(rows) != total:
        raise MeasurementError(
            f"jobs pagination mismatch for run {run_id}: total_count={total}, collected={len(rows)}"
        )
    return rows


def _minimal_run(row: dict, jobs: list[dict]) -> dict:
    head_repo = row.get("head_repository") or {}
    return {
        "id": row["id"],
        "name": row.get("name"),
        "event": row.get("event"),
        "status": row.get("status"),
        "conclusion": row.get("conclusion"),
        "created_at": row.get("created_at"),
        "run_started_at": row.get("run_started_at"),
        "updated_at": row.get("updated_at"),
        "head_repository": {"full_name": head_repo.get("full_name")},
        "pull_requests": [
            {"number": pr.get("number")}
            for pr in (row.get("pull_requests") or [])
            if isinstance(pr, dict)
        ],
        "jobs": [
            {
                "id": job.get("id"),
                "name": job.get("name"),
                "status": job.get("status"),
                "conclusion": job.get("conclusion"),
                "created_at": job.get("created_at"),
                "started_at": job.get("started_at"),
                "completed_at": job.get("completed_at"),
                "runner_name": job.get("runner_name"),
                "labels": job.get("labels") or [],
            }
            for job in jobs
        ],
    }


def collect_runners(repo: str, fetch: Callable[[str], object] = gh_api) -> list[dict]:
    """Inventaire des runners enregistres : la moitie STATIQUE de la co-residence.

    Le nombre de slots par hote se lit directement ici -- c'est le chiffre que
    les distributions par label ou par runner ne peuvent pas rendre, et que
    `docs/transients/2026-09-15-po2024-topology-baseline.md` classe « non mesurable OS-localement ».
    Il l'est, mais cote API, pas cote machine.

    L'appel exige un droit d'administration sur le depot. L'echec remonte comme
    echec : un inventaire vide et un « je n'ai pas le droit de lire » ne se
    ressemblent pas et ne doivent jamais etre confondus.
    """
    rows: list[dict] = []
    page = 1
    total: int | None = None
    while total is None or len(rows) < total:
        endpoint = f"repos/{repo}/actions/runners?" + urlencode(
            {"per_page": PER_PAGE, "page": page}
        )
        payload = fetch(endpoint)
        if not isinstance(payload, dict) or not isinstance(payload.get("runners"), list):
            raise MeasurementError(f"invalid actions/runners response, page {page}")
        reported = payload.get("total_count")
        if not isinstance(reported, int) or reported < 0:
            raise MeasurementError("actions/runners response has no valid total_count")
        if total is None:
            total = reported
        elif reported != total:
            raise MeasurementError("actions/runners total_count changed while paging")
        chunk = payload["runners"]
        if not chunk and len(rows) < total:
            raise MeasurementError(
                f"actions/runners page {page} empty before total_count={total}"
            )
        rows.extend(chunk)
        page += 1
    if len(rows) != total:
        raise MeasurementError(
            f"actions/runners pagination mismatch: total_count={total}, collected={len(rows)}"
        )
    return [
        {
            "id": row.get("id"),
            "name": row.get("name"),
            "status": row.get("status"),
            "busy": row.get("busy"),
            "labels": sorted(
                label.get("name")
                for label in (row.get("labels") or [])
                if isinstance(label, dict) and label.get("name")
            ),
        }
        for row in rows
        if isinstance(row, dict)
    ]


def collect_snapshot(
    repo: str,
    since: datetime,
    until: datetime,
    fetch: Callable[[str], object] = gh_api,
    include_runners: bool = False,
) -> dict:
    runs = collect_runs(repo, since, until, fetch)
    collected = [
        _minimal_run(run, collect_jobs(repo, run["id"], fetch))
        for run in runs
    ]
    snapshot = {
        "schema_version": 1,
        "repo": repo,
        "since": iso_z(since),
        "until": iso_z(until),
        "runs": collected,
    }
    if include_runners:
        # Un inventaire illisible ne doit pas emporter la mesure de temps avec
        # lui : l'echec est consigne dans le snapshot, et l'analyse le rendra
        # comme « non disponible » plutot que comme un parc vide.
        try:
            snapshot["runners"] = collect_runners(repo, fetch)
        except MeasurementError as exc:
            snapshot["runners"] = {"error": str(exc)}
    return snapshot



def load_snapshot(path: Path) -> dict:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise MeasurementError(f"cannot read snapshot {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise MeasurementError("snapshot root must be an object")
    # A prior output can be replayed directly; retain only its source snapshot.
    if "snapshot" in value and isinstance(value["snapshot"], dict):
        return value["snapshot"]
    return value


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--input", type=Path, help="replay an existing JSON snapshot")
    source.add_argument("--repo", help="owner/repository for live collection")
    parser.add_argument("--since", help="inclusive UTC ISO-8601 start (live mode)")
    parser.add_argument("--until", help="exclusive UTC ISO-8601 end (live mode)")
    parser.add_argument("--output", type=Path, help="write JSON result (default: stdout)")
    parser.add_argument(
        "--runners",
        action="store_true",
        help=(
            "collecter aussi l'inventaire des runners enregistres (slots par hote). "
            "Exige un droit d'administration sur le depot : sans lui l'inventaire "
            "sort `unavailable` avec sa raison, jamais un parc vide."
        ),
    )
    args = parser.parse_args(argv)

    try:
        if args.input:
            if args.since or args.until:
                raise MeasurementError("--since/--until cannot be combined with --input")
            if args.runners:
                raise MeasurementError("--runners cannot be combined with --input")
            snapshot = load_snapshot(args.input)
        else:
            if not args.since or not args.until:
                raise MeasurementError("live mode requires --since and --until")
            snapshot = collect_snapshot(
                args.repo,
                parse_time(args.since),
                parse_time(args.until),
                include_runners=args.runners,
            )
        result = {"snapshot": snapshot, "analysis": analyze(snapshot)}
        rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(rendered, encoding="utf-8")
            print(f"[runner-demand] wrote {args.output}")
        else:
            print(rendered, end="")
        return EXIT_OK
    except MeasurementError as exc:
        print(f"[runner-demand] BROKEN INSTRUMENT: {exc}", file=sys.stderr)
        return EXIT_BROKEN


if __name__ == "__main__":
    raise SystemExit(main())
