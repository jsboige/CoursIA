#!/usr/bin/env python3
"""La DÉCISION de la santé de la file GitHub (#26364, tranche T7).

`scripts/ci/gh_queue_health.py` (l'organe) mélangeait ce qui parle à
GitHub (les appels API, leur compteur, les codes de sortie) et ce qui se
DÉCIDE :

  * le CLASSEMENT d'un run en file -- fantôme mesuré ou vivant (les
    classes `pre-cutoff`, `pr-closed`, `scheduled-orphan`,
    `stale-runs-on`, `no-job`, `phantom-non-annulable`) ;
  * le PLAN de mesure -- la borne brute suffit-elle, ou faut-il payer la
    mesure vivante (114 appels API, #26739) ;
  * la SÉLECTION des candidats `no-job` -- quels runs méritent une sonde,
    et comment le résultat des sondes se rend ;
  * le RAPPORT de profondeur VIVANTE -- la population MOINS ses fantômes.

Cette moitié-là est désormais ici, dans des fonctions PURES : ni réseau,
ni disque, ni horloge, ni journal -- un test le vérifie sur son ARBRE
SYNTAXIQUE (`scripts/tests/test_gh_queue_health_decision.py`).

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code
de sortie, ne lit AUCUN fichier et ne parle à PERSONNE ;
`gh_queue_health` reste le seul à mesurer et à appliquer les décisions.

Les trois grandeurs que le classement décide (`SCHEDULED_ORPHAN_EVENTS`,
`SCHEDULED_ORPHAN_HOURS`, `PHANTOM_REASON`) vivent ici avec leur
règle ; l'organe les réexporte, pour que son espace de noms ne change pas.

Les trois fonctions qui MESURENT restent dans l'organe --
`detect_no_job_runs` sonde l'API, `live_depth_report` lit la population
et les états de PR, `measure_queue_depth` compte les appels API -- et
lui confient ici leur cœur pur : l'organe mesure, le module décide.
"""
from __future__ import annotations

from datetime import datetime


# Troisième classe permanente (issue #20249) : les runs d'un événement qui
# ne porte AUCUNE PR par construction, bloqués en `queued`, donc que la
# classe `pr-closed` ne peut jamais revendiquer. Forme mesurée : 4 runs
# "Linux runner starvation advisory" créés le 2026-10-07 15:08-15:11Z,
# identiques sur 4 instantanes consecutifs (~12 jours en file) -- le jour
# même où les labels coursia-linux ont été reposés (08:04Z), c'est-à-dire
# le limbo d'admission d'avant l'étiquetage. L'API vivante mesure leur
# `event` comme `workflow_run` (PAS `schedule` -- le NOM du workflow
# dit "advisory", l'événement déclencheur non), donc l'ensemble
# d'événements ci-dessous couvre les runs déclenchés par chaîne ET par
# cron. Un cinquième run du même workflow s'est écoulé entre-temps : la
# classe est donc définie STRUCTURELLEMENT (ensemble d'événements +
# âge), jamais par identifiants de run -- un run de tel événement bloqué
# plus de 7 jours est un fantôme expliqué ; en dessous il reste vivant et
# la watch alerte dessus comme un nouveau zombie candidat.
SCHEDULED_ORPHAN_EVENTS = frozenset({"schedule", "workflow_run"})
SCHEDULED_ORPHAN_HOURS = 168.0

#: Le `reason` porte par les ghosts de la classe « non annulable ».
PHANTOM_REASON = "phantom-non-annulable"


def classify_runs(runs: list[dict], cutoff: datetime,
                  pr_states: dict[str, str] | None = None,
                  now: datetime | None = None,
                  stale_runs_on: set[int] | None = None,
                  no_job: set[int] | None = None,
                  phantom_non_annulable: set[int] | None = None) -> dict:
    """Split queued runs into explained ghosts and live runs.

    A run is a ghost when its class is measured and permanent:

    * `pre-cutoff` -- created before `cutoff` (the 2026-08-19 corruption
      floor, #13579). `cutoff` is exclusive for the ghost bucket, inclusive
      for the live bucket: a run created exactly at cutoff is treated as
      live (defensive against off-by-one floor contamination).
    * `pr-closed` -- a `pull_request` run whose head-branch PR is closed
      (the 2026-09-13 pre-admission limbo of #18215: PR #15946 closed
      while its runs awaited admission, and the API refuses to cancel a
      run "that has not been queued yet"). Regardless of age: a closed PR
      can never be admitted.
    * `scheduled-orphan` -- a run of an event that carries no PR by
      construction (`SCHEDULED_ORPHAN_EVENTS`: `schedule`, `workflow_run`)
      queued for more than `SCHEDULED_ORPHAN_HOURS` (issue #20249: the
      2026-10-07 starvation advisories, event measured as `workflow_run`,
      wedged in the label re-pose window). Structural (event set + age),
      never by run IDs: a sibling run of the same workflow drained on its
      own, so an ID set would drift. Only applied when `now` is provided; a
      raw-shape replay without `now` keeps them live, and the prior-analysis
      replay carries their `reason` through `_ghost_reason`.
    * `stale-runs-on` -- the workflow file at the run's `head_sha` declared
      a `runs-on` pool that no longer exists in the workflow file at the
      `main` HEAD (a tranche of #17397 migrated the workflow to
      `ubuntu-latest`, but the run was queued before the merge and is now
      waiting for a self-hosted pool the workflow no longer requests).
      Cancellation is safe: the API can cancel these runs without the
      "has not been queued yet" 409 the pre-cutoff/pr-closed classes hit.
      Unlike the other two, this class is NOT permanent by nature -- a
      future re-migration back to self-hosted would re-admit them. The
      watch only counts them when they coexist with a non-draining live
      queue, and `--cancel` opts in explicitly.
    * `no-job` -- a queued run with NO job created (opt-in, #26357): the
      run was never admitted to a runner, so it carries no check-run and
      cannot gate anything. The class is supplied by the caller (detecting
      it costs one API call per queued run, so the scheduled watch never
      computes it) and is honoured only when the caller provides it.
    * `phantom-non-annulable` -- a run the API REFUSES to cancel, on
      `cancel` as on `force-cancel`, with the 409 "has not been queued
      yet": it was never admitted to a runner, so no mutation can free it
      (measured 2026-11-14: 91 runs on 91 answered 409 on both endpoints).
      The class is supplied by the caller -- it is PROVEN by the API
      answer, never guessed -- and separates the dead padding from the
      runs that are really waiting for a runner.

    Anything else is live: an undrained live queue is the drift signal, not
    a classification failure. Entries carry `reason` (ghosts only), `event`
    and `head_branch` so a replayed prior output reproduces its verdict --
    synthesized ghost entries carry their original reason under
    `_ghost_reason`, which this classifier honors as authoritative.
    """
    pr_states = pr_states or {}
    stale_runs_on = stale_runs_on or set()
    no_job = no_job or set()
    phantom_non_annulable = phantom_non_annulable or set()
    ghosts: list[dict] = []
    live: list[dict] = []
    parse_failures: list[dict] = []

    def entry(run: dict, reason: str | None = None) -> dict:
        out = {"id": run.get("id"), "name": run.get("name"),
               "created_at": run.get("created_at"), "html_url": run.get("html_url"),
               "event": run.get("event"), "head_branch": run.get("head_branch"),
               "path": run.get("path")}
        if reason:
            out["reason"] = reason
        return out

    for run in runs:
        created_raw = run.get("created_at")
        if not isinstance(created_raw, str):
            parse_failures.append({"id": run.get("id"), "reason": "missing created_at"})
            continue
        try:
            created = datetime.fromisoformat(created_raw.replace("Z", "+00:00"))
        except ValueError:
            parse_failures.append({"id": run.get("id"), "reason": f"bad created_at {created_raw!r}"})
            continue
        replayed_reason = run.get("_ghost_reason")
        if isinstance(replayed_reason, str) and replayed_reason:
            ghosts.append(entry(run, replayed_reason))
        elif created < cutoff:
            ghosts.append(entry(run, "pre-cutoff"))
        elif (run.get("event") == "pull_request"
              and pr_states.get(run.get("head_branch")) == "closed"):
            ghosts.append(entry(run, "pr-closed"))
        elif (now is not None
              and run.get("event") in SCHEDULED_ORPHAN_EVENTS
              and (now - created).total_seconds() / 3600.0
              > SCHEDULED_ORPHAN_HOURS):
            ghosts.append(entry(run, "scheduled-orphan"))
        elif run.get("id") in stale_runs_on:
            ghosts.append(entry(run, "stale-runs-on"))
        elif run.get("id") in phantom_non_annulable:
            # Preuve par l'API (409 sur cancel ET force-cancel) : le run n'a
            # jamais ete admis, il n'occupe donc pas la file des runners.
            # On le garde hors du seau `live` : c'est de la file morte.
            # La preuve par l'API prime sur la detection structurelle
            # `no-job` : elle est plus forte, et elle nomme la classe exacte.
            ghosts.append(entry(run, PHANTOM_REASON))
        elif run.get("id") in no_job:
            ghosts.append(entry(run, "no-job"))
        else:
            live.append(entry(run))
    return {"ghosts": ghosts, "live": live, "parse_failures": parse_failures}


def depth_measurement_plan(raw_count: int | None, threshold: int) -> str:
    """Which measurement the saturation decision needs -- pure, testable.

    "measure" -- the live depth must be measured: the raw count is AT OR
                 ABOVE the threshold, so it can still be under it (the raw
                 count counts the ghost padding with the real work).
    "bound"   -- the raw count is UNDER the threshold: the live depth is at
                 most the raw count, so the threshold is exceeded PROVABLY
                 NOT, and the expensive measurement cannot change the
                 verdict. A raw count that could not be read is not a
                 bound: the plan is then "measure", because nothing proves
                 the saturation out.
    """
    if raw_count is None:
        return "measure"
    return "bound" if raw_count < threshold else "measure"


def no_job_candidates(runs: list[dict], *, events: frozenset[str],
                      min_age_hours: float, now: datetime) -> list[int]:
    """Les runs qui méritent une sonde `no-job` -- pur.

    Un run n'est candidat que si son événement est dans `events` (les
    événements qui ne portent aucune PR par construction) ET si son âge
    dépasse `min_age_hours` (en dessous, c'est un simple arrière de
    file, pas un run bloqué). Un `created_at` illisible ou un `id` non
    entier exclut le run : la classe exige une PREUVE, jamais une absence
    de preuve.

    L'âge est mesuré sur le `now` INJECTÉ : le module ne lit pas
    l'horloge, l'organe la lit et la lui passe.
    """
    candidates: list[int] = []
    for run in runs:
        if run.get("event") not in events:
            continue
        created_raw = run.get("created_at")
        run_id = run.get("id")
        if not isinstance(created_raw, str) or not isinstance(run_id, int):
            continue
        try:
            created = datetime.fromisoformat(created_raw.replace("Z", "+00:00"))
        except ValueError:
            continue
        if (now - created).total_seconds() / 3600.0 <= min_age_hours:
            continue
        candidates.append(run_id)
    return candidates


def no_job_report(ids, checked: int, unknown: int) -> dict:
    """Le rendu du résultat des sondes `no-job` -- pur.

    Les ids passés en preuve (job list vide) forment la classe ; les
    sondes inconnues sont comptées à part, jamais mêlées aux preuves.
    `probed` vaut `checked` : chaque candidat a été sondé une fois.
    """
    return {"ids": set(ids), "checked": checked, "probed": checked,
            "unknown": unknown}


def pr_lookup_candidates(runs: list[dict], cutoff_date: str) -> list[str]:
    """Les branches dont l'état de PR doit être demandé -- pur.

    Seuls les runs `pull_request` CRÉÉS APRÈS le cutoff sont concernés :
    tout ce qui est plus ancien est un fantôme `pre-cutoff` par
    définition, et une lecture de PR pour lui serait du coût pour rien.
    `created_at` est en ISO-8601 et `cutoff_date` en YYYY-MM-DD : la
    comparaison lexicographique est donc un filtre de préfixe de date
    valide.
    """
    return sorted({
        run.get("head_branch") for run in runs
        if run.get("event") == "pull_request"
        and isinstance(run.get("created_at"), str)
        and run["created_at"] >= cutoff_date
    } - {None})


def ghosts_by_class(ghosts: list[dict]) -> dict[str, int]:
    """Le décompte des fantômes par classe -- pur."""
    by_class: dict[str, int] = {}
    for ghost in ghosts:
        reason = ghost.get("reason") or "unknown"
        by_class[reason] = by_class.get(reason, 0) + 1
    return by_class


def live_depth_payload(*, population: dict, pr_states: dict[str, str],
                      detection: dict, cutoff: datetime, cutoff_date: str,
                      now: datetime) -> dict:
    """Le rapport de profondeur VIVANTE -- pur : la mesure est déjà faite.

    La profondeur VIVANTE est le nombre de runs en file qui représentent
    du VRAI travail en cours : toute la population MOINS chaque classe de
    fantôme mesurée (`pre-cutoff`, `pr-closed`, `scheduled-orphan`,
    `no-job`). C'est LE nombre que les lanes citent et que le balayeur
    compare à son seuil de saturation : le `total_count` brut compte le
    REMPLISSAGE avec lui.

    La population brute est publiée à côté : l'écart entre les deux EST le
    remplissage, et un lecteur qui veut le nombre brut le trouve (le
    balayeur le garde en diagnostic).

    Un run dont le `created_at` est illisible n'est ni un fantôme ni un
    run vivant : il est compté à part, et l'appelant refuse de publier
    une profondeur calculée sur une population incomplète (code de sortie
    2).

    L'organe fournit la population, les états de PR et le résultat des
    sondes `no-job` : ce module ne lit rien, il ne décide que.
    """
    raw_runs = population["runs"]
    classification = classify_runs(raw_runs, cutoff, pr_states, now=now,
                                   no_job=detection["ids"])
    ghosts = classification["ghosts"]
    return {
        "live_depth": len(classification["live"]),
        "population": len(raw_runs),
        "total_count": population["total_count"],
        "pages": population["pages"],
        "duplicate_ids": population["duplicate_ids"],
        "ghosts": len(ghosts),
        "ghosts_by_class": ghosts_by_class(ghosts),
        "parse_failures": len(classification["parse_failures"]),
        "no_job_checked": detection["checked"],
        "no_job_unknown": detection["unknown"],
        "cutoff": cutoff_date,
        "measured_at": now.isoformat(),
    }


def bound_report(*, raw_count: int, saturation_threshold: int,
                 cutoff_date: str, measured_at: str, api_calls: int,
                 raw_probe_error: str | None) -> dict:
    """Le rapport de la BORNE brute -- pur.

    Quand le brut est SOUS le seuil de saturation, la profondeur VIVANTE
    est au plus le brut : le seuil est donc PROUVÉ non franchi, et la
    mesure coûteuse n'est pas payée. Le rapport publié alors le brut
    comme MAJORANT de la profondeur vivante (`depth_kind:
    "raw-upper-bound"`), jamais comme la profondeur elle-même.
    """
    return {
        "live_depth": None,
        "depth": raw_count,
        "depth_kind": "raw-upper-bound",
        "saturation_threshold": saturation_threshold,
        "saturated": False,
        "saturation_excluded_by": (
            "majoration : la profondeur VIVANTE est au plus le brut"),
        "population": None,
        "total_count": raw_count,
        "pages": 0,
        "duplicate_ids": 0,
        "ghosts": None,
        "ghosts_by_class": {},
        "parse_failures": 0,
        "no_job_checked": 0,
        "no_job_unknown": 0,
        "cutoff": cutoff_date,
        "measured_at": measured_at,
        "api_calls": api_calls,
        "raw_probe_error": raw_probe_error,
    }


def with_saturation(report: dict, *, saturation_threshold: int | None,
                    api_calls: int, raw_probe_error: str | None) -> dict:
    """La décision de saturation posée sur un rapport de profondeur -- pur.

    `saturated` ne se lit que si un seuil est demandé ET que la
    profondeur vivante est connue : sans seuil, la question n'est pas
    posée ; avec une profondeur mesurée, elle se compare.
    """
    out = dict(report)
    out["depth"] = report["live_depth"]
    out["depth_kind"] = "live"
    out["saturation_threshold"] = saturation_threshold
    out["saturated"] = bool(
        saturation_threshold is not None
        and report["live_depth"] >= saturation_threshold)
    out["saturation_excluded_by"] = None
    out["api_calls"] = api_calls
    out["raw_probe_error"] = raw_probe_error
    return out
