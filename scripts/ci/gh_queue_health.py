#!/usr/bin/env python3
"""Measure GitHub Actions queued-run health, isolating known ghost classes.

The CoursIA repo carries ghost runs in its queued list from measured
incidents. The first two refuse every API mutation (cancel = 409/422,
delete = 403, rerun = "already running"):

* 2026-08-19 03:03-05:15Z : 18 runs stranded by server-side state-machine
  corruption (#13579). Isolated by the original workaround: a `created_at`
  cutoff date (default 2026-08-20) -- ghost class "pre-cutoff".
* 2026-09-13 : 37 runs (35 on wt/vibe-g2-quantconnect, PR #15946 closed
  18:05Z the same day) stuck in pre-admission limbo -- the API reports
  status=queued forever, and cancel answers "Cannot cancel a workflow run
  that has not been queued yet" (#18215). Isolated structurally: a queued
  run whose pull request is closed can never be admitted -- ghost class
  "pr-closed", regardless of age.
* 2026-11-11 20:31-20:54Z : 82 runs (60 `issue_comment` on main, 9
  `pull_request_review` on PR branches, 13 `push` on main) never admitted
  -- empty `jobs` list when probed 2026-11-26, 80 of them identical across
  the eight daily watch payloads of 2026-11-16..25 (#26357); 42 further runs
  of the same evening sit on since-closed pull requests and are already
  "pr-closed" ghosts. The 82 carry no pull request, so "pr-closed" cannot
  reach them: the watch recognises them by identity
  (LIMBO_2026_11_11_RUN_IDS).

The first two classes are reported as ghosts with a `reason` field, so the
live count stays unbiased and the ghost floor is auditable. A queued run
that is neither pre-cutoff nor pr-closed stays live: a live queue that
never drains is the drift signal the watch exists to surface.

A fourth class is available but OFF by default -- "no-job" (issue #26357,
measured 2026-11-14): a queued run whose `jobs` list is EMPTY. The run was
never admitted to a runner, so no job was created and therefore NO check-run
exists for it. Such a run occupies a queue slot while doing nothing, and
cancelling it cannot turn any check red -- there is no check-run to cancel.
That is the opposite of a run that carries a live check-run on a PR head,
whose cancellation yields a CANCELLED leg that blocks the merge (c.925).
The class costs one API call per queued run to detect, so it is never
computed by the scheduled watch; it is opt-in via `--cancel no-job`.

## Les runs sans job ne sont PAS annulables (mesure du 14/11)

La classe `no-job` est un etat PERMANENT, pas une file a vider : un run qui
n'a jamais ete admis en file ne peut pas etre annule par l'API. Sur
`cancel` ET sur `force-cancel`, la reponse est un 409 « Cannot cancel a
workflow run that has not been queued yet ».

Mesure du 14/11 sur `jsboige/CoursIA` : 91 runs de plus de 24 h (76
`issue_comment` + 15 `pull_request_review`), tous sans job, tous refuses en
409 sur les deux endpoints. Le leveur « annuler les runs qui paddingent la
file » n'existe donc pas : ces runs ne sont pas annulables, ils sont
simplement morts.

L'instrument le dit desormais :

- le 409 est RECONNU comme une classe a part entiere -- « phantom non
  annulable » -- et non plus comme un echec ordinaire (`rc=1`) ;
- le rapport SEPARE ces runs des runs vivants, dans un seau dedie ;
- `--apply` n'est PAS recommande pour eux : la classe ne propose plus de
  les annuler, elle mesure une file morte.

## La profondeur VIVANTE de la file (le nombre que les lanes citent)

`total_count` compte le **padding** avec le travail : au 2026-11-15 la file
mesurait 358 runs `queued`, dont 234 fantomes mesures (142 `pr-closed`,
88 `no-job`, 4 `scheduled-orphan`) -- la profondeur VIVANTE etait ~115. Le
balayeur de portes stale comparait le nombre BRUT a son seuil de saturation :
il comptait le padding comme de la file.

`--live-depth` rend la profondeur VIVANTE, c'est-a-dire la population MOINS
chaque classe de fantome mesuree. C'est la commande unique que les lanes
citent et que le balayeur consomme :

  python scripts/ci/gh_queue_health.py --repo jsboige/CoursIA --live-depth
  # -> 115

Le rapport complet (population, `total_count`, fantomes par classe, ecart de
churn) est disponible avec `--json` ou `--output`.

### Le cout de la mesure, et la porte qui l'evite (#26739)

La mesure complete coute **114 appels API** par invocation (un par branche de
PR en file, un par candidat `no-job`). Le quota horaire est partage par tous
les workflows du depot : la mesure n'est donc pas un detail de cout, c'est
une part du budget des autres.

Avec `--saturation-threshold N`, l'organe lit d'abord le **brut** (UN appel)
et ne mesure la profondeur VIVANTE que si le brut **atteint** N. Le brut
MAJORE la profondeur vivante (la vivante = population MOINS ses fantomes) :
un brut sous N PROUVE que la file n'est pas saturee, donc que la mesure ne
peut pas changer le verdict -- elle n'est pas payee. Dans ce cas le rapport
publie le brut comme **MAJORANT** de la profondeur vivante
(`depth_kind: raw-upper-bound`), jamais comme la profondeur ; le verdict de
saturation reste exact, parce que la seule reponse possible de cette borne
est « non sature ». Un brut ILLISIBLE ne prouve rien : la mesure a lieu.

Examples:
  python scripts/ci/gh_queue_health.py --repo jsboige/CoursIA
  python scripts/ci/gh_queue_health.py --repo jsboige/CoursIA --live-depth
  python scripts/ci/gh_queue_health.py --repo jsboige/CoursIA \
      --cutoff 2026-08-25 --output queue-health.json
  python scripts/ci/gh_queue_health.py --input queue-health.json
  python scripts/ci/gh_queue_health.py --repo jsboige/CoursIA \
      --cancel no-job               # dry run: lists the no-job class
  python scripts/ci/gh_queue_health.py --repo jsboige/CoursIA \
      --cancel no-job --apply       # opt-in: PROVES the 409 (not a repair)
"""
from __future__ import annotations

import argparse
import base64
import concurrent.futures
import json
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

try:
    import yaml
except ImportError:  # pragma: no cover -- PyYAML absent on a slim runner
    # The organ must run on a bare CI runner (the sweep measures the live
    # depth from a sparse checkout, where PyYAML is not guaranteed). Only
    # the `stale-runs-on` fingerprint needs YAML; every other mode runs
    # without it, and the fingerprint returns "unknown" when it is missing
    # (fail-CLOSED: the caller skips the run, it never guesses).
    yaml = None  # type: ignore[assignment]

EXIT_OK = 0
EXIT_GHOST = 1
EXIT_BROKEN = 2

PER_PAGE = 100

# Second incident (#18131): 37 runs created 2026-09-13 08:46-09:10Z (36 on
# branch wt/vibe-g2-quantconnect, PR #15946 merged, + 1 Variation Tag Guard on
# main) stuck in `queued` with the same server-side corruption -- cancel and
# force-cancel both answer 409 "has not been queued yet". They sit after the
# 2026-08-20 cutoff, so the date filter counts them as live. The watch mode
# recognises them by IDENTITY, not by count: a new zombie is a run outside this
# set, stuck longer than the stale threshold.
KNOWN_ZOMBIE_RUN_IDS = frozenset({
    34748469766, 34749036033, 34749036037, 34749036038, 34749036040,
    34749036047, 34749036048, 34749036050, 34749036051, 34749036060,
    34749036061, 34749036064, 34749036069, 34749036070, 34749036074,
    34749036077, 34749036085, 34749036088, 34749036097, 34749036099,
    34749036100, 34749036102, 34749036103, 34749036104, 34749036108,
    34749036111, 34749036113, 34749036117, 34749036119, 34749036127,
    34749036141, 34749036144, 34749036149, 34749036157, 34749036169,
    34749036262, 34749066861,
})
# Third admission incident (issue #26357, measured 2026-11-26 on CoursIA): 82
# runs created 2026-11-11 20:31-20:54Z (60 Variation Tag Guard on
# `issue_comment`, 9 perimeter-review-guard on `pull_request_review`, 13
# `push` runs on main), each with an EMPTY `jobs` list when probed that day,
# 80 of them present in all eight daily watch payloads of 2026-11-16..25.
# The same evening left 42 further runs on since-closed pull requests
# (created 20:32-20:57Z), which the pr-closed class already reports as
# ghosts. The 82 carry no pull request, so that class cannot reach them, and
# `--watch` never pays the per-run probe of the no-job class: the watch kept
# counting them as stale live runs, and its 2026-11-26 payload reported DRIFT
# while holding no live run outside this stock. Recognised
# by IDENTITY like the second incident -- the set is the measured stock of
# one evening, never a rule: a job-less run outside this set stays in
# `stale_live` and still alarms.
LIMBO_2026_11_11_RUN_IDS = frozenset({
    43096520914, 43096525827, 43096525833, 43096525885, 43096525895, 43096525943, 43096525962,
    43096652180, 43096677466, 43096682040, 43096682066, 43096682068, 43096682143, 43096682168,
    43096682188, 43096682340, 43096707463, 43096852609, 43097136035, 43097150293, 43097167062,
    43097180764, 43097182345, 43097185229, 43097191839, 43097194029, 43097211269, 43097222060,
    43097240324, 43097252005, 43097263593, 43097278434, 43097293583, 43097308453, 43097320456,
    43097334319, 43097344426, 43097358360, 43097367506, 43097371541, 43097383778, 43097396147,
    43097411132, 43097428709, 43097439461, 43097453542, 43097465726, 43097595705, 43097606650,
    43097618425, 43097623881, 43097636590, 43097649235, 43097665040, 43097671332, 43097678043,
    43097685269, 43097701150, 43097717039, 43097731845, 43097745512, 43097761303, 43097773864,
    43097781896, 43097787335, 43097795267, 43097798562, 43097802620, 43097805803, 43097808805,
    43097811487, 43097844484, 43097855112, 43097859307, 43097862382, 43097865785, 43097873262,
    43098308644, 43098389661, 43098584161, 43098688143, 43098738366,
})
#: Every run the watch recognises by identity, whatever the incident.
KNOWN_ZOMBIE_IDS = KNOWN_ZOMBIE_RUN_IDS | LIMBO_2026_11_11_RUN_IDS
# A live run queued longer than this is no longer backlog: it is a candidate
# zombie. Below it, a queued run is ordinary pool saturation, not drift.
DEFAULT_STALE_HOURS = 24.0

# Third permanent class (issue #20249): runs of an event that carries no PR
# by construction, wedged in `queued`, so the pr-closed class can never
# claim them. Measured shape: 4 "Linux runner starvation advisory" runs
# created 2026-10-07 15:08-15:11Z, identical across 4 consecutive daily
# snapshots (~12 days queued) -- the same day the coursia-linux labels
# were re-posed (08:04Z), i.e. the pre-labelling admission limbo. The live
# API measures their `event` as `workflow_run` (NOT `schedule` -- the
# workflow NAME says "advisory", the chaining event does not), so the
# event set below covers both chained and cron-triggered runs. A fifth run
# of the same workflow drained in the meantime, so the class is defined
# *structurally* (event set + age), never by run IDs: a run of such an
# event stuck past 7 days is treated as an explained ghost; below it stays
# live and the watch alarms on it as a candidate new zombie.
SCHEDULED_ORPHAN_EVENTS = frozenset({"schedule", "workflow_run"})
SCHEDULED_ORPHAN_HOURS = 168.0

# Fourth class, opt-in (issue #26357, measured 2026-11-14 on CoursIA):
# a queued run whose `jobs` list is empty. The run never reached a runner,
# so no job was created and no check-run exists for it -- the run holds a
# queue slot while producing nothing. Measured on that day: 75 such runs on
# `variation-tag-guard.yml` (event `issue_comment`), the oldest 63 days old,
# plus 19 `perimeter-review-guard` runs on `pull_request_review`; together
# 93 of the 269 runs queued for more than 24 h. The repair organs are
# themselves queue-bound (`pr-gate-stale-sweep.yml` waited over an hour for
# its runner), so a queue padded with job-less runs starves the organs that
# clear stale PR gate legs.
#
# Only events that carry no PR by construction are eligible: a
# comment- or review-triggered run decides nothing on its own, and the
# `if:` conditions of those workflows skip their jobs on such events. A
# `pull_request` or `push` run is NOT eligible: admitting it would create a
# real check-run on the head SHA, and cancelling it could suppress a gate
# that the branch protection expects to see.
NO_JOB_EVENTS = frozenset({
    "issue_comment", "pull_request_review", "pull_request_review_comment",
})
# A run queued for less than this is ordinary backlog, not a stuck run.
DEFAULT_NO_JOB_MIN_AGE_HOURS = 24.0

# Classe des runs NON ANNULABLES (mesure du 14/11, 91 runs sur 91).
#
# Un run qui n'a jamais ete admis en file (aucun job cree) n'est pas dans la
# file des runners : l'API refuse de l'annuler. Le refus porte le MEME
# libelle sur les deux endpoints (mesure en direct du 14/11) :
#   - `cancel`       -> 409 "Cannot cancel a workflow run that has not been queued yet."
#   - `force-cancel` -> 409 "Cannot cancel a workflow run that has not been queued yet."
#
# Le marquage se fait sur la PHRASE, pas sur le code HTTP : un 409 d'une autre
# nature (verrou, conflit) ne porte pas la phrase et reste une erreur
# ordinaire.
NOT_QUEUED_REFUSAL_MARKERS = ("has not been queued yet", "not been queued yet")
#: Le `reason` porte par les ghosts de cette classe.
PHANTOM_REASON = "phantom-non-annulable"


class InstrumentError(RuntimeError):
    """The instrument cannot prove that its result is complete or coherent."""


#: Signatures of a GITHUB API RATE LIMIT, not a generic transport failure.
#: Measured 2026-12-01 on jsboige/CoursIA: a 403 "API rate limit exceeded
#: for installation" (#29866) is indistinguishable from a generic `gh api`
#: failure by status code alone, so the transport matches the MESSAGE.
#: "API rate limit exceeded" is the measured string; the bare "rate limit"
#: family is kept for the secondary 429/403 wordings GitHub has used.
RATE_LIMIT_MARKERS = ("API rate limit exceeded", "rate limit")


class RateLimitError(InstrumentError):
    """The transport was refused because the shared API quota is exhausted.

    A sub-class of InstrumentError so every existing BROKEN path keeps
    working unchanged; the extra type is what lets the BROKEN payload name
    its cause. A rate limit is a FLEET/infra condition, not a defect of
    this instrument: the fix is quota, backoff policy, or a token, never a
    redeploy of the watch.
    """


def _is_rate_limit_error(message: str) -> bool:
    """Does a transport error message carry a GitHub rate-limit signature?"""
    return any(marker in message for marker in RATE_LIMIT_MARKERS)


def parse_date(value: str) -> datetime:
    """Parse a YYYY-MM-DD date into a UTC midnight datetime."""
    try:
        parsed = datetime.strptime(value, "%Y-%m-%d")
    except ValueError as exc:
        raise InstrumentError(f"invalid date (expected YYYY-MM-DD): {value!r}") from exc
    return parsed.replace(tzinfo=timezone.utc)


# Compteur d'appels API -- le COUT de la mesure, rendu lisible (#26739).
# Chaque TENTATIVE compte : un rety est un appel de plus sur le quota
# horaire partage par tous les workflows du depot. Un organe qui consomme
# 114 appels par passage doit pouvoir le dire dans sa sortie.
_API_CALLS = 0


def api_call_count() -> int:
    """How many API calls this process made (attempts included)."""
    return _API_CALLS


def count_api_call() -> None:
    """Account ONE API call (a transport attempt)."""
    global _API_CALLS
    _API_CALLS += 1


def reset_api_calls() -> None:
    """Zero the counter: a measurement reports its OWN cost, not the
    process's cumulative spend."""
    global _API_CALLS
    _API_CALLS = 0


def _gh_api_json(endpoint: str, *, attempts: int = 2, backoff: float = 5.0):
    """Call `gh api <endpoint>` and return the parsed JSON payload.

    Shared transport for the queued-runs listing and the PR-state lookups,
    so both fail through the same InstrumentError channel.

    A single bounded retry (``attempts`` total, ``backoff`` seconds apart)
    absorbs a *transient* API hiccup -- a 429 rate-limit, a 5xx, a momentary
    gh failure -- that would otherwise declare the whole watch BROKEN for the
    day (the failure mode that opened #22186). A *structural* failure is not
    retried: ``gh`` missing from PATH and a non-JSON body both fail on the
    first attempt. A failure that persists after the retry still raises
    InstrumentError, so the watch degrades to BROKEN exactly as before.
    """
    last_error = "gh api failed (no attempt ran)"
    for attempt in range(max(1, attempts)):
        if attempt:
            time.sleep(backoff)
        count_api_call()
        try:
            proc = subprocess.run(
                ["gh", "api", endpoint],
                capture_output=True, text=True, encoding="utf-8",
                check=False,
            )
        except FileNotFoundError as exc:
            # `gh` not on PATH is not transient -- fail immediately.
            raise InstrumentError("gh CLI not on PATH") from exc
        if proc.returncode == 0:
            try:
                return json.loads(proc.stdout)
            except json.JSONDecodeError as exc:
                # A non-JSON body is a structural failure, not transient.
                raise InstrumentError(
                    f"non-JSON response: {proc.stdout[:200]!r}") from exc
        last_error = (
            f"gh api failed (rc={proc.returncode}) "
            f"after {attempt + 1} attempt(s): {proc.stderr.strip()}"
        )
    if _is_rate_limit_error(last_error):
        # A 403 "API rate limit exceeded" is NOT a defect of this instrument
        # -- it is the shared quota exhausted. Raise the specific type so the
        # BROKEN payload can name its cause (#29866); the 5-second retry above
        # cannot help a multi-minute quota exhaustion, and it no longer hides
        # the diagnosis inside an opaque generic InstrumentError.
        raise RateLimitError(last_error)
    raise InstrumentError(last_error)


def fetch_queued_population(repo: str) -> dict:
    """Page through `GET /repos/{repo}/actions/runs?status=queued` until empty.

    The stop condition is an EMPTY page, never a SHORT one. The queue is
    mutated while it is read -- a run is admitted (or queued) between the
    server's `total_count` and the page slice -- so a page can come back
    with fewer items than `PER_PAGE` while hundreds of runs are still
    queued. Measured 2026-11-15 on jsboige/CoursIA: pages of 99, 100, 100
    and 59 items for a `total_count` of 358. The former stop condition (a
    page shorter than `PER_PAGE`) truncated the collection at 99 of 358 --
    three quarters of the population invisible to EVERY class, which is how
    a "queue of 358" was classified as "a queue of 99".

    Returns {"runs": [...], "total_count": int|None, "pages": int,
             "duplicate_ids": int}. `total_count` is the server's own
    count at the FIRST page: it is the authority on the population size,
    and the gap between it and `len(runs)` is the churn of a live queue
    (reported, never hidden).
    """
    runs: list[dict] = []
    seen: set[int] = set()
    duplicates = 0
    page = 1
    total_count: int | None = None
    while True:
        endpoint = f"repos/{repo}/actions/runs?status=queued&per_page={PER_PAGE}&page={page}"
        payload = _gh_api_json(endpoint)
        if not isinstance(payload, dict) or "workflow_runs" not in payload:
            raise InstrumentError(f"unexpected payload shape: keys={list(payload)[:5]}")
        batch = payload["workflow_runs"]
        if not isinstance(batch, list):
            raise InstrumentError(f"workflow_runs is not a list: {type(batch).__name__}")
        if total_count is None:
            tc = payload.get("total_count")
            total_count = tc if isinstance(tc, int) else None
        if not batch:
            # Empty page = end of the population. A SHORT page is not an
            # end: the queue churns while it is read (see the docstring).
            break
        for run in batch:
            rid = run.get("id")
            if isinstance(rid, int):
                if rid in seen:
                    duplicates += 1
                    continue
                seen.add(rid)
            runs.append(run)
        page += 1
        if page > 50:  # safety cap: 5000 queued runs is implausible
            raise InstrumentError(f"pagination exceeded 50 pages for {repo}")
    return {"runs": runs, "total_count": total_count, "pages": page - 1,
            "duplicate_ids": duplicates}


def fetch_queued_runs(repo: str) -> list[dict]:
    """The queued population, raw. See `fetch_queued_population` for the paging.

    Returns the raw `workflow_runs` array. We cannot use the gh CLI `--created`
    filter here because the gh run list interface does not expose it on
    `status=queued` directly (and even if it did, server-side filtering would
    be preferable but is not required for a small N like the 18 ghosts).
    """
    return fetch_queued_population(repo)["runs"]


def fetch_raw_total_count(repo: str) -> int | None:
    """The server's own count of the queued population -- ONE call.

    `GET /repos/{repo}/actions/runs?status=queued&per_page=1` returns the
    same `total_count` the paginated population read uses; the page slice is
    only the vehicle, the count is the server's. One call, no paging.

    Why this number alone is enough to skip the expensive measurement: the
    LIVE depth is the population MINUS its measured ghost classes, so the
    raw count MAJORS the live depth. A raw count under a threshold proves
    the live depth is under it too -- the measurement cannot change the
    verdict, so it is not paid (#26739 : 114 calls per invocation, on a
    quota the whole repository shares).
    """
    payload = _gh_api_json(
        f"repos/{repo}/actions/runs?status=queued&per_page=1")
    if not isinstance(payload, dict):
        raise InstrumentError(
            f"unexpected runs payload: {type(payload).__name__}")
    tc = payload.get("total_count")
    return tc if isinstance(tc, int) else None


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


def fetch_pr_states(repo: str, branches: list[str]) -> dict[str, str]:
    """Look up the PR state for each distinct head branch (one call per branch).

    Returns {branch: "open" | "closed" | "missing"}. Callers only pass the
    branches of post-cutoff `pull_request` runs (the pre-cutoff floor is
    already ghost-classified, so no lookup is wasted on it). A branch with
    several PRs reports the state of the most recent one -- on CoursIA a
    superseded closed PR behind a new open one is not a produced shape, and
    the misread would only delay a ghost classification, never fabricate one.
    """
    owner = repo.split("/", 1)[0]
    states: dict[str, str] = {}
    for branch in sorted(set(branches)):
        payload = _gh_api_json(f"repos/{repo}/pulls?head={owner}:{branch}&state=all")
        if not isinstance(payload, list):
            raise InstrumentError(
                f"unexpected pulls payload for {branch}: {type(payload).__name__}"
            )
        states[branch] = payload[0]["state"] if payload else "missing"
    return states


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


def verdict(ghosts: int, live: int, parse_failures: int) -> str:
    """Verdict for one measurement.

    `CLEAN` if no ghosts (a pure live backlog with an empty ghost set is a
    healthy queue, not a drift). `STALE_FLOOR` is the "every ghost belongs
    to a measured, permanent class and the live queue is empty" shape --
    ghosts > 0 AND live == 0. The count itself carries no signal since
    #18215: the floor grew from 18 (pre-cutoff, #13579) to 55 when the
    pr-closed class absorbed the 37 runs stranded by PR #15946's closure,
    and any future closed-PR wave grows it further by construction. What
    the watch must catch is different: `GHOST_RUNS_DETECTED` fires when
    ghosts coexist with a live queue that is not draining (a NEW zombie
    class -- e.g. the 2026-08-19 shape with open PRs -- lands in the live
    bucket and pins live > 0 at every watch). `INCOMPLETE` means the
    instrument itself could not parse one or more runs -- never confuse a
    broken instrument with a broken state (#14367 acceptance).
    """
    if parse_failures > 0:
        return "INCOMPLETE"
    if ghosts == 0:
        return "CLEAN"
    if live == 0:
        return "STALE_FLOOR"
    return "GHOST_RUNS_DETECTED"


def watch_verdict(ghosts: int, live: int, parse_failures: int) -> str:
    """Verdict for the watch workflow (--watch mode).

    The watch runs on a cron and exists to surface NEW ghost activity
    (zombie runs the API cannot purge). It collapses the four measurement
    verdicts into three actionable buckets:

      * `OK`         : either CLEAN (no ghosts at all) or STALE_FLOOR
                       (explained ghosts, empty live queue) -- the routine
                       CoursIA shape, no action.
      * `DRIFT`      : GHOST_RUNS_DETECTED (a live queue coexisting with
                       the ghost floor is not draining -- new zombie class
                       or blocked runners). The watch opens an alert.
      * `BROKEN`     : INCOMPLETE (the instrument could not parse). The
                       watch cannot conclude and surfaces the failure so a
                       human can investigate.

    This split keeps the steady-state CoursIA signature (explained ghosts,
    0 live) from spamming an issue every day while still catching real
    drift the moment it happens. See PR for #14367 and #18215.

    In `--watch` mode, `main()` passes as `live` only the STALE UNKNOWN live
    runs (see split_live, #18131): known zombies and the fresh backlog of a
    saturated pool no longer count as drift. The pr-closed classification
    (#18215) routes closed-PR runs to ghosts BEFORE split_live runs, so the
    known-zombie ID set is a defensive net for runs whose PR state could
    not be resolved. The 2026-11-11 set (#26357) is the only route, not a
    net: its runs carry no pull request, and the scheduled watch does not
    pay the per-run probe that would prove them job-less.

    """
    v = verdict(ghosts, live, parse_failures)
    if v in ("CLEAN", "STALE_FLOOR"):
        return "OK"
    if v == "INCOMPLETE":
        return "BROKEN"
    return "DRIFT"


def _count_by_event(runs: list[dict]) -> dict[str, int]:
    """Count runs per event, sorted by name for a stable rendering."""
    counts: dict[str, int] = {}
    for run in runs:
        event = run.get("event")
        key = event if isinstance(event, str) and event else "unknown"
        counts[key] = counts.get(key, 0) + 1
    return dict(sorted(counts.items()))


def split_live(live: list[dict], now: datetime, stale_hours: float) -> dict:
    """Split the live bucket for the watch mode (#18131).

    * `known_zombies` : runs of a measured incident recognised by identity
      (KNOWN_ZOMBIE_IDS: the 2026-09-13 and the 2026-11-11 stocks),
      reported but never alarming.
    * `stale_live`    : other runs queued for more than `stale_hours` -- the
      candidate NEW zombies, the only live runs the watch alarms on.
    * `fresh_live`    : runs queued for less than `stale_hours` -- ordinary
      backlog of a saturated pool, not drift.

    A run whose `created_at` cannot be parsed has already been routed to
    parse_failures by classify_runs, so every entry here parses.
    """
    known: list[dict] = []
    stale: list[dict] = []
    fresh: list[dict] = []
    for run in live:
        if run.get("id") in KNOWN_ZOMBIE_IDS:
            known.append(run)
            continue
        created = datetime.fromisoformat(str(run["created_at"]).replace("Z", "+00:00"))
        age_hours = (now - created).total_seconds() / 3600.0
        (stale if age_hours > stale_hours else fresh).append(run)
    return {"known_zombies": known, "stale_live": stale, "fresh_live": fresh}


def load_snapshot(path: Path) -> tuple[list[dict], list[dict]]:
    """Read a snapshot and return (runs, preserved_parse_failures).

    A snapshot is one of:
    - a list of raw `workflow_run` dicts (the live API shape),
    - a dict `{workflow_runs: [...]}`,
    - a dict `{snapshot: {workflow_runs: [...]}}` envelope,
    - a prior analysis output `{cutoff, verdict, counts, snapshot_size,
      ghosts, live, parse_failures}`.

    For raw shapes (the first three), `classify_runs` will re-derive parse
    failures from the runs themselves -- preserved_parse_failures is empty.

    For a prior analysis output, the `parse_failures` bucket is preserved
    as-is (it cannot be re-derived from the synthesized runs). Without this
    propagation, an `INCOMPLETE` snapshot would replay as `CLEAN` or
    `GHOST_RUNS_DETECTED` -- a verdict class change at replay, which
    defeats the purpose of replaying a snapshot.
    """
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise InstrumentError(f"cannot read snapshot {path}: {exc}") from exc
    if isinstance(value, dict) and "snapshot" in value and isinstance(value["snapshot"], dict):
        if "workflow_runs" in value["snapshot"]:
            return value["snapshot"]["workflow_runs"], []
        return value["snapshot"].get("runs", []), []
    if isinstance(value, list):
        return value, []
    if isinstance(value, dict) and "workflow_runs" in value:
        return value["workflow_runs"], []
    # A prior analysis output looks like {cutoff, verdict, counts, snapshot_size,
    # ghosts, live, parse_failures}. It is already classified, so replaying it
    # through classify_runs is pointless -- but the caller still needs the raw
    # timeline to recompute. We synthesize a synthetic list whose created_at is
    # not used: the ghosts and live buckets carry the real IDs and timestamps,
    # and classify_runs will reproduce the same partition if cutoff matches.
    # The `parse_failures` bucket is preserved verbatim because it cannot be
    # re-derived from the synthesized runs.
    if isinstance(value, dict) and "ghosts" in value and "live" in value:
        synthetic: list[dict] = []
        for entry in value.get("ghosts", []) or []:
            if isinstance(entry, dict) and "created_at" in entry:
                # Carry the original ghost class under `_ghost_reason` so the
                # replay classifies by reason (authoritative) instead of
                # re-deriving cutoff-only: a pr-closed ghost created after the
                # cutoff would otherwise replay as live and flip the verdict
                # class (#18215, same replay-fidelity concern as parse_failures
                # in #13966).
                synth = dict(entry)
                if isinstance(entry.get("reason"), str) and entry["reason"]:
                    synth["_ghost_reason"] = entry["reason"]
                synthetic.append(synth)
        for entry in value.get("live", []) or []:
            if isinstance(entry, dict) and "created_at" in entry:
                synthetic.append(dict(entry))
        preserved = list(value.get("parse_failures", []) or [])
        if synthetic or preserved:
            return synthetic, preserved
    raise InstrumentError("snapshot must be a list of runs, a dict with workflow_runs, "
                          "a {snapshot: {...}} envelope, or a prior analysis output")


def _normalize_runs_on(value) -> list[str] | None:
    """Normalize a workflow `runs-on` value to a list of label strings.

    Returns None when the shape is unparseable (caller treats it as "unknown"
    and skips the comparison). Accepts the four GitHub Actions shapes:

    * scalar: `runs-on: ubuntu-latest` -> `["ubuntu-latest"]`
    * list of scalars: `[self-hosted, linux, x64]` -> `["self-hosted", "linux", "x64"]`
    * selector with labels: `{group: ..., labels: [a, b]}` -> `["a", "b"]`
    * list of selectors (mixed): each item's `labels` are flattened

    The default for jobs that omit `runs-on` is propagated from the workflow
    top-level `runs-on` by the caller; this function is the per-job normalizer.
    """
    if value is None:
        return None
    if isinstance(value, str):
        return [value]
    if isinstance(value, list):
        out: list[str] = []
        for v in value:
            if isinstance(v, str):
                out.append(v)
            elif isinstance(v, dict):
                # A selector dict without a `labels` key is malformed --
                # GitHub's syntax requires either `labels` (full form) or
                # `group` (matched against registered groups), and the
                # helper receives the full form. Reject as None so the
                # caller skips the comparison rather than silently
                # producing an empty label set.
                labels = v.get("labels")
                if not isinstance(labels, list):
                    return None
                for label in labels:
                    if isinstance(label, str):
                        out.append(label)
            else:
                return None
        return out
    if isinstance(value, dict):
        labels = value.get("labels")
        if not isinstance(labels, list):
            return None
        out = [label for label in labels if isinstance(label, str)]
        return out
    return None


def _workflow_runs_on_fingerprint(yaml_text: str) -> frozenset | None:
    """Return a fingerprint of a workflow's (job, runs-on) pairs.

    Two workflows that share the same fingerprint declare the same runner
    pools for the same jobs (order-independent). This is what the
    stale-runs-on check compares: a run was queued against a workflow at
    `head_sha`; that workflow's fingerprint must match the workflow's
    fingerprint at the current main HEAD -- otherwise the run waits for a
    runner pool the workflow no longer requests.

    Returns None on parse failure. Returns an empty frozenset for a
    workflow with no jobs (pathological but unobjectionable).
    """
    if yaml is None:  # pragma: no cover -- PyYAML absent on a slim runner
        return None
    try:
        data = yaml.safe_load(yaml_text)
    except yaml.YAMLError:
        return None
    if not isinstance(data, dict):
        return frozenset()
    jobs = data.get("jobs")
    if not isinstance(jobs, dict):
        return frozenset()
    default = _normalize_runs_on(data.get("runs-on"))
    pairs: set[tuple[str, tuple[str, ...]]] = set()
    for job_name, job_spec in jobs.items():
        # A bare `job_name:` (no value) parses to None, not {}. Treat
        # as an empty spec: inherit the default runs-on, no overrides.
        spec = job_spec if isinstance(job_spec, dict) else {}
        if "runs-on" in spec:
            runs_on = _normalize_runs_on(spec["runs-on"])
        else:
            runs_on = default
        if runs_on is None:
            return None
        pairs.add((str(job_name), tuple(runs_on)))
    return frozenset(pairs)


def fetch_workflow_runs_on_at_ref(repo: str, workflow_path: str,
                                  ref: str) -> frozenset | None:
    """Read .github/workflows/{path} at {ref} and return its runs-on fingerprint.

    Returns None on any failure (API error, non-text payload, unparseable
    YAML, missing jobs). The caller treats None as "unknown" and skips the
    run -- never synthesizes a fingerprint, never guesses a runner pool.
    """
    endpoint = (f"repos/{repo}/contents/.github/workflows/{workflow_path}"
                f"?ref={ref}")
    try:
        payload = _gh_api_json(endpoint)
    except InstrumentError:
        return None
    if not isinstance(payload, dict):
        return None
    content_b64 = payload.get("content")
    if not isinstance(content_b64, str):
        return None
    try:
        text = base64.b64decode(content_b64).decode("utf-8")
    except (ValueError, UnicodeDecodeError):
        return None
    return _workflow_runs_on_fingerprint(text)


def detect_stale_runs_on(runs: list[dict],
                         runs_on_at_ref) -> set[int]:
    """Return the IDs of runs whose workflow `runs-on` drifted from main HEAD.

    A run is stale when its workflow at `head_sha` has a different
    (job, runs-on) fingerprint than the same workflow at the `main` ref
    -- the run was queued against a runner pool the workflow no longer
    requests, so the queue will never admit it.

    `runs_on_at_ref(workflow_path, ref)` returns the fingerprint, or None
    when the lookup failed for any reason. A None on either side skips
    the run (no synthesis, no guess): a stale-runs-on verdict requires
    a positive comparison on both sides.

    The default top-level `runs-on` is inherited per-job by the fingerprint
    helper, so workflows that lean on the default behave consistently.

    Two caches: (path, head_sha) for the per-run lookups, and path for
    the shared main-HEAD lookup. Without the head_sha component, runs
    from the same workflow file but different commits would all share
    one head fingerprint -- a measured miss on a tranche with multiple
    open PRs pointing at distinct SHAs.
    """
    stale: set[int] = set()
    head_cache: dict[tuple[str, str], frozenset | None] = {}
    main_cache: dict[str, frozenset | None] = {}
    for run in runs:
        path = run.get("path")
        head_sha = run.get("head_sha")
        if not isinstance(path, str) or not isinstance(head_sha, str):
            continue
        run_id = run.get("id")
        if not isinstance(run_id, int):
            continue
        head_key = (path, head_sha)
        if head_key not in head_cache:
            head_cache[head_key] = runs_on_at_ref(path, head_sha)
        if path not in main_cache:
            main_cache[path] = runs_on_at_ref(path, "main")
        head_fp = head_cache[head_key]
        main_fp = main_cache[path]
        if head_fp is None or main_fp is None:
            continue
        if head_fp != main_fp:
            stale.add(run_id)
    return stale


def fetch_run_jobs(repo: str, run_id: int) -> list[dict] | None:
    """Return the jobs of a workflow run, or None when the lookup is unknown.

    An EMPTY list means the run has no job: it was never admitted to a
    runner, so it carries no check-run. None means the lookup failed (a run
    that vanished, a transport error) -- the caller treats it as unknown and
    never guesses (fail-CLOSED, the same contract as
    `fetch_workflow_runs_on_at_ref`).
    """
    endpoint = f"repos/{repo}/actions/runs/{run_id}/jobs?per_page={PER_PAGE}"
    try:
        payload = _gh_api_json(endpoint, attempts=1)
    except InstrumentError:
        return None
    if not isinstance(payload, dict):
        return None
    jobs = payload.get("jobs")
    if not isinstance(jobs, list):
        return None
    return jobs


def detect_no_job_runs(repo: str, runs: list[dict], *, events: frozenset[str],
                       min_age_hours: float, now: datetime,
                       max_workers: int = 8) -> dict:
    """Return the queued runs that have NO job created.

    Candidates are the queued runs whose event is in `events` and whose age
    exceeds `min_age_hours`. Each candidate is then probed with
    `GET /runs/{id}/jobs`: an empty job list PROVES the run was never
    admitted, hence carries no check-run, hence can be cancelled without
    turning any check red. A failed probe (None) excludes the run -- the
    class requires a positive proof, never an absence of evidence.

    Returns {"ids": set[int], "checked": int, "probed": int, "unknown": int}.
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

    found: set[int] = set()
    unknown = 0

    def _probe(run_id: int) -> tuple[int, bool]:
        jobs = fetch_run_jobs(repo, run_id)
        if jobs is None:
            return run_id, False
        return run_id, not jobs

    if candidates:
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
            for run_id, is_empty in ex.map(_probe, candidates):
                if is_empty:
                    found.add(run_id)
                else:
                    unknown += 1
    return {"ids": found, "checked": len(candidates), "probed": len(candidates),
            "unknown": unknown}


def live_depth_report(*, repo: str, cutoff: datetime, cutoff_date: str,
                      now: datetime, no_job_events: frozenset[str],
                      no_job_min_age_hours: float,
                      max_workers: int = 8) -> dict:
    """Measure the LIVE depth of the queued population.

    The live depth is the number of queued runs that represent REAL work in
    progress: the whole population MINUS every measured ghost class
    (pre-cutoff, pr-closed, scheduled-orphan, no-job). It is THE number the
    lanes cite and the number the stale sweep compares to its saturation
    threshold -- the raw `total_count` counts the ghost padding with it.

    The raw population is reported beside it: the gap between the two IS
    the padding, and a reader who wants the raw number still finds it (the
    sweep keeps it as a diagnostic).

    A run whose `created_at` cannot be parsed is a parse failure, not a
    ghost and not a live run: it is counted apart, and the caller refuses
    to publish a depth computed over an incomplete population (exit code 2).
    """
    population = fetch_queued_population(repo)
    raw_runs = population["runs"]
    # PR-state lookups are only needed for post-cutoff pull_request
    # candidates: everything older is pre-cutoff ghost by definition.
    # created_at is ISO-8601 and cutoff_date is YYYY-MM-DD, so the lexical
    # comparison is a valid date-prefix filter.
    candidates = sorted({
        run.get("head_branch") for run in raw_runs
        if run.get("event") == "pull_request"
        and isinstance(run.get("created_at"), str)
        and run["created_at"] >= cutoff_date
    } - {None})
    pr_states = fetch_pr_states(repo, candidates) if candidates else {}
    detection = detect_no_job_runs(repo, raw_runs, events=no_job_events,
                                   min_age_hours=no_job_min_age_hours,
                                   now=now, max_workers=max_workers)
    classification = classify_runs(raw_runs, cutoff, pr_states, now=now,
                                   no_job=detection["ids"])
    ghosts = classification["ghosts"]
    by_class: dict[str, int] = {}
    for ghost in ghosts:
        reason = ghost.get("reason") or "unknown"
        by_class[reason] = by_class.get(reason, 0) + 1
    return {
        "live_depth": len(classification["live"]),
        "population": len(raw_runs),
        "total_count": population["total_count"],
        "pages": population["pages"],
        "duplicate_ids": population["duplicate_ids"],
        "ghosts": len(ghosts),
        "ghosts_by_class": by_class,
        "parse_failures": len(classification["parse_failures"]),
        "no_job_checked": detection["checked"],
        "no_job_unknown": detection["unknown"],
        "cutoff": cutoff_date,
        "measured_at": now.isoformat(),
    }


def measure_queue_depth(*, repo: str, cutoff: datetime, cutoff_date: str,
                        now: datetime, no_job_events: frozenset[str],
                        no_job_min_age_hours: float,
                        max_workers: int = 8,
                        saturation_threshold: int | None = None) -> dict:
    """The depth the saturation decision needs -- measured only if it can
    change that decision.

    Without `saturation_threshold` this is `live_depth_report` itself, and
    the report says so (`depth_kind: "live"`).

    With a threshold, the raw count is read FIRST (one call). The live
    depth is at most the raw count, so a raw count under the threshold
    proves the saturation out: the 114-call measurement is not paid, and
    the report publishes the RAW as an UPPER BOUND of the live depth
    (`depth_kind: "raw-upper-bound"`), never as the depth itself.

    The bound is a decision, not a measurement: the caller compares the
    depth to the threshold, and the bound answers that comparison exactly
    (live <= raw < threshold means "not saturated", which is the only
    verdict the bound can produce).
    """
    reset_api_calls()
    raw_count: int | None = None
    raw_error: str | None = None
    if saturation_threshold is not None:
        try:
            raw_count = fetch_raw_total_count(repo)
        except InstrumentError as exc:
            # Unreadable raw count: nothing proves the saturation out, so
            # the measurement is paid (the conservative branch).
            raw_error = str(exc)
        if depth_measurement_plan(raw_count, saturation_threshold) == "bound":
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
                "measured_at": now.isoformat(),
                "api_calls": api_call_count(),
                "raw_probe_error": raw_error,
            }
    report = live_depth_report(
        repo=repo, cutoff=cutoff, cutoff_date=cutoff_date, now=now,
        no_job_events=no_job_events,
        no_job_min_age_hours=no_job_min_age_hours,
        max_workers=max_workers,
    )
    report["depth"] = report["live_depth"]
    report["depth_kind"] = "live"
    report["saturation_threshold"] = saturation_threshold
    report["saturated"] = bool(
        saturation_threshold is not None
        and report["live_depth"] >= saturation_threshold)
    report["saturation_excluded_by"] = None
    report["api_calls"] = api_call_count()
    report["raw_probe_error"] = raw_error
    return report


def verify_no_job_before_cancel(repo: str, run_ids: list[int],
                                max_workers: int = 8) -> tuple[list[int], list[int]]:
    """Re-probe the job lists right before cancelling.

    A run can be admitted between the detection pass and the cancellation,
    and an admitted run creates its jobs -- cancelling it then would produce
    a CANCELLED check-run on a head SHA, which blocks the merge like a
    failure (c.925). The re-probe narrows that window to the milliseconds
    between the probe and the POST; a run that gained a job in the meantime
    is dropped from the batch and reported, never cancelled.

    Returns (ids_to_cancel, ids_dropped).
    """
    keep: list[int] = []
    dropped: list[int] = []

    def _probe(run_id: int) -> tuple[int, bool]:
        jobs = fetch_run_jobs(repo, run_id)
        return run_id, (jobs is not None and not jobs)

    if not run_ids:
        return keep, dropped
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
        for run_id, still_empty in ex.map(_probe, run_ids):
            (keep if still_empty else dropped).append(run_id)
    return keep, dropped


def is_not_queued_refusal(text: str) -> bool:
    """True si la reponse de l'API est le refus « run pas encore en file ».

    Le marquage est sur la PHRASE, pas sur le code HTTP : le meme refus revient
    sur `cancel` et sur `force-cancel` (seul le verbe change dans le message),
    et un 409 d'une autre nature (verrou, conflit) ne porte pas la phrase.
    """
    lowered = (text or "").lower()
    return any(marker in lowered for marker in NOT_QUEUED_REFUSAL_MARKERS)


def cancel_run(repo: str, run_id: int, *, force: bool = False) -> dict:
    """Cancel a single queued run via the API. Returns a per-run verdict.

    Three verdicts, told apart by the API's own answer:

    * `cancelled` (rc 0, HTTP 202) -- the cancellation was accepted;
    * `phantom-non-annulable` -- the API REFUSES: "a workflow run that has
      not been queued yet". The run was never admitted to a runner (no job
      was ever created for it), so neither `cancel` nor `force-cancel` can
      free it. This is a permanent state, not an error to retry -- measured
      2026-11-14: 91 runs on 91 answered 409 on both endpoints;
    * `rc=<n>` -- any other failure, ordinary.

    The result is reported, never interpreted: the caller decides what to do.
    """
    action = "force-cancel" if force else "cancel"
    endpoint = f"repos/{repo}/actions/runs/{run_id}/{action}"
    try:
        proc = subprocess.run(
            ["gh", "api", "-X", "POST", endpoint, "--silent"],
            capture_output=True, text=True, encoding="utf-8", check=False,
        )
    except FileNotFoundError:
        return {"ok": False, "status": "gh-missing", "class": "error",
                "cancellable": True, "error": "gh CLI not on PATH"}
    if proc.returncode == 0:
        return {"ok": True, "status": "cancelled", "class": "cancelled",
                "cancellable": True}
    snippet = (proc.stderr or proc.stdout).strip()
    if is_not_queued_refusal(snippet):
        return {"ok": False, "status": PHANTOM_REASON, "class": "phantom",
                "cancellable": False, "error": snippet[:200]}
    return {"ok": False, "status": f"rc={proc.returncode}", "class": "error",
            "cancellable": True, "error": snippet[:200]}


def force_cancel_run(repo: str, run_id: int) -> dict:
    """Force-cancel a queued run -- same verdict vocabulary as `cancel_run`.

    Measured in direct contact on 2026-11-14: the `force-cancel` endpoint
    answers the SAME refusal as `cancel` ("Cannot cancel a workflow run that
    has not been queued yet.", HTTP 409). The classification is therefore
    shared -- a run refused by one is refused by the other, and the report
    says so instead of retrying forever.
    """
    return cancel_run(repo, run_id, force=True)


def cancel_runs_parallel(repo: str, run_ids: list[int],
                         max_workers: int = 8,
                         force: bool = False) -> list[dict]:
    """Cancel multiple runs concurrently. Returns per-run verdicts.

    The 2026-10-15 measurement was ~2 s per cancellation sequentially; 8
    workers keep the wall clock bounded while staying well under the API
    secondary rate limits (1,000 requests per hour per token). The list is
    shuffled lightly in spirit (as_completed order is non-deterministic by
    design) -- no fairness guarantee, only that the slowest run bounds
    the batch.

    `force=True` hits the `force-cancel` endpoint instead of `cancel`; the
    verdict vocabulary is identical.
    """
    if not run_ids:
        return []
    out: list[dict] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
        def _submit(rid: int):
            # The default path keeps the historical two-argument call, so a
            # caller that patches `cancel_run` with the old signature keeps
            # working; `force` is only passed when it is asked for.
            if force:
                return ex.submit(cancel_run, repo, rid, force=True)
            return ex.submit(cancel_run, repo, rid)

        future_to_id = {_submit(rid): rid for rid in run_ids}
        for fut in concurrent.futures.as_completed(future_to_id):
            rid = future_to_id[fut]
            try:
                res = fut.result()
            except Exception as exc:  # pragma: no cover -- defensive
                res = {"ok": False, "status": "exception", "class": "error",
                       "cancellable": True, "error": str(exc)}
            res["id"] = rid
            out.append(res)
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--repo", help="owner/repository for live collection")
    source.add_argument("--input", type=Path, help="replay an existing snapshot")
    parser.add_argument("--cutoff", default="2026-08-20",
                        help=f"ghost-vs-live cutoff date (YYYY-MM-DD); default 2026-08-20")
    parser.add_argument("--output", type=Path, help="write JSON result (default: stdout)")
    parser.add_argument("--stale-hours", type=float, default=DEFAULT_STALE_HOURS,
                        help="watch mode: a live run queued longer than this, and not "
                             "a known zombie, counts as drift (default "
                             f"{DEFAULT_STALE_HOURS:g}h); younger runs are backlog")
    parser.add_argument("--now", help="watch mode: reference time (ISO 8601), for "
                                      "replaying a snapshot deterministically; "
                                      "default: current UTC time")
    parser.add_argument("--watch", action="store_true",
                        help="emit the watch verdict (OK / DRIFT / BROKEN) and a "
                             "matching exit code; intended for the advisory cron "
                             "workflow that surfaces new ghost activity. Collapses "
                             "the measurement verdict to actionable buckets -- see "
                             "watch_verdict(). Without --watch, the original four-"
                             "bucket measurement verdict is returned.")
    parser.add_argument("--cancel", choices=["stale-runs-on", "no-job"], default=None,
                        help="detect-and-optionally-cancel a ghost class. "
                             "`stale-runs-on` finds queued runs whose workflow "
                             "no longer requests the runner pool they were "
                             "queued against (a tranche of #17397). "
                             "`no-job` finds queued runs that have NO job "
                             "created -- never admitted to a runner, hence no "
                             "check-run (#26357). Requires --repo (live "
                             "API). Dry-run by default; pass --apply to cancel.")
    parser.add_argument("--apply", action="store_true",
                        help="with --cancel: actually POST cancel requests "
                             "(8 parallel workers, ~2 s/cancellation). "
                             "Default is dry-run -- the affected IDs are "
                             "reported, not touched. NOT recommended on the "
                             "no-job class: those runs were never admitted, "
                             "so the API refuses to cancel them (409).")
    parser.add_argument("--force-cancel", action="store_true",
                        help="with --cancel --apply: use the `force-cancel` "
                             "endpoint instead of `cancel`. Both answer the "
                             "same refusal for a run that was never admitted "
                             "('has not been queued yet'), so this is the way "
                             "to PROVE the non-annulability on the second "
                             "endpoint rather than to obtain a cancellation.")
    parser.add_argument("--cancel-workers", type=int, default=8,
                        help="parallel workers for --apply (default 8). "
                             "8 is below the API secondary rate limits and "
                             "keeps the batch wall-clock bounded.")
    parser.add_argument("--no-job-min-age-hours", type=float,
                        default=DEFAULT_NO_JOB_MIN_AGE_HOURS,
                        help="with --cancel no-job: minimum age (hours) a "
                             "queued run must exceed to be a candidate. "
                             "Below it, a queued run is ordinary backlog, "
                             f"not a stuck one (default {DEFAULT_NO_JOB_MIN_AGE_HOURS:g}h).")
    parser.add_argument("--no-job-events", default=",".join(sorted(NO_JOB_EVENTS)),
                        help="with --cancel no-job: the comma-separated events "
                             "whose queued runs may enter the class. Only "
                             "comment- and review-triggered events are "
                             "eligible by default: a pull_request or push run "
                             "can gate a head SHA, and cancelling it could "
                             "suppress a check the branch protection expects.")
    parser.add_argument("--live-depth", action="store_true",
                        help="measure the LIVE depth of the queued population "
                             "-- the total minus every measured ghost class "
                             "(pre-cutoff, pr-closed, scheduled-orphan, "
                             "no-job) -- and print it as a single integer. "
                             "This is the number the lanes cite and the number "
                             "the stale sweep compares to its saturation "
                             "threshold: the raw `total_count` counts the "
                             "ghost padding with it. Requires --repo (live "
                             "API): a snapshot cannot prove the job state of "
                             "a run. Exit code 2 if the population cannot be "
                             "parsed in full (an incomplete measurement is "
                             "never published as a depth).")
    parser.add_argument("--saturation-threshold", type=int, default=None,
                        metavar="N",
                        help="with --live-depth: the saturation threshold the "
                             "caller compares the depth to. When it is given, "
                             "the raw count is read FIRST (ONE call) and the "
                             "expensive live measurement is SKIPPED when the "
                             "raw count is under N: the live depth is at most "
                             "the raw count, so the threshold is provably not "
                             "exceeded and the measurement cannot change the "
                             "verdict. The report then carries "
                             "`depth_kind: raw-upper-bound` and the raw as an "
                             "UPPER BOUND of the live depth -- never as the "
                             "depth itself. An unreadable raw count measures "
                             "anyway (nothing proves the saturation out). "
                             "#26739 : the live measurement costs ~114 API "
                             "calls, on a quota the whole repository shares.")
    parser.add_argument("--json", action="store_true",
                        help="with --live-depth: print the full report as JSON "
                             "instead of the bare integer (the report always "
                             "reaches --output when that flag is given).")
    args = parser.parse_args(argv)

    try:
        cutoff = parse_date(args.cutoff)
        if args.live_depth:
            if args.input:
                raise InstrumentError(
                    "--live-depth requires --repo (live API): a snapshot "
                    "cannot prove the job state of a run")
            if args.cancel:
                raise InstrumentError(
                    "--live-depth is exclusive of --cancel: one measurement, "
                    "one report")
            now = datetime.now(timezone.utc)
            report = measure_queue_depth(
                repo=args.repo, cutoff=cutoff, cutoff_date=args.cutoff,
                now=now,
                no_job_events=frozenset(
                    e.strip() for e in args.no_job_events.split(",") if e.strip()),
                no_job_min_age_hours=args.no_job_min_age_hours,
                max_workers=max(1, args.cancel_workers),
                saturation_threshold=args.saturation_threshold)
            rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(rendered, encoding="utf-8")
            if report.get("depth_kind") == "raw-upper-bound":
                print(f"[queue-health] profondeur VIVANTE NON MESUREE : le "
                      f"brut ({report['depth']}) est sous le seuil de "
                      f"saturation ({report['saturation_threshold']}) -- la "
                      f"profondeur vivante est au plus {report['depth']}, la "
                      f"saturation est exclue par majoration "
                      f"(api-quota: {report['api_calls']} appel(s))",
                      file=sys.stderr)
            if args.json:
                print(rendered, end="")
            else:
                print(report["depth"])
            if report["parse_failures"]:
                print(f"[queue-health] BROKEN INSTRUMENT: "
                      f"{report['parse_failures']} parse failures", file=sys.stderr)
                return EXIT_BROKEN
            return EXIT_OK
        if args.input:
            raw_runs, preserved_pf = load_snapshot(args.input)
            pr_states: dict[str, str] = {}
        else:
            raw_runs = fetch_queued_runs(args.repo)
            preserved_pf = []
            # PR-state lookups are only needed for post-cutoff pull_request
            # candidates: everything older is pre-cutoff ghost by definition.
            # created_at is ISO-8601 and args.cutoff is YYYY-MM-DD, so the
            # lexical comparison is a valid date-prefix filter.
            candidates = sorted({
                run.get("head_branch") for run in raw_runs
                if run.get("event") == "pull_request"
                and isinstance(run.get("created_at"), str)
                and run["created_at"] >= args.cutoff
            } - {None})
            pr_states = fetch_pr_states(args.repo, candidates) if candidates else {}
        # Resolve the reference instant once, before classification. An
        # explicit --now always wins (deterministic replay by instant). A
        # live run resolves the wall clock. A snapshot replay without --now
        # keeps now=None for classification: the scheduled-orphan age class
        # (#20249) is inert offline, so the same snapshot renders the same
        # verdict at D+0 and at D+10 -- the replay-fidelity property already
        # guaranteed for parse_failures and _ghost_reason (#13966, #18215).
        if args.now:
            try:
                now = datetime.fromisoformat(args.now.replace("Z", "+00:00"))
            except ValueError as exc:
                raise InstrumentError(f"invalid --now: {args.now!r}") from exc
            if now.tzinfo is None:
                now = now.replace(tzinfo=timezone.utc)
        else:
            now = None if args.input else datetime.now(timezone.utc)

        # stale-runs-on detection: requires --repo (live API), and only
        # for runs whose `path` (the workflow file) and `head_sha` are
        # both set. The result is a set of run IDs routed to the ghost
        # bucket by `classify_runs`. Cancellation is opt-in via --apply
        # (dry-run by default).
        stale_runs_on: set[int] = set()
        cancel_report: list[dict] = []
        # Runs dont l'API a refuse l'annulation (409 « pas encore en file »).
        # La preuve vient de la REPONSE de l'API, jamais d'une supposition.
        phantom_ids: set[int] = set()
        if args.cancel == "stale-runs-on":
            if args.input:
                raise InstrumentError(
                    "--cancel stale-runs-on requires --repo (live API); "
                    "snapshot mode does not embed workflow fingerprints"
                )
            fingerprint_cache: dict[tuple[str, str], frozenset | None] = {}

            def _runs_on_at_ref(path: str, ref: str) -> frozenset | None:
                key = (path, ref)
                if key not in fingerprint_cache:
                    fingerprint_cache[key] = fetch_workflow_runs_on_at_ref(
                        args.repo, path, ref)
                return fingerprint_cache[key]

            stale_runs_on = detect_stale_runs_on(raw_runs, _runs_on_at_ref)
            if args.apply and stale_runs_on:
                cancel_report = cancel_runs_parallel(
                    args.repo, sorted(stale_runs_on),
                    max_workers=max(1, args.cancel_workers),
                    force=args.force_cancel,
                )
                # Un 409 « pas encore en file » prouve la non-annulabilite :
                # le run n'entrait pas dans la file des runners, il etait donc
                # classe a tort comme annulable.
                phantom_ids = {
                    r["id"] for r in cancel_report
                    if r.get("class") == "phantom"
                }
        # no-job class (opt-in, #26357): queued runs that were never
        # admitted to a runner, hence carry no job and no check-run. The
        # detection costs one API call per queued run, so it runs ONLY when
        # the class is asked for -- the scheduled watch never pays for it.
        #
        # Measured 2026-11-14: these runs are NOT cancellable. The API
        # refuses them with a 409 "has not been queued yet" on `cancel` as on
        # `force-cancel` (91 runs on 91). The class is therefore a MEASUREMENT
        # of dead padding, not a lever: the report separates them from the
        # live runs and does NOT recommend `--apply` for them.
        no_job_ids: set[int] = set()
        no_job_report: dict = {}
        no_job_events = frozenset(
            e.strip() for e in args.no_job_events.split(",") if e.strip()
        )
        if args.cancel == "no-job":
            if args.input:
                raise InstrumentError(
                    "--cancel no-job requires --repo (live API); snapshot "
                    "mode cannot prove the job state of a run"
                )
            detection = detect_no_job_runs(
                args.repo, raw_runs, events=no_job_events,
                min_age_hours=args.no_job_min_age_hours,
                now=now or datetime.now(timezone.utc),
                max_workers=max(1, args.cancel_workers),
            )
            no_job_ids = detection["ids"]
            no_job_report = {
                "detected": sorted(no_job_ids),
                "checked": detection["checked"],
                "unknown": detection["unknown"],
                "events": sorted(no_job_events),
                # Sans job = jamais admis = l'API refuse l'annulation
                # (409 sur cancel ET force-cancel, mesure du 14/11 : 91 sur
                # 91). La classe est donc une file MORTE, pas une file a
                # vider : `--apply` n'est pas recommande pour elle.
                "phantoms": sorted(no_job_ids),
                "phantom_evidence": (
                    "aucun job cree : le run n'a jamais ete admis en file, "
                    "donc l'API refuse son annulation (409) -- mesure du "
                    "14/11 : 91 runs sur 91 refuses, sur cancel comme sur "
                    "force-cancel"
                ),
                "cancellable": [],
                "apply_recommended": False,
                "apply_refusal": (
                    "ces runs n'ont jamais ete admis en file (aucun job "
                    "cree) : l'API refuse leur annulation en 409 "
                    "'has not been queued yet', sur cancel comme sur "
                    "force-cancel -- mesure du 14/11 : 91 sur 91"
                ),
                "applied": False,
                "results": [],
                "dropped": [],
            }
            if args.apply and no_job_ids:
                to_cancel, dropped = verify_no_job_before_cancel(
                    args.repo, sorted(no_job_ids),
                    max_workers=max(1, args.cancel_workers),
                )
                results = cancel_runs_parallel(
                    args.repo, to_cancel,
                    max_workers=max(1, args.cancel_workers),
                    force=args.force_cancel,
                )
                no_job_report["results"] = results
                no_job_report["dropped"] = dropped
                no_job_report["applied"] = True
                # Le verdict de l'API fait la loi : un 409 « pas encore en
                # file » PROUVE la non-annulabilite, un 202 prouve
                # l'annulation. Les deux seaux sont separes.
                no_job_phantoms = {
                    r["id"] for r in results if r.get("class") == "phantom"
                }
                cancelled_ids = {
                    r["id"] for r in results if r.get("class") == "cancelled"
                }
                error_ids = {
                    r["id"] for r in results
                    if r.get("class") not in ("phantom", "cancelled")
                }
                phantom_ids = phantom_ids | no_job_phantoms
                no_job_report["phantoms"] = sorted(no_job_phantoms)
                no_job_report["phantom_evidence"] = (
                    "409 'has not been queued yet' sur "
                    + ("force-cancel" if args.force_cancel else "cancel")
                )
                no_job_report["cancelled"] = sorted(cancelled_ids)
                no_job_report["errors"] = sorted(error_ids)
                # Seuls les echecs ordinaires restent annuables : un run
                # refuse par l'API ne se retente pas.
                no_job_report["cancellable"] = sorted(error_ids)
        classification = classify_runs(raw_runs, cutoff, pr_states, now=now,
                                        stale_runs_on=stale_runs_on,
                                        no_job=no_job_ids,
                                        phantom_non_annulable=phantom_ids)
        # When the input was a prior analysis output, `classify_runs` cannot
        # re-derive the parse_failures from the synthesized runs -- they were
        # never serialized into the synthesized list. Merge the preserved
        # bucket in so the verdict survives replay unchanged (#13966).
        if preserved_pf:
            seen_ids = {pf.get("id") for pf in classification["parse_failures"]}
            for pf in preserved_pf:
                if pf.get("id") not in seen_ids:
                    classification["parse_failures"].append(pf)
        gh_count, lv_count, pf_count = (
            len(classification["ghosts"]),
            len(classification["live"]),
            len(classification["parse_failures"]),
        )
        v = verdict(gh_count, lv_count, pf_count)
        result = {
            "cutoff": args.cutoff,
            "verdict": v,
            "counts": {"total": len(raw_runs), "ghosts": gh_count,
                       "live": lv_count, "parse_failures": pf_count},
            "snapshot_size": len(raw_runs),
            "ghosts": classification["ghosts"],
            "live": classification["live"],
            "parse_failures": classification["parse_failures"],
        }
        rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
        if args.cancel == "stale-runs-on":
            # Surface the cancel verdict regardless of --apply. A dry run
            # is exactly as useful as an applied run when the goal is to
            # know which IDs would be cancelled and whether the API
            # accepted the request.
            result["stale_runs_on"] = {
                "detected": sorted(stale_runs_on),
                "applied": args.apply,
                "results": cancel_report,
            }
            rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
        if args.cancel == "no-job":
            # Same contract as the stale-runs-on block: the verdict is
            # surfaced whether or not --apply was passed. A dry run already
            # carries the whole answer (which IDs carry no job), and the
            # applied run carries the per-run API answer on top of it.
            result["no_job"] = no_job_report
            rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
        if args.watch:
            # Watch mode replaces the four-bucket verdict with three
            # actionable buckets (OK / DRIFT / BROKEN) and corresponding
            # exit codes. The measurement verdict is preserved under
            # `verdict_measurement` so the alert payload remains
            # diagnosable by the receiver of the JSON.
            # The watch alarms on live runs only when they are stale AND
            # unknown (#18131): the 2026-09-13 and 2026-11-11 stocks and a
            # saturated pool's fresh backlog are reported, never alarmed on.
            # The watch split measures report time: on a replay without an
            # explicit --now the classification instant is None (frozen
            # verdict above), so split_live ages runs against this
            # rendering's wall clock.
            parts = split_live(classification["live"],
                               now or datetime.now(timezone.utc),
                               args.stale_hours)
            result["stale_hours"] = args.stale_hours
            result["counts"].update({
                "known_zombies": len(parts["known_zombies"]),
                "stale_live": len(parts["stale_live"]),
                "fresh_live": len(parts["fresh_live"]),
            })
            result["stale_live"] = parts["stale_live"]
            # Cheap diagnostic (no extra API call): the share of the live
            # queue carried by COMMENT- and REVIEW-triggered runs. Those
            # events create no PR leg of their own, so a queue padded with
            # them is padding, not work. The no-job class (opt-in) proves
            # how many of them were never even admitted to a runner; this
            # counter is the free proxy that the scheduled watch can always
            # afford (#26357).
            result["live_by_event"] = _count_by_event(classification["live"])
            watch = watch_verdict(gh_count, len(parts["stale_live"]), pf_count)
            result["verdict_watch"] = watch
            result["verdict_measurement"] = v
            watch_rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(watch_rendered, encoding="utf-8")
                print(f"[queue-health-watch] wrote {args.output} (verdict={watch})")
            else:
                print(watch_rendered, end="")
            if watch == "OK":
                return EXIT_OK
            if watch == "BROKEN":
                print(f"[queue-health-watch] BROKEN INSTRUMENT: {pf_count} parse failures",
                      file=sys.stderr)
                return EXIT_BROKEN
            # DRIFT: ghost count drifted from the floor, or an unknown live
            # run is stuck past the stale threshold. Exit code 1 -- the
            # workflow uses this to fan out the alert (issue or comment).
            return EXIT_GHOST
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(rendered, encoding="utf-8")
            print(f"[queue-health] wrote {args.output} (verdict={v})")
        else:
            print(rendered, end="")
        if v == "CLEAN":
            return EXIT_OK
        if v == "INCOMPLETE":
            print(f"[queue-health] BROKEN INSTRUMENT: {pf_count} parse failures",
                  file=sys.stderr)
            return EXIT_BROKEN
        return EXIT_GHOST
    except InstrumentError as exc:
        # Write the failure to the output file so the workflow's BROKEN step
        # has a payload to surface -- before this the exception returned here
        # with no file written, so the issue opened with "payload non produit"
        # and no diagnosis (#22186).
        # `broken_cause` names WHY it broke, not just that it did: a rate
        # limit is a quota condition, not an instrument defect, so the
        # payload self-diagnoses instead of leaving the operator to reverse-
        # engineer the stderr (#29866).
        print(f"[queue-health] BROKEN INSTRUMENT: {exc}", file=sys.stderr)
        if args.output:
            try:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(
                    json.dumps(
                        {"verdict_watch": "BROKEN",
                         "verdict_measurement": "BROKEN",
                         "broken_cause": (
                             "rate-limit"
                             if isinstance(exc, RateLimitError)
                             else "instrument"),
                         "instrument_error": str(exc)},
                        indent=2, ensure_ascii=False) + "\n",
                    encoding="utf-8")
            except OSError as write_exc:
                print(f"[queue-health] cannot write output on failure: {write_exc}",
                      file=sys.stderr)
        return EXIT_BROKEN


if __name__ == "__main__":
    raise SystemExit(main())
