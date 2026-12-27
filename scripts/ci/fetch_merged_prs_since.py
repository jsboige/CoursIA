#!/usr/bin/env python3
r"""fetch_merged_prs_since.py -- fetch merged PRs merged since a date (date-sliced).

## Why

The G-VAR-3 adjacency guard resolves a lane's REAL predecessor from the merged
sequence (`variation_adjacency_guard.py --merged-prs-file`). When this fetch
returns nothing, the caller's `|| rm -f` degrades the guard to the frozen
`prev:` field the worker wrote themselves -- so G-VAR-3 stops measuring what
actually merged and starts measuring a declaration. That degradation is silent
by construction: the guard still runs, still passes or blocks, and nothing in
its output says which axis it used unless you read `prev_source`.

Two distinct mechanisms have produced that degradation:

1. **#12636** -- `gh pr list --limit 100` orders by CREATION date, so a
   low-activity lane's grain merged days ago fell out of the batch. Fixed by
   searching on `merged:>=` (merge-time).

2. **This file, until 2026-08-29** -- the fix for (1) paginated with
   `gh pr list ... --page N`. **`gh pr list` has no `--page` flag** (it belongs
   to `gh api`). Every real invocation therefore raised `CalledProcessError`,
   emitted nothing, and fell back to `declared` -- measured that day on 5/5
   sampled PRs (#12459, #13473, #13472, #13465, #13456), i.e. repo-wide, for
   the whole life of the script. The three unit tests all injected a fake
   `run`, so the argv was never once executed against a real `gh`.

## Why date slices rather than a bigger --limit

`--search` goes through GitHub's search API, which caps a result set at **1000**
server-side. Measured 2026-08-29: `--limit 1000` and `--limit 1500` both return
exactly 1000, while the real 21-day window held **2289** merged PRs. A single
call therefore cannot cover the window, and the 1289 it drops are the OLDEST --
precisely where a quiet lane's predecessor lives. Raising `--limit` looks like a
fix and reproduces the original bug.

Slicing the window by date keeps every request under the cap using only flags
that exist. Measured slice occupancy at `SLICE_DAYS = 3` over 2026-08-08..29:
275 / 340 / 403 / 379 / 310 / 227 / 296 -- max 403, i.e. 2.5x headroom. A slice
that comes back AT the cap is halved and retried; a one-day slice still at the
cap raises rather than truncating, because a silent truncation here is
indistinguishable from a healthy fetch.

## Output

A single JSON array on stdout:

    [{"number": 123, "body": "...", "mergedAt": "2026-08-24T09:32:39Z"}, ...]

## Usage

    python3 scripts/ci/fetch_merged_prs_since.py --days 21 > /tmp/merged_prs.json
    python3 scripts/ci/fetch_merged_prs_since.py --since 2026-08-01 > /tmp/merged_prs.json
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import subprocess
import sys
from datetime import date, timedelta

# GitHub's search API caps a result set at 1000 items. Measured 2026-08-29:
# `gh pr list --search "merged:>=..." --limit 1000` and `--limit 1500` both
# return exactly 1000. A batch of this size is therefore NOT a measurement --
# it is the cap, and it hides everything past it.
SEARCH_RESULT_CAP = 1000

# Width of one query window. 3 days keeps the busiest observed slice (403) at
# ~40% of the cap. Slices are halved on demand, so this is a starting point,
# not a throughput assumption.
SLICE_DAYS = 3

# Ancrage FIXE de la grille de tranches (#19236). Une grille ancree a `since`
# se decale d'un jour a chaque appel (`since` avance avec la date du jour) :
# des cles de cache par tranche ne vivraient alors qu'un jour. En alignant
# les bornes interieures sur un multiple de `slice_days` depuis une date
# fixe, la tranche [b, b+3) garde la MEME cle d'un jour a l'autre -- une
# tranche passee, immuable une fois la journee close, reste servie par le
# cache au lieu d'etre re-telechargee chaque matin. Seul
# `(jour - SLICE_ANCHOR).days % slice_days` compte : n'importe quelle date
# fixe convient.
SLICE_ANCHOR = date(2026, 1, 5)

DEFAULT_DAYS = 21

# Borne de l'appel `subprocess.run` d'une tranche (#19643). Le picker peut
# consumer au dela du timeout par defaut des tools shell d'agent (~115-120 s) ;
# poser une borne ici permet a `pick_idle_grain.fetch_visits` (qui attrape
# deja `subprocess.TimeoutExpired`) de rendre un verdict explicite
# (« tirage NON mesure »), pas un crash nu ni un timeout-mute. Mesure
# du 2026-10-07 : une tranche 30 j prend ~38 s, et le belt complet prend
# ~123 s. Une borne a 60 s sur une tranche laisse 2x la mesure observee.
# Surchargeable par `run_gh(..., timeout=...)` pour un appelant qui veut
# etre plus strict.
RUN_GH_TIMEOUT_S = 60.0

# Champs demandes par defaut. Les appelants qui n'ont besoin que du corps et de
# la date gardent ce jeu : `files` est le champ le plus cher de l'API (il porte
# la liste des fichiers touches), et le demander pour rien paie le cout sans la
# donnee. Un appelant qui a besoin des fichiers (le tapis, via `family_of`)
# passe `fields=` explicitement.
DEFAULT_FIELDS = "number,body,mergedAt"


def since_date(days: int) -> str:
    """Return the ISO cutoff ``today - days``."""
    return (date.today() - timedelta(days=days)).isoformat()


def run_gh(since: str, until: str, fields: str = DEFAULT_FIELDS,
           timeout: float | None = None, run=None) -> list[dict]:
    """One date slice of merged PRs, ``[since, until)`` on MERGE time.

    Uses only flags `gh pr list` actually has -- `--search` and `--limit`.
    Injected as ``run`` by the tests; `test_run_gh_argv_is_accepted_by_gh`
    executes this exact argv against the real binary, which is the control
    the `--page` regression escaped for its whole life.

    `timeout` is the `subprocess.run` bound (seconds). Defaults to
    ``RUN_GH_TIMEOUT_S`` (#19643) so a slow `gh` raises
    ``subprocess.TimeoutExpired`` -- the caller in `pick_idle_grain` catches
    it explicitly, and never produces a partial corpus labelled complete.
    Pass `math.inf` to opt out (not recommended).

    `run` is the COMMAND's launcher -- the contract of
    `coordination.gh_bulk.run_defaut` : ``(argv, timeout) -> str``. When it is
    given, this function keeps its own argv and its own JSON parsing and only
    borrows the process launcher (#28114, I6 : the caller that owns a budget
    must be able to run this organ under it). When it is omitted, the argv is
    run by `subprocess.run` exactly as before.
    """
    if timeout is None:
        timeout = RUN_GH_TIMEOUT_S
    argv = [
        "gh", "pr", "list",
        "--state", "merged",
        "--search", f"merged:>={since} merged:<{until}",
        "--limit", str(SEARCH_RESULT_CAP),
        "--json", fields,
    ]
    if run is None:
        out = subprocess.run(
            argv,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True,
            timeout=timeout,
        )
        return json.loads(out.stdout)
    texte = run(argv, int(timeout))
    return json.loads(texte)


# --- Transport REST : l'API de BASE, pas l'API de recherche ---------------
#
# `gh pr list --search` passe par l'API de RECHERCHE de GitHub : 30
# requetes/minute pour un compte partage, et 1000 resultats par jeu. Sur le
# compte partage de la flotte, cette voie est saturee -- le tapis retombait
# alors sur une sonde PAR NUMERO dans la boucle de tirage (41 appels
# `gh pr list --search` mesures dans le corps de #31435).
#
# `gh api repos/<owner>/<repo>/pulls` passe par l'API de BASE : 5000
# requetes/heure. Deux ecarts de ce transport, mesures et documentes :
#
# 1. `/pulls` ne porte PAS `files`. L'appelant qui veut les fichiers
#    reste sur la recherche (seule voie qui les produit) ; l'appelant qui
#    lit le corps, le titre et la date passe par REST. Le CHOIX du
#    transport se fait donc sur les CHAMPS demandes (cf
#    `series_saturation.fetch_merged`).
#
# 2. `/pulls` n'a pas de filtre de date. Le tri du serveur est sur
#    `updated`, la clef de filtre est `merged_at` -- la MEME famille de
#    faux silencieux que le tri par CREATION (#12636) : la pagination
#    s'arrete sur `updated_at < since`, jamais sur `merged_at < since`.
#    Une PR mergee avant la fenetre et editee apres le serait sinon
#    perdue. L'inverse est impossible : une PR mergee apres `since` a
#    son `updated_at` au plus tard a l'instant du merge, donc
#    `updated_at >= merged_at > since` -- elle est toujours vue.
#
# La borne de pages LEVE : un corpus partiel qui dirait complet est le
# defaut que ce fichier combat depuis le debut (#12636, #19209).

# Taille de page de l'API REST des PRs. 100 est le maximum de l'API.
REST_PAGE_SIZE = 100

# Borne de pages d'une fenetre. Mesure du 2026-12-11 : une fenetre de 90 j
# vaut 13 300 PRs fermees, soit 133 pages -- la borne laisse ~3x de marge
# sur une fenetre de 90 j et ne se approche jamais de la limite.
REST_MAX_PAGES = 400

# Depot par defaut du transport REST. L'appelant le passe explicitement
# quand il vise un autre depot.
REST_REPO = "jsboige/CoursIA"


def _ts(value: str) -> dt.datetime:
    """Un timestamp GitHub (ISO-8601, suffixe `Z`) en datetime UTC."""
    return dt.datetime.fromisoformat(value.replace("Z", "+00:00"))


def rest_project(item: dict) -> dict:
    """Projection d'un item REST `/pulls` vers la forme de `gh pr list`.

    `gh pr list --json number,title,body,mergedAt` rend des cles camelCase ;
    l'API REST rend `merged_at`. La projection porte en outre `state` :
    la voie recherche rend `MERGED`, l'API REST rend `closed` -- sans cette
    correction, la sonde par candidat (`_newest_merged_citation`) ecarterait
    TOUT le corpus REST comme « etat non merge » et l'index local ne
    trouverait jamais rien.
    """
    merged_at = item.get("merged_at")
    return {
        "number": item.get("number"),
        "title": item.get("title"),
        "body": item.get("body"),
        "mergedAt": merged_at,
        "state": "MERGED" if merged_at else None,
    }


def run_gh_rest(page: int, repo: str = REST_REPO, timeout: float | None = None,
                run=None) -> list[dict]:
    """Une page de l'API REST des PRs, triee par `updated` decroissant.

    Meme CONTRAT que `run_gh` : `run` est le lanceur du COMMANDE, soit
    ``(argv, timeout) -> str``. Les deux transports sont donc injectables
    de la MEME facon -- un test peut les remplacer l'un et l'autre par le
    meme faux, et un appelant qui doit tourner sous un budget de reseau
    (cf `coordination.gh_bulk.run_defaut`) les lance tous les deux a
    travers ce meme lanceur.

    `timeout` est la borne de `subprocess.run` (secondes), comme dans
    `run_gh` : un `gh` bloque leve `subprocess.TimeoutExpired`, que
    l'appelant attrape explicitement -- jamais un corpus partiel qui
    dirait complet.
    """
    if timeout is None:
        timeout = RUN_GH_TIMEOUT_S
    url = ("repos/{repo}/pulls?state=closed&sort=updated&direction=desc"
           "&per_page={size}&page={page}").format(
               repo=repo, size=REST_PAGE_SIZE, page=page)
    argv = ["gh", "api", url]
    if run is None:
        out = subprocess.run(
            argv,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True,
            timeout=timeout,
        )
        return json.loads(out.stdout)
    texte = run(argv, int(timeout))
    return json.loads(texte)


def fetch_rest(since: str, until: str | None = None, repo: str = REST_REPO,
               timeout: float | None = None, run=None,
               max_pages: int = REST_MAX_PAGES) -> list[dict]:
    """Corpus des PRs MERGEES de la fenetre ``[since, until)``, via l'API REST.

    La fenetre est bornee COTE CLIENT : `/pulls` ne sait pas filtrer sur
    `merged_at`. La pagination s'arrete des que la page courante porte un
    item plus vieux que `since` -- le tri du serveur est sur `updated`, donc
    tout ce qui suit est plus vieux encore. L'arret vient APRES le
    traitement de la page : le tri borne la pagination, pas le contenu
    (chaque item est filtre sur son propre `merged_at`).

    Une PR fermee sans merge est ignoree (`merged_at` nul) : l'API REST ne
    sait pas dire `state=merged`, sa seule porte `state=closed`.

    La BORNE de pages LEVE : rendre un corpus partiel qui dirait complet
    est le defaut que ce fichier combat depuis le debut (#12636, #19209).
    """
    since_ts = _ts(since + "T00:00:00Z")
    until_ts = _ts(until + "T00:00:00Z") if until else None
    out: list[dict] = []
    seen: set[int] = set()
    for page in range(1, max_pages + 1):
        items = run_gh_rest(page, repo=repo, timeout=timeout, run=run)
        if not items:
            break
        for item in items:
            merged_at = item.get("merged_at")
            if not merged_at:
                continue
            merged_ts = _ts(merged_at)
            if merged_ts < since_ts:
                continue
            if until_ts is not None and merged_ts >= until_ts:
                continue
            number = item.get("number")
            if number is not None and number in seen:
                continue
            seen.add(number)
            out.append(rest_project(item))
        # La pagination s'arrete ICI, APRES avoir traite la page : le tri du
        # serveur est sur `updated` DECROISSANT, donc le dernier item de la
        # page est le plus ancien, et tout ce qui suit sera plus vieux encore.
        #
        # Arriver AVANT le traitement de la page perdait les PRs merges dans
        # la fenetre qui se trouvaient sur cette page (mesure du 2026-12-11 :
        # la tranche VIVE de 2 jours rendait 0 PR au lieu de 36 -- la page
        # 100 du tri `updated` portait 36 PRs merges les 12-10 et 12-11 et un
        # item plus vieux que la fenetre, qui suffisait a faire ecarter la
        # page ENTIERE). Le tri `updated` borne la PAGINATION, pas le
        # CONTENU : chaque item est filtre sur son propre `merged_at`, donc
        # une page melangee (des PRs de la fenetre et des items plus vieux)
        # doit etre traitee, puis la pagination s'arrete.
        oldest = items[-1].get("updated_at")
        if oldest and _ts(oldest) < since_ts:
            break
        if len(items) < REST_PAGE_SIZE:
            break
    else:
        raise RuntimeError(
            "fetch_rest: la borne de {max_pages} pages est atteinte sur la "
            "fenetre depuis {since} -- le corpus serait TRONQUE, ce qui "
            "dirait complet a tort. Lever plutot que rendre un corpus "
            "partiel.".format(max_pages=max_pages, since=since)
        )
    return out


def aligned_boundaries(start: date, end: date, slice_days: int):
    """Base slices covering ``[start, end)``, interior edges on fixed anchors.

    The FIRST slice may be partial ``[start, b)`` where ``b`` is the first
    boundary AFTER ``start`` aligned on ``SLICE_ANCHOR`` (no partial slice
    when ``start`` is already aligned); the following ones are aligned
    ``[b, b + k)``; the LAST is clipped at ``end``. Coverage is identical to
    a grid anchored at ``start`` -- only the position of interior edges
    changes, and that position is what makes a slice key stable from one day
    to the next (#19236).
    """
    k = max(1, slice_days)
    offset = (start - SLICE_ANCHOR).days % k
    aligned = start + timedelta(days=k if offset == 0 else k - offset)
    cur = start
    while cur < end:
        stop = min(aligned, end)
        yield cur, stop
        cur = stop
        aligned = cur + timedelta(days=k)


def fetch(since: str, run=None, slice_days: int = SLICE_DAYS,
          today: date | None = None, fields: str = DEFAULT_FIELDS) -> list[dict]:
    """Walk ``[since, tomorrow)`` in date slices and merge them into one list.

    ``run`` is dependency-injected for tests -- a two-argument callable
    ``(since, until) -> list[dict]``. When it is omitted, the real fetch is
    bound to ``fields`` (so an injected fake keeps its two-argument contract).

    A slice that returns exactly ``SEARCH_RESULT_CAP`` items was truncated by
    the search API: it is halved and retried, and a one-day slice still at the
    cap raises -- returning it would silently drop merges and hand the caller a
    partial sequence that looks complete.

    Since #19236, interior slice edges are anchored on ``SLICE_ANCHOR`` (cf
    ``aligned_boundaries``) so a given past slice keeps the same
    ``(since, until)`` bounds across days -- the caller caches per slice, and
    a grid anchored at ``since`` would re-key every entry once a day.
    """
    if run is None:
        run = lambda s, u: run_gh(s, u, fields)  # noqa: E731
    start = date.fromisoformat(since)
    end = (today or date.today()) + timedelta(days=1)
    acc: list[dict] = []
    seen: set[int] = set()
    for base_cur, bound in aligned_boundaries(start, end, slice_days):
        cur = base_cur
        while cur < bound:
            width = min(max(1, slice_days), (bound - cur).days)
            while True:
                nxt = cur + timedelta(days=width)
                batch = run(cur.isoformat(), nxt.isoformat())
                if len(batch) < SEARCH_RESULT_CAP or width == 1:
                    break
                width = max(1, width // 2)
            if len(batch) >= SEARCH_RESULT_CAP:
                raise RuntimeError(
                    f"fetch_merged_prs_since: the single day {cur.isoformat()} "
                    f"returned {len(batch)} PRs, at the search cap of "
                    f"{SEARCH_RESULT_CAP}. The window cannot be sliced any finer, "
                    "so the result would be silently truncated -- failing instead."
                )
            for pr in batch:
                n = pr.get("number")
                if n is not None and n not in seen:
                    seen.add(n)
                    acc.append(pr)
            cur = nxt
    return acc


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("--days", type=int, default=None,
                   help=f"fetch PRs merged within the last N days (default {DEFAULT_DAYS})")
    p.add_argument("--since", metavar="YYYY-MM-DD", default=None,
                   help="fetch PRs merged on or after this date (overrides --days)")
    args = p.parse_args(argv)

    if args.since:
        since = args.since
    else:
        since = since_date(args.days if args.days is not None else DEFAULT_DAYS)

    try:
        prs = fetch(since)
    except (subprocess.CalledProcessError, json.JSONDecodeError, OSError,
            RuntimeError, ValueError) as e:
        print(f"fetch_merged_prs_since: {e}", file=sys.stderr)
        return 1

    # Windows stdout est cp1252 -- forcer UTF-8 (UnicodeEncodeError sinon, #15184).
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    json.dump(prs, sys.stdout, ensure_ascii=False)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
