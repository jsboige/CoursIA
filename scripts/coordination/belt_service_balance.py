#!/usr/bin/env python3
r"""belt_service_balance.py -- organe d'equilibre du service du tapis (#18832).

## Why

Le user a constate le 2026-10-07 (deja mesure le 05/10) que les issues recentes
sont servies bien plus que les anciennes. Mesure du 07/10 : sur 278 fermetures
en 7 jours, 116 (42 %) sont intervenues moins de 3 jours apres la creation de
l'issue ; 7 seulement portaient sur les 62 issues d'avant septembre. Le tapis
classe correctement, mais le service le contourne -- les consignes n'ont pas
tenu. Il faut un organe.

## Spec (DM dispatch-ai01c2-18832-service-balance, 2026-10-07)

1. Fenetre `--days 7` par defaut. Un **service** est :
   (a) une issue fermee dans la fenetre (closedEvent), OU
   (b) une PR mergee dans la fenetre qui cite l'issue par
       `closingIssuesReferences`.
2. Lecture GraphQL paginee bornee (pas un `gh issue list` plafonne a 30).
3. Age au service = date du service - `createdAt` de l'issue.
   Trois classes :
   - **courant** (< 7 j),
   - **tapis** (7 <= age <= 30 j),
   - **ancien** (> 30 j).
4. Attribution par lane : par le tag `Grain:` de la PR qui sert. Utiliser le
   **parseur canonique** de `scripts/grain_tag.py` (pas une regex maison -- la
   mienne a rate 39 PRs sur 116). Fermeture manuelle sans PR : classe
   `manuel`. PR sans tag lisible : `sans-lane`, a lister, jamais a ignorer.
5. Sortie texte : une ligne par lane (services, % courant, % ancien,
   `[WARN]` si courant > 1/3), une ligne flotte, une ligne stock (ouvertes
   par mois de creation). Plus mode `--json` et `--dashboard-line` (200 chars).
6. **Advisory** : exit 0 sauf panne gh (exit 2, UNKNOWN, jamais un faux 0).
7. Aucun branchement CI bloquant : un gate exige un sign-off user, qui sera
   demande apres 48 h de mesure.

## Usage

    python scripts/coordination/belt_service_balance.py [--days 7] [--json] [--dashboard-line]
        [--owner jsboige] [--repo CoursIA]
        [--max-pages 120]   # GraphQL pagination bound

## Sortie

- Mode texte : TABLE formatee par lane avec % courant, % ancien, [WARN] si
  > 1/3 du service hebdo. Plus une ligne flotte et une ligne stock.
- Mode `--json` : objet JSON `{services: [...], by_lane: {...}, fleet: {...},
  stock: {open_by_month: {YYYY-MM: N}}}`.
- Mode `--dashboard-line` : 1 ligne d'environ 200 caracteres pour le [DONE]
  du coordinateur.

## Coupling

- Construit sur `scripts/grain_tag.py` (parseur canonique de `Grain:`,
  variation-protocol §1).
- Pas de dependance reseau pour les tests purs (fixtures injectees).
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from datetime import date, datetime, timezone, timedelta
from pathlib import Path
from typing import Iterable

# Make the shared tag extractor importable when the script is invoked from
# anywhere in the repo.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import belt_service_balance_analyse as bsa  # noqa: E402
import grain_tag as gt  # noqa: E402
import pick_idle_grain as pig  # noqa: E402
from belt_service_balance_analyse import (  # noqa: E402
    ANCIEN_MIN_DAYS,
    COURANT_CEILING_FRAC,
    COURANT_MAX_DAYS,
    MANUEL_RESIDUAL_MOTIVE,
    LaneStats,
    Service,
    _parse_iso,
    aggregate_by_lane,
    attribute_service,
    classify_service,
    deduplicate_services,
    manuel_residual_section,
    render_dashboard_line,
    render_json,
    render_text,
    stock_open_by_month,
)


# ---------------------------------------------------------------------------
# Attribution des fermetures sans PR (garde dans l'organe : fallback reseau)
# ---------------------------------------------------------------------------


def attribute_closure(s: Service, comments: list[dict] | None = None) -> None:
    """Remplit `s.lane` et `s.attribution_kind` pour une fermeture SANS PR liee.

    Spec #19804 : la majorite des fermetures (81 % au 2026-10-07 sur la
    fenetre 7j) tombent en `_manuel` parce qu'aucune PR ne les ferme par
    `closingIssuesReferences` (les lanes livrent sous `See #N` / `Part of
    #N`, qui ne ferment pas). Mais la lane du dernier marqueur de visite
    (claim, [RELEASED], [DONE], [INFO] candidate-delivered) sur l'issue
    est connue : on l'utilise pour attribuer le service a la lane qui a
    effectivement travaille dessus.

    Selection :
    1. Si `comments` est fourni, on parse inline (cas du fetch ferme
       GraphQL qui inclut `comments(first: 100)`).
    2. Sinon, fallback sur `pick_idle_grain.latest_claim_lane(N)` (1 requete
       `gh issue view --json comments` par issue, plus cher).

    Si une lane est trouvee, on attribue :
      `attribution_kind = "visit"` et `s.lane = <lane>`.

    Sinon, on retombe sur `_manuel` (comportement historique, c.245-c.247).
    """
    comments_list = comments or []
    lane: str | None = None
    if comments_list:
        # Variante offline (fetch ferme, cout reseau nul)
        lane = pig.latest_claim_lane_from_payload(comments_list)
    if lane is None:
        # Fallback : 1 requete par issue. Coûte N+1 ; a eviter en pratique.
        try:
            lane = pig.latest_claim_lane(s.issue_number)
        except Exception:
            lane = None
    if lane:
        s.attribution_kind = "visit"
        s.lane = lane
    else:
        s.attribution_kind = "manuel"
        s.lane = None


def count_famine_progression(
    open_issues: Iterable[dict],
    threshold_weeks: int = 4,
) -> dict[str, int | list[int]]:
    """Compte les issues en famine de progression (#21067 item 4).

    L'horloge est lue ICI (l'organe mesure) ; la decision pure vit dans
    `belt_service_balance_analyse.count_famine_progression_at`, qui recoit
    l'instant courant en parametre. Le comportement observable ne change pas.
    """
    return bsa.count_famine_progression_at(
        open_issues,
        datetime.now(timezone.utc),
        threshold_weeks=threshold_weeks,
    )


# ---------------------------------------------------------------------------
# Network I/O (gh CLI -- paginated, bounded)
# ---------------------------------------------------------------------------


def _gh_graphql_paginated(query: str, owner: str, repo: str, max_pages: int = 30) -> list[dict]:
    """Execute une requete GraphQL paginee via gh api graphql, plafonnee.

    Accepte une query qui prend `$owner: String!, $repo: String!, $cursor: String`
    et DOIT retourner un champ `nodes` et `pageInfo { hasNextPage endCursor }`.
    """
    token = os.environ.get("GH_TOKEN") or _run_capture(["gh", "auth", "token"])
    if not token:
        return []

    cursor = "null"
    nodes: list[dict] = []
    pages = 0
    while pages < max_pages:
        pages += 1
        full_query = query.replace("$cursor: String", f"$cursor: {cursor}")
        result = subprocess.run(
            [
                "gh", "api", "graphql",
                "-f", f"query={full_query}",
                "-f", f"owner={owner}",
                "-f", f"repo={repo}",
                "-H", "GraphQL-Features:MergeCommitInfo",
            ],
            env={**os.environ, "GH_TOKEN": token},
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            timeout=60,
        )
        if result.returncode != 0:
            raise RuntimeError(f"gh api graphql returncode={result.returncode} stderr={result.stderr[:200]!r}")
        try:
            data = json.loads(result.stdout)
        except Exception as e:
            raise RuntimeError(f"gh api graphql JSON parse error: {e!r}")
        # Caller is responsible for the path traversal
        nodes.append(data)
        page_info = data.get("data", {}).get("repository", {}).get("defaultBranchRef", {}) \
            if False else None  # not used; left for caller
        # Generic: caller passes a query whose last field is pageInfo
        break  # the above query template returns at most 100 nodes per page; caller can re-call
    return nodes


def _run_capture(argv: list[str], timeout: int = 30) -> str:
    """gh subcommand capture, returns stdout (stripped)."""
    try:
        r = subprocess.run(argv, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        if r.returncode == 0:
            return r.stdout.strip()
    except Exception:
        pass
    return ""


def fetch_services(
    owner: str,
    repo: str,
    window_start: datetime,
    max_pages: int = 120,
) -> list[Service]:
    """Recupere tous les services dans la fenetre.

    Un service = PR mergee referencant une issue via `closingIssuesReferences`.
    Le tri GraphQL est force sur `UPDATED_AT` desc (MERGED_AT NOT supported
    par l'API), donc on filtre en memoire sur `mergedAt >= window_start`.
    Les PRs sans closingIssuesReferences (`See #N`, `Part of #N`) ne sont
    pas comptabilisees comme service d'issue -- c'est le `delivery` au sens
    du tapis.

    Pagination via `gh api graphql --input <JSON>` avec variables JSON
    (null pour la premiere page, string pour les suivantes). Plafonnee a
    `max_pages` (defaut 120 = 6000 PRs explorees). Si ce plafond est atteint
    avant la fin de la fenetre, une erreur signale la mesure incomplete.
    """
    services: list[Service] = []
    end_cursor: str | None = None
    pages = 0
    has_next = True
    query = (
        "query($owner: String!, $repo: String!, $endCursor: String) {\n"
        "  repository(owner: $owner, name: $repo) {\n"
        "    pullRequests(first: 50, after: $endCursor, "
        "orderBy: {field: UPDATED_AT, direction: DESC}, "
        "states: [MERGED]) {\n"
        "      nodes {\n"
        "        number\n"
        "        mergedAt\n"
        "        updatedAt\n"
        "        closingIssuesReferences(first: 10) { nodes { number createdAt } }\n"
        "        body\n"
        "      }\n"
        "      pageInfo { hasNextPage endCursor }\n"
        "    }\n"
        "  }\n"
        "}\n"
    )
    token = os.environ.get("GH_TOKEN") or _run_capture(["gh", "auth", "token"])
    if not token:
        raise RuntimeError("GH_TOKEN absent et gh auth muet (token requis)")
    while has_next and pages < max_pages:
        pages += 1
        payload = json.dumps({
            "query": query,
            "variables": {
                "owner": owner,
                "repo": repo,
                "endCursor": end_cursor,  # JSON null on first page
            },
        })
        r = subprocess.run(
            ["gh", "api", "graphql", "--input", "-"],
            input=payload,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            env={**os.environ, "GH_TOKEN": token},
            timeout=60,
        )
        if r.returncode != 0:
            raise RuntimeError(f"gh api graphql returncode={r.returncode} stderr={r.stderr[:200]!r}")
        try:
            data = json.loads(r.stdout)
        except Exception as e:
            raise RuntimeError(f"gh api graphql JSON parse error: {e!r}")
        if data.get("errors"):
            raise RuntimeError(f"gh api graphql errors: {data['errors']}")
        prs = (
            data.get("data", {}).get("repository", {})
            .get("pullRequests", {})
        )
        nodes = prs.get("nodes", [])
        for pr in nodes:
            merged_at = pr.get("mergedAt")
            if not merged_at:
                continue
            try:
                d_merge = _parse_iso(merged_at)
            except Exception:
                continue
            if d_merge < window_start:
                continue
            body = pr.get("body") or ""
            for ref in pr.get("closingIssuesReferences", {}).get("nodes", []):
                created = ref.get("createdAt")
                if not created:
                    continue
                svc = Service(
                    issue_number=ref.get("number", 0),
                    issue_created_at=created,
                    service_date=merged_at,
                    service_kind="pr_merge",
                    pr_number=pr.get("number"),
                    pr_body=body,
                )
                attribute_service(svc)
                services.append(svc)
        # Le tri porte sur updatedAt, jamais sur mergedAt : une vieille PR
        # reactualisee peut preceder une fusion recente sur la page suivante.
        if nodes:
            try:
                if _parse_iso(nodes[-1]["updatedAt"]) < window_start:
                    return services
            except (KeyError, TypeError, ValueError):
                pass  # Sans borne fiable, poursuivre jusqu'a la fin ou au plafond.
        pi = prs.get("pageInfo", {})
        has_next = bool(pi.get("hasNextPage"))
        end_cursor = pi.get("endCursor")
    if has_next:
        raise RuntimeError(f"fetch_services: pagination incomplete apres {max_pages} pages")
    return services


def fetch_open_issues(owner: str, repo: str, max_pages: int = 30) -> list[dict]:
    """Liste les issues ouvertes pour le stock."""
    out: list[dict] = []
    end_cursor: str | None = None
    pages = 0
    has_next = True
    query = (
        "query($owner: String!, $repo: String!, $endCursor: String) {\n"
        "  repository(owner: $owner, name: $repo) {\n"
        "    issues(first: 50, after: $endCursor, "
        "orderBy: {field: UPDATED_AT, direction: DESC}, "
        "states: [OPEN]) {\n"
        "      nodes { number createdAt }\n"
        "      pageInfo { hasNextPage endCursor }\n"
        "    }\n"
        "  }\n"
        "}\n"
    )
    token = os.environ.get("GH_TOKEN") or _run_capture(["gh", "auth", "token"])
    if not token:
        raise RuntimeError("GH_TOKEN absent et gh auth muet (token requis)")
    while has_next and pages < max_pages:
        pages += 1
        payload = json.dumps({
            "query": query,
            "variables": {
                "owner": owner,
                "repo": repo,
                "endCursor": end_cursor,
            },
        })
        r = subprocess.run(
            ["gh", "api", "graphql", "--input", "-"],
            input=payload,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            env={**os.environ, "GH_TOKEN": token},
            timeout=60,
        )
        if r.returncode != 0:
            raise RuntimeError(f"gh api graphql returncode={r.returncode} stderr={r.stderr[:200]!r}")
        try:
            data = json.loads(r.stdout)
        except Exception as e:
            raise RuntimeError(f"gh api graphql JSON parse error: {e!r}")
        if data.get("errors"):
            raise RuntimeError(f"gh api graphql errors: {data['errors']}")
        nodes = (
            data.get("data", {}).get("repository", {})
            .get("issues", {}).get("nodes", [])
        )
        out.extend(nodes)
        pi = (
            data.get("data", {}).get("repository", {})
            .get("issues", {}).get("pageInfo", {})
        )
        has_next = bool(pi.get("hasNextPage"))
        end_cursor = pi.get("endCursor")
    return out


def fetch_closed_issues(
    owner: str,
    repo: str,
    window_start: datetime,
    max_pages: int = 30,
    *,
    _end_date: date | None = None,
) -> tuple[list[Service], int]:
    """Issues CLOSED dans la fenetre, attribuees a `manuel` (sans PR).

    Le canal manquant du compteur historique : 278 fermetures sur 7 j ne
    sont pas toutes portees par une PR mergee (cf. review #19786 c.6047207444
    point 1). Une fermeture sans PR fermee (closer issue, sans merge) apparait
    dans la fenetre et doit etre comptee comme service, attribuee a la lane
    `manuel` (les PRs de fermeture batch ne sont pas toutes enregistees).

    Tri via GraphQL `search(type: ISSUE)` avec `closed:>=<date>` (filtre
    cote serveur). Anciennement : tri UPDATED_AT desc + filtre memoire, mais
    une issue fermee depuis longtemps mais commentee recemment (claim, release,
    levee) remonte en tete du tri UPDATED_AT et fait tomber la fenetre trop
    tot. Le filtre cote serveur evite ce piege.

    Controle positif : `issueCount` de la meme requete = nombre de noeuds
    lus (apres pagination complete), compte AVANT le filtre memoire ci-dessous.
    Une fermeture anterieure a l'heure de debut de la fenetre est lue puis
    ecartee : elle ne fait pas echouer le controle. Si ecart, RuntimeError.

    Spec #19804 : la requete inclut `comments(first: 100, orderBy: UPDATED_AT
    DESC)` pour attribuer les fermetures a la lane du dernier claim/delivery
    (organ-first via `pick_idle_grain.latest_claim_lane_from_payload`).
    Cout : 1 requete par page de 100 issues (memes 3-4 pages qu'avant), pas
    de N+1.

    Spec #19804 annexe : la requete cote serveur tronque `closed:>=YYYY-MM-DD`
    a la date (le fuseau du runner peut compter jusqu'a 1 jour de trop).
    On filtre en memoire sur `closedAt >= window_start` apres le controle
    `issueCount` (qui lui reste sur la requete serveur pour eviter le piege
    de l'arret anticipe -- une vieille issue commentee recemment).

    Au-dela de 1000 resultats, decoupe les dates en intervalles disjoints ;
    chaque intervalle garde son controle issueCount. Une journee depassant
    elle-meme la limite echoue explicitement.

    Retourne : (services, somme des issueCount des intervalles lus).
    """
    out: list[Service] = []
    end_cursor: str | None = None
    pages = 0
    has_next = True
    expected_total = 0  # issueCount de la premiere page
    read_total = 0  # noeuds lus, avant le filtre memoire (controle positif)
    query = (
        "query($q: String!, $endCursor: String) {\n"
        "  search(query: $q, type: ISSUE, first: 100, after: $endCursor) {\n"
        "    issueCount\n"
        "    nodes {\n"
        "      ... on Issue {\n"
        "        number createdAt closedAt\n"
        "        comments(first: 100, orderBy: {field: UPDATED_AT, direction: DESC}) {\n"
        "          nodes { createdAt body }\n"
        "        }\n"
        "      }\n"
        "    }\n"
        "    pageInfo { hasNextPage endCursor }\n"
        "  }\n"
        "}\n"
    )
    start_date_str = window_start.strftime("%Y-%m-%d")
    date_filter = (f"{start_date_str}..{_end_date.isoformat()}" if _end_date is not None
                   else f">={start_date_str}")
    search_q = f"repo:{owner}/{repo} is:issue is:closed closed:{date_filter}"
    token = os.environ.get("GH_TOKEN") or _run_capture(["gh", "auth", "token"])
    if not token:
        raise RuntimeError("GH_TOKEN absent et gh auth muet (token requis)")
    while has_next and pages < max_pages:
        pages += 1
        payload = json.dumps({
            "query": query,
            "variables": {
                "q": search_q,
                "endCursor": end_cursor,
            },
        })
        r = subprocess.run(
            ["gh", "api", "graphql", "--input", "-"],
            input=payload,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            env={**os.environ, "GH_TOKEN": token},
            timeout=60,
        )
        if r.returncode != 0:
            raise RuntimeError(f"gh api graphql returncode={r.returncode} stderr={r.stderr[:200]!r}")
        try:
            data = json.loads(r.stdout)
        except Exception as e:
            raise RuntimeError(f"gh api graphql JSON parse error: {e!r}")
        if data.get("errors"):
            raise RuntimeError(f"gh api graphql errors: {data['errors']}")
        search = data.get("data", {}).get("search", {})
        if pages == 1:
            expected_total = search.get("issueCount", 0)
            if expected_total > 1000:
                start_date = window_start.date()
                end_date = _end_date or datetime.now(timezone.utc).date()
                if start_date >= end_date:
                    raise RuntimeError(
                        f"closed-issues search exceeds 1000 for one day: {start_date}"
                    )
                midpoint = start_date + (end_date - start_date) // 2
                left, left_count = fetch_closed_issues(
                    owner, repo, window_start, max_pages, _end_date=midpoint
                )
                next_day = midpoint + timedelta(days=1)
                right_start = datetime.combine(next_day, datetime.min.time(), tzinfo=timezone.utc)
                right, right_count = fetch_closed_issues(
                    owner, repo, right_start, max_pages, _end_date=end_date
                )
                split_count = left_count + right_count
                if split_count != expected_total:
                    raise RuntimeError(
                        f"closed-issues split count mismatch: "
                        f"parent={expected_total} children={split_count}"
                    )
                return left + right, split_count
        for issue in search.get("nodes", []):
            read_total += 1
            closed_at = issue.get("closedAt")
            created = issue.get("createdAt")
            if not closed_at or not created:
                continue
            # Filtre en memoire : fermer avant la fenetre ne compte pas
            # (cf. annexe #19804 sur la troncature cote serveur de `closed:>=DATE`).
            try:
                if _parse_iso(closed_at) < window_start:
                    continue
            except Exception:
                continue
            comments_nodes = (
                issue.get("comments", {}).get("nodes", [])
                if isinstance(issue.get("comments"), dict) else []
            )
            svc = Service(
                issue_number=issue.get("number", 0),
                issue_created_at=created,
                service_date=closed_at,
                service_kind="manuel",
                pr_number=None,
                pr_body=None,  # closures sans PR -- attribute_closure visite la lane
            )
            attribute_closure(svc, comments=comments_nodes)
            out.append(svc)
        pi = search.get("pageInfo", {})
        has_next = bool(pi.get("hasNextPage"))
        end_cursor = pi.get("endCursor")
    if read_total != expected_total:
        raise RuntimeError(
            f"closed-issues count mismatch: read={read_total} "
            f"issueCount={expected_total} (search_q={search_q!r})"
        )
    return out, expected_total


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def explain_attribution(issue_number: int, owner: str, repo: str) -> int:
    """Rejoue a la main l'attribution d'une fermeture (#19804 acceptance 3).

    Lit les commentaires de l'issue et applique le MEME lecteur que l'organe
    (`pick_idle_grain.latest_claim_lane_from_payload`, organ-first : pas de
    second parseur), puis imprime la lane retenue AVEC le marqueur qui la
    porte. Une issue fermee apres un `[DELIVERED] lane <m:w> -- PR #N` est
    donc attribuee a la lane qui a livre ; une issue dont le fil ne porte
    aucun marqueur de la famille claim reste `_manuel`, et le temoin le dit
    explicitement plutot que de rendre un silence.
    """
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--repo", f"{owner}/{repo}",
             "--json", "comments"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True, timeout=30,
        ).stdout
        comments = [
            c for c in (json.loads(out) or {}).get("comments") or []
            if isinstance(c, dict)
        ]
    except Exception as e:  # noqa: BLE001 - sonde CLI best-effort
        print(
            f"UNKNOWN: lecture des commentaires de #{issue_number} impossible: {e}",
            file=sys.stderr,
        )
        return 2
    lane = pig.latest_claim_lane_from_payload(comments)
    if lane is None:
        print(
            f"explain #{issue_number} : aucune visite lisible "
            f"-- aucun marqueur de la famille claim portant une lane "
            f"({len(comments)} commentaire(s) lus) -> _manuel"
        )
        return 0
    from check_lane_claim import _sort_events

    events = [ev for ev in _sort_events({"comments": comments}) if ev.lane and ev.created_at]
    last = events[-1]
    print(
        f"explain #{issue_number} : lane={lane} | marqueur={last.get('marker')} "
        f"@ {last.get('created_at')} par {last.get('author')} "
        f"({len(comments)} commentaire(s) lus)"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--days", type=int, default=7,
                        help="Fenetre de service en jours (defaut 7)")
    parser.add_argument("--famine-weeks", type=int, default=4,
                        help="Seuil de famine de progression en semaines (defaut 4)")
    parser.add_argument("--owner", default="jsboige",
                        help="Proprietaire du repo (defaut jsboige)")
    parser.add_argument("--repo", default="CoursIA",
                        help="Nom du repo (defaut CoursIA)")
    parser.add_argument("--max-pages", type=int, default=120,
                        help="Plafond pagination GraphQL (defaut 120)")
    parser.add_argument("--json", action="store_true",
                        help="Sortie JSON structuree")
    parser.add_argument("--dashboard-line", action="store_true",
                        help="Une ligne ~200 chars pour dashboard [DONE]")
    parser.add_argument("--no-fetch", action="store_true",
                        help="Skip la lecture reseau (utile pour debug fixtures)")
    parser.add_argument("--explain", type=int, metavar="ISSUE",
                        help="#19804 acc.3 : rejoue l'attribution d'une issue "
                             "(lecteur de l'organe + marqueur qui porte la lane)")
    args = parser.parse_args(argv)

    if args.explain is not None:
        return explain_attribution(args.explain, args.owner, args.repo)

    window_start = datetime.now(timezone.utc) - timedelta(days=args.days)

    if args.no_fetch:
        services = []
        stock: dict[str, int] = {}
        open_issues: list[dict] = []
    else:
        try:
            services_pr = fetch_services(args.owner, args.repo, window_start, max_pages=args.max_pages)
            services_manuel, _closed_count = fetch_closed_issues(args.owner, args.repo, window_start, max_pages=args.max_pages)
            open_issues = fetch_open_issues(args.owner, args.repo, max_pages=args.max_pages)
        except Exception as e:
            print(f"UNKNOWN: {e}", file=sys.stderr)
            return 2
        services = deduplicate_services(services_pr + services_manuel)
        stock = stock_open_by_month(open_issues)

    by_lane = aggregate_by_lane(services)
    fleet_total = len(services)
    fleet_courant = sum(s.is_courant for s in services)
    fleet_ancien = sum(s.is_ancien for s in services)
    famine = count_famine_progression(open_issues, threshold_weeks=args.famine_weeks)
    famine["threshold_weeks"] = args.famine_weeks

    # #19804 acc.1 : le residuel `_manuel` sort avec son compte ET son motif.
    manuel_residual = [s for s in services if s.attribution_kind == "manuel"]

    if args.json:
        print(render_json(services, by_lane, fleet_total, fleet_courant, fleet_ancien, stock, famine,
                          manuel_services=manuel_residual))
    elif args.dashboard_line:
        print(render_dashboard_line(by_lane, fleet_total, fleet_courant, famine))
    else:
        print(render_text(by_lane, fleet_total, fleet_courant, fleet_ancien, stock, famine,
                          manuel_services=manuel_residual))
    return 0


if __name__ == "__main__":
    sys.exit(main())