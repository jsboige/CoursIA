#!/usr/bin/env python3
"""Lecture EN LOT des issues GitHub (GraphQL) pour les orges de coordination.

Le lecteur par defaut de ``belt_queues.py`` faisait un ``gh issue view --json
number,state,comments`` par issue, en **sequentiel** : sur une affectation de
15 lanes et ~370 issues (c0351), le tableau de decision ne s'affichait pas en
30 minutes, deux tours de suite (#32177).

Ici, une affectation se lit en une vingtaine d'appels :

1. ``repository.issues(states:OPEN)`` pagine -- **numero -> identifiant de
   noeud** (7 appels pour 687 issues ouvertes au 14/12) ;
2. ``nodes(ids:[...])`` par paquet de 50 issues -- **etat + commentaires**
   (~8 appels pour 370 issues).

Une issue **close** n'a pas besoin de ses commentaires : le tableau la sort de
l'assiette sur le seul etat. Elle est donc rendue ``CLOSED`` sans lecture de
commentaire -- une lecture de moins, pas une approximation.

Chaque appel est borne par un **timeout**. Une issue illisible est **nommee**
(jamais comptee vide) et ne bloque pas les autres : le contrat fail-closed de
``measure_plates`` (une issue qu'on n'a pas pu lire **reste** en assiette) est
respecte, et l'issue est rendue dans la rubrique des incidents.

La sortie est le couple ``(payloads, errors)`` :
``payloads[numero]`` porte la charge utile au format de ``gh issue view
--json number,state,comments`` (donc ``comments[i].author.login``,
``.createdAt``, ``.body``, ``.url``) ; ``errors[numero]`` porte la cause
courte d'une lecture impossible.
"""
from __future__ import annotations

import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import gh_identity  # noqa: E402

#: Le depot lu. Surchargeable pour un miroir ou un test.
REPO = "jsboige/CoursIA"

#: Taille d'un paquet de noeuds dans une requete ``nodes(ids:...)``.
BATCH = 50

#: Timeout d'un appel GraphQL, en secondes. Au-dela, le lot est declare
#: illisible -- jamais vide.
TIMEOUT = 90.0

#: Nombre de commentaires lus d'un coup. Au-dela, la suite est relue a la
#: demande (une issue a plus de 100 commentaires est rare).
COMMENTS_PAGE = 100

#: Nombre d'appels menes **en parallele**. Les lectures sont independantes
#: (paquets disjoints) : mesure du 14/12, la phase des noeuds sequentiale
#: coutait 47 s pour 8 appels, ~12 s avec 6 fils.
WORKERS = 6



class BulkError(Exception):
    """Un lot n'a pas ete lu : la cause est nommee, jamais muette."""


#: Memoire courte de la liste des issues ouvertes : le tableau des files et le
#: tour de recette lisent les memes issues dans la meme seconde, la liste
#: n'est donc pas relue. TTL court : au-dela, elle est relue.
_MEMO_TTL = 300.0
_MEMO: dict[str, tuple[float, dict[int, str]]] = {}


def _repo_owner_repo(repo: str = REPO) -> tuple[str, str]:
    owner, _, name = repo.partition("/")
    return owner, name


def _graphql(query: str, timeout: float = TIMEOUT) -> dict:
    """Une requete GraphQL, en un appel `gh` borne par `timeout`."""
    try:
        proc = subprocess.run(
            ["gh", "api", "graphql", "-f", f"query={query}"],
            capture_output=True, text=True, encoding="utf-8",
            env=gh_identity.read_env(), timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        raise BulkError(f"timeout GraphQL apres {timeout:g} s") from None
    if proc.returncode != 0:
        tail = (proc.stderr or "").strip().splitlines()
        raise BulkError("gh rc=%d : %s" % (proc.returncode, tail[-1][:160] if tail else ""))
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise BulkError("json illisible (%s)" % exc.msg) from None
    if payload.get("errors"):
        first = payload["errors"][0]
        raise BulkError("GraphQL : %s" % (first.get("message") or first)[:160])
    return payload.get("data") or {}


def _open_issue_nodes(repo: str = REPO, timeout: float = TIMEOUT) -> dict[int, str]:
    """Numero -> identifiant de noeud, pour toutes les issues OUVERTES.

    La pagination est explicite (curseur), pas une hypothese de pagination :
    l'assiette d'une lane ne doit pas dependre d'une limite de page.
    """
    owner, name = _repo_owner_repo(repo)
    memo = _MEMO.get(repo)
    if memo and (time.time() - memo[0]) < _MEMO_TTL:
        return memo[1]
    out: dict[int, str] = {}
    cursor = None
    while True:
        after = "null" if cursor is None else json.dumps(cursor)
        query = (
            "query { repository(owner: %s, name: %s) { "
            "issues(states: OPEN, first: 100, after: %s) { "
            "nodes { id number } "
            "pageInfo { hasNextPage endCursor } } } }"
            % (json.dumps(owner), json.dumps(name), after)
        )
        data = _graphql(query, timeout=timeout)
        conn = ((data.get("repository") or {}).get("issues") or {})
        for node in conn.get("nodes") or []:
            if node and node.get("number"):
                out[int(node["number"])] = node["id"]
        info = conn.get("pageInfo") or {}
        if not info.get("hasNextPage"):
            _MEMO[repo] = (time.time(), out)
            return out
        cursor = info.get("endCursor")
        if not cursor:
            _MEMO[repo] = (time.time(), out)
            return out


def _comment_nodes(issue: dict) -> list[dict]:
    """Les commentaires d'une issue, au format de `gh issue view --json comments`."""
    conn = issue.get("comments") or {}
    out = []
    for c in conn.get("nodes") or []:
        if not c:
            continue
        out.append({
            "body": c.get("body") or "",
            "createdAt": c.get("createdAt") or "",
            "url": c.get("url") or "",
            "author": {"login": ((c.get("author") or {}).get("login") or "")},
        })
    return out


def _issue_payload(issue: dict) -> dict:
    """La charge utile d'une issue, au format de `gh issue view --json`."""
    return {
        "number": int(issue.get("number") or 0),
        "state": (issue.get("state") or "OPEN").upper(),
        "title": issue.get("title") or "",
        "body": issue.get("body") or "",
        "createdAt": issue.get("createdAt") or "",
        "url": issue.get("url") or "",
        "comments": _comment_nodes(issue),
    }


def _more_comments_batch(wanted: list[tuple[int, str, str]],
                         timeout: float = TIMEOUT) -> tuple[dict[int, list[dict]],
                                                          dict[int, str],
                                                          dict[int, str]]:
    """La suite des commentaires de PLUSIEURS issues, en un appel.

    Les alias GraphQL permettent de demander la page suivante de chaque issue
    dans une seule requete : une issue a plus de 100 commentaires ne coute
    donc pas un appel a elle (mesure : 40 issues de l'affectation c0351 en ont
    plus de 100 -- une relance par issue coutait plus de temps que tout le
    reste de la lecture en lot).

    ``wanted`` porte ``(numero, identifiant de noeud, curseur)``. Renvoie les
    commentaires suppLEMENTaires par numero, les erreurs par numero, et le
    curseur de la page suivante par numero (absent quand l'historique est
    epuise).
    """
    out: dict[int, list[dict]] = {n: [] for n, _, _ in wanted}
    errors: dict[int, str] = {}
    cursors: dict[int, str] = {}
    if not wanted:
        return out, errors, cursors
    parts = []
    for i, (number, node_id, cursor) in enumerate(wanted):
        parts.append(
            "n%d: node(id: %s) { ... on Issue { comments(first: %d, after: %s) { "
            "nodes { body createdAt url author { login } } "
            "pageInfo { hasNextPage endCursor } } } }"
            % (i, json.dumps(node_id), COMMENTS_PAGE, json.dumps(cursor))
        )
    query = "query { %s }" % " ".join(parts)
    try:
        data = _graphql(query, timeout=timeout)
    except BulkError as exc:
        for number, _, _ in wanted:
            errors[number] = str(exc)
        return out, errors, cursors
    for i, (number, _, _) in enumerate(wanted):
        conn = ((data.get("n%d" % i) or {}).get("comments") or {})
        for c in conn.get("nodes") or []:
            if c:
                out[number].append({
                    "body": c.get("body") or "",
                    "createdAt": c.get("createdAt") or "",
                    "url": c.get("url") or "",
                    "author": {"login": ((c.get("author") or {}).get("login") or "")},
                })
        info = conn.get("pageInfo") or {}
        if info.get("hasNextPage") and info.get("endCursor"):
            cursors[number] = info["endCursor"]
    return out, errors, cursors


def _rest_comment_page(number: int, page: int, repo: str = REPO,
                       timeout: float = TIMEOUT) -> list[dict]:
    """Une page de commentaires par l'API REST, au meme format que GraphQL.

    REST numerote les pages (`?page=k`) alors que GraphQL donne des curseurs
    opaques : pour une issue a plus de 100 commentaires, la suite se lit donc
    en REST -- une page par appel, sans curseur a deviner. L'ORDRE est le
    meme (chronologique croissant) des deux cotes, ce que la suite de tests
    verifie sur les 16 issues profondes de l'affectation c0351.
    """
    owner, name = _repo_owner_repo(repo)
    url = ("repos/%s/%s/issues/%d/comments?per_page=%d&page=%d"
           % (owner, name, number, COMMENTS_PAGE, page))
    try:
        proc = subprocess.run(
            ["gh", "api", url],
            capture_output=True, text=True, encoding="utf-8",
            env=gh_identity.read_env(), timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        raise BulkError("timeout REST apres %g s" % timeout) from None
    except subprocess.CalledProcessError as exc:
        raise BulkError("gh rc=%d : %s" % (exc.returncode,
                                           (exc.stderr or "").strip()[:160])) from None
    if proc.returncode != 0:
        tail = (proc.stderr or "").strip().splitlines()
        raise BulkError("gh rc=%d : %s" % (proc.returncode, tail[-1][:160] if tail else ""))
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise BulkError("json illisible (%s)" % exc.msg) from None
    out = []
    for c in data if isinstance(data, list) else []:
        out.append({
            "body": c.get("body") or "",
            "createdAt": c.get("created_at") or "",
            "url": c.get("html_url") or "",
            "author": {"login": ((c.get("user") or {}).get("login") or "")},
        })
    return out


def _rest_extra_comments(number: int, repo: str = REPO,
                         timeout: float = TIMEOUT) -> list[dict]:
    """Les commentaires AU-DELA de la premiere page, par l'API REST.

    La premiere page a deja ete lue par GraphQL : on commence donc a la
    page 2. La lecture s'arrete sur une page incomplete -- une page pleine
    signifie qu'il en reste une autre.
    """
    out: list[dict] = []
    page = 2
    while page <= 60:
        comments = _rest_comment_page(number, page, repo=repo, timeout=timeout)
        out.extend(comments)
        if len(comments) < COMMENTS_PAGE:
            return out
        page += 1
    return out


def fetch_issues(numbers: list[int], repo: str = REPO, timeout: float = TIMEOUT,
                 batch: int = BATCH, with_body: bool = False) -> tuple[dict[int, dict], dict[int, str]]:
    """Les issues demandees, lues en lot.

    Renvoie ``(payloads, errors)`` : ``payloads`` pour les issues lues,
    ``errors`` pour celles qui n'ont pas pu lues (la cause est nommee).

    ``with_body`` demande le corps de l'issue : le tour de recette en a
    besoin (le validateur y est declare), l'assiette des files non -- le
    corps est alors ecarte de la charge utile.
    """
    wanted = [int(n) for n in numbers]
    payloads: dict[int, dict] = {}
    errors: dict[int, str] = {}
    if not wanted:
        return payloads, errors
    try:
        open_nodes = _open_issue_nodes(repo=repo, timeout=timeout)
    except BulkError as exc:
        return {}, {n: str(exc) for n in wanted}
    # Une issue absente de la liste des ouvertes est CLOSE : le tableau la sort
    # de l'assiette sur le seul etat, ses commentaires ne sont pas lus.
    to_read = []
    for n in wanted:
        node_id = open_nodes.get(n)
        if node_id:
            to_read.append((n, node_id))
        else:
            payloads[n] = {"number": n, "state": "CLOSED", "title": "", "body": "",
                           "createdAt": "", "url": "", "comments": []}
    extra = " title body createdAt url" if with_body else ""
    # Les paquets sont disjoints : ils se lisent EN PARALLELE. Mesure du
    # 14/12 : la phase sequentielle coutait 47 s pour 8 appels (~12 s en
    # parallele) sur l'affectation c0351 (369 issues).
    chunks = [to_read[start:start + batch] for start in range(0, len(to_read), batch)]

    def lire_paquet(chunk):
        ids = [node_id for _, node_id in chunk]
        query = (
            "query { nodes(ids: %s) { ... on Issue { "
            "number state%s "
            "comments(first: %d) { nodes { body createdAt url author { login } } "
            "pageInfo { hasNextPage endCursor } } } } }"
            % (json.dumps(ids), extra, COMMENTS_PAGE)
        )
        try:
            return chunk, _graphql(query, timeout=timeout), None
        except BulkError as exc:
            return chunk, None, str(exc)

    pending: list[tuple[int, str, str]] = []
    if chunks:
        with ThreadPoolExecutor(max_workers=min(WORKERS, len(chunks))) as pool:
            for chunk, data, cause in pool.map(lire_paquet, chunks):
                if cause is not None:
                    for n, _ in chunk:
                        errors[n] = cause
                    continue
                by_id = {}
                for node in data.get("nodes") or []:
                    if node and node.get("number"):
                        by_id[int(node["number"])] = node
                for n, node_id in chunk:
                    issue = by_id.get(n)
                    if not issue:
                        errors[n] = "issue absente de la lecture en lot"
                        continue
                    payload = _issue_payload(issue)
                    conn = issue.get("comments") or {}
                    info = conn.get("pageInfo") or {}
                    if info.get("hasNextPage") and info.get("endCursor"):
                        pending.append((n, node_id, info["endCursor"]))
                    payloads[n] = payload
    # La suite des commentaires des issues profondes se lit en REST, en
    # parallele (une page par appel) ; GraphQL reste le repli quand REST
    # echoue, et le groupe alors les relances en un seul appel.
    if pending:
        def lire_suite(item):
            number, node_id, _cursor = item
            try:
                return number, _rest_extra_comments(number, repo=repo, timeout=timeout), None
            except BulkError as exc:
                return number, None, str(exc)

        restants = []
        par_numero = {item[0]: item for item in pending}
        with ThreadPoolExecutor(max_workers=min(WORKERS, len(pending))) as pool:
            for number, comments, cause in pool.map(lire_suite, pending):
                if cause is not None or comments is None:
                    # REST a echoue : l'issue part au repli GraphQL, qui pose
                    # lui-meme l'erreur si LUI aussi echoue. Une erreur posee
                    # ici effacerait une lecture reussie par le repli.
                    restants.append(par_numero[number])
                    continue
                if number in payloads:
                    payloads[number]["comments"].extend(comments)
        pending = restants
    rounds = 0
    while pending and rounds < 20:
        rounds += 1
        more, errs, cursors = _more_comments_batch(pending, timeout=timeout)
        for number, cause in errs.items():
            errors[number] = cause
            payloads.pop(number, None)
        for number, _, _ in pending:
            if number in payloads:
                payloads[number]["comments"].extend(more.get(number) or [])
        if errs:
            break
        pending = [(n, node_id, cursors[n]) for n, node_id, _ in pending if n in cursors]
    return payloads, errors


def main(argv: list[str] | None = None) -> int:
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("numbers", nargs="+", type=int, help="numeros d'issues")
    ap.add_argument("--repo", default=REPO)
    args = ap.parse_args(argv)
    payloads, errors = fetch_issues(args.numbers, repo=args.repo)
    for n in args.numbers:
        payload = payloads.get(n)
        if payload is None:
            print("%d ILLISIBLE (%s)" % (n, errors.get(n, "raison inconnue")))
        else:
            print("%d %s %s commentaires=%d" % (n, payload["state"], payload["title"][:50],
                                                len(payload["comments"])))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
