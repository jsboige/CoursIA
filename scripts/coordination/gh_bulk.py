"""Lectures groupees de GitHub et de git pour le tapis rapide (#22983).

Modules de la voie legere qui lancent un processus : celui-ci et
`coordination.gh_selection` (selection leger) ; `run(argv, timeout)` est
injecte. Le cache et le verrou sont dans `coordination.gh_cache` (#22630).
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import time
from datetime import UTC, datetime, timedelta
from pathlib import Path

from coordination.gh_lecture import (  # noqa: F401  -- adresse unique
    Lecture, LectureIncomplete, issue)
from coordination.gh_run import Run, run_defaut
from coordination.tapis_citations_merges import des_commits_merges
from coordination.gh_bulk_echeance import (  # noqa: F401  -- re-export : une seule adresse
    FETCH_TIMEOUT_S, MUR_TIRAGE_S, TIMEOUT_S, TIMEOUT_S_CORPS, _timeout)
from coordination.gh_bulk_prs import _normaliser_prs  # noqa: F401  -- re-export

DEPOT_GH = "jsboige/CoursIA"
# Un 502/504 se resorbe en relisant la meme page en plus petit.
TAILLES_PAGE = (50, 25, 12)
PAGES_PRS_MAX = 20  # au-dela : lecture incomplete plutot que tronquee
FETCH_AGE_MAX_H = 6  # age max de la pointe locale d'origin/main sans fetch
_TRANSITOIRE_RE = re.compile(r"\b50[24]\b|Bad Gateway|Gateway Time-?out", re.IGNORECASE)
_ISO = "%Y-%m-%dT%H:%M:%SZ"
# Requete legere : y ajouter `timelineItems` fait repondre le serveur en 504.
QUERY = """query($owner:String!,$name:String!,$n:Int!,$after:String){
 repository(owner:$owner,name:$name){
  issues(states:OPEN,first:$n,after:$after,orderBy:{field:CREATED_AT,direction:ASC}){
   pageInfo{hasNextPage endCursor}
   nodes{number title body createdAt updatedAt labels(first:20){nodes{name}}
    comments(last:12){totalCount nodes{createdAt author{login} body}}}}}}"""


def _appel(run: Run, argv: list[str], lecture: str, page: object,
           timeout: int | None = None) -> str | None:
    """Un appel ; None sur une panne transitoire (502/504, timeout)."""
    try:
        return run(argv, TIMEOUT_S if timeout is None else timeout)
    except subprocess.TimeoutExpired:
        return None
    except subprocess.CalledProcessError as exc:
        cause = f"{' '.join(argv[:3])} rc={exc.returncode} : {str(exc.stderr or '')[:300]}"
        if _TRANSITOIRE_RE.search(cause):
            return None
        raise LectureIncomplete(lecture, page, cause) from exc
    except OSError as exc:
        raise LectureIncomplete(lecture, page, f"commande introuvable : {exc}") from exc


def _page_issues(run: Run, depot: str, after: str | None, page: int) -> dict:
    """Une page d'issues, rejouee a la taille suivante sur panne transitoire."""
    owner, name = depot.split("/")
    for taille in TAILLES_PAGE:
        argv = ["gh", "api", "graphql", "-f", f"query={QUERY}", "-f", f"owner={owner}",
                "-f", f"name={name}", "-F", f"n={taille}"]
        texte = _appel(run, argv + (["-f", f"after={after}"] if after else []), "issues",
                       page, timeout=TIMEOUT_S_CORPS)
        if texte is None:
            continue
        try:
            return json.loads(texte)["data"]["repository"]["issues"]
        except (ValueError, KeyError, TypeError) as exc:
            raise LectureIncomplete("issues", page, f"reponse illisible : {exc}") from exc
    raise LectureIncomplete("issues", page, f"502/504 ou timeout aux tailles {TAILLES_PAGE}")


def lire_issues_ouvertes(run: Run = run_defaut, depot: str = DEPOT_GH) -> list[dict]:
    """Toutes les issues ouvertes (12 derniers commentaires), jamais partielle."""
    issues: list[dict] = []
    after, page = None, 1
    while True:
        data = _page_issues(run, depot, after, page)
        issues.extend(issue(node) for node in data["nodes"])
        if not data["pageInfo"]["hasNextPage"]:
            return issues
        after, page = data["pageInfo"]["endCursor"], page + 1


def lire_prs_ouvertes(run: Run = run_defaut, depot: str = DEPOT_GH,
                      echeance: float | None = None) -> list[dict]:
    """Les PRs ouvertes, REST pagine par 100 (un rejeu sur panne transitoire)."""
    rows: list[dict] = []
    for page in range(1, PAGES_PRS_MAX + 1):
        argv = ["gh", "api", f"repos/{depot}/pulls?state=open&per_page=100&page={page}"]
        texte = _appel(run, argv, "prs_ouvertes", page,
                       timeout=_timeout(echeance, TIMEOUT_S_CORPS)) or _appel(
            run, argv, "prs_ouvertes", page, timeout=_timeout(echeance, TIMEOUT_S_CORPS))
        if not texte or not texte.strip():
            raise LectureIncomplete(
                "prs_ouvertes", page,
                "deux appels SANS REPONSE (timeout ou 502/504) : le budget de "
                "commande est epuise ou le service est indisponible")
        try:
            chunk = json.loads(texte)
        except ValueError as exc:
            raise LectureIncomplete("prs_ouvertes", page,
                                    f"reponse illisible : {exc}") from exc
        try:
            rows.extend(_normaliser_prs(chunk))
        except (KeyError, TypeError, AttributeError) as exc:
            raise LectureIncomplete("prs_ouvertes", page,
                                    f"reponse illisible : {exc}") from exc
        if len(chunk) < 100:
            return rows
    raise LectureIncomplete("prs_ouvertes", PAGES_PRS_MAX, "plus de pages que le plafond")


def lire_citations_mergees(depot: str | Path, jours: int = 45,
                           run: Run = run_defaut,
                           echeance: float | None = None) -> dict[int, list[dict]]:
    """Par numero cite, les commits `{sha, date, sujet, ferme, canonique}` d'`origin/main` sur `jours` jours.
    Un seul `git log`, sans fetch : le body de la PR devient le message du squash."""
    argv = ["git", "-C", str(depot), "log", "origin/main", f"--since={jours}.days",
            "--format=%x1e%H%x1f%ct%x1f%s%x1f%b"]
    try:
        texte = run(argv, _timeout(echeance))
    except (subprocess.SubprocessError, OSError) as exc:
        raise LectureIncomplete("citations_mergees", "git log", str(exc)) from exc
    return des_commits_merges(texte)


def dossier_cache_defaut() -> Path:
    """`%LOCALAPPDATA%/CoursIA/tapis_rapide`, ou `~/.cache/coursia/tapis_rapide`."""
    local = os.environ.get("LOCALAPPDATA")
    return (Path(local) / "CoursIA" if local else Path.home() / ".cache/coursia") / "tapis_rapide"


def _rafraichir_origin_main(run: Run, depot: str | Path,
                            echeance: float | None = None) -> str | None:
    """`git fetch origin main` si la pointe locale d'origin/main a plus de
    `FETCH_AGE_MAX_H` h ou est illisible : une panne se NOMME, ne leve pas."""
    try:
        argv = ["git", "-C", str(depot), "log", "-1", "--format=%ct", "origin/main"]
        tip = datetime.fromtimestamp(int(run(argv, TIMEOUT_S).strip()), UTC)
        if datetime.now(UTC) - tip <= timedelta(hours=FETCH_AGE_MAX_H):
            return None
    except (ValueError, subprocess.SubprocessError, OSError):
        pass  # pointe illisible : le fetch se tente quand meme
    try:
        run(["git", "-C", str(depot), "fetch", "-q", "origin", "main"],
            _timeout(echeance, FETCH_TIMEOUT_S))
        return None
    except (subprocess.SubprocessError, OSError) as exc:
        return f"fetch origin/main impossible ({str(exc)[:100]}), pointe locale gardee"


def lire_tout(depot: str | Path, cache_s: int = 300, run: Run = run_defaut, jours: int = 45,
              dossier_cache: Path | None = None) -> Lecture:
    """Les trois lectures, ou le cache local de moins de `cache_s` s (0 : sans cache).

    **Une seule lecture reseau par machine et par instant** (#22630) : le cache est
    relu apres le verrou partage -- si une autre lane a rafraichi pendant l'attente,
    cette passe ne consomme aucun credit gh. Le verrou n'est jamais bloquant.
    """
    from coordination import gh_cache

    chemin = (dossier_cache or dossier_cache_defaut()) / f"lecture-{jours}j.json"

    def _depuis_cache(brut: dict) -> Lecture:
        brut["citations"] = {int(k): v for k, v in brut["citations"].items()}
        return Lecture(**{**brut, "depuis_cache": True})

    def _reseau() -> Lecture:
        return _lire_reseau(depot, cache_s, run, jours)

    return gh_cache.lire_unique(chemin, cache_s, _reseau, _depuis_cache)


def _lire_reseau(depot: str | Path, cache_s: int, run: Run, jours: int) -> Lecture:
    """Les trois lectures reseau."""
    appels = [0]

    def compte(argv: list[str], timeout: int) -> str:
        appels[0] += 1
        return run(argv, timeout)

    debut = time.monotonic()
    fetch_note = _rafraichir_origin_main(compte, depot)  # AVANT les citations
    lecture = Lecture(issues=lire_issues_ouvertes(compte), prs=lire_prs_ouvertes(compte),
                      citations=lire_citations_mergees(depot, jours, compte),
                      lu_a=datetime.now(UTC).strftime(_ISO), fetch_note=fetch_note)
    lecture.appels, lecture.secondes = appels[0], round(time.monotonic() - debut, 1)
    return lecture


def charger_depuis(dossier: str | Path, depot: str | Path | None = None, jours: int = 45,
                   run: Run = run_defaut) -> Lecture:
    """Rejoue `issues.json` et `prs_ouvertes.json` d'un dossier deja lu ; avec
    `depot`, les citations se lisent en plus sur son `origin/main` local."""
    base, debut = Path(dossier), time.monotonic()
    try:
        issues, prs = (json.loads((base / nom).read_text(encoding="utf-8"))
                       for nom in ("issues.json", "prs_ouvertes.json"))
        meta = base / "meta.json"
        lu_a = json.loads(meta.read_text(encoding="utf-8")).get("fetched_at", "") \
            if meta.exists() else ""
    except (OSError, ValueError, AttributeError) as exc:
        raise LectureIncomplete("dossier", str(base), str(exc)) from exc
    lecture = Lecture(issues=issues, prs=prs, lu_a=str(lu_a))
    if depot is not None:
        lecture.citations, lecture.appels = lire_citations_mergees(depot, jours, run), 1
    lecture.secondes = round(time.monotonic() - debut, 1)
    return lecture
