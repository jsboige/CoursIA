#!/usr/bin/env python3
"""Mesure les défauts détectés par étage et les reprises après fusion.

Lecture seule : interroge GitHub, les organes locaux et le journal merge_ready.
Les résultats sont des volumes observés, pas des taux de qualité causaux : une
absence de trace signée ne prouve pas l'absence de revue ou de correction.

Usage : python scripts/coordination/defect_stages.py [--days N] [--json]
La fenêtre par défaut couvre sept jours. Pour que les premières fusions
aient sept jours de recul, choisir une fenêtre plus longue, par exemple
--days 14. Les reprises déjà visibles restent listées quel que soit le recul.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
CI = SCRIPTS / "ci"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(CI))

import seat_production  # noqa: E402
import pool_review_verdicts  # noqa: E402
import merge_ready  # noqa: E402
import check_unaddressed_nits  # noqa: E402

REPO = "jsboige/CoursIA"
COORDINATOR = "myia-ai-01"

#: L'adjoint et le coordinateur postent sous le login PARTAGE (`jsboige`) :
#: l'etage d'un COMMENTAIRE se lit donc sur son MARQUEUR, pas sur son auteur
#: (le login ne distingue pas les deux et l'attribution par auteur y serait
#: structurellement fausse -- un etage toujours a zero).
ADJOINT_MARKERS = ("[ADJOINT]", "[ADJOINT PREFLIGHT]", "[CLOSURE PREFLIGHT]")
COORDINATOR_MARKERS = ("[OVERRIDE]",)

#: Un dossier de cloture de verdict KEEP est une RESERVE de l'adjoint : la
#: cloture a ete refusee, l'issue n'est pas livree.
_KEEP_DOSSIER_RE = re.compile(r"verdict\s*:\s*KEEP", re.IGNORECASE)

#: Un rouge d'INFRA n'est pas un defaut de contenu : il ne compte pas a
#: l'etage « organes » (l'issue demande l'exclusion de STARVED/timeout/runner).
INFRA_TOKENS = ("starved", "timeout", "runner", "cancel", "infrastructure", "no-host")

#: Le prefixe de raison qui porte un rouge de CONTENU vu par merge_ready.
CONTENT_RED_PREFIX = "combined-tree-red"

#: Les logins des bots de revue : leurs reserves se lisent par le login,
#: comme les revues.
BOT_LOGINS = {"copilot-pull-request-reviewer", "clustermanager-myia", "hermes", "nanoclaw"}


def _utc(value: str | None) -> datetime | None:
    if not value:
        return None
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
        return parsed.astimezone(timezone.utc) if parsed.tzinfo else None
    except (TypeError, ValueError):
        return None


def _run(command: list[str], env: dict[str, str] | None = None) -> str:
    result = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    if result.returncode:
        raise RuntimeError((result.stderr or result.stdout or f"exit {result.returncode}").strip()[:500])
    return result.stdout


def _gh_env() -> dict[str, str]:
    env = os.environ.copy()
    token = _run(["gh", "auth", "token", "--user", "jsboige"]).strip()
    if not token:
        raise RuntimeError("jeton jsboige absent")
    env["GH_TOKEN"] = token
    return env


#: L'API de RECHERCHE de GitHub plafonne a 30 requetes par minute, plafond
#: distinct du quota de points GraphQL : une mesure de 14 jours en fait plus
#: d'une trentaine, et le depassement se lit comme une erreur de lecture
#: ("API rate limit already exceeded"). Les appels sont donc espaces, et un
#: depassement se rejoue apres une pause : on ne perd pas une mesure pour
#: un plafond.
SEARCH_MIN_INTERVAL_SECONDS = 2.2
SEARCH_RETRY_PAUSE_SECONDS = 65.0

#: Une passerelle qui repond 5xx est un incident TRANSITIF : la mesure
#: rejoue le meme appel. Ce n'est pas une lecture impossible -- se priver
#: d'une mesure entiere pour un 502 serait le pire des deux.
#:
#: Une reponse HTTP TRONQUEE est du meme ordre, et elle s'ecrit dans le
#: langage de l'outil : `gh` est ecrit en Go, et `encoding/json` dit
#: "unexpected end of JSON input" quand le corps recu s'arrete au milieu.
#: Le module `json` de Python n'ecrit jamais cette phrase -- mesure : la
#: chaine est presente UNE fois dans le binaire `gh` et ABSENTE de
#: `json/*.py`. La lire comme une erreur de parsing Python serait faux :
#: elle dit que le SOUS-PROCESSUS `gh` a recu un corps incomplet.
#: "unexpected EOF" (trois occurrences dans le meme binaire) dit la meme
#: chose du cote du transport, et "context deadline exceeded" dit que la
#: requete a expire -- les trois se rejouent comme un 502.
_SEARCH_TRANSIENT_MARKERS = ("rate limit", "http 500", "http 502", "http 503",
                             "http 504", "bad gateway", "timeout",
                             "unexpected end of json input", "unexpected eof",
                             "context deadline exceeded")

_LAST_SEARCH_AT: float | None = None


def _run_search(args: list[str], env: dict[str, str], attempts: int = 3) -> str:
    """Un appel a l'API de recherche : espace, et rejoue sur incident passager."""
    global _LAST_SEARCH_AT
    for attempt in range(attempts):
        maintenant = time.monotonic()
        if _LAST_SEARCH_AT is not None:
            attente = SEARCH_MIN_INTERVAL_SECONDS - (maintenant - _LAST_SEARCH_AT)
            if attente > 0:
                time.sleep(attente)
        _LAST_SEARCH_AT = time.monotonic()
        try:
            return _run(args, env)
        except RuntimeError as exc:
            dernier = attempt == attempts - 1
            message = str(exc).lower()
            transitoire = any(marqueur in message for marqueur in _SEARCH_TRANSIENT_MARKERS)
            if dernier or not transitoire:
                raise
            time.sleep(SEARCH_RETRY_PAUSE_SECONDS)
    raise RuntimeError("appel de recherche injoignable")


def fetch_closed_prs(since: str, until: str, env: dict[str, str]) -> list[dict[str, Any]]:
    """Fetch every merged PR in daily search slices (GH search caps at 1000)."""
    query = """
    query($cursor:String, $search:String!) {
      search(query:$search, type:ISSUE, first:100, after:$cursor) {
        pageInfo { hasNextPage endCursor }
        nodes {
          ... on PullRequest {
            number title body mergedAt createdAt author { login }
            reviews(last:100) { nodes { author { login } state body submittedAt } }
            comments(last:100) { nodes { author { login } body createdAt } }
            files(first:100) { totalCount nodes { path } }
          }
        }
      }
    }
    """
    start_dt, end_dt = _utc(since), _utc(until)
    if start_dt is None or end_dt is None:
        raise ValueError("borne de fenêtre UTC invalide")
    rows: list[dict[str, Any]] = []
    day = start_dt.replace(hour=0, minute=0, second=0, microsecond=0)
    while day < end_dt:
        day_end = min(day + timedelta(days=1), end_dt)
        day_start = max(day, start_dt)
        day_query = day.strftime("%Y-%m-%d")
        lower = day_start.strftime("%Y-%m-%dT%H:%M:%SZ")
        upper = day_end.strftime("%Y-%m-%dT%H:%M:%SZ")
        cursor = None
        seen = 0
        for _ in range(12):
            query_range = f"repo:{REPO} is:pr is:merged merged:{day_query}"
            args = ["gh", "api", "graphql", "-f", "query=" + query,
                    "-f", "search=" + query_range]
            if cursor:
                args += ["-f", "cursor=" + cursor]
            data = json.loads(_run_search(args, env))
            conn = data["data"]["search"]
            batch = conn.get("nodes") or []
            seen += len(batch)
            if seen >= 1000:
                raise RuntimeError(f"fenêtre journalière {lower}..{upper} atteint la limite 1000; résultat incomplet")
            for pr in batch:
                merged = _utc(pr.get("mergedAt"))
                if merged and start_dt <= merged < end_dt:
                    rows.append(pr)
                    # Le jeu de fichiers suit la PR : sans lui, aucune
                    # correlation par fichier n'est demontrable. Il est
                    # tronque au-dela de 100 fichiers (limite de l'API), et
                    # cette troncature se dit -- elle n'est pas un silence.
                    fichiers = pr.get("files") or {}
                    total = fichiers.get("totalCount")
                    chemins = tuple(
                        noeud.get("path") for noeud in (fichiers.get("nodes") or [])
                        if noeud.get("path")
                    )
                    pr["_files"] = chemins
                    pr["_files_truncated"] = bool(
                        total is not None and int(total) > len(chemins)
                    )
            info = conn.get("pageInfo") or {}
            if not info.get("hasNextPage"):
                break
            cursor = info.get("endCursor")
            if not cursor:
                raise RuntimeError("pagination GitHub sans curseur")
        else:
            raise RuntimeError(f"pagination GitHub >1200 PR dans la journée {lower}")
        day += timedelta(days=1)
    unique = {int(row["number"]): row for row in rows}
    return list(unique.values())


def _stage_for_review(review: dict[str, Any]) -> str | None:
    author = ((review.get("author") or {}).get("login") or "").lower()
    if author in BOT_LOGINS:
        return "bot"
    if author == COORDINATOR:
        return "coordinateur"
    if author in {"coursia-lane-po-2025[bot]", "myia-po-2025"}:
        return "adjoint"
    return None


def _has_defect_signal(text: str) -> bool:
    value = (text or "").upper()
    return any(token in value for token in (
        "CHANGES_REQUESTED", "COMMENT_WITH_CONCERNS", "REQUEST_CHANGES",
        "NEEDS_CHANGES", "VERDICT: CONCERNS", "BEFORE-MERGE", "AVANT MERGE",
        "RÉSERVE", "RESERVE", "À CORRIGER", "A CORRIGER",
    ))


def _stage_for_comment(comment: dict[str, Any]) -> str | None:
    """L'etage d'un COMMENTAIRE, lu sur son marqueur (le login est partage)."""
    body = comment.get("body") or ""
    head = body.lstrip()[:200].upper()
    if any(marker in head for marker in ADJOINT_MARKERS):
        return "adjoint"
    if any(marker in head for marker in COORDINATOR_MARKERS):
        return "coordinateur"
    author = ((comment.get("author") or {}).get("login") or "").lower()
    if author in BOT_LOGINS:
        return "bot"
    return "coordinateur" if author == COORDINATOR else None


def _is_refused_dossier(body: str) -> bool:
    """Un dossier de cloture de verdict KEEP est une reserve de l'adjoint."""
    return "[CLOSURE PREFLIGHT]" in (body or "").upper() and _KEEP_DOSSIER_RE.search(body or "") is not None


def _is_infra(reason: str) -> bool:
    """Un rouge d'infra (STARVED, timeout, runner) n'est pas un defaut."""
    low = (reason or "").lower()
    return any(token in low for token in INFRA_TOKENS)


def classify_journal(reasons_by_pr: dict[int, list[str]]) -> tuple[dict[int, list[str]], set[int], int]:
    """Les PRs vues en rouge de CONTENU par merge_ready, et les exclusions.

    Le rouge d'infra (STARVED, timeout, runner) n'est pas un defaut de
    contenu : il est exclu et compte. Le hold herite de `main` n'est pas
    imputable a la PR : il est compte a part.
    """
    organ_reds: dict[int, list[str]] = {}
    inherited_holds: set[int] = set()
    infra_excluded = 0
    for pr, reasons in reasons_by_pr.items():
        kept = [r for r in reasons
                if r.startswith(CONTENT_RED_PREFIX) and not _is_infra(r)]
        infra_excluded += sum(1 for r in reasons
                              if r.startswith(CONTENT_RED_PREFIX) and _is_infra(r))
        if kept:
            organ_reds[pr] = kept
        if any(r.startswith("hold:main-red-sentinel") for r in reasons):
            inherited_holds.add(pr)
    return organ_reds, inherited_holds, infra_excluded


def _timeline(pr: dict[str, Any]) -> list[tuple[datetime, str, str | None, str, str]]:
    """(quand, nature, etage, corps, etat) : revues et commentaires, par temps."""
    events: list[tuple[datetime, str, str | None, str, str]] = []
    for rv in (pr.get("reviews") or {}).get("nodes") or []:
        when = _utc(rv.get("submittedAt"))
        if when:
            events.append((when, "review", _stage_for_review(rv), rv.get("body") or "",
                           (rv.get("state") or "").upper()))
    for cm in (pr.get("comments") or {}).get("nodes") or []:
        when = _utc(cm.get("createdAt"))
        if when:
            events.append((when, "comment", _stage_for_comment(cm), cm.get("body") or "", ""))
    events.sort(key=lambda event: event[0])
    return events


def classify_pr(pr: dict[str, Any]) -> dict[str, Any]:
    """Les defauts SIGNALES et les defauts VIVANTS, par etage.

    Un signal est **leve** si une levee est ecrite apres lui et qu'aucun signal
    ne la suit : le defaut qui a ete repris n'est plus vivant, mais il a bien
    ete signale -- les deux comptes sont donc rapportes.
    """
    stages: Counter[str] = Counter()
    live: Counter[str] = Counter()
    first_detection: dict[str, str] = {}
    merged_at = _utc(pr.get("mergedAt"))
    rework = False
    for when, kind, stage, body, state in _timeline(pr):
        signal = stage is not None and (state == "CHANGES_REQUESTED"
                                        or _has_defect_signal(body)
                                        or _is_refused_dossier(body))
        lift = check_unaddressed_nits.has_live_lift(body)
        if signal and not lift:
            stages[stage] += 1
            live[stage] += 1
            first_detection.setdefault(stage, when.isoformat())
        elif lift:
            for key in list(live):
                live[key] = 0
        if merged_at and kind == "comment" and when > merged_at:
            if _has_defect_signal(body) or _is_refused_dossier(body):
                rework = True
    return {"number": pr.get("number"), "title": pr.get("title", ""),
            "mergedAt": pr.get("mergedAt"),
            "defect_signals_by_stage": dict(stages),
            "live_defects_by_stage": {k: v for k, v in live.items() if v},
            "first_detection_by_stage": first_detection,
            "post_merge_rework_signal": rework, "post_merge_followup_prs": []}


#: Fenetre de correlation : une PR corrective qui touche un fichier d'une PR
#: fusionnee, dans les sept jours qui suivent la fusion.
CORRECTION_WINDOW_DAYS = 7

#: Une PR corrective se reconnait a son TYPE (`fix(...)`, `revert`, ...) : le
#: type est la convention du depot, pas une intention declaree dans le corps.
_CORRECTION_TITLE_RE = re.compile(
    r"^\s*(fix|revert|hotfix|backport|refix|re-fix|patch)\s*(\(|:|\s|/|\[)",
    re.IGNORECASE,
)

#: Le corps n'est lu qu'en appoint, et seulement sur des marqueurs forts : le
#: mot "corrige" y est trop frequent pour designer une reprise de contenu.
_CORRECTION_BODY_MARKERS = ("this reverts", "revert de la pr", "annule la pr #")


def is_correction_pr(title: str, body: str = "") -> bool:
    """Une PR corrective (ou un revert) : elle reprend le travail d'une autre.

    Le type se lit sur le TITRE, qui porte la convention du depot
    (`fix(...)`, `revert`, `hotfix`, `backport`), ou sur un marqueur fort du
    corps. Un `fix` de dependance n'est donc pas compté comme reprise : la
    correlation exige en plus que la PR touche un fichier de l'origine.
    """
    if _CORRECTION_TITLE_RE.match(title or ""):
        return True
    lowered = (body or "").lower()
    return any(marqueur in lowered for marqueur in _CORRECTION_BODY_MARKERS)


def format_relation(relation: dict[str, Any]) -> str:
    """La ligne de bilan d'une relation : une par PR corrective reprise."""
    fichiers = relation["files"]
    pluriel = "s" if len(fichiers) > 1 else ""
    return "#%s <- #%s (%d fichier%s : %s) ; +%d j" % (
        relation["origin"], relation["correction"], len(fichiers), pluriel,
        ", ".join(fichiers), relation["days"],
    )


def correlate_corrections(records: list[dict[str, Any]], now: datetime,
                          window_days: int = CORRECTION_WINDOW_DAYS) -> dict[str, Any]:
    """Corréler les PR correctives avec les PR d’origine par fichier.

    Une relation existe quand une PR corrective fusionnee TOUCHE un fichier
    d'une PR fusionnee anterieure, dans la fenetre de `window_days`.

    Deux exclusions, qui ne sont pas la meme chose :

    - une **fenetre censuree** : l'origine est fusionnee trop recemment pour
      que sa fenetre soit complete a la date de reference -- elle
      peut avoir des corrections provisoires, mais sort du denominateur ;
    - un **jeu de fichiers inconnu** : l'origine (ou la corrective) n'a pas
      de jeu de fichiers complet (absent, ou tronque par la limite de
      l'API) -- une correlation y serait un faux positif, elle sort aussi.

    Une meme corrective qui touche plusieurs fichiers de la meme origine
    compte UNE fois : une relation, plusieurs fichiers. Et une origine
    reprise par deux correctives compte UNE fois dans le denominateur.
    """
    window = timedelta(days=window_days)
    fusionnees = [r for r in records if r.get("merged_at") and r["merged_at"] <= now]
    origines = [r for r in fusionnees if not r.get("is_correction")]
    correctives = [r for r in fusionnees if r.get("is_correction")]

    fenetres_censurees: set[int] = set()
    jeux_inconnus: list[int] = []
    origines_connues: list[dict[str, Any]] = []
    observees = 0
    for origine in origines:
        censuree = origine["merged_at"] + window > now
        if censuree:
            fenetres_censurees.add(origine["number"])
        fichiers = origine.get("files")
        if not fichiers or origine.get("files_truncated"):
            jeux_inconnus.append(origine["number"])
            continue
        origines_connues.append(origine)
        if not censuree:
            observees += 1

    correctives_utilisables: list[dict[str, Any]] = []
    for corrective in correctives:
        fichiers = corrective.get("files")
        if not fichiers or corrective.get("files_truncated"):
            jeux_inconnus.append(corrective["number"])
            continue
        correctives_utilisables.append(corrective)

    relations: list[dict[str, Any]] = []
    censored_relations: list[dict[str, Any]] = []
    reprises: set[int] = set()
    for origine in origines_connues:
        censuree = origine["number"] in fenetres_censurees
        cible = censored_relations if censuree else relations
        fichiers_origine = set(origine["files"])
        for corrective in correctives_utilisables:
            ecart = corrective["merged_at"] - origine["merged_at"]
            if ecart <= timedelta(0) or ecart > window:
                continue
            communs = sorted(fichiers_origine.intersection(corrective["files"]))
            if not communs:
                continue
            cible.append({
                "origin": origine["number"],
                "correction": corrective["number"],
                "files": communs,
                "days": ecart.days,
            })
            if not censuree:
                reprises.add(origine["number"])

    for groupe in (relations, censored_relations):
        groupe.sort(key=lambda relation: (relation["origin"], relation["correction"]))
    return {
        "window_days": window_days,
        "relations": relations,
        "lines": [format_relation(relation) for relation in relations],
        "censored_relations": censored_relations,
        "censored_lines": [format_relation(relation) for relation in censored_relations],
        "originals_observed": observees,
        "originals_reworked": len(reprises),
        "fraction": (len(reprises) / observees) if observees else None,
        "censored_windows": sorted(fenetres_censurees),
        "unknown_file_sets": sorted(jeux_inconnus),
    }


def attach_followups(results: list[dict[str, Any]], correlation: dict[str, Any]) -> None:
    """Renseigne `post_merge_followup_prs` de chaque PR mesuree.

    Le champ porte les PRs correctives qui reprennent cette PR-la : c'est
    lui qui etait vide avant cette correction de l'organe.
    """
    par_origine: dict[int, list[int]] = {}
    for relation in correlation["relations"]:
        par_origine.setdefault(relation["origin"], []).append(relation["correction"])
    for row in results:
        row["post_merge_followup_prs"] = sorted(
            par_origine.get(int(row.get("number") or 0), [])
        )


_CURRENT_ENV: dict[str, str] = {}


def _args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--days", type=int, default=7,
        help="fenêtre de mesure en jours UTC (par défaut %(default)s, de 1 à 90). "
             "Utiliser --days 14 pour inclure des fusions ayant sept jours de recul.",
    )
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--journal", type=Path, default=merge_ready.default_journal_path())
    return parser.parse_args(argv)


def _read_pool_verdicts() -> dict[str, Any]:
    """Les verdicts du pool ouvert : une lecture SECONDAIRE de la mesure.

    Un incident passager de l'API (502) ne doit pas faire perdre une mesure
    de 14 jours deja payee en quotas : l'echec est consigne dans la sortie,
    et le lecteur principal -- les PRs fusionnees -- reste mesure.
    """
    for attempt in range(3):
        try:
            pool = pool_review_verdicts.fetch_pool(REPO, 100, 100)
        except (RuntimeError, ValueError, KeyError) as exc:
            if attempt == 2:
                return {"error": str(exc)[:500], "complete": False}
            time.sleep(SEARCH_RETRY_PAUSE_SECONDS)
            continue
        return dict(Counter(pool_review_verdicts.classify_pr(node)["verdict"] for node in pool))
    return {"error": "lecteur de verdicts injoignable", "complete": False}


def _read_seat_production(days: int, env: dict[str, str]) -> dict[str, Any]:
    """La production par siege : un lecteur SECONDAIRE, qui ne doit pas
    effacer la mesure principale.

    Ce lecteur fait plus d'une trentaine de requetes de recherche en rafale,
    et le plafond de 30/minute de l'API se lit alors comme un echec de
    lecture. On rejoue apres une pause ; si le plafond tient malgre tout,
    l'echec est consigne dans la sortie plutot que de faire perdre la
    mesure entiere -- le lecteur secondaire ne decide pas du sort de la
    mesure principale.
    """
    for attempt in range(3):
        try:
            return json.loads(_run(
                [sys.executable, str(HERE / "seat_production.py"),
                 "--hours", str(days * 24), "--json"], env))
        except (RuntimeError, ValueError) as exc:
            if attempt == 2:
                return {"error": str(exc), "complete": False}
            time.sleep(SEARCH_RETRY_PAUSE_SECONDS)
    return {"error": "lecteur de production par siege injoignable", "complete": False}


def format_summary(days: int, stages: Counter[str], correlation: dict[str, Any],
                   infra_excluded: int | None) -> str:
    """Ligne du rapport de cycle. Une origine compte une fois par suivi."""
    provisoires = len({r["origin"] for r in correlation["censored_relations"]})
    reprises = correlation["originals_reworked"]
    observees = correlation["originals_observed"]
    taux = f"{reprises}/{observees}" if observees else "indisponible"
    organes = (f"organes {stages['organes']} (infra exclue {infra_excluded})"
               if infra_excluded is not None else "organes non mesurés (journal absent)")
    return (
        f"Défauts par étage ({days} j UTC) — bots {stages['bot']}, adjoint {stages['adjoint']}, "
        f"coordinateur {stages['coordinateur']}, {organes} · "
        f"PR reprises après fusion {reprises + provisoires} dont {provisoires} à suivi incomplet · "
        f"taux à {correlation['window_days']} j {taux} · "
        f"fenêtres censurées {len(correlation['censored_windows'])}, "
        f"jeux de fichiers inconnus {len(correlation['unknown_file_sets'])}"
    )


def measure(days: int, journal: Path, now: datetime | None = None) -> dict[str, Any]:
    if days <= 0 or days > 90:
        raise ValueError("--days doit être entre 1 et 90")
    end = now or datetime.now(timezone.utc)
    start = end - timedelta(days=days)
    since = start.strftime("%Y-%m-%dT%H:%M:%SZ")
    until = end.strftime("%Y-%m-%dT%H:%M:%SZ")
    env = _gh_env()
    # Child processes in the canonical readers inherit the identity pinned here.
    os.environ["GH_TOKEN"] = env["GH_TOKEN"]
    global _CURRENT_ENV
    _CURRENT_ENV = env

    # Respect the canonical organs for general production, current review verdicts,
    # and B.0 status; all are read-only and fail closed on unreadable sources.
    prod = _read_seat_production(days, env)
    verdict_counts = _read_pool_verdicts()
    prs = fetch_closed_prs(since, until, env)
    results = [classify_pr(pr) for pr in prs]
    # La reprise par une PR CORRECTIVE (et non par un commentaire) : elle se
    # mesure par le FICHE touche, dans la fenetre qui suit la fusion.
    records = [{
        "number": int(pr.get("number") or 0),
        "merged_at": _utc(pr.get("mergedAt")),
        "files": pr.get("_files"),
        "files_truncated": bool(pr.get("_files_truncated")),
        "is_correction": is_correction_pr(pr.get("title") or "", pr.get("body") or ""),
    } for pr in prs]
    correlation = correlate_corrections(records, end)
    attach_followups(results, correlation)
    stages: Counter[str] = Counter()
    for row in results:
        stages.update(row["defect_signals_by_stage"])
    reworked = sum(row["post_merge_rework_signal"] for row in results)
    rate = (reworked / len(results)) if results else None
    journal_rows: Counter[str] = Counter()
    journal_malformed = 0
    reasons_by_pr: dict[int, list[str]] = {}
    try:
        for line in journal.read_text(encoding="utf-8").splitlines():
            try:
                entry = json.loads(line)
            except ValueError:
                journal_malformed += 1
                continue
            when = _utc(entry.get("ts")) if isinstance(entry, dict) else None
            if when and start <= when < end:
                journal_rows[str(entry.get("verdict") or "unknown")] += 1
                pr = entry.get("pr")
                if isinstance(pr, int):
                    reasons_by_pr.setdefault(pr, []).append(str(entry.get("reason") or ""))
    except FileNotFoundError:
        journal_rows["journal_absent"] += 1

    # L'etage « organes » : le rouge de CONTENU vu par merge_ready. Le rouge
    # d'infra est exclu, et le hold herite de `main` est compte a part (il
    # n'est pas imputable a la PR).
    organ_reds, inherited_holds, infra_excluded = classify_journal(reasons_by_pr)
    for row in results:
        row["organ_content_red"] = organ_reds.get(int(row["number"] or 0), [])
        row["main_red_inherited_hold"] = int(row["number"] or 0) in inherited_holds
    stages["organes"] = len(organ_reds)

    live_stages: Counter[str] = Counter()
    for row in results:
        live_stages.update(row["live_defects_by_stage"])

    synthese = format_summary(days, stages, correlation,
                              None if journal_rows["journal_absent"] else infra_excluded)
    return {"summary_line": synthese, "repo": REPO, "window_utc": {"since": since, "until": until, "days": days},
            "definitions": {
                "stage_signals": "nombre de reviews/commentaires signalant une réserve; pas une attribution causale ni un dénominateur de défauts",
                "live_defects": "signaux non levés : une levée écrite après le signal, sans signal ultérieur, l'annule",
                "stages_attribution": "revues par login ; commentaires par MARQUEUR (le login `jsboige` est partagé et ne distingue pas les sièges)",
                "organes": "PRs dont le passage merge_ready a vu un rouge de CONTENU (`combined-tree-red`); le rouge d'infra est exclu, le hold hérité de `main` est compté à part",
                "post_merge_rework": "merged PR avec commentaire après fusion signalant une réserve; proxy strict, sous-compte les corrections portées par une PR distincte",
                "post_merge_correction": "PR corrective (fix/revert) qui TOUCHE un fichier d'une PR fusionnée, dans les 7 jours qui suivent la fusion; les fenêtres censurées (fusion trop récente) et les jeux de fichiers inconnus (absents ou tronqués à 100) sortent du dénominateur",
                "censored_relations": "relations provisoires pour les origines à suivi incomplet. Les lignes de censored_lines les nomment. Elles sont exclues du taux",
                "summary_line": "synthèse des signaux et des origines uniques reprises, distincte du proxy par commentaire",
                "merge_ready_journal": "comptes des verdicts observés dans le journal local de ce siège; journal non partagé, zéro ne signifie pas zéro évaluation",
                "current_pool_verdicts": "état actuel du pool ouvert, pas limité à la fenêtre historique",
            },
            "merged_prs": len(results), "stage_signal_counts": dict(stages),
            "live_defect_counts": dict(live_stages),
            "organ_content_reds": {str(pr): reasons for pr, reasons in sorted(organ_reds.items())},
            "organ_infra_excluded": infra_excluded,
            "main_red_inherited_holds": len(inherited_holds),
            "post_merge_rework": {"count": reworked, "denominator": len(results), "fraction": rate,
                                  "proxy": "signal post-merge sur la PR fusionnée uniquement",
                                  "prs": [row["number"] for row in results if row["post_merge_rework_signal"]]},
            "post_merge_correction": correlation,
            "merge_ready_local_journal": {"path": str(journal), "verdicts": dict(journal_rows),
                                          "malformed_lines": journal_malformed},
            "current_open_pool_verdicts": dict(verdict_counts),
            "seat_production": prod, "merged_pr_details": results}


def main(argv: list[str] | None = None) -> int:
    args = _args(argv)
    try:
        result = measure(args.days, args.journal)
    except (RuntimeError, ValueError, OSError, KeyError) as exc:
        print(json.dumps({"error": str(exc), "complete": False}, ensure_ascii=False))
        return 2
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(result["summary_line"])
        print(f"Fenêtre UTC : {result['window_utc']['since']} → {result['window_utc']['until']}")
        print(f"PR fusionnées: {result['merged_prs']}")
        print("Signaux par étage (réserves signalées) :")
        for stage, count in sorted(result['stage_signal_counts'].items(), key=lambda kv: -kv[1]):
            if stage == "organes":
                print(f"  {stage:<14} {count:>5} rouge(s) de contenu vus par merge_ready "
                      f"(journal local ; pas de notion de levée)")
                continue
            live = result['live_defect_counts'].get(stage, 0)
            print(f"  {stage:<14} {count:>5} signal(s)   dont {live} vivant(s) après levée")
        rm = result['post_merge_rework']
        print(f"Reprise post-fusion: {rm['count']}/{rm['denominator']} (proxy strict; fraction={rm['fraction']})")
        print(f"  PRs: {rm['prs']}")
        corr = result['post_merge_correction']
        if corr['fraction'] is None:
            print(f"Reprise par PR corrective : taux à {corr['window_days']} j indisponible")
        else:
            print(f"Reprise par PR corrective (fenêtre {corr['window_days']} j, corrélation par fichier): "
                  f"{corr['originals_reworked']}/{corr['originals_observed']} "
                  f"(fraction={corr['fraction']})")
        print(f"  fenêtres censurées: {len(corr['censored_windows'])}; "
              f"jeux de fichiers inconnus: {len(corr['unknown_file_sets'])}")
        for ligne in corr['lines']:
            print(f"  {ligne}")
        if corr['censored_lines']:
            print("  Correctifs provisoires (suivi incomplet) :")
            for ligne in corr['censored_lines']:
                print(f"  {ligne}")
        print(f"Rouge d'infra exclu de l'étage organes: {result['organ_infra_excluded']}; "
              f"holds hérités de `main` comptés à part: {result['main_red_inherited_holds']}")
        print(f"Verdicts du pool ouvert courant: {result['current_open_pool_verdicts']}")
        print("Limites et données détaillées disponibles avec --json.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
