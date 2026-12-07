#!/usr/bin/env python3
"""La couche de DECISION de la file de consommation du gate de prevalidation
d'adjoint.

Le gate ``scripts/check_adjoint_prevalidation.py`` parle au reseau (les
lectures ``gh``, les lotissements paralleles) et a l'horloge (le budget de
passage, le chrono du run). Sa fonction ``build_queue`` melangeait les deux :
la LECTURE, qui est un effet (le reseau, les fils, le chrono), et la
DECISION, qui est la file elle-meme (la deduplication des demandes, le tri
oldest-first, le nommage des trous, le compte par verdict, les projections
consomme, la forme du payload publie).

Ce module ne parle a PERSONNE : il calcule des DECISIONS a partir de donnees
recues en parametre et rend le meme payload, au meme octet, qu'avant
l'extraction. La lecture et l'horloge restent dans l'organe.

Ce qui est decide ici
---------------------
* la DEDUPLICATION des PRs demandees : l'ordre de la demande est preserve
  (la lecture suit la demande), la liste publiee est triee par numero ;
* le TRI de la file : la plus ancienne d'abord (l'horodatage de creation), le
  numero de PR en departage -- l'ordre est STABLE ;
* le TRI des trous : par numero de PR, pour que deux passages sur le meme
  pool produisent le meme fichier ;
* les METRIQUES : le compte par verdict, la projection consomme (tentatives,
  succes, rejets par cause) et les chronometries (age du dossier, delai
  dossier -> merge) ;
* la FORME du payload publie, bloc ``run`` compris ;
* la POLITIQUE de relecture d'une PR : ce qui est transitoire (donc
  reessayable), combien de tentatives, et le recul entre deux tentatives ;
* la FORME de la ligne de suivi d'une PR classee.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie et AUCUN verdict de PR. ``build_queue`` reste le seul point d'entree,
et le seul a parler au reseau et a l'horloge.
"""
from __future__ import annotations

from datetime import datetime, timezone
from typing import Any, Mapping, Sequence

#: Motif porte par les PRs non lues parce que le budget de temps est epuise.
BUDGET_EXHAUSTED_MARKER = "budget de temps depasse"

#: Version du schema publie par la file.
SCHEMA = "1"

#: Signatures transitoires pour la relecture d'une PR. Meme famille que celle
#: de ``check_lane_claim.py`` et ``pr_gate.py`` : ce qui est MOTIF
#: D'ENVIRONNEMENT (reseau, quota, erreur de serveur) se relit, tout le
#: reste (PR introuvable, schema casse) echoue aussitot. Une erreur inconnue
#: n'est PAS transitoire : le defaut reste fatal.
TRANSIENT_READ_MARKERS = (
    "timed out",
    "timeout",
    "could not resolve host",
    "connection",
    "dial tcp",
    "temporary failure",
    "network",
    "rate limit",
    "http 429",
    "http 500",
    "http 502",
    "http 503",
    "http 504",
    "server error",
    "unexpected eof",
    "tls handshake",
)

#: Relectures consecutives permises pour UNE PR. Trois absorbent un hoquet ;
#: une panne de quota d'installation ne se franchit pas en quelques
#: secondes -- la PR reste illisible et la queue la nomme dans ``unknown``.
TRANSIENT_READ_ATTEMPTS = 3

#: Les reculs entre deux tentatives, en secondes.
TRANSIENT_READ_BACKOFF = (2.0, 5.0)


def parse_ts(value: Any) -> datetime | None:
    """ISO-8601 GitHub (``...Z``) vers datetime UTC aware, ou None.

    Lecture pure : une chaine illisible ne vaut pas d'horodatage, elle ne
    vaut pas non plus d'erreur -- l'appelant decide ce qu'il en fait.
    """
    if not value or not isinstance(value, str):
        return None
    try:
        return datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None


def is_transient_read_error(exc: BaseException) -> bool:
    """L'echec de lecture est-il transitoire (donc reessayable) ?

    Le motif decide : une erreur permanente est relancee aussitot, une
    erreur transitoire est reessayee avec un recul.
    """
    text = str(exc).lower()
    return any(marker in text for marker in TRANSIENT_READ_MARKERS)


def read_backoff(attempt: int) -> float:
    """Le recul a appliquer apres un echec de tentative, en secondes.

    Le recul ne croit pas au-dela de la derniere valeur : une panne de
    quota ne se franchit pas en quelques secondes.
    """
    return TRANSIENT_READ_BACKOFF[min(attempt, len(TRANSIENT_READ_BACKOFF) - 1)]


def dedupe_requested(prs: Sequence[int]) -> list[int]:
    """Les PRs demandees, sans doublon, dans l'ordre de la demande.

    L'ordre de la demande est preserve : la lecture suit la demande, et
    l'ordre de publication est decide ailleurs (par numero).
    """
    seen: set[int] = set()
    unique: list[int] = []
    for pr in prs:
        if pr in seen:
            continue
        seen.add(pr)
        unique.append(pr)
    return unique


def missing_after_budget(
    requested: Sequence[int], attempted: set[int]
) -> list[int]:
    """Les PRs demandees que le budget de temps a laisse de cote.

    L'ordre de la demande est conserve ; l'appelant nomme chaque trou.
    """
    return [pr for pr in requested if pr not in attempted]


def entry_sort_key(entry: Mapping[str, Any]) -> tuple[datetime, int]:
    """La cle de tri de la file : la plus ancienne d'abord, le numero en
    departage.

    Un horodatage illisible ne fait pas echouer la file : l'entree part a la
    fin, a la borne haute, comme avant l'extraction.
    """
    return (
        parse_ts(entry.get("created_at"))
        or datetime.max.replace(tzinfo=timezone.utc),
        entry.get("pr") or 0,
    )


def order_entries(
    entries: Sequence[Mapping[str, Any]],
) -> list[Mapping[str, Any]]:
    """La file, la plus ancienne d'abord, le numero de PR en departage.

    Le tri est STABLE : a age egal, l'ordre de la demande decide.
    """
    return sorted(entries, key=entry_sort_key)


def order_unknown(
    unknown: Sequence[Mapping[str, Any]],
) -> list[Mapping[str, Any]]:
    """Les trous de la file, par numero de PR.

    La lecture en parallele les rend dans l'ordre d'arrivee : deux passages
    sur le meme pool doivent produire le meme fichier.
    """
    return sorted(unknown, key=lambda item: item.get("pr") or 0)


def summarize_stats(values: Sequence[float]) -> dict[str, Any]:
    """Min/max/mean/median/count d'un echantillon.

    Vide = ``count: 0`` + ``None`` pour les autres champs, jamais une
    division par zero ni une cle absente. L'echantillon est derive des
    horodatages deja lus, et le contrat d'interface reste stable que
    l'echantillon soit vide ou non.
    """
    if not values:
        return {"count": 0, "min": None, "max": None, "mean": None, "median": None}
    ordered = sorted(values)
    n = len(ordered)
    total = sum(ordered)
    median = (
        ordered[n // 2]
        if n % 2 == 1
        else (ordered[n // 2 - 1] + ordered[n // 2]) / 2
    )
    return {
        "count": n,
        "min": ordered[0],
        "max": ordered[-1],
        "mean": total / n,
        "median": median,
    }


def queue_metrics(
    entries: Sequence[Mapping[str, Any]],
    *,
    ready_verdict: str,
) -> dict[str, Any]:
    """Les metriques de la file, derivees des entrees deja classees.

    Trois mesures, sans aucun stockage : le COMPTE par verdict (sur la
    racine), la PROJECTION consomme (tentatives, succes, rejets par cause --
    groupes par verdict, la phrase descriptive reste par entree) et les
    CHRONOMETRIES (age du dossier au moment de la queue, delai dossier ->
    merge). Le delai dossier -> merge se mesure sur l'historique, pas sur le
    verdict courant : un PR fusionne dont le gate derive aujourd'hui un refus
    reste un PR dont le merge a ete declenche apres la pose du dossier.
    """
    metrics: dict[str, Any] = {}
    consume: dict[str, Any] = {
        "attempts": len(entries),
        "success": 0,
        "rejects_by_cause": {},
    }
    dossier_ages: list[float] = []
    merge_delays: list[float] = []
    for item in entries:
        verdict = item["verdict"]
        metrics[verdict] = metrics.get(verdict, 0) + 1
        if verdict == ready_verdict:
            consume["success"] += 1
        else:
            bucket = verdict or "UNKNOWN"
            consume["rejects_by_cause"][bucket] = (
                consume["rejects_by_cause"].get(bucket, 0) + 1
            )
        if item.get("dossier_age_minutes") is not None:
            dossier_ages.append(float(item["dossier_age_minutes"]))
        if item.get("merged_at") and item.get("dossier_created_at"):
            merged_ts = parse_ts(item["merged_at"])
            dossier_ts = parse_ts(item["dossier_created_at"])
            if merged_ts is not None and dossier_ts is not None:
                diff_minutes = (merged_ts - dossier_ts).total_seconds() / 60.0
                if diff_minutes >= 0:
                    merge_delays.append(diff_minutes)
    metrics["consume"] = consume
    metrics["timing"] = {
        "dossier_age_minutes": summarize_stats(dossier_ages),
        "merged_after_dossier_minutes": summarize_stats(merge_delays),
    }
    return metrics


def progress_item(
    pr: int, verdict: str | None, elapsed_seconds: float
) -> dict[str, Any]:
    """La ligne de suivi d'une PR classee : une par PR, sur le flux de suivi.

    La forme est FIXE : le lecteur du suivi reconnait les trois champs, et
    le payload publie sur la sortie principale reste complet et analysable.
    """
    return {
        "pr": pr,
        "verdict": verdict,
        "elapsed_seconds": elapsed_seconds,
    }


def build_queue_payload(
    *,
    requested: Sequence[int],
    entries: Sequence[Mapping[str, Any]],
    unknown: Sequence[Mapping[str, Any]],
    stale_after_minutes: int,
    workers: int,
    time_budget_seconds: float | None,
    elapsed_seconds: float,
    api_calls: Mapping[str, int],
    ready_verdict: str,
) -> dict[str, Any]:
    """Le payload publie par la file, au meme octet qu'avant l'extraction.

    Les entrees sont classees (la plus ancienne d'abord) et les trous nommes
    (par numero de PR) ; les metriques sont derivees des memes entrees, donc
    le compte par verdict suit l'ordre publie.
    """
    ordered = order_entries(entries)
    holes = order_unknown(unknown)
    return {
        "schema": SCHEMA,
        "stale_after_minutes": stale_after_minutes,
        "requested": sorted(requested),
        "queue": [dict(item) for item in ordered],
        "unknown": [dict(item) for item in holes],
        "metrics": queue_metrics(ordered, ready_verdict=ready_verdict),
        "run": {
            "workers": workers,
            "elapsed_seconds": elapsed_seconds,
            "time_budget_seconds": time_budget_seconds,
            "budget_exhausted": any(
                item.get("error") == BUDGET_EXHAUSTED_MARKER for item in holes
            ),
            "prs_requested": len(requested),
            "prs_classified": len(entries),
            "api_calls": {
                "rest": api_calls.get("rest", 0),
                "graphql": api_calls.get("graphql", 0),
            },
        },
    }
