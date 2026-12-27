#!/usr/bin/env python3
"""La couche de DECISION de la mise a jour des branches de PR en retard (#26364, tranche T7).

`scripts/ci/update_stale_pr_branches.py` parle au reseau (les lectures
`gh`), au disque (le registre en vol), a l'horloge (`time.time()`) et au
journal (stdout, code de sortie). Ce module ne parle a aucun des quatre : il
recoit des donnees deja lues et rend des structures — verdict, resultat,
schemas de registre. Aucune lecture de fichier, aucune ecriture, aucun appel
reseau, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun print.

Ce qui est decide ici
---------------------
* les gardes de METADONNEES (`classify_metadata`) et la decision COMPLETE
  (`classify`) : etat, fork, brouillon, derive TOCTOU, conflit, indetermination,
  deficit de commits et plafond `--max-updates` ;
* la FORME du resultat par PR (`build_result`, `blank_result`, `error_result`,
  `cap_reached_result`) et le motif du plafond (`cap_reason`) ;
* le SCHEMA minimal d'un enregistrement du registre en vol
  (`valid_ledger_record`) et la fenetre d'une mise a jour en vol
  (`record_in_flight`) — `now` est recu en parametre, jamais lu ici ;
* la nature de la base (`base_kind`), la cle du registre (`ledger_key`) et la
  deduplication des numeros de PR (`dedupe`).

Ce qui reste dans l'organe
--------------------------
L'organe mesure, reserve sous verrou et applique. La garde UPDATE_IN_FLIGHT
n'est pas decidable sur une photo en memoire : elle doit etre ATOMIQUE avec
l'ecriture du registre, donc elle reste portee par `try_reserve_update` sous
verrou, juste avant l'appel distant. L'organe re-expose tous les noms extraits
dans son espace de noms : le comportement observable ne change pas.
"""

from __future__ import annotations

import math
import re
from dataclasses import dataclass
from typing import Any

MAIN_BRANCHES = {"main", "master"}

ACTION_UPDATE = "UPDATE"
ACTION_SKIP = "SKIP"
ACTION_REFUSE = "REFUSE"

#: Ce qu'un `update-branch` perime pour la lecture suivante.
UPDATED_INVALIDATES = ["checks", "reviews", "dossier"]

#: Un `previous_head` est un SHA Git : hexadecimal SHA-1 (40) ou SHA-256 (64),
#: les deux formats que l'API GitHub rend pour une ref de branche -- accepter
#: les deux n'est pas de la complaisance, c'est la compatibilite avec un depot
#: migre en SHA-256 (testee).
RECORD_SHA_RE = re.compile(r"^[0-9a-f]{40}$|^[0-9a-f]{64}$")


@dataclass(frozen=True)
class Verdict:
    action: str
    code: str
    reason: str


def base_kind(base: str | None) -> str:
    """`main` pour la base d'integration, `stacked` pour toute autre base."""
    return "main" if (base or "") in MAIN_BRANCHES else "stacked"


def valid_ledger_record(record: Any) -> bool:
    """Schema structurel MINIMAL d'un enregistrement du registre en vol.

    Un enregistrement ecrit par `try_reserve_update` porte TOUJOURS
    `previous_head` (SHA hex 40 ou 64, jamais None -- la reservation n'a lieu
    qu'apres un compare reussi, donc sur une tete epinglee) et `started_at`
    (numerique FINI, pas booleen -- un bool est un int en Python, et `True`
    n'est pas un instant). Tout enregistrement qui ne respecte pas ce schema
    n'a pas pu etre ecrit par cet organe : corruption structurelle, pas une
    version future.

    Les champs SUPPLEMENTAIRES sont acceptes (review 5240575597) : une version
    future de l'organe peut en ajouter, et rejeter l'inconnu casserait la
    compatibilite sans gain de surete -- les champs requis restent valides.
    C'est la SEULE tolerance de compatibilite, et elle est testee.
    """
    if not isinstance(record, dict):
        return False
    head = record.get("previous_head")
    if not isinstance(head, str) or not RECORD_SHA_RE.fullmatch(head):
        return False
    started = record.get("started_at")
    if isinstance(started, bool) or not isinstance(started, (int, float)):
        return False
    return math.isfinite(started)


def ledger_key(repo: str, pr: int) -> str:
    return f"{repo}#{pr}"


def record_in_flight(record: dict[str, Any], *, head: str | None, now: float, ttl: int) -> bool:
    """Un enregistrement du registre bloque-t-il encore la tete donnee ?

    Fenetre `--in-flight-ttl` non perimee ET meme tete : la mise a jour
    enregistree est toujours en vol. Une tete differente (l'ancienne mise a
    jour a atterri) ou un enregistrement perime ne bloquent pas.

    Pas de try/except ici : l'appelant (`try_reserve_update`) n'atteint cette
    fonction qu'avec un enregistrement VALIDE par `valid_ledger_record` -- un
    `started_at` non numerique y serait un defaut de wiring a faire rougir,
    pas une corruption a silencer (review 5240575597).
    """
    started_at = float(record["started_at"])
    return (now - started_at) < ttl and record.get("previous_head") == head


def classify_metadata(
    snapshot: dict[str, Any],
    *,
    measured: dict[str, Any] | None,
) -> Verdict | None:
    """Gardes decidables sur les SEULES metadonnees. `None` = continuer.

    Separees de `classify` pour que l'appel de comparaison (le seul cout
    variable de l'organe) ne soit paye que par les PR qui passent tout ceci :
    une PR fermee, un fork, un brouillon, un conflit ou un `mergeable=UNKNOWN`
    se tranchent sans savoir de combien de commits la branche est en retard.

    `measured` est la mesure de reference (premiere lecture) ; `None` pour la
    premiere passe. Quand elle est fournie, toute derive de base ou de tete
    entre les deux lectures est un REFUSE -- c'est la garde TOCTOU.
    """
    if snapshot.get("state") != "OPEN":
        return Verdict(
            ACTION_SKIP,
            "NOT_OPEN",
            f"state={snapshot.get('state')} : seules les PR OPEN portent une branche a rafraichir",
        )
    if snapshot.get("isCrossRepository"):
        return Verdict(
            ACTION_REFUSE,
            "FORK",
            "isCrossRepository=true : la branche appartient a un fork, "
            "`gh pr update-branch` n'y ecrit pas",
        )
    if snapshot.get("isDraft"):
        return Verdict(
            ACTION_SKIP,
            "DRAFT",
            "brouillon : la mise a jour se fera quand la PR sera presentee",
        )

    if measured is not None:
        before_base = measured.get("baseRefName")
        after_base = snapshot.get("baseRefName")
        if before_base != after_base:
            return Verdict(
                ACTION_REFUSE,
                "BASE_CHANGED",
                f"base changee entre mesure et application : {before_base} -> {after_base}",
            )
        before_head = measured.get("headRefOid")
        after_head = snapshot.get("headRefOid")
        if before_head != after_head:
            return Verdict(
                ACTION_REFUSE,
                "HEAD_CHANGED",
                f"tete changee entre mesure et application : {before_head} -> {after_head}",
            )

    mergeable = snapshot.get("mergeable")
    if mergeable == "CONFLICTING":
        return Verdict(
            ACTION_REFUSE,
            "CONFLICTING",
            "mergeable=CONFLICTING : conflit avec la base ; "
            "aucun repli force-push/rebase n'est applique ici",
        )
    if mergeable != "MERGEABLE":
        return Verdict(
            ACTION_SKIP,
            "MERGEABLE_UNKNOWN",
            f"mergeable={mergeable} : GitHub calcule encore ; reessayer plus tard",
        )

    # `DIRTY` est un conflit franc, redondant avec `mergeable` mais sans cout.
    # Tout autre `mergeStateStatus` est IGNORE : il ne porte pas le retard sur
    # ce depot (0 `BEHIND` sur les 200 lignes ouvertes lues, mesure du module).
    if snapshot.get("mergeStateStatus") == "DIRTY":
        return Verdict(
            ACTION_REFUSE,
            "CONFLICTING",
            "mergeStateStatus=DIRTY : conflit avec la base ; "
            "aucun repli force-push/rebase n'est applique ici",
        )
    # Fail-closed sur l'indetermination (review 5240194972, finding 3) :
    # `mergeable=MERGEABLE` avec `mergeStateStatus=UNKNOWN` signifie que GitHub
    # n'a pas fini de calculer l'etat de fusion -- un `MERGEABLE` rendu avant
    # la fin du calcul n'est pas un verdict. SKIP nomme, reessayable, avant
    # tout appel de comparaison.
    if snapshot.get("mergeStateStatus") == "UNKNOWN":
        return Verdict(
            ACTION_SKIP,
            "MERGE_STATE_UNKNOWN",
            "mergeStateStatus=UNKNOWN bien que mergeable=MERGEABLE : GitHub "
            "n'a pas fini de calculer l'etat de fusion ; fail-closed, reessayer",
        )
    return None


def classify(
    snapshot: dict[str, Any],
    *,
    measured: dict[str, Any] | None,
    applied: int,
    max_updates: int,
) -> Verdict:
    """Rend la decision COMPLETE pour une mesure de PR. Fonction pure.

    Enchaine les gardes de metadonnees (`classify_metadata`) puis celles qui
    supposent la mesure du retard : le deficit lui-meme et le plafond.

    La garde UPDATE_IN_FLIGHT ne vit PAS ici : elle n'est pas decidable sur une
    photo en memoire, elle doit etre ATOMIQUE avec l'ecriture -- c'est la
    reservation `try_reserve_update` qui la porte, sous verrou, juste avant
    l'appel distant (review 5240194972, finding 2).
    """
    gate = classify_metadata(snapshot, measured=measured)
    if gate is not None:
        return gate

    behind_by = snapshot.get("behind_by")
    if behind_by is None:
        return Verdict(
            ACTION_SKIP,
            "BEHIND_UNKNOWN",
            f"retard illisible ({snapshot.get('behind_error') or 'behind_by absent'}) : "
            "fail-closed, reessayer plus tard",
        )
    if behind_by <= 0:
        return Verdict(
            ACTION_SKIP,
            "UP_TO_DATE",
            f"behind_by={behind_by} : la branche n'est pas en retard sur sa base ; "
            "un update serait un no-op",
        )

    if max_updates and applied >= max_updates:
        return Verdict(ACTION_SKIP, "CAP_REACHED", cap_reason(max_updates))

    return Verdict(
        ACTION_UPDATE,
        "OK",
        f"branche en retard de {behind_by} commit(s) sur sa base, sans conflit",
    )


def build_result(
    pr: int,
    snapshot: dict[str, Any],
    verdict: Verdict,
    *,
    updated: bool,
    warnings: list[str] | None = None,
) -> dict[str, Any]:
    base = snapshot.get("baseRefName")
    stale = bool(updated)
    return {
        "pr": pr,
        "action": verdict.action,
        "code": verdict.code,
        "reason": verdict.reason,
        "base": base,
        "base_kind": base_kind(base),
        "stacked": base_kind(base) == "stacked",
        "base_source": "pr.baseRefName",
        "rebase": False,
        # La tete N'EST PAS re-lue apres l'appel : `gh pr update-branch` rend la
        # main a son client avant que GitHub reecrive la reference, donc une
        # relecture immediate peut rendre l'ANCIENNE valeur -- une precision
        # fausse. L'organe nomme donc ce qu'il a reellement observe au moment de
        # la decision, et laisse la nouvelle tete au lecteur.
        "previous_head": snapshot.get("headRefOid"),
        "head_ref": snapshot.get("headRefName"),
        "mergeable": snapshot.get("mergeable"),
        "merge_state_status": snapshot.get("mergeStateStatus"),
        "behind_by": snapshot.get("behind_by"),
        "url": snapshot.get("url"),
        "updated": updated,
        "freshness": "STALE" if stale else None,
        "refresh_required": stale,
        "invalidated": list(UPDATED_INVALIDATES) if stale else [],
        "warnings": list(warnings or []),
    }


def blank_result(pr: int) -> dict[str, Any]:
    """Squelette commun : une PR dont AUCUNE surface n'a ete lue."""
    return {
        "pr": pr,
        "action": ACTION_SKIP,
        "code": "",
        "reason": "",
        "base": None,
        "base_kind": None,
        "stacked": False,
        "base_source": "pr.baseRefName",
        "rebase": False,
        "previous_head": None,
        "head_ref": None,
        "mergeable": None,
        "merge_state_status": None,
        "behind_by": None,
        "url": None,
        "updated": False,
        "freshness": None,
        "refresh_required": False,
        "invalidated": [],
        "warnings": [],
    }


def error_result(
    pr: int,
    exc: BaseException,
    *,
    warnings: list[str] | None = None,
) -> dict[str, Any]:
    return {
        **blank_result(pr),
        "action": ACTION_REFUSE,
        "code": "ERROR",
        "reason": f"{type(exc).__name__}: {exc}",
        "warnings": list(warnings or []),
    }


def cap_reached_result(pr: int, max_updates: int) -> dict[str, Any]:
    """Resultat du plafond, rendu SANS aucune lecture reseau.

    Une fois `--max-updates` epuise, l'etat des PR restantes ne peut plus
    changer la decision : les lire serait payer deux lectures et un appel de
    comparaison pour un verdict deja connu.
    """
    return {
        **blank_result(pr),
        "code": "CAP_REACHED",
        "reason": cap_reason(max_updates),
    }


def cap_reason(max_updates: int) -> str:
    return f"plafond --max-updates {max_updates} atteint : PR suivante au prochain appel"


def dedupe(prs: list[int]) -> list[int]:
    """Conserve l'ordre, retire les doublons : une PR n'est jamais traitee 2 fois."""
    seen: set[int] = set()
    out: list[int] = []
    for pr in prs:
        if pr not in seen:
            seen.add(pr)
            out.append(pr)
    return out
