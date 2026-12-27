#!/usr/bin/env python3
"""La couche de DECISION de la CLASSIFICATION d'un instantane de PR.

Le gate ``scripts/check_adjoint_prevalidation.py`` parle au reseau (les
lectures ``gh``, les lotissements paralleles), a l'horloge (le budget de
passage, le chrono du run) et au B.0 vivant (la sonde ``probe_b0``). Sa
fonction ``classify_snapshot`` melangeait la LECTURE et la DECISION : elle
decide du VERDICT d'UNE PR pour la file -- READY, BLOCKED, STALE,
DWELL_PENDING, REVIEW_READY --, de la CAUSE nommee de chaque refus et de la
FORME de l'entree publiee.

Ce module ne parle a PERSONNE : il ne lit pas l'horloge (l'instant-T est
injecte), ne lit pas le disque, n'ouvre aucune connexion et n'ecrit aucun
journal. Les collaborateurs de l'organe -- l'evaluation du dossier, la
derivation du verdict, le rejeu B.0, le veto de campagne gelee, la
normalisation d'un login, la lecture d'un horodatage -- sont INJECTES en
parametre : ils ne sont ni deplaces, ni reecrits, ni dupliques ici. Le
module n'importe que la bibliotheque standard : rien d'autre n'a de prise
sur lui.

Ce qui est decide ici
---------------------
* le VERDICT d'une PR pour la file (READY, BLOCKED, STALE, DWELL_PENDING,
  REVIEW_READY) et la CAUSE nommee de chaque refus ;
* la PARTITION DWELL du rouge PR gate : un plancher est un minuteur, pas un
  defaut de dossier -- seule la contradiction PR gate se laisse intercepter,
  toute autre erreur garde le refus integral (fail-closed) ;
* la PORTE de review qualifiante (disposition de la derniere voix) ;
* la PEREMPTION : mutation du fil apres le dossier, anciennete du dossier ;
* le GEL de campagne (veto user) ;
* la FORME de l'entree publiee (les champs de la ligne de file) ;
* les LECTURES de la classification : les jambes en vol, le plancher DWELL
  lu sur la jambe PR gate, le tag de grain du corps de la PR.

Un module propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie, ne lit AUCUNE PR et n'ouvre AUCUN dossier. ``classify_snapshot``
reste le seul point d'entree, et l'organe garde la lecture, l'horloge, le
pool de fils et le rendu des sorties.
"""
from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Any, Callable

#: Verdict du gate : la PR est mergeable sur la tete exacte.
VERDICT_READY = "READY"

#: Verdict du gate : la PR n'est PAS mergeable (dossier atteste ou refus).
VERDICT_BLOCKED = "BLOCKED"

#: La file : seule manque la porte de review qualifiante.
QUEUE_VERDICT_REVIEW_READY = "REVIEW_READY"

#: La file : le plancher DWELL n'est pas ecoule.
QUEUE_VERDICT_DWELL_PENDING = "DWELL_PENDING"

#: La file : le dossier ne vaut plus (fil mute, dossier perime).
QUEUE_VERDICT_STALE = "STALE"

#: Ancre de partition des raisons de ``derive_verdict`` : le prefixe exact
#: que ``check_claim_contradictions`` construit pour une jambe PR gate
#: rouge. La classe DWELL vit dans le ``output.title`` du run, jamais dans
#: le predicat -- la file le re-parse au travers de
#: ``merge_dwell.parse_pending_message`` (la forme du message vit chez
#: l'emetteur, une copie deriverait en silence).
PR_GATE_CONTRADICTION_PREFIX = (
    "checks claim 'latest-wins-green' is contradicted by live check 'PR gate'"
)


@dataclass(frozen=True)
class Collaborators:
    """Les collaborateurs de l'organe, injectes dans la decision.

    Aucun n'est deplace ni reecrit ici : le module les APPELLE, il ne les
    possede pas. Les cinq premiers sont ceux que la tranche precedente
    (#31042) avait nommes comme bloquants -- ils ne bougent pas, ils sont
    passes en parametre. Les suivants sont les predicats du gate que la
    classification consomme, et que l'organe garde : les deux versions
    (gate et file) lisent le meme predicat, jamais deux copies.

    L'organe les resout AU MOMENT DE L'APPEL : un test qui remplace un
    collaborateur sur l'organe voit la decision suivre le remplacement.
    """

    #: L'evaluation du dossier : ``(verdict, erreurs, dossier)``.
    evaluate_with_dossier: Callable[
        [dict[str, Any]], tuple[str, list[str], Any]
    ]
    #: Le verdict vivant de l'organe : ``(verdict, raisons)``.
    derive_verdict: Callable[[dict[str, Any], Any], tuple[str, list[str]]]
    #: Le rejeu B.0 d'un dossier BLOCKED : ``(verdict, expiration, dossier)``.
    recheck_blocked_b0: Callable[
        [int, str, Any, Any], tuple[Any, list[str], Any]
    ]
    #: Le veto de campagne gelee : la cause nommee, ou la chaine vide.
    frozen_umbrella_exclusion: Callable[[str, str, str], str]
    #: Le login normalise d'un auteur de review (``gh_identity``).
    normalize_author_login: Callable[[dict[str, Any]], str]
    #: Les voix qui ouvrent la porte de review qualifiante.
    coordinator_review_logins: frozenset[str]
    #: Le latest-wins des check-runs : ``{nom: run}``.
    latest_wins_check_runs: Callable[
        [list[dict[str, Any]] | None], dict[str, dict[str, Any]]
    ]
    #: Les contradictions de la claim ``checks:`` du dossier.
    check_claim_contradictions: Callable[
        [str, list[dict[str, Any]] | None], list[str]
    ]
    #: Le plancher DWELL lu sur la jambe PR gate, ou None.
    dwell_pending_message: Callable[[dict[str, Any] | None], dict[str, Any] | None]
    #: Le dernier commentaire-dossier parse, SANS validation.
    last_dossier_candidate: Callable[[dict[str, Any]], Any]
    #: Les commentaires posterieurs au dossier qui periment le fil.
    foreign_tail_rows: Callable[[list[dict[str, Any]], Any], list[Any]]
    #: Les champs attestes qui ne sont pas a leur valeur READY.
    blocking_fields: Callable[[Any], list[str]]
    #: Le tag de grain lu dans le corps de la PR.
    parse_grain_tag: Callable[[str], dict[str, Any] | None]
    #: La lecture d'un horodatage : ``None`` quand l'instant est illisible.
    parse_ts: Callable[[Any], datetime | None]


def in_flight_names(
    check_runs: list[dict[str, Any]] | None,
) -> list[str]:
    """Noms des jambes sans conclusion sur la tete (en vol, en file, annulees?).

    Le nom manquant vaut ``?`` : une jambe sans nom reste une jambe, et
    l'entree publiee doit la nommer plutot que de la taire.
    """
    if not check_runs:
        return []
    return sorted({
        (row.get("name") or "?")
        for row in check_runs
        if (row.get("status") or "") != "completed"
    })


def review_disposition(
    snapshot: dict[str, Any],
    *,
    normalize_author_login: Callable[[dict[str, Any]], str],
    coordinator_review_logins: frozenset[str],
) -> tuple[str, bool]:
    """(disposition de la derniere voix de review, porte coordinateur ouverte).

    La disposition lit la review la plus recente par ``submittedAt`` (latest
    voice wins, meme regle que le 2ter de ``merge_ready`). Un
    CHANGES_REQUESTED recent n'est pas « une review manquante » : c'est une
    reserve a lever, la candidate va au dispatch, pas a la file de review --
    divergence assumee du design #16483, motivee par le piege « reserve en
    prose libre » (#14658) qu'aucun marqueur ne couvre. Champ informatif : le
    2ter reste l'autorite.

    L'APPROVED n'ouvre la porte que sur la TETE EXACTE et par une voix
    qualifiante : une approbation posee sur une autre tete ne dit rien de la
    tete courante.
    """
    reviews = snapshot.get("reviews") or []
    if not reviews:
        return "unreviewed", False
    latest = max(reviews, key=lambda row: row.get("submittedAt") or "")
    state = (latest.get("state") or "").upper()
    if state == "CHANGES_REQUESTED":
        return "changes-requested", False
    if state == "APPROVED":
        oid = ((latest.get("commit") or {}).get("oid")) or ""
        if oid != (snapshot.get("headRefOid") or ""):
            return "approval-not-on-head", False
        login = normalize_author_login(latest.get("author") or {})
        return "approved-exact-head", login in coordinator_review_logins
    return "reviewed-without-disposition", False


def classify_snapshot(
    snapshot: dict[str, Any],
    *,
    now: datetime,
    stale_after_minutes: int,
    probe: Any,
    collaborators: Collaborators,
) -> dict[str, Any]:
    """Classe UNE PR pour la file et rend les CHAMPS de l'entree publiee.

    Reutilise la chaine du gate (``evaluate_with_dossier`` puis les mesures
    vivantes de ``derive_verdict``) et n'ajoute que ce que la file demande :
    partition DWELL du rouge PR gate, detection du rollup en vol, porte de
    review qualifiante, gel de campagne, peremption par mutation du fil ou
    anciennete du dossier. ``now`` est injecte pour les tests : le module ne
    lit jamais l'heure.

    Le rendu est un DICT de champs, pas une entree typee : la forme publiee
    appartient a l'organe, la DECISION appartient ici.
    """
    c = collaborators
    pr = snapshot.get("number") or 0
    check_runs = snapshot.get("checkRuns")
    in_flight = in_flight_names(check_runs)
    verdicts = c.latest_wins_check_runs(check_runs)
    dwell = c.dwell_pending_message(verdicts.get("PR gate"))
    disposition, qualifying = review_disposition(
        snapshot,
        normalize_author_login=c.normalize_author_login,
        coordinator_review_logins=c.coordinator_review_logins,
    )
    tag = c.parse_grain_tag(snapshot.get("body") or "")
    comments = snapshot.get("comments") or []

    verdict, errors, dossier = c.evaluate_with_dossier(snapshot)
    # Annotation des dossiers REFUSES (#16480) : quand le gate refuse le
    # dossier, la queue re-connait le dernier candidat pour exposer ses
    # champs (domaine, empreinte, age) -- jamais son verdict : le refus du
    # gate reste la seule verite, la queue ne retablit rien.
    refused = (
        None if dossier is not None else c.last_dossier_candidate(snapshot)
    )
    record = dossier or refused

    def entry(verdict_value: str, cause: str = "") -> dict[str, Any]:
        tail = max(0, len(comments) - 1 - record.comment_index) if record else 0
        age = None
        if record and record.created_at:
            stamp = c.parse_ts(record.created_at)
            if stamp is not None and now is not None:
                age = max(0, int((now - stamp).total_seconds() // 60))
        comment_id = ""
        if record:
            row = comments[record.comment_index] if (
                record and 0 <= record.comment_index < len(comments)
            ) else {}
            comment_id = str(row.get("id") or row.get("databaseId") or "")
        checks_label = (
            "in-flight" if in_flight
            else "latest-wins-green" if not c.check_claim_contradictions(
                "latest-wins-green", check_runs
            )
            else "not-green"
        )
        return {
            "pr": pr,
            "verdict": verdict_value,
            "created_at": snapshot.get("createdAt") or "",
            "head": snapshot.get("headRefOid") or "",
            "dossier_comment_id": comment_id,
            "dossier_created_at": record.created_at if record else "",
            "merged_at": snapshot.get("mergedAt") or "",
            "surfaces_sha256": (
                record.fields.get("surfaces-sha256", "") if record else ""
            ),
            "b0_rc": record.fields.get("b0", "") if record else "",
            "checks": checks_label,
            "domain": record.fields.get("domain", "") if record else "",
            "review_qualifying": qualifying,
            "review_disposition": disposition,
            "grain_tag": tag,
            "last_comment_is_dossier": bool(record) and record.comment_index == (
                len(comments) - 1
            ),
            "tail_to_read": tail,
            "dossier_age_minutes": age,
            "dwell_until": (dwell or {}).get("lift_at", "") if dwell else "",
            "reject_cause": cause,
        }

    if dossier is None:
        stale = any(
            "head is stale" in reason or "discussion changed after dossier" in reason
            for reason in errors
        )
        if stale:
            return entry(QUEUE_VERDICT_STALE, "; ".join(errors))
        # Interception DWELL (#16480) : le gate REFUSE le dossier dont la
        # claim ``checks:`` est contredite par la jambe PR gate -- mais un
        # rouge de classe DWELL est un minuteur, pas un defaut de dossier.
        # Si c'est la SEULE erreur, la queue re-connait le dossier refuse et
        # l'annote au lieu de l'enterrer en BLOCKED anonyme ; toute autre
        # erreur garde le refus integral (fail-closed).
        if dwell:
            candidate = c.last_dossier_candidate(snapshot)
            if candidate is not None and not [
                reason for reason in errors
                if not reason.startswith(PR_GATE_CONTRADICTION_PREFIX)
            ]:
                # ``record`` porte deja le dernier candidat refuse : c'est
                # lui que l'entree annote, la variable ``dossier`` n'est
                # plus relue ici.
                if in_flight:
                    return entry(
                        VERDICT_BLOCKED,
                        "checks in-flight on the head: " + ", ".join(in_flight),
                    )
                lift = c.parse_ts(dwell.get("lift_at"))
                if lift is not None and now < lift:
                    return entry(
                        QUEUE_VERDICT_DWELL_PENDING,
                        f"DWELL floor not elapsed until {dwell.get('lift_at')}",
                    )
                return entry(
                    VERDICT_BLOCKED,
                    f"DWELL floor elapsed at {dwell.get('lift_at')} -- replay the "
                    "leg (gh run rerun) or let the sweep conclude, then re-consume",
                )
        return entry(
            VERDICT_BLOCKED,
            "no dossier worth trusting: " + "; ".join(errors) if errors
            else "no dossier on this pull request",
        )

    tail = max(0, len(comments) - 1 - dossier.comment_index)
    foreign = c.foreign_tail_rows(comments, dossier)
    age_minutes: int | None = None
    if dossier.created_at:
        stamp = c.parse_ts(dossier.created_at)
        if stamp is not None:
            age_minutes = max(0, int((now - stamp).total_seconds() // 60))
    if foreign:
        # #16480-c2151 : le gate vient de valider ce dossier contre les
        # memes predicats, donc un STALE ici ne leve que sur des lignes NON
        # neutralisees -- le compte brut perimait des dossiers valides sur
        # la seule pose consultative d'un bot (mesure 11/10 : #20094,
        # #20372). ``tail`` reste le compte brut, a titre d'information.
        return entry(
            QUEUE_VERDICT_STALE,
            f"{len(foreign)} foreign comment(s) posted after the dossier "
            f"({tail} total) -- re-read the tail, "
            "the exact-head contract no longer holds",
        )
    if age_minutes is not None and age_minutes > stale_after_minutes:
        return entry(
            QUEUE_VERDICT_STALE,
            f"dossier is {age_minutes} min old (> {stale_after_minutes}) -- "
            "a fresh adjoint preflight is required",
        )

    frozen_cause = c.frozen_umbrella_exclusion(
        snapshot.get("title") or "",
        snapshot.get("body") or "",
        snapshot.get("headRefName") or "",
    )
    if frozen_cause:
        return entry(VERDICT_BLOCKED, f"frozen campaign: {frozen_cause}")

    if verdict == VERDICT_READY:
        derived, reasons = c.derive_verdict(snapshot, probe)
        if derived != VERDICT_READY:
            # NB : une contradiction checks fait deja refuser le dossier par
            # ``validate_dossier`` -- le cas DWELL est traite par
            # l'interception du chemin de refus ci-dessus ; ce qui reste ici
            # (B.0 refute, thread ouvert, draft) est une demotion a nommer.
            return entry(
                VERDICT_BLOCKED,
                "verdict READY no longer derived at the head: "
                + "; ".join(reasons),
            )
        if in_flight:
            return entry(
                VERDICT_BLOCKED,
                "checks in-flight on the head: " + ", ".join(in_flight),
            )
        if disposition == "changes-requested":
            return entry(
                VERDICT_BLOCKED,
                "latest review voice is CHANGES_REQUESTED -- lift the remark or "
                "obtain a re-review before consuming",
            )
        if not qualifying:
            return entry(
                QUEUE_VERDICT_REVIEW_READY,
                "only the qualifying review door is missing: "
                f"disposition={disposition}",
            )
        return entry(VERDICT_READY)

    # Dossier present, verdict BLOCKED atteste.
    _, expiry, refreshed = c.recheck_blocked_b0(pr, verdict, dossier, probe)
    if refreshed is None:
        return entry(
            VERDICT_BLOCKED,
            "dossier BLOCKED for b0 only, but the live B.0 organ no longer "
            "blocks -- a fresh third-party dossier is required: "
            + "; ".join(expiry),
        )
    return entry(
        VERDICT_BLOCKED,
        "dossier attests BLOCKED -- fields not at their READY value: "
        + ", ".join(c.blocking_fields(dossier)),
    )
