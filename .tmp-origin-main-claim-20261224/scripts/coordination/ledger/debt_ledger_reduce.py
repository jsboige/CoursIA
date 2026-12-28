#!/usr/bin/env python3
"""La couche de DECISION de la REDUCTION du registre, en fonctions PURES.

`scripts/coordination/ledger/debt_ledger.py` garde ce qui parle au monde -- le
disque, l'horloge, le journal. Ce module garde ce qui se DECIDE : le refus
d'un registre inconnu, la fusion de la configuration, le contrat du
checkpoint (fail-CLOSED), l'ordre des lignes, la detection du rejeu, la
fenetre des identifiants recents, la regle de peremption, et la FORME des
deux artefacts publies (le checkpoint et le snapshot).

Chaque fonction ici est une fonction de ses arguments : ni reseau, ni
disque, ni horloge implicite, sans `sys.exit` et sans ecriture. Un test
les appelle sur des donnees enregistrees, une par une.

CE QUE LA REDUCTION DECIDE NE CHANGE PAS : un registre inconnu est refuse,
une fenetre incrementale sans checkpoint est refusee, un export plus ancien
que le checkpoint est signale sans faire reculer l'etat, une observation
rejouee est COMPTE, et les deux artefacts publies gardent la meme forme.
Ce module ne pose aucune politique nouvelle : il nomme les decisions que la
commande prenait deja, pour qu'elles soient testables une par une.

L'organe propose, il ne fait pas autorite : ce module ne LIT aucun etat et
n'ecrit rien ; `debt_ledger.reduce_ledger` reste le seul point d'entree, et
le seul a parler a l'horloge et a la LECTURE (export, baseline, checkpoint).
"""
from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timedelta
from typing import Any, Mapping, Protocol, Sequence


# ---------------------------------------------------------------------------
# 1. LE REFUS -- ce qui interdit de reduire


# ---------------------------------------------------------------------------


@dataclass(frozen=True)


class Refusal:
    """Le motif d'un refus : une raison de contrat, et son detail.

    Le module ne leve rien : il DECIDE, et l'organe fait l'effet (lever son
    `LedgerError`, ne rien ecrire). La raison et le detail sont ceux du
    contrat historique, a l'octet pres.
    """

    reason: str
    detail: str = ""


def unknown_ledger(ledger: str, ledgers: Sequence[str]) -> Refusal | None:
    """Le registre demande existe-t-il ? `None` quand il existe.

    Un registre inconnu ne se reduit pas en un registre vide : le nom
    inconnait est refuse, et le nom refuse est nomme.
    """
    if ledger not in ledgers:
        return Refusal(
            "UNKNOWN_LEDGER",
            f"{ledger!r} not in {'/'.join(ledgers)}",
        )
    return None


def checkpoint_ledger_mismatch(
    prior_snapshot: Mapping[str, Any] | None,
    ledger: str,
) -> Refusal | None:
    """Le checkpoint appartient-il au registre demande ? `None` quand oui.

    Un checkpoint d'un AUTRE registre, plie dans celui-ci, transporterait
    l'etat d'un ledger dans un autre : c'est refuse, et les deux noms sont
    cites.
    """
    if prior_snapshot is None:
        return None
    prior_ledger = prior_snapshot.get("ledger")
    if prior_ledger is not None and prior_ledger != ledger:
        return Refusal(
            "CHECKPOINT_LEDGER_MISMATCH",
            f"prior snapshot ledger={prior_ledger!r} but target is {ledger!r}",
        )
    return None


def missing_checkpoint(window_kind: str, has_checkpoint: bool) -> Refusal | None:
    """Une fenetre INCREMENTALE sans checkpoint : l'etat serait incomplet.

    Fail-CLOSED : un export qui ne porte qu'une queue du journal ne peut
    pas reconstruire l'etat depuis la queue -- il faut le checkpoint qui
    porte deja ce que le journal a condense.
    """
    if window_kind == "incremental" and not has_checkpoint:
        return Refusal(
            "MISSING_CHECKPOINT",
            "an incremental window does not carry the whole journal: the prior "
            "snapshot is mandatory (pass --snapshot, or --window-full if the "
            "export really is complete)",
        )
    return None


# ---------------------------------------------------------------------------
# 2. LA CONFIGURATION -- les defauts, recouverts par la config lue


# ---------------------------------------------------------------------------


def resolve_config(
    default_config: Mapping[str, Any],
    config: Mapping[str, Any] | None,
) -> dict[str, Any]:
    """La configuration effective : les defauts, recouverts par la config.

    Le bloc `ledgers` est FUSIONNE, pas remplace : une config qui ne
    declare qu'un registre ne doit pas effacer le dashboard des autres.
    Les autres cles remplacent la valeur par defaut, cle par cle.
    """
    resolved = dict(default_config)
    if config:
        resolved.update({k: v for k, v in config.items() if k != "ledgers"})
        if isinstance(config.get("ledgers"), dict):
            merged = dict(default_config["ledgers"])
            merged.update(config["ledgers"])
            resolved["ledgers"] = merged
    return resolved


# ---------------------------------------------------------------------------
# 3. CE QUE LE CHECKPOINT APPORTE DEJA


# ---------------------------------------------------------------------------


@dataclass(frozen=True)


class CheckpointFacts:
    """Les trois faits que le checkpoint apporte au fold."""

    consumed_total: int
    observation_ids_recent: list[str]
    newest_observed_at: str | None


def checkpoint_facts(checkpoint: Mapping[str, Any]) -> CheckpointFacts:
    """Les faits du checkpoint : ce qui a ete consomme, la fenetre des
    identifiants a retenir, et l'horodatage le plus recent qu'il porte.

    Le checkpoint est l'etat deja plie : il dit combien d'observations ont
    ete consommees, lesquelles il retient encore (la fenetre des identifiants
    recents), et jusqu'ou il a vu le journal.
    """
    events = checkpoint.get("events", {})
    return CheckpointFacts(
        consumed_total=int(events.get("consumed_total", 0)),
        observation_ids_recent=list(events.get("observation_ids_recent") or []),
        newest_observed_at=events.get("newest_observed_at"),
    )


# ---------------------------------------------------------------------------
# 4. L'ENREGISTREMENT VU PAR LE MODULE -- ce dont il decide


# ---------------------------------------------------------------------------


class RecordLike(Protocol):
    """Ce que le module attend d'un enregistrement.

    Le module ne connait pas la classe `Record` de l'organe : il ne lit que
    les cinq faits dont il DECIDE -- la CLE de la ligne, l'IDENTIFIANT de
    l'observation, l'ACTEUR, l'HORODATAGE et l'IDENTIFIANT du message.
    """

    key: str
    observation_id: str
    actor: str
    observed_at: datetime
    message_id: str | None


def group_by_key(
    records: Sequence[RecordLike],
) -> dict[str, list[RecordLike]]:
    """Les enregistrements, groupes par cle de ligne, dans l'ordre de lecture.

    L'ordre de LECTURE est conserve dans chaque groupe : deux observations
    de la meme ligne se departagent sur leur horodatage, pas sur leur place dans
    le journal.
    """
    groupes: dict[str, list[RecordLike]] = {}
    for record in records:
        groupes.setdefault(record.key, []).append(record)
    return groupes


def fold_order(keys: Sequence[str]) -> list[str]:
    """L'ORDRE des lignes du snapshot : par cle, donc deterministe.

    Deux reductions du meme etat produisent le meme fichier, octet pour
    octet : l'ordre des lignes n'est pas un hasard de dictionnaire.
    """
    return sorted(keys)


def newest_by_key(
    groupes: Mapping[str, Sequence[RecordLike]],
) -> dict[str, datetime]:
    """L'OBSERVATION la plus recente de chaque ligne.

    C'est elle qui date la ligne -- et qui decide de sa peremption.
    """
    return {
        key: max(record.observed_at for record in records)
        for key, records in groupes.items()
    }


def replayed_observations(
    journal: Sequence[RecordLike],
    already_seen: Sequence[str],
) -> int:
    """Combien d'observations du journal ont DEJA ete pliees ?

    Le rejeu n'est pas une erreur : l'identifiant de l'observation est
    stable, donc la meme observation relue se reconnait. Elle est COMPTEE,
    pour que le lecteur du checkpoint voie ce qui a ete rejoue au lieu de
    le decouvrir dans les champs.
    """
    vus = set(already_seen)
    return sum(1 for record in journal if record.observation_id in vus)


def recent_observation_ids(
    journal_ids: Sequence[str],
    checkpoint_ids: Sequence[str],
    limit: int,
) -> list[str]:
    """La FENETRE des identifiants recents : sans doublon, dans l'ordre.

    Le journal passe devant le checkpoint : une observation rejouee garde
    la place qu'elle avait. La fenetre est BORNEE : elle ne peut pas
    grossir sans fin.
    """
    uniques = list(dict.fromkeys(list(journal_ids) + list(checkpoint_ids)))
    return uniques[:limit]


def newest_message_id(journal: Sequence[RecordLike]) -> str | None:
    """L'identifiant du message le plus RECENT qui en porte un.

    Le tri est celui de l'organe (horodatage, acteur, identifiant de
    l'observation) : le message nomme est celui de l'observation la plus
    recente. Un journal dont aucun message ne porte d'identifiant ne
    nomme aucun message.
    """
    for record in sorted(
        journal,
        key=lambda item: (item.observed_at, item.actor, item.observation_id),
        reverse=True,
    ):
        if record.message_id:
            return record.message_id
    return None


# ---------------------------------------------------------------------------
# 5. LE CONTRAT DE FENETRE -- un export perime ne fait pas reculer l'etat


# ---------------------------------------------------------------------------


def checkpoint_ordering_warnings(
    *,
    previous_text: str | None,
    previous_moment: datetime | None,
    export_moment: datetime | None,
    export_text: str | None,
) -> list[str]:
    """Les avertissements du contrat de fenetre, dans l'ordre.

    Un export plus ancien que le checkpoint ne fait PAS reculer l'etat (les
    observations anciennes perdent sur `observed_at`), mais il est signale :
    un export perime doit se voir. Un horodatage de checkpoint illisible ne
    peut rien interdire : il est signale, puis ignore pour l'ordre.

    Sans export, il n'y a rien a comparer : le contrat de fenetre ne parle
    que d'un export qui arrive.
    """
    if not previous_text or export_moment is None:
        return []
    if previous_moment is None:
        return ["checkpoint_newest_unreadable: ignored for ordering"]
    if export_moment < previous_moment:
        return [
            f"export_older_than_checkpoint: newest event {export_text} "
            f"is older than the folded checkpoint {previous_text}; older "
            "observations lose on observed_at and cannot regress state"
        ]
    return []


# ---------------------------------------------------------------------------
# 6. LA PEREMPTION -- une observation trop vieille ne parle plus


# ---------------------------------------------------------------------------


def stale_before(moment: datetime, stale_hours: float) -> datetime:
    """La borne de peremption : avant cet instant, une observation est perimee."""
    return moment - timedelta(hours=stale_hours)


def stale_rows(
    rows: Sequence[Mapping[str, Any]],
    newest_by_key: Mapping[str, datetime],
    stale_before: datetime,
) -> list[dict[str, Any]]:
    """Les lignes, chacune avec son MARQUEUR de peremption.

    Une ligne est perimee quand sa plus recente observation est plus
    vieille que la borne. Une ligne sans observation n'est pas perimee :
    elle n'existe pas.
    """
    marquees: list[dict[str, Any]] = []
    for row in rows:
        marquee = dict(row)
        marquee["stale"] = newest_by_key[row["key"]] < stale_before
        marquees.append(marquee)
    return marquees


# ---------------------------------------------------------------------------
# 7. LE DIGEST D'ETAT -- ce que l'etat compare porte


# ---------------------------------------------------------------------------


def state_digest_payload(rows: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    """L'ENTREE du digest d'etat : la cle, les champs, l'historique.

    Le digest compare deux etats par ce qu'ils AFFIRMENT (les champs
    courants et le statut historique), pas par la maniere dont ils y sont
    parvenus (la provenance, l'historique des champs, les horodatages).
    """
    return [
        {
            "key": row["key"],
            "fields": row["fields"],
            "historical": row["historical"],
        }
        for row in rows
    ]


# ---------------------------------------------------------------------------
# 8. LA FORME PUBLIEE -- le checkpoint et le snapshot


# ---------------------------------------------------------------------------


def checkpoint_window(window: Mapping[str, Any]) -> dict[str, Any]:
    """La section `window` du checkpoint : ce que l'export couvrait."""
    return {
        "kind": window["kind"],
        "archives": window["archives"],
        "messages": window.get("messages", 0),
        "ignored": window.get("ignored", 0),
        "path": window.get("path"),
    }


def checkpoint_events(
    journal: Sequence[RecordLike],
    facts: CheckpointFacts,
    *,
    newest_observed_at: str | None,
    rejected: int,
    limit: int,
) -> dict[str, Any]:
    """La section `events` du checkpoint : ce que le journal a consomme.

    Quatre faits : ce qui a ete consomme (checkpoint + journal), ce qui a
    ete REJOUE (une observation deja pliee qui revient dans le journal),
    ce qui est le plus recent (observation et message), et la fenetre des
    identifiants recents.
    """
    journal_ids = [record.observation_id for record in journal]
    return {
        "consumed_total": facts.consumed_total + len(journal),
        "replayed": replayed_observations(journal, facts.observation_ids_recent),
        "newest_observed_at": newest_observed_at,
        "newest_message_id": newest_message_id(journal),
        "rejected": rejected,
        "observation_ids_recent": recent_observation_ids(
            journal_ids, facts.observation_ids_recent, limit
        ),
    }


def folded_counts(
    baseline_records: Sequence[RecordLike],
    checkpoint_records: Sequence[RecordLike],
    journal_records: Sequence[RecordLike],
) -> dict[str, Any]:
    """La section `folded` du checkpoint : ce que chaque source a folds.

    Le compte est par LIGNE (une cle), pas par observation : ce qui compte,
    c'est l'etat produit, pas le nombre de messages lus.
    """
    return {
        "baseline_rows": len({record.key for record in baseline_records}),
        "checkpoint_rows": len({record.key for record in checkpoint_records}),
        "journal_records": len(journal_records),
    }


def checkpoint_payload(
    *,
    schema: str,
    ledger: str,
    folded_at: str,
    window: Mapping[str, Any],
    events: Mapping[str, Any],
    folded: Mapping[str, Any],
    state_digest: str,
) -> dict[str, Any]:
    """LE CHECKPOINT publie : la forme, a l'octet pres.

    C'est ce fichier que le cycle suivant relit : sa forme fait partie du
    contrat, pas de l'implementation.
    """
    return {
        "schema": schema,
        "ledger": ledger,
        "folded_at": folded_at,
        "window": checkpoint_window(window),
        "events": dict(events),
        "folded": dict(folded),
        "state_digest": state_digest,
    }


def snapshot_payload(
    *,
    schema: str,
    ledger: str,
    workspace: str,
    generated_at: str,
    counts: Mapping[str, Any],
    rows: Sequence[Mapping[str, Any]],
    rejections: Sequence[Mapping[str, Any]],
    warnings: Sequence[str],
    checkpoint: Mapping[str, Any],
) -> dict[str, Any]:
    """LE SNAPSHOT publie : la forme, a l'octet pres.

    Le snapshot est un artefact DERIVE : il se relit d'un cycle a l'autre,
    et un lecteur automat doit pouvoir compter sur ses cles.
    """
    return {
        "schema": schema,
        "ledger": ledger,
        "workspace": workspace,
        "generated_at": generated_at,
        "counts": dict(counts),
        "rows": [dict(row) for row in rows],
        "rejections": [dict(rejection) for rejection in rejections],
        "warnings": list(warnings),
        "checkpoint": dict(checkpoint),
    }
