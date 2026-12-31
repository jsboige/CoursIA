#!/usr/bin/env python3
"""L'IDENTITE DE CARTE d'une reservation GPU (#35490).

Le registre de reservation nomme une machine et un **emplacement**
(`<machine>#gpu<n>`). L'emplacement n'est pas une carte : deux enumerations
divergent des qu'une carte est perdue, rendue, ou echangee (le 30/12/2026, la
visite de 09:00Z sur la machine `myia-ai-01` a echange deux cartes -- les
index ont change, les UUID non). Une reservation qui ne nomme qu'un
emplacement designe donc, a cet instant, un **emplacement** et pas la carte
qui s'y trouve : le registre peut promettre une carte que le job n'occupe
pas.

Ce module porte la correction, en deux morceaux :

1. **LE TRANSPORT** -- l'identite de la carte voyage avec la reservation, dans
   le champ libre `workload`, sous la forme `<charge> carte=<UUID>`. Ce champ
   est choisi VOLONTAIREMENT : c'est un champ que TOUTES les versions de
   l'organe savent lire. Un champ dedie (`fields.gpu_card`) aurait rendu la
   ligne **ILLISIBLE** aux outils de la flotte anterieurs -- ils refusent un
   champ inconnu (`unknown_field`) et la ligne entiere disparait de leur
   reduction. Une reservation invisible vaut PIRE qu'une reservation designee
   par convention : l'invisibilite ouvre le double lancement, la convention
   ne le fait pas. La convention est donc documentee, testee, et lisible par
   un humain sur le tableau de bord.

2. **LA RESOLUTION fail-CLOSED** -- quand un appelant demande une carte, la
   reservation vivante doit designer CETTE carte. Si elle en designe une
   autre, la reservation ne vaut plus rien : elle ne se redeplace pas
   silencieusement sur l'emplacement. Le verdict devient `HOLD` et nomme les
   deux cartes. Une reservation qui ne designe aucune carte (les reservations
   anterieures a ce protocole) ne prouve rien non plus : elle ne contredit
   pas la carte demandee, elle ne la confirme pas -- le verdict reste ce
   qu'il etait, et la prise suivante capture l'identite.

L'EVALUATION de la gate (`evaluate_gpu_pending`) est JOINTE a ce module : elle
decide de l'etat d'une reservation, donc de ce qu'elle designe. Elle a ete
extraite de `scripts/coordination/ledger/debt_ledger.py` (meme geste que
#26364 T7) pour que l'organe -- epingle par le cliquet de taille -- n'ait pas
a grossir pour porter cette correction.

Chaque fonction ici est une fonction de ses arguments : ni reseau, ni
disque, ni horloge implicite, sans `sys.exit` et sans ecriture. Un test le
verifie sur l'ARBRE SYNTAXTIQUE du module, temoin negatif a l'appui.

L'organe propose, il ne fait pas autorite : ce module ne LIT aucun etat
externe et n'ecrit rien ; `debt_ledger.evaluate_gpu_pending` reste le point
d'entree public (il est re-exporte), et `debt_ledger.py` reste le seul a
parler du disque, du depot git, de l'horloge et du journal.
"""
from __future__ import annotations

from typing import Any

import debt_ledger_parsing as parsing
import debt_ledger_prerun as prerun


# ---------------------------------------------------------------------------
# 1. LE VOCABULAIRE DE LA CARTE
# ---------------------------------------------------------------------------

#: Le jeton qui porte l'identite dans le champ libre `workload`.
CARTE_JETON = "carte="

#: Les trois verdicts de la confrontation d'identites.
CARTE_MATCH = "MATCH"
CARTE_MISMATCH = "MISMATCH"
CARTE_INDETERMINEE = "INDETERMINEE"


# ---------------------------------------------------------------------------
# 2. LE TRANSPORT -- l'identite voyage avec la reservation
# ---------------------------------------------------------------------------

def _sans_carte(workload: str) -> str:
    """Le texte du champ `workload`, jeton de carte retire."""
    morceaux = [m for m in workload.split() if not m.startswith(CARTE_JETON)]
    return " ".join(morceaux)


def workload_avec_carte(workload: str | None, carte: str | None) -> str:
    """Le champ `workload` qui porte l'identite de la carte designee.

    Le jeton est POSITIONNE une seule fois : un `workload` qui en porte deja
    un est remplace, pas double (une reservation renouvellee ne doit pas
    empiler les identites). Sans carte, le texte est rendu tel quel -- une
    reservation sans identite reste lisible par les versions anterieures.
    """
    base = _sans_carte((workload or "").strip())
    if not carte:
        return base
    return f"{base} {CARTE_JETON}{carte}".strip()


def carte_dans_workload(workload: str | None) -> str | None:
    """L'identite de la carte designee par une observation, ou ``None``.

    Le DERNIER jeton gagne : c'est lui qui a ete ecrit le plus recemment dans
    le texte. Un jeton vide est traite comme absent -- une reservation ne
    designe pas une carte sans nom.
    """
    if not workload:
        return None
    for mot in reversed(workload.split()):
        if mot.startswith(CARTE_JETON):
            valeur = mot[len(CARTE_JETON):].strip()
            return valeur or None
    return None


# ---------------------------------------------------------------------------
# 3. LA RESOLUTION fail-CLOSED
# ---------------------------------------------------------------------------

def confronter_carte(designee: str | None, demandee: str | None) -> tuple[str, str]:
    """Confronte la carte designee par une reservation et la carte demandee.

    Rend ``(verdict, raison)`` :

    * ``MATCH`` -- la reservation designe bien la carte demandee ;
    * ``MISMATCH`` -- elle en designe une autre : la reservation ne vaut plus
      rien, elle ne se deplace pas sur l'emplacement ;
    * ``INDETERMINEE`` -- l'une des deux identites manque : rien n'est
      prouve, dans un sens ni dans l'autre.
    """
    if not designee:
        return (CARTE_INDETERMINEE, "la reservation ne designe aucune carte")
    if not demandee:
        return (CARTE_INDETERMINEE, "aucune carte demandee")
    if designee == demandee:
        return (CARTE_MATCH, f"la reservation designe la carte {designee}")
    return (
        CARTE_MISMATCH,
        f"la reservation designe la carte {designee}, la carte demandee est "
        f"{demandee} : la reservation ne suit pas l'emplacement",
    )


# ---------------------------------------------------------------------------
# 4. L'EVALUATION DE LA GATE -- deplacee de l'organe (#35490)
# ---------------------------------------------------------------------------

def evaluate_gpu_pending(
    records: list,
    entity: dict,
    now,
    my_lane,
    *,
    announcements: list | None = None,
    carte_demandee: str | None = None,
):
    """Return (verdict, reason) for a gpu-reservation entity.

    The verdict is one of GPU_PENDING_VERDICTS; the reason is a one-line
    human-readable explanation that names the dominant input (e.g. the
    holder, the expected_end, or the absence of a record).

    The function is pure -- no IO, no clock, no shared state -- so a test
    or a pre-launch gate can call it with a fixed `now` and a list of
    records read from the snapshot. Callers that want to walk the
    fold-from-snapshot first use ``records_from_snapshot``.

    `my_lane` may be None: in that case, a `held` record is always reported
    as HOLD (no ownership can be proven), and OK_TO_RUN is never returned.
    This is the safe default for a caller that is not yet sure it owns the
    device. Likewise, a `held` record WITHOUT a holder is HOLD for every
    caller: nobody can prove it owns that window.

    OK_TO_RUN also requires the window to have been announced PRE-RUN
    (#32537): a `held` published after the launch it announces is HOLD.
    `announcements` carries the published observations when `records` is a
    merged view (snapshot rows); it defaults to `records`.

    `carte_demandee` (#35490) est l'identite de la carte que l'appelant va
    reellement occuper. Si la reservation vivante designe une AUTRE carte,
    le verdict est HOLD : une reservation qui ne suit pas l'emplacement ne
    vaut plus rien. Une reservation qui ne designe aucune carte ne prouve
    rien et ne contredit rien : le verdict reste ce qu'il etait.
    """
    # Filter records to this entity, newest observed_at first.
    matching = []
    for record in records:
        record_entity = record.entity
        if record_entity.get("machine") != entity.get("machine"):
            continue
        if str(record_entity.get("gpu_index")) != str(entity.get("gpu_index")):
            continue
        matching.append(record)
    matching.sort(key=lambda r: r.observed_at, reverse=True)

    if not matching:
        return ("NO_OBS", f"no record for {entity.get('machine')}#gpu{entity.get('gpu_index')}")

    latest = matching[0]
    fields = latest.fields
    state = fields.get("state")
    holder = fields.get("holder")
    started_at_raw = fields.get("started_at")
    expected_end_raw = fields.get("expected_end")

    if state == "released":
        return ("RELEASED", f"last state=released at {latest.observed_at.isoformat()} by {holder}")

    if state == "stale":
        return ("STALE", f"last state=stale at {latest.observed_at.isoformat()} by {holder}")

    if state != "held":
        return ("HOLD", f"unknown state={state!r} at {latest.observed_at.isoformat()}")

    # state == "held" -- ownership FIRST, then the window.
    #
    # OK_TO_RUN is reserved to the holder: it needs a NAMED caller and a
    # named holder equal to it. The former predicate (`my_lane is not None
    # and holder is not None and holder != my_lane`) let both unnamed cases
    # fall through to the window checks and end in OK_TO_RUN -- a caller
    # that did not say who it was was admitted onto a device held by another
    # lane, against the contract stated above (PR #22755, Hermes finding 1).
    if my_lane is None:
        return (
            "HOLD",
            f"held by {holder} at {latest.observed_at.isoformat()} -- no calling "
            "lane given (--my-lane): ownership cannot be proven, never OK_TO_RUN",
        )
    if holder != my_lane:
        return ("HOLD", f"held by {holder} (not {my_lane}) at {latest.observed_at.isoformat()}")

    # L'IDENTITE DE CARTE (#35490) : avant la fenetre, parce qu'une reservation
    # qui ne designe pas la carte demandee ne vaut plus rien -- son occupation
    # est une autre carte, meme si la fenetre est ouverte et le tenant le
    # meme. C'est le fail-CLOSED de la resolution : pas de deplacement
    # silencieux de l'emplacement vers la carte.
    if carte_demandee:
        designee = carte_dans_workload(fields.get("workload"))
        confrontation, raison = confronter_carte(designee, carte_demandee)
        if confrontation == CARTE_MISMATCH:
            return (
                "HOLD",
                f"held by {holder}, CARTE_INDISPONIBLE: {raison} "
                f"(held at {latest.observed_at.isoformat()})",
            )

    if started_at_raw is not None:
        try:
            started_at = parsing.parse_utc_timestamp(started_at_raw, where="started_at")
        except parsing.ObservationError as exc:
            return ("HOLD", f"unparseable started_at={started_at_raw!r}: {exc.detail}")
        if now < started_at:
            return ("HOLD", f"held by {holder}, window starts at {started_at.isoformat()}")

    if expected_end_raw is not None:
        try:
            expected_end = parsing.parse_utc_timestamp(expected_end_raw, where="expected_end")
        except parsing.ObservationError as exc:
            return ("HOLD", f"unparseable expected_end={expected_end_raw!r}: {exc.detail}")
        if now > expected_end:
            return ("STALE", f"held by {holder}, expected_end {expected_end.isoformat()} passed")

    # Derniere garde, et la seule qui ne remplace QUE `OK_TO_RUN` : tous les
    # autres verdicts sont deja rendus, une annonce tardive ne les change pas.
    late = prerun.late_reservation(
        [r for r in announcements or [] if r.key == latest.key] or matching
    )
    if late is not None:
        return ("HOLD", f"held by {holder}, PRE_RUN_HOLD: {late}")

    return ("OK_TO_RUN", f"held by {holder} (= calling lane), now={now.isoformat()}")
