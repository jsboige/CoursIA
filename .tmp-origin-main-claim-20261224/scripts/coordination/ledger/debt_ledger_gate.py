#!/usr/bin/env python3
"""Le coeur de decision de la gate GPU (`check_pending`), en fonctions PURES.

`scripts/coordination/ledger/debt_ledger.py` garde ce qui parle au monde -- le
disque, le depot git, l'horloge. Ce module garde ce qui se DECIDE : chaque
fonction ici est une fonction de ses arguments, sans appel reseau, sans acces
disque, sans horloge implicite, sans `sys.exit` et sans ecriture. Un test les
appelle sur des donnees enregistrees, une par une.

Ce que la gate LIT ne change pas : la source primaire reste la branche dediee
`ops/gpu-ledger`, le snapshot local reste un CACHE, et un registre illisible
reste un registre illisible. Ce module ne pose aucune politique nouvelle : il
nomme les decisions que la commande prenait deja, pour qu'elles soient
testables une par une -- et pour qu'un lecteur n'ait pas a relire 260 lignes
de branches pour savoir ce que la gate Decide.

LE CONTRAT DE LA COMMANDE EST IMMOBILE : memes arguments, memes codes de
sortie, meme verdict, meme forme de sortie (la ligne de verdict, la ligne
`source=`, et l'objet JSON). Les fonctions de rendu (`render_json`,
`render_text`) reproduisent la forme exacte de la sortie historique, cle par
cle et dans le meme ordre.
"""
from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# 1. VOCABULAIRE -- les verdicts de la gate et leurs codes de sortie
# ---------------------------------------------------------------------------

#: Verdict rendu par la gate ELLE-MEME, avant toute lecture de l'etat.
#: UNREADABLE_SPOOL : un fichier de l'outbox est illisible ; il peut porter une
#: reservation, donc le ledger est illisible, pas libre.
#: UNPOSTED : l'outbox porte des observations qui n'ont jamais atteint le
#: registre ; un verdict reduit d'un snapshot ne voit pas ce qui n'a pas voyag.
VERDICT_UNREADABLE_SPOOL = "UNREADABLE_SPOOL"
VERDICT_UNPOSTED = "UNPOSTED"
VERDICT_UNREADABLE = "UNREADABLE"

#: Les verdicts rendus par l'EVALUATION d'un etat lu (snapshot ou branche).
GPU_PENDING_VERDICTS: tuple[str, ...] = (
    "OK_TO_RUN",
    "NO_OBS",
    "HOLD",
    "RELEASED",
    "STALE",
)

#: Les trois verdicts que la gate rend elle-meme.
GPU_GATE_VERDICTS: tuple[str, ...] = (
    VERDICT_UNREADABLE_SPOOL,
    VERDICT_UNPOSTED,
    VERDICT_UNREADABLE,
)

#: Code de sortie par verdict -- source unique, reprise telle quelle par le
#: tableau de ``docs/coordination/gpu-reservation.md``. Un verdict qui refuse
#: porte 1, un etat perime porte 2 (l'appelant decide), un verdict neutre 0.
GPU_VERDICT_EXIT_CODES: dict[str, int] = {
    "OK_TO_RUN": 0,
    "NO_OBS": 0,
    "RELEASED": 0,
    "HOLD": 1,
    VERDICT_UNREADABLE_SPOOL: 1,
    VERDICT_UNPOSTED: 1,
    VERDICT_UNREADABLE: 1,
    "STALE": 2,
}

# ---------------------------------------------------------------------------
# 2. LE VERDICT RENDU
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GateVerdict:
    """Ce que la gate rend : un verdict, son motif, sa source, son code.

    ``source`` vaut ``None`` pour le seul verdict qui n'a pas de source a
    nommer (le spool illisible) : l'absence est un fait du contrat de sortie,
    pas une valeur manquante.

    ``pending`` ne vaut que pour ``UNPOSTED`` : c'est le compte du backlog que
    le verdict nomme, et que la sortie JSON porte.

    ``extra`` porte les cles de DIAGNOSTIC ajoutees a la sortie JSON (jamais
    un second verdict : le champ ``verdict`` reste le seul que l'appelant lit).
    """

    verdict: str
    reason: str
    source: str | None = None
    pending: int | None = None
    extra: Mapping[str, Any] = field(default_factory=dict)

    @property
    def exit_code(self) -> int:
        """Le code de sortie du verdict -- table unique, jamais une copie."""
        return GPU_VERDICT_EXIT_CODES.get(self.verdict, 0)


def evaluated_verdict(
    verdict: str,
    reason: str,
    *,
    source: str | None = None,
    extra: Mapping[str, Any] | None = None,
) -> GateVerdict:
    """Le verdict rendu par l'EVALUATION d'un etat lu, avec sa source.

    ``extra`` n'ajoute que du DIAGNOSTIC a la sortie JSON ; le champ
    ``verdict`` reste le seul que l'appelant lit.
    """
    return GateVerdict(
        verdict=verdict,
        reason=reason,
        source=source,
        extra=dict(extra or {}),
    )


def render_json(verdict: GateVerdict, entity: str, now: str) -> str:
    """La sortie JSON de la gate : une ligne, toujours la meme forme.

    L'ordre des cles est celui du contrat historique -- ``verdict``,
    ``reason``, ``entity``, puis les cles de diagnostic (``pending``),
    ``now``, ``source``, puis les diagnostics supplementaires (``extra``).
    """
    payload: dict[str, Any] = {
        "verdict": verdict.verdict,
        "reason": verdict.reason,
        "entity": entity,
    }
    if verdict.pending is not None:
        payload["pending"] = verdict.pending
    payload["now"] = now
    if verdict.source is not None:
        payload["source"] = verdict.source
    if verdict.extra:
        payload.update(verdict.extra)
    return json.dumps(payload)


def render_text(verdict: GateVerdict, entity: str) -> str:
    """La sortie texte de la gate : le verdict, puis sa source si elle existe."""
    lines = [f"{verdict.verdict}  {entity}  {verdict.reason}"]
    if verdict.source is not None:
        lines.append(f"source={verdict.source}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 3. LES GARDES DE L'OUTBOX -- avant toute lecture d'etat
# ---------------------------------------------------------------------------


def unreadable_spool_verdict(
    unreadable: Sequence[Mapping[str, str]],
) -> GateVerdict:
    """Un fichier de l'outbox illisible : la gate REFUSE, et nomme chaque fichier.

    Ce verdict PRECEDE ``UNPOSTED`` : le defaut a reparer ne doit pas etre
    masque par le decompte des enveloppes saines.
    """
    reason = "; ".join(f"{item['path']} ({item['reason']})" for item in unreadable)
    return GateVerdict(verdict=VERDICT_UNREADABLE_SPOOL, reason=reason)


def unposted_verdict(
    pending: int,
    oldest_observed_at: str | None,
    spool_dir: str,
) -> GateVerdict:
    """Une observation qui n'a jamais atteint le registre : aucun verdict n'est fiable.

    Une observation encore dans l'outbox local n'a pas voyage : un verdict
    reduit de n'importe quelle source en est aveugle, et deux lanes se
    lanceraient sur le meme device. Le gate nomme donc l'etat au lieu de
    repondre autour de lui.
    """
    reason = (
        f"{pending} observation(s) still pending in {spool_dir} "
        f"(oldest {oldest_observed_at or 'unknown'}) -- post them "
        "(debt_ledger.py flush, or publish --git --emit) before trusting any verdict"
    )
    return GateVerdict(
        verdict=VERDICT_UNPOSTED,
        reason=reason,
        source="local (outbox non vide)",
        pending=pending,
    )


# ---------------------------------------------------------------------------
# 4. L'ETAT DE LA BRANCHE DISTANTE
# ---------------------------------------------------------------------------

#: La branche dediee n'existe pas sur le remote : rien n'a jamais ete publie.
REMOTE_ABSENT = "absent"
#: La branche dediee existe sur le remote : elle peut porter le hold d'une
#: autre machine.
REMOTE_EXISTS = "exists"
#: Le remote est injoignable : on ne peut rien affirmer.
REMOTE_UNKNOWN = "unknown"


def remote_state(returncode: int, out: str) -> str:
    """L'etat de la branche dediee cote remote, par le CODE DE SORTIE.

    Jamais par le TEXTE de stderr : il est localise, et sa formulation
    distingue "ref absent" de "reseau coupe" par une phrase, pas par un code.

    * ``absent``  -- le remote a repondu et la liste est vide : la branche
      n'a jamais ete publiee, donc aucun hold n'existe ailleurs ;
    * ``exists``  -- le remote a repondu et la liste nomme la branche ;
    * ``unknown`` -- le remote est injoignable : on ne peut rien affirmer.
    """
    if returncode != 0:
        return REMOTE_UNKNOWN
    return REMOTE_EXISTS if out.strip() else REMOTE_ABSENT


def branch_unavailable_message(
    fetch_error: str | None,
    remote: str,
    branch: str,
) -> str:
    """Pourquoi la branche dediee n'a pas pu etre lue."""
    return fetch_error or f"branche {remote}/{branch} absente"


def local_fallback_source(remote: str, branch: str) -> str:
    """La source nommee quand le repli sur le cache local est permis.

    Le repli n'est permis que si la branche n'a JAMAIS ete publiee : le
    cache ne peut alors pas manquer un hold.
    """
    return f"local (branche {remote}/{branch} absente)"


# ---------------------------------------------------------------------------
# 5. LES VERDICTS D'INDISPONIBILITE -- fail-CLOSED
# ---------------------------------------------------------------------------


def unusable_target_verdict(unavailable: str) -> GateVerdict:
    """La cible de publication est inutilisable : la source PRIMAIRE est illisible.

    Le repli "auto" sur le cache local exige de pouvoir affirmer que la
    branche n'a JAMAIS ete publiee -- ce qu'une cible mal configuree
    interdit. Fail-CLOSED : un device ne se libere pas parce que la cible de
    reference est mal configuree.
    """
    return GateVerdict(
        verdict=VERDICT_UNREADABLE,
        reason=f"cible de publication inutilisable : {unavailable}",
        source=f"git (cible inutilisable : {unavailable})",
    )


def stale_ref_verdict(
    fetch_error: str,
    stale_sha: str,
    verdict: str,
    reason: str,
) -> GateVerdict:
    """Le fetch a echoue : le ref de suivi n'est que le DERNIER ETAT CONNU.

    Un hold publie depuis par une autre lane y est invisible, et ce ref
    rendrait RELEASED (ou OK_TO_RUN) sur un device deja repris. Le ref est
    donc lu pour le DIAGNOSTIC -- le verdict qu'il porterait est nomme --
    mais il n'autorise rien : UNREADABLE, fail-CLOSED, comme une branche
    illisible.
    """
    return GateVerdict(
        verdict=VERDICT_UNREADABLE,
        reason=(
            f"fetch impossible : {fetch_error} ; le dernier ref local "
            f"({stale_sha}) dirait {verdict} ({reason}) -- lecture "
            "PERIMEE, diagnostic seulement : elle n'autorise aucun "
            "lancement (fail-CLOSED)"
        ),
        source=(
            f"git (fetch impossible : {fetch_error} ; dernier ref "
            "local lu pour diagnostic seulement)"
        ),
        extra={"stale_ref": {"sha": stale_sha, "verdict": verdict, "reason": reason}},
    )


def source_git_unavailable_verdict(unavailable: str) -> GateVerdict:
    """``--source git`` demande, source indisponible : UNREADABLE, nomme."""
    return GateVerdict(
        verdict=VERDICT_UNREADABLE,
        reason=f"source git indisponible : {unavailable}",
        source=f"git (indisponible : {unavailable})",
    )


def remote_state_unreadable_verdict(
    unavailable: str,
    remote: str,
    branch: str,
    state: str,
) -> GateVerdict:
    """La branche existe, ou son etat est inconnu : le cache ne repond pas.

    Un cache anterieur ne repond pas a la place de la source primaire : si
    la branche existe (elle porte peut-etre le hold d'une autre machine) ou
    si le remote est injoignable (on ne peut rien affirmer), le verdict est
    UNREADABLE -- fail-CLOSED.
    """
    return GateVerdict(
        verdict=VERDICT_UNREADABLE,
        reason=(
            f"git indisponible : {unavailable} ; la branche "
            f"{remote}/{branch} "
            + ("EXISTE" if state == REMOTE_EXISTS else "est INCONNUE")
            + " : elle peut porter le hold d'une autre machine, que le cache "
            "local (anterieur) ne montre pas. Fail-CLOSED."
        ),
        source=f"git (indisponible : {unavailable})",
    )
