#!/usr/bin/env python3
"""La couche de DECISION de la commande `check_pending`, en fonctions PURES.

`scripts/coordination/ledger/debt_ledger.py` garde ce qui parle au monde -- le
disque, le depot git, l'horloge, le journal. Ce module garde ce que la
commande DECIDE :

* la validite de la DEMANDE (un registre que la commande ne sait pas lire,
  une entite absente, une entite que le validateur refuse) ;
* l'ORDRE des gardes de l'outbox (un fichier illisible PRECEDE le compte des
  enveloppes saines) ;
* le ROUTAGE de la source (le cache local, ou la branche dediee) ;
* le VERDICT rendu quand le ref de suivi est lisible mais perime
  (diagnostic nomme, fail-CLOSED) ;
* le REPLI quand la branche dediee est illisible (fail-CLOSED, sauf si la
  branche n'a jamais ete publiee) ;
* le VERDICT rendu quand le cache local ne porte aucun snapshot
  (UNREADABLE ou NO_OBS).

Chaque fonction ici est une fonction de ses arguments : ni reseau, ni
disque, ni horloge implicite, sans `sys.exit` et sans ecriture. Un test les
appelle sur des donnees enregistrees, une par une ; un autre test verifie,
sur l'ARBRE SYNTAXIQUE du module, qu'il ne parle a personne.

CE QUE LA COMMANDE DECIDE NE CHANGE PAS : un registre autre que
`gpu-reservation` est refuse, une entite absente ou mal formee est refusee,
un fichier d'outbox illisible l'emporte sur le compte des enveloppes
saines, la branche dediee reste la source PRIMAIRE, un ref de suivi perime
ne vaut que diagnostic, le cache local ne repond que si la branche n'a
JAMAIS ete publiee, et un registre illisible n'est jamais un device libre
(fail-CLOSED). Ce module ne pose aucune politique nouvelle : il nomme les
decisions que la commande prenait deja, pour qu'elles soient testables une
par une.

L'organe propose, il ne fait pas autorite : ce module ne LIT aucun etat et
n'ecrit rien ; `debt_ledger._cli_check_pending` reste le seul point
d'entree, et le seul a parler au disque, au depot git, a l'horloge et au
journal.

Les VERDICTS sont construits par le module voisin
`scripts/coordination/ledger/debt_ledger_gate.py` : une seule definition, deux
consommateurs (l'organe et ce module). Ce module est donc charge comme ses
freres, depuis `scripts/coordination/` -- le repertoire est deja sur la
`sys.path`, pose par l'organe et par les tests.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Mapping, Sequence

import debt_ledger_gate as gate

# ---------------------------------------------------------------------------
# 1. LE VOCABULAIRE DE LA SOURCE
# ---------------------------------------------------------------------------

#: La source par defaut : la branche dediee d'abord, le cache local en repli.
SOURCE_AUTO = "auto"
#: La source demandee explicitement : la branche dediee, source PRIMAIRE.
SOURCE_GIT = "git"
#: La source demandee explicitement : le cache local, un CACHE jamais une
#: autorite -- c'est le comportement historique, preserve tel quel.
SOURCE_LOCAL = "local"

#: Ce que la commande dit du ref de suivi quand elle n'arrive pas a le lire :
#: il est LA, mais on ne sait pas lequel -- on le nomme, on ne l'invente pas.
UNKNOWN_SHA = "?"


# ---------------------------------------------------------------------------
# 2. LA DEMANDE -- ce que la commande refuse de faire
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Refusal:
    """Le refus de la commande : la ligne a ecrire sur stderr, et son code.

    Le module ne leve rien et n'ecrit rien : il DECIDE (le mot et le code),
    l'organe fait l'effet (ecrire la ligne, rendre le code). Le refus d'usage
    porte 2 : c'est une commande malformee, pas un registre illisible.
    """

    message: str
    exit_code: int = 2


def usage_refusal(ledger: str, supported: str, entity: str | None) -> Refusal | None:
    """La demande est-elle recevable ? `None` quand elle l'est.

    Deux refus, dans cet ORDRE : un registre que la commande ne sait pas
    lire, puis une entite absente. Les deux sont nommes -- un appelant qui
    se trompe doit savoir quoi corriger.
    """
    if ledger != supported:
        return Refusal(
            f"ERROR: check_pending only supports ledger={supported!r}, got {ledger!r}"
        )
    if not entity:
        return Refusal("ERROR: --entity is required (e.g. 'myia-ai-01#gpu2')")
    return None


def entity_refusal(error: Exception) -> Refusal:
    """Une entite que le validateur refuse : le refus nomme.

    L'erreur d'OBSERVATION porte son motif et son detail ; une erreur de FORME
    n'en porte pas : elle est un ECART DE FORME, nomme comme tel. Le module ne
    depend pas de l'organe : il lit la FORME de l'erreur, pas sa classe.
    """
    reason = getattr(error, "reason", None)
    if isinstance(reason, str):
        return Refusal(f"ERROR {reason}: {getattr(error, 'detail', '')}")
    return Refusal(f"ERROR entity_mismatch: {error}")


# ---------------------------------------------------------------------------
# 3. LA GARDE DE L'OUTBOX -- quelle garde parle, et dans quel ORDRE
# ---------------------------------------------------------------------------


def outbox_verdict(
    unreadable: Sequence[Mapping[str, str]],
    count_pending: Callable[[], tuple[int, str | None]],
    spool_dir: str,
) -> gate.GateVerdict | None:
    """La garde de l'outbox qui parle, ou `None` quand l'outbox est sain.

    L'ORDRE est une decision : un fichier ILLISIBLE l'emporte sur le compte
    des enveloppes saines -- le defaut a reparer ne doit pas etre masque par
    un decompte. Les deux gardes precedent toute lecture d'etat : un verdict
    lu d'une source ne voit pas ce qui n'a pas voyage.

    Le COMPTE est demande -- par `count_pending` -- SEULEMENT quand l'outbox
    ne retient aucun fichier illisible : un decompte peut lever sur une
    enveloppe lisible dont l'horodatage ne se lit pas, et ce lever ne doit
    pas masquer le verdict qui nomme le fichier a reparer.

    `None` signifie : l'outbox ne retient rien, la commande peut lire
    l'etat de l'entite.
    """
    if unreadable:
        return gate.unreadable_spool_verdict(unreadable)
    pending, oldest_observed_at = count_pending()
    if pending:
        return gate.unposted_verdict(pending, oldest_observed_at, spool_dir)
    return None


# ---------------------------------------------------------------------------
# 4. LE ROUTAGE DE LA SOURCE
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SnapshotRoute:
    """La lecture du cache local : avec quelle source, et fail-CLOSED ?

    `source` est l'etiquette que la sortie portera ; `fail_closed` dit ce
    que vaut l'ABSENCE de snapshot (UNREADABLE quand True, NO_OBS quand
    False).
    """

    source: str
    fail_closed: bool


def source_is_local(source: str) -> bool:
    """La source demandee est-elle le CACHE local ?

    Le cache local demande explicitement n'est jamais fail-CLOSED : c'est le
    comportement historique (sans snapshot, le verdict est NO_OBS). Tout le
    reste passe par la branche dediee, source PRIMAIRE.
    """
    return source == SOURCE_LOCAL


def local_snapshot_route() -> SnapshotRoute:
    """La source `local` demandee : le cache local, sans fail-CLOSED."""
    return SnapshotRoute(source=SOURCE_LOCAL, fail_closed=False)


# ---------------------------------------------------------------------------
# 5. LA BRANCHE DISTANTE -- ce que la mesure decide
# ---------------------------------------------------------------------------


def no_repo() -> str:
    """Aucun depot git lisible : le motif nomme.

    Le motif est cite tel quel dans le verdict : un appelant doit savoir
    que la source primaire n'a pas repondu, et pourquoi.
    """
    return "aucun depot git lisible (git rev-parse --show-toplevel a echoue)"


def branch_verdict(
    verdict: str,
    reason: str,
    fetch_error: str | None,
    stale_sha: str | None,
) -> gate.GateVerdict:
    """Le ref de suivi est lisible : quel verdict la commande rend-elle ?

    * le fetch a REUSSI : le verdict de l'etat lu, avec sa source (`git`) ;

    * le fetch a ECHOUE : le ref de suivi n'est que le DERNIER ETAT CONNU de
      la branche. Un hold publie depuis par une autre lane y est invisible,
      et ce ref rendrait RELEASED (ou OK_TO_RUN) sur un device deja repris.
      Il est donc lu pour le DIAGNOSTIC -- le verdict qu'il porterait est
      nomme -- mais il n'autorise rien : UNREADABLE, fail-CLOSED.

    `stale_sha` est le SHA du ref de suivi, ou `None` quand il n'a pas pu
    etre lu : le module dit alors `?` plutot que d'inventer un SHA.
    """
    if fetch_error:
        return gate.stale_ref_verdict(
            fetch_error,
            stale_sha if stale_sha is not None else UNKNOWN_SHA,
            verdict,
            reason,
        )
    return gate.evaluated_verdict(verdict, reason, source=SOURCE_GIT)


# ---------------------------------------------------------------------------
# 6. LE REPLI -- la branche dediee est illisible
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Fallback:
    """Ce que la commande fait quand la branche dediee est illisible.

    `verdict` non vide : la commande rend ce verdict et s'arrete (fail-CLOSED,
    ou source primaire demandee). `verdict` vide : la commande replie sur le
    cache local -- `route` nomme alors la source du repli et dit si
    l'absence de snapshot vaut UNREADABLE ou NO_OBS.
    """

    verdict: gate.GateVerdict | None = None
    route: SnapshotRoute | None = None


def fallback(
    source: str,
    unavailable: str,
    remote_state: str,
    remote: str,
    branch: str,
) -> Fallback:
    """La branche dediee est illisible : que decide la commande ?

    * source `git` demandee : UNREADABLE, nomme -- la source primaire a ete
      demandee, elle n'a pas repondu ;

    * source `auto` et la branche EXISTE (elle peut porter le hold d'une
      autre machine) ou son etat est INCONNUE (le remote est injoignable) :
      UNREADABLE, fail-CLOSED -- un cache anterieur ne repond pas a la
      place de la source primaire, c'est le double-reservation exact que
      cette commande existe pour empecher ;

    * source `auto` et la branche n'a JAMAIS ete publiee : le cache local
      peut repondre (rien n'a jamais ete publie, donc le cache ne peut pas
      manquer un hold), en mode fail-CLOSED -- sans snapshot, le verdict est
      UNREADABLE, pas NO_OBS.
    """
    if source == SOURCE_GIT:
        return Fallback(verdict=gate.source_git_unavailable_verdict(unavailable))
    if remote_state != gate.REMOTE_ABSENT:
        return Fallback(
            verdict=gate.remote_state_unreadable_verdict(
                unavailable, remote, branch, remote_state
            )
        )
    return Fallback(
        route=SnapshotRoute(
            source=gate.local_fallback_source(remote, branch),
            fail_closed=True,
        )
    )


# ---------------------------------------------------------------------------
# 7. LE CACHE LOCAL -- quand il ne porte aucun snapshot
# ---------------------------------------------------------------------------


def missing_snapshot(
    snapshot_path: str,
    source: str,
    fail_closed: bool,
) -> gate.GateVerdict:
    """Le cache local ne porte aucun snapshot : quel verdict ?

    * fail-CLOSED (le repli `auto`) : UNREADABLE -- sans source lisible,
      le verdict nomme l'indisponibilite au lieu de rendre l'entite libre ;

    * source `local` demandee explicitement : NO_OBS -- le comportement
      historique, preserve tel quel.
    """
    verdict = gate.VERDICT_UNREADABLE if fail_closed else "NO_OBS"
    return gate.evaluated_verdict(
        verdict, f"no snapshot at {snapshot_path}", source=source
    )
