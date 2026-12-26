#!/usr/bin/env python3
"""La couche de DECISION de la purge des worktrees (#26364, tranche T7).

`scripts/ci/prune_merged_worktrees.py` parle au réseau (les lectures `gh`),
au disque (les worktrees, la quarantaine, le cache des verdicts PR), à
l'horloge (l'horodatage du rapport, le nom d'archive) et au journal
(stdout, stderr). Ce module ne parle à aucun des quatre : il calcule des
DECISIONS à partir de données reçues en paramètre, et rend les objets que
l'organe applique ensuite.

Ce qui est décidé ici
---------------------
* l'ORDRE de traitement d'une passe `--apply` et la BORNE `--max-removals` :
  quels verdicts REMOVE sont retirés, lesquels restent en place ;
* le MOTIF que chaque refus porte (`reparse-point-refused:...`,
  `quarantine-refused:...`, `pr-open-archive-refused:...`) et la FORME de
  l'entrée de rapport qui l'accompagne ;
* la FRONTIÈRE entre un REFUS (une décision, exit 0) et une PANNE (exit 2)
  pour la quarantaine ;
* le COMPTE des événements d'une passe (retraits, échecs, refus par classe)
  et le CODE DE SORTIE qui en découle.

Ce qui est rendu ailleurs
-------------------------
La FORME du rapport JSON et le RENDU TEXTUEL de la passe sont sortis dans
`scripts/ci/prune_worktree_render.py` : un module pur, qui reçoit des
données déjà calculées et rend du texte ou du JSON. Ce module garde les
noms publics du rendu pour les appelants d'AVANT -- l'organe
`prune_merged_worktrees.py` appelle `prune_decision.render_text(...)` --
et les délègue au module qui les porte.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code
de sortie et AUCUN verdict de worktree. `prune_merged_worktrees.main`
reste le seul à décider du code de sortie, et `diagnose_worktree` le seul
à décider d'un worktree. Une décision dit CE QUI doit être fait ; l'organe
qui l'applique reste le seul à parler au réseau, au disque et au journal.

Le récit des incidents -- dates, mesures, jobs -- vit dans
`docs/reference/prune_worktree_decision.md` ; ici restent les invariants et
l'issue qui les a motivés.
"""

from __future__ import annotations

import dataclasses
from typing import Any, Optional

# #26364 (tranche T7) : le RENDU est un module à part entière
# (`scripts/ci/prune_worktree_render.py`, pur : ni réseau, ni disque, ni
# horloge, ni journal). Ce module garde les noms publics du rendu pour les
# appelants d'AVANT et les délègue au module qui les porte.
import prune_worktree_render as pwr

#: Les NOMS du rendu que l'organe et les tests d'AVANT appellent par
#: `prune_decision.<nom>` : ils ne changent pas d'une ligne.
build_json_report = pwr.build_json_report
apply_summary_line = pwr.apply_summary_line
organ_identity_line = pwr.organ_identity_line
lock_lines = pwr.lock_lines
api_stats_line = pwr.api_stats_line
remote_tip_line = pwr.remote_tip_line
render_text = pwr.render_text
refusal_reason_breakdown = pwr.refusal_reason_breakdown
purge_report = pwr.purge_report
purge_ok_text = pwr.purge_ok_text
purge_refused_text = pwr.purge_refused_text
path_unusable_text = pwr.path_unusable_text
path_outside_repo_text = pwr.path_outside_repo_text
diagnose_error_text = pwr.diagnose_error_text


# --- les motifs que portent les refus ---------------------------------------
#
# Un motif est écrit UNE fois. Le rapport JSON le porte dans `stderr`, le
# rendu texte le RELIT (`max-removals-reached:`), et l'exploitant le lit
# dans le journal de la tâche planifiée. Deux écritures du même motif
# finiraient par diverger -- et le lecteur de la ligne de texte verrait
# un motif que le JSON ne porte pas.
#
# Le motif que le RENDU relit est donc écrit là où il est relu : dans
# `prune_worktree_render.py`. Les motifs qui ne sont que PORTÉS par le
# rapport restent ici, dans le module qui les produit.

MOTIF_MAX_REMOVALS_REACHED = pwr.MOTIF_MAX_REMOVALS_REACHED
MOTIF_REPARSE_POINT_REFUSED = "reparse-point-refused"
MOTIF_QUARANTINE_REFUSED = "quarantine-refused"
MOTIF_PR_OPEN_ARCHIVE_REFUSED = "pr-open-archive-refused"

# Les deux motifs de quarantaine qui sortent en 2 (une PANNE de l'organe)
# et non en 0 (une DECISION de l'organe) :
#   * `quarantine-restore-failed` -- la restauration a echoue, l'etat est
#     incoherent (les objets sont en quarantaine, le worktree n'est pas
#     decontamine) ;
#   * `decontamination-failed` -- le marqueur n'a pas pu quitter le
#     worktree : l'objet de l'organe a echoue en cours de route, il ne doit
#     pas se deguiser en decision.
# Tout autre refus de quarantaine est une decision : le retrait est annule,
# le worktree reste en place, la passe est verte.
MOTIFS_QUARANTINE_FATALS = (
    "quarantine-restore-failed",
    "decontamination-failed",
)

# --- les signaux de la passe muete -------------------------------------------
#
# Un organe qui n'a diagnostique AUCUN worktree (scanned=0) n'atteste pas
# une ferme propre : il est MUET. Le flag rend un silence (`scanned=0`,
# stdout vide, rc=0) discriminable d'une passe propre (#127). Les deux
# surfaces -- stdout et stderr -- disent la meme chose, avec les memes
# mots.

TEXTE_MUTE_STDOUT = (
    "scanned=0  (aucun worktree diagnostique -- passage muet, "
    "pas propre ; voir aussi MUTE sur stderr, #127)"
)
TEXTE_MUTE_STDERR = (
    "MUTE: aucun worktree diagnostique (scanned=0) -- ce rapport "
    "n'atteste pas une ferme propre ; le passage est silencieux, "
    "pas propre (#127)."
)


# --- le plan de la passe `--apply` ------------------------------------------


ACTION_REMOVE = "remove"
ACTION_DEFER = "defer"


@dataclasses.dataclass(frozen=True)
class PlannedWorktree:
    """Ce que la passe `--apply` doit faire d'un worktree, dans l'ordre du rapport.

    `status` : le statut diagnostique (l'organe le fournit, il n'est pas
    recopie ici) ; `action` : `remove` ou `defer` ; `reason` : le motif que
    l'entree de rapport porte quand l'action n'est pas un retrait.
    """

    status: Any
    action: str
    reason: Optional[str] = None


def max_removals_reason(max_removals: int) -> str:
    """Le motif que porte un verdict REMOVE que la borne a laisse en place.

    La forme est lue par le rendu texte (`max-removals-reached:`) : elle ne
    peut pas changer sans que les deux surfaces soient changees ensemble.
    """
    return f"{MOTIF_MAX_REMOVALS_REACHED}:{max_removals}"


def plan_apply(
    statuses: list, max_removals: Optional[int] = None
) -> list[PlannedWorktree]:
    """L'ordre de traitement d'une passe `--apply`, et la borne `--max-removals`.

    Les N premiers verdicts REMOVE -- dans l'ordre du RAPPORT, pas dans
    l'ordre du disque -- sont retires ; les suivants restent en place,
    signes `max-removals-reached:N` (ils ne sont ni nettoyes ni retires).
    Sans borne (`None`), le comportement est celui d'avant : tous les
    verdicts REMOVE sont retires.

    Les statuts qui ne sont pas REMOVE ne sont pas planifies : ils ne
    produisent aucune entree de rapport d'application. Un REFUSE est un
    VERDICT, pas un evenement d'application.
    """
    plan: list[PlannedWorktree] = []
    retires = 0
    for status in statuses:
        if getattr(status, "decision", None) != "REMOVE":
            continue
        if max_removals is not None and retires >= max_removals:
            plan.append(PlannedWorktree(
                status,
                ACTION_DEFER,
                max_removals_reason(max_removals),
            ))
            continue
        retires += 1
        plan.append(PlannedWorktree(status, ACTION_REMOVE))
    return plan


# --- les entrees de rapport d'application -----------------------------------


def deferred_result(status: Any, max_removals: int) -> dict:
    """L'entree de rapport d'un verdict REMOVE que la borne a laisse en place."""
    return {
        "path": status.path,
        "branch": status.branch,
        "pr_number": status.pr_number,
        "applied": False,
        "stderr": max_removals_reason(max_removals),
        "cleaned_artifacts": [],
        "quarantine": None,
        "pr_open_archive": None,
    }


def link_refusal_result(status: Any, motif: str) -> dict:
    """L'entree de rapport d'un retrait refuse pour un lien ignore non detachable.

    La cible du lien n'a pas pu etre detachee, ou n'etait pas intacte : le
    retrait est REFUSE (fail-closed, motif nomme), le worktree reste sur
    disque.
    """
    return {
        "path": status.path,
        "branch": status.branch,
        "pr_number": status.pr_number,
        "applied": False,
        "stderr": f"{MOTIF_REPARSE_POINT_REFUSED}:{motif}",
        "cleaned_artifacts": [],
        "quarantine": None,
        "pr_open_archive": None,
    }


def quarantine_refusal_result(
    status: Any,
    cleaned: list,
    quarantine_info: Optional[dict],
    message: str,
) -> dict:
    """L'entree de rapport d'un retrait annule par un refus de quarantaine.

    Le `modules/` du gitdir du worktree n'a pas pu etre deplace en
    quarantaine : le retrait n'a pas lieu (on ne retire jamais un worktree
    dont les objets seraient perdus). Le motif porte le message brut, et
    l'absence d'information de quarantaine porte l'erreur -- un champ
    absent se lirait « non mesure ».
    """
    return {
        "path": status.path,
        "branch": status.branch,
        "pr_number": status.pr_number,
        "applied": False,
        "stderr": f"{MOTIF_QUARANTINE_REFUSED}:{message}",
        "cleaned_artifacts": cleaned,
        "quarantine": quarantine_info or {"error": message},
        "pr_open_archive": None,
    }


def archive_refusal_result(
    status: Any,
    cleaned: list,
    quarantine_info: Optional[dict],
    archive_info: dict,
) -> dict:
    """L'entree de rapport d'un retrait annule par un refus d'archivage.

    Un worktree a PR OPEN expiree n'est retirable QUE son HEAD ait d'abord
    ete archive (bundle + MANIFEST). Un echec d'archivage annule le
    retrait : c'est une decision de l'organe, avec son propre decompte.
    """
    return {
        "path": status.path,
        "branch": status.branch,
        "pr_number": status.pr_number,
        "applied": False,
        "stderr": f"{MOTIF_PR_OPEN_ARCHIVE_REFUSED}:{archive_info['reason']}",
        "cleaned_artifacts": cleaned,
        "quarantine": quarantine_info,
        "pr_open_archive": archive_info,
    }


def removal_result(
    status: Any,
    applied: bool,
    stderr: str,
    cleaned: list,
    quarantine_info: Optional[dict],
    archive_info: Optional[dict],
    liens: list,
) -> dict:
    """L'entree de rapport d'un retrait tente (reussi ou echoue).

    `liens_detaches` n'est porte que par cette entree : les refus
    n'ont pas de lien a detacher, et un champ absent se lirait « non
    mesure » -- d'ou son absence explicite plutot qu'une liste vide.
    """
    return {
        "path": status.path,
        "branch": status.branch,
        "pr_number": status.pr_number,
        "applied": applied,
        "stderr": stderr,
        "cleaned_artifacts": cleaned,
        "quarantine": quarantine_info,
        "pr_open_archive": archive_info,
        "liens_detaches": liens,
    }


# --- le compte des evenements d'une passe -----------------------------------

OUTCOME_REMOVED = "removed"
OUTCOME_APPLY_ERROR = "apply_error"
OUTCOME_DEFERRED = "deferred"
OUTCOME_LINK_REFUSED = "link_refused"
OUTCOME_QUARANTINE_REFUSED = "quarantine_refused"
OUTCOME_QUARANTINE_FATAL = "quarantine_fatal"
OUTCOME_ARCHIVE_REFUSED = "archive_refused"


# La FORME du compte -- les six champs que le rapport projette -- vit dans
# le module de rendu : c'est lui qui les lit. Le COMPTE, lui, est décidé
# ici (voir `count_outcomes`).
ApplyCounters = pwr.ApplyCounters




def quarantine_refusal_is_fatal(message: str) -> bool:
    """Un refus de quarantaine est-il une PANNE (exit 2) ou une DECISION (exit 0)?

    La restauration ratee et la decontamination ratee sont des pannes : elles
    laissent un etat incoherent, ou l'objet de l'organe a echoue en cours de
    route. Tout autre refus annule le retrait et laisse le worktree en
    place : c'est une decision, pas une panne.
    """
    return message.startswith(MOTIFS_QUARANTINE_FATALS)


def count_outcomes(outcomes: list) -> ApplyCounters:
    """Le compte des evenements d'une passe, par classe.

    Les issues d'evenement sont NOMMEES ici : une seule definition par
    classe, pour que le compteur du rapport et le code de sortie ne
    puissent pas diverger du motif que le rapport porte.
    """
    counters = ApplyCounters()
    for outcome in outcomes:
        if outcome == OUTCOME_REMOVED:
            counters.removals += 1
        elif outcome == OUTCOME_APPLY_ERROR:
            counters.errors += 1
        elif outcome == OUTCOME_DEFERRED:
            counters.deferred += 1
        elif outcome == OUTCOME_LINK_REFUSED:
            counters.link_refusals += 1
        elif outcome == OUTCOME_QUARANTINE_REFUSED:
            counters.quarantine_refusals += 1
        elif outcome == OUTCOME_QUARANTINE_FATAL:
            counters.errors += 1
        elif outcome == OUTCOME_ARCHIVE_REFUSED:
            counters.archive_refusals += 1
        else:
            raise ValueError(f"issue d'application inconnue : {outcome}")
    return counters


def exit_code(counters: ApplyCounters) -> int:
    """Le code de sortie de la passe.

    Un REFUS est une decision de l'outil, pas une panne : la tache
    planifiee reste verte (LastResult 0) quand la passe s'est deroulee.
    Seules les pannes d'application sortent en 2 : le retrait a echoue, ou
    la quarantaine a laisse un etat incoherent.
    """
    return 2 if counters.errors > 0 else 0
