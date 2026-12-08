#!/usr/bin/env python3
"""La couche de DECISION de la purge des worktrees (#26364, tranche T7).

`scripts/ci/prune_merged_worktrees.py` parle au reseau (les lectures `gh`),
au disque (les worktrees, la quarantaine, le cache des verdicts PR), a
l'horloge (l'horodatage du rapport, le nom d'archive) et au journal
(stdout, stderr). Ce module ne parle a aucun des quatre : il calcule des
DECISIONS a partir de donnees recues en parametre, et rend des objets que
l'organe applique ensuite.

Ce qui est decide ici
---------------------
* l'ORDRE de traitement d'une passe `--apply` et la BORNE `--max-removals` :
  quels verdicts REMOVE sont retires, lesquels restent en place ;
* le MOTIF que chaque refus porte (`max-removals-reached:N`,
  `reparse-point-refused:...`, `quarantine-refused:...`,
  `pr-open-archive-refused:...`) et la FORME de l'entree de rapport qui
  l'accompagne ;
* la FRONTIERE entre un REFUS (une decision, exit 0) et une PANNE (exit 2)
  pour la quarantaine ;
* le COMPTE des evenements d'une passe (retraits, echecs, refus par
  classe) et le CODE DE SORTIE qui en decoule ;
* la FORME du rapport JSON et le RENDU TEXTUEL de la passe : la banniere de
  degradation, les lignes par verdict, la ligne de resume, la ventilation
  des refus par classe ;

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et AUCUN verdict de worktree. `prune_merged_worktrees.main`
reste le seul a decider du code de sortie, et `diagnose_worktree` le seul
a decider d'un worktree. Une decision dit CE QUI doit etre fait ; l'organe
qui l'applique reste le seul a parler au reseau, au disque et au journal.

Le recit des incidents -- dates, mesures, jobs -- vit dans
`docs/reference/prune_worktree_decision.md` ; ici restent les invariants et
l'issue qui les a motives.
"""
from __future__ import annotations

import dataclasses
from typing import Any, Optional

# --- les motifs que portent les refus ---------------------------------------
#
# Un motif est ecrit UNE fois. Le rapport JSON le porte dans `stderr`, le
# rendu texte le RELIT (`max-removals-reached:`), et l'exploitant le lit
# dans le journal de la tache planifiee. Deux ecritures du meme motif
# finiraient par diverger -- et le lecteur de la ligne de texte verrait
# un motif que le JSON ne porte pas.

MOTIF_MAX_REMOVALS_REACHED = "max-removals-reached"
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


@dataclasses.dataclass
class ApplyCounters:
    """Les evenements d'une passe `--apply`, comptes par CLASSE.

    Une classe par compteur : le compteur de la quarantaine de
    sous-modules ne porte plus deux registres (reserve Hermes du 26/11),
    et le lien ignore non detachable a le sien.
    """

    removals: int = 0
    errors: int = 0
    quarantine_refusals: int = 0
    archive_refusals: int = 0
    link_refusals: int = 0
    deferred: int = 0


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


# --- le rapport --------------------------------------------------------------


def build_json_report(
    statuses: list,
    *,
    dry_run: bool,
    max_removals: Optional[int],
    gh_unavailable_reason: Optional[str],
    api_stats: dict,
    remote_tip_stats: dict,
    organ: dict,
    locks: list,
    refusal_reasons: dict,
    lane_refusals: dict,
    refused: int,
    apply_results: Optional[list] = None,
    counters: Optional[ApplyCounters] = None,
) -> dict:
    """Le rapport JSON de la passe.

    Les LECTURES (decomptes, verrous, identite, budget API) sont RECUES en
    parametre : ce module ne lit ni le disque ni le reseau. Seule la FORME
    du rapport -- les cles, leur presence, leur ordre -- est decidee ici, et
    elle ne bouge pas : un champ absent se lirait « non mesure ».
    """
    out = {
        "scanned": len(statuses),
        # #127 : un organe qui n'a diagnostique AUCUN worktree (scanned=0)
        # n'atteste PAS une ferme propre -- il est MUET.
        "mute": len(statuses) == 0,
        "removable": sum(1 for s in statuses if s.decision == "REMOVE"),
        "refused": refused,
        "refusal_reasons": refusal_reasons,
        "lane_refusals": lane_refusals,
        "skipped_current": sum(
            1 for s in statuses if s.decision == "SKIP_CURRENT"
        ),
        "dry_run": dry_run,
        # #DISK 28/11 : la borne de la passe --apply (None = pas de
        # borne, comportement inchange). Toujours present.
        "max_removals": max_removals,
        "degraded": gh_unavailable_reason is not None,
        "gh_unavailable_reason": gh_unavailable_reason,
        "api_stats": api_stats,
        # #23330 : budget et effet de la confrontation au tip distant.
        "remote_tip_stats": dict(remote_tip_stats),
        # v1.3 : chemins des worktrees REMOVE-ready dont le lock d'agent a
        # ete reconnu mort. Toujours present, vide si rien.
        "dead_lock_unlocked": [
            s.path for s in statuses if s.dead_lock_unlocked
        ],
        # #14195 : identite du code et de la ferme (additif) + nommage un
        # par un des verrous vus.
        "organ": organ,
        "locks": locks,
        "statuses": [s.to_dict() for s in statuses],
    }
    if not dry_run:
        compte = counters or ApplyCounters()
        out["apply_results"] = apply_results or []
        out["applied"] = compte.removals
        out["apply_errors"] = compte.errors
        out["apply_quarantine_refusals"] = compte.quarantine_refusals
        out["apply_archive_refusals"] = compte.archive_refusals
        # #29365 : retraits refuses pour lien ignore non detachable.
        out["apply_link_refusals"] = compte.link_refusals
        # #DISK 28/11 : nombre de verdicts REMOVE au-dela de la borne
        # --max-removals (deferres, non retires, non des echecs).
        out["max_removals_deferred"] = compte.deferred
    return out


def apply_summary_line(counters: ApplyCounters) -> str:
    """La ligne de compte de la passe `--apply`.

    Elle ne s'allonge que quand une classe a refuse : sans
    `--max-pr-open-days`, sans lien ignore et sans borne, la ligne est
    byte-identique a l'avant.
    """
    ligne = (
        f"applied={counters.removals}  errors={counters.errors}"
        f"  quarantine_refusals={counters.quarantine_refusals}"
    )
    if counters.archive_refusals:
        ligne += f"  archive_refusals={counters.archive_refusals}"
    if counters.link_refusals:
        ligne += f"  link_refusals={counters.link_refusals}"
    if counters.deferred:
        ligne += f"  max_removals_deferred={counters.deferred}"
    return ligne


def organ_identity_line(ident: dict) -> str:
    """La ligne d'identite du code et de la ferme (#14195)."""
    return (
        f"organ: script={ident['script_path']}"
        f" sha256={ident['script_sha256']}"
        f" repo_root={ident['repo_root']}"
        f" at={ident['generated_at']}"
    )


def lock_lines(locks: list) -> list[str]:
    """Les lignes de nommage des verrous vus (#14195).

    Une liste vide = aucun verrou vu : la ligne d'entete n'est alors pas
    emise.
    """
    if not locks:
        return []
    lignes = [f"locks: {len(locks)} verrou(s) vu(s)"]
    for row in locks:
        lignes.append(
            f"  LOCK {row['path']} class={row['lock_class']}"
            f" pid={row['lock_pid']} decision={row['decision']}"
            f" reason={row['refusal_reason']}"
            f" raw={row['reason']}"
        )
    return lignes


def api_stats_line(stats: dict) -> str:
    """La ligne du budget API de la passe (#15369).

    La mesure est un livrable, pas un side-effect silencieux.
    """
    return (
        f"api: cache={stats['cache_hits']} lot={stats['listing_calls']}"
        f" hits_lot={stats['listing_hits']} ancre={stats['anchor_calls']}"
        f" degrade={stats['listing_degraded']}"
    )


def remote_tip_line(stats: dict) -> Optional[str]:
    """La ligne de ce que la confrontation au tip distant a change (#23330).

    `None` quand la confrontation n'a pas eu lieu : la ligne ne s'affiche
    alors pas, comme avant.
    """
    if not stats.get("calls"):
        return None
    return (
        f"tip distant: appels={stats['calls']} ok={stats['ok']}"
        f" absent={stats['absent']} indetermine={stats['unknown']}"
        f" leves_egalite={stats['cleared_equal']}"
        f" leves_ancetre={stats['cleared_ancestor']}"
    )


# --- le rendu texte de la passe ---------------------------------------------
#
# Le rendu est PUR : il lit des statuts et des resultats d'application, et
# rend une chaine. Ni disque, ni reseau, ni horloge, ni journal -- la meme
# entree rend toujours la meme sortie, au caractere pres.
#
# Les fragments de ligne sont nommes un par un -- la branche, la PR, les
# gitignores ignores, le deverrouillage, l'archive, la lane -- pour qu'un
# test les eprouve separement, et pour que la ligne reste lisible.
#
# Les etiquettes font toutes la meme largeur : les chemins des worktrees
# restent alignes d'une ligne a l'autre.

DECISION_REMOVE = "REMOVE"
DECISION_REFUSE = "REFUSE"
DECISION_SKIP_CURRENT = "SKIP_CURRENT"
EVENEMENT_FAILED = "FAILED"
EVENEMENT_DEFERRED = "DEFERRED"


def _etiquette(texte: str, largeur: int) -> str:
    """L'etiquette d'une ligne de statut, completee a une largeur donnee.

    La largeur est celle du contrat de sortie : le rendu texte est lu par
    des tiers, et le journal montre l'alignement des colonnes.
    """
    return texte.ljust(largeur)


# L'etiquette du dry-run porte un caractere de plus que les autres : c'est
# le contrat de sortie d'origine, et le journal le montre.
ETIQUETTE_WOULD_REMOVE = _etiquette("WOULD REMOVE", 13)
ETIQUETTE_REMOVED = _etiquette("REMOVED", 12)
ETIQUETTE_DEFERRED = _etiquette("DEFERRED", 12)
ETIQUETTE_FAILED = _etiquette("FAILED", 12)
ETIQUETTE_REFUSE = _etiquette("REFUSE", 12)
ETIQUETTE_SKIP = _etiquette("SKIP", 12)


def branch_part(status: Any) -> str:
    """Le fragment de branche d'une ligne de statut.

    Une branche nommee, sinon `no_branch` : un worktree sans branche se
    dit, il ne se devine pas.
    """
    return f"branch={status.branch}" if status.branch else "no_branch"


def lane_part(status: Any) -> str:
    """Le fragment d'attribution de lane.

    La lane attribue le refus ; elle ne fait pas autorite.
    """
    return f"  lane={status.lane_owner}" if status.lane_owner else ""


def ignored_part(status: Any) -> str:
    """Le fragment des gitignores ignores.

    Au plus trois liens ignores sont nommes, puis `...` : la ligne reste
    lisible quand le worktree en porte davantage.
    """
    if not status.ignored_extra:
        return ""
    nommes = ", ".join(status.ignored_extra[:3])
    if len(status.ignored_extra) > 3:
        nommes += ", ..."
    return f"  ignored={nommes}"


def pr_part(status: Any) -> str:
    """Le fragment qui dit POURQUOI le worktree est retirable.

    Trois preuves, dans cet ordre : une PR rattachee, le contenu deja
    integre a main -- en disant quelle jambe l'a etabli --, la preservation
    par la branche distante. Elles ne se confondent pas : confondre une
    ascendance et un patch-id fait lire un squash-merge comme une
    ascendance.
    """
    if status.pr_state and status.pr_number:
        return f"pr=#{status.pr_number}({status.pr_state})"
    if status.content_on_main:
        return f"content_on_main({status.content_on_main_by or '?'})"
    if status.content_preserved_by:
        return f"preserved_on_origin({status.content_preserved_by})"
    return ""


def lock_part(status: Any) -> str:
    """Le fragment de deverrouillage.

    Le suffixe de visibilite n'apparait que quand le retrait passera par un
    deverrouillage : un lock d'agent a pid mort.
    """
    if not status.dead_lock_unlocked:
        return ""
    return f"  dead_lock_unlocked(pid={status.lock_pid})"


def archive_part(status: Any) -> str:
    """Le fragment d'archive de la tete.

    Un retrait de ce type depose une archive de la tete : le lecteur doit
    le voir sur la ligne, pas seulement dans le JSON -- c'est ce qui
    distingue un retrait reversible d'une suppression.
    """
    if not status.pr_open_archived:
        return ""
    return f"  archive=pr_open({status.pr_open_age_days}j)"


@dataclasses.dataclass(frozen=True)
class RenderedStatus:
    """La ligne d'un statut, et le compteur que son rendu incremente.

    `counter` vaut None quand la ligne n'incremente aucun compteur
    d'evenement : `FAILED` et `DEFERRED` ne sont pas des verdicts de
    worktree, ce sont des evenements d'application.
    """
    line: str
    counter: Optional[str] = None


def render_remove(
    status: Any,
    *,
    dry_run: bool,
    result: Optional[dict],
) -> RenderedStatus:
    """La ligne d'un verdict de retrait.

    En mode `dry_run`, la ligne dit ce qui SERAIT retire. En mode apply,
    elle dit ce qui a QUITTE le disque (`REMOVED`), ce qui est RESTE en
    place (`DEFERRED`) et ce qui a ECHOUE (`FAILED`) : jamais de
    `REMOVED` pour un retrait qui n'a pas eu lieu.
    """
    branche = branch_part(status)
    pr = pr_part(status)
    ignores = ignored_part(status)
    if dry_run:
        return RenderedStatus(
            f"{ETIQUETTE_WOULD_REMOVE}{status.path}  {branche}  {pr}"
            f"{archive_part(status)}{ignores}{lock_part(status)}".rstrip()
        )
    if result is None or result.get("applied"):
        return RenderedStatus(
            f"{ETIQUETTE_REMOVED}{status.path}  {branche}  {pr}"
            f"{archive_part(status)}{ignores}{lock_part(status)}".rstrip()
        )
    stderr = result.get("stderr") or ""
    if stderr.startswith(MOTIF_MAX_REMOVALS_REACHED + ":"):
        # La borne a laisse ce verdict en place : ni retire ni un echec.
        # `DEFERRED` est une etiquette a part -- le compte FAILED (echec
        # d'application reel) reste propre.
        return RenderedStatus(
            f"{ETIQUETTE_DEFERRED}{status.path}  {branche}  {pr}"
            f"{ignores}  {MOTIF_MAX_REMOVALS_REACHED}",
            counter=EVENEMENT_DEFERRED,
        )
    # Le retrait a echoue : on dit FAILED et la cause.
    cause = result.get("stderr") or "unknown error"
    return RenderedStatus(
        f"{ETIQUETTE_FAILED}{status.path}  {branche}  {pr}"
        f"{ignores}  apply_error={cause[:120]}",
        counter=EVENEMENT_FAILED,
    )


def render_refuse(status: Any) -> RenderedStatus:
    """La ligne d'un verdict de refus.

    La raison est nommee -- c'est elle qui rend le refus actionnable --
    et la lane qui l'attribue est nommee quand elle existe.
    """
    return RenderedStatus(
        f"{ETIQUETTE_REFUSE}{status.path}  {branch_part(status)}"
        f"  reason={status.refusal_reason}"
        f"{lane_part(status)}{ignored_part(status)}"
    )


def render_status(
    status: Any,
    *,
    dry_run: bool,
    applied_by_path: dict,
) -> Optional[RenderedStatus]:
    """La ligne d'un statut, ou None quand le verdict ne se dit pas.

    Un statut dont le verdict n'est ni un retrait, ni un refus, ni le
    worktree courant ne produit aucune ligne : il compte, il ne se dit
    pas.
    """
    if status.decision == DECISION_REMOVE:
        return render_remove(
            status,
            dry_run=dry_run,
            result=applied_by_path.get(status.path),
        )
    if status.decision == DECISION_REFUSE:
        return render_refuse(status)
    if status.decision == DECISION_SKIP_CURRENT:
        return RenderedStatus(
            f"{ETIQUETTE_SKIP}{status.path}  reason=current_worktree"
        )
    return None


def degraded_banner(statuses: list, gh_unavailable_reason: str) -> str:
    """La banniere de degradation, quand la sonde d'identite gh a echoue.

    Une passee degradee ne doit JAMAIS se lire comme un constat de PRs
    ouvertes : la banniere est la premiere ligne, et elle nomme le nombre
    de worktrees concernes.
    """
    concernes = sum(
        1 for s in statuses
        if s.refusal_reason == "no_gh_unverifiable"
    )
    return (
        f"gh unavailable on this seat — PR lookups skipped, "
        f"{concernes} worktrees in degraded mode "
        f"({gh_unavailable_reason})"
    )


def summary_line(counts: dict, total: int) -> str:
    """La ligne de resume de la passe.

    Le terme `deferred` n'apparait que quand la borne a deferre un
    verdict : sans borne, la ligne de resume reste celle d'avant.
    """
    ligne = (
        f"total={total}  "
        f"removable={counts.get(DECISION_REMOVE, 0)}  "
        f"refused={counts.get(DECISION_REFUSE, 0)}  "
        f"failed={counts.get(EVENEMENT_FAILED, 0)}  "
        f"skipped={counts.get(DECISION_SKIP_CURRENT, 0)}"
    )
    if counts.get(EVENEMENT_DEFERRED):
        ligne += f"  deferred={counts[EVENEMENT_DEFERRED]}"
    return ligne


def refusal_classes_line(classes: dict) -> Optional[str]:
    """La ligne de ventilation des refus par classe.

    Elle ne sort que s'il y a des refus a ventiler : sans refus, la ligne
    n'apparait pas.
    """
    if not classes:
        return None
    return "refusals: " + "  ".join(
        f"{cls}={n}" for cls, n in classes.items()
    )


def refusal_reason_breakdown(statuses: list) -> dict:
    """Compte les refus par CLASSE de raison (avant le ':' de detail).

    `unpushed_commits:2` et `untolerated_untracked:3` portent un detail
    variable par worktree ; seule la classe s'agregate. Tri : compte
    decroissant puis cle alphabetique -- rendu texte stable, JSON
    deterministe (un meme etat rend toujours la meme sortie).
    """
    counts: dict = {}
    for s in statuses:
        if s.decision != DECISION_REFUSE or not s.refusal_reason:
            continue
        cls = s.refusal_reason.split(":", 1)[0]
        counts[cls] = counts.get(cls, 0) + 1
    return dict(sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))


def render_text(
    statuses: list,
    dry_run: bool,
    apply_results: Optional[list[dict]] = None,
    gh_unavailable_reason: Optional[str] = None,
) -> str:
    """Le rendu texte canonique de la passe (lisible humain).

    `apply_results` est la liste exacte retournee par l'apply :
    `[{path, branch, pr_number, applied, stderr}, ...]`. En mode apply, on
    imprime `REMOVED` UNIQUEMENT pour les entrees dont `applied` est vrai.
    Si le retrait a echoue (worktree sale par exemple), on imprime
    `FAILED` avec le stderr -- c'est lisible, factuel, et JAMAIS
    mensonger sur ce qui a effectivement quitte le disque.

    Le rendu est PUR : memes entrees, memes octets. L'organe se contente
    d'imprimer la chaine.
    """
    applied_by_path: dict = {}
    if apply_results is not None:
        for r in apply_results:
            applied_by_path[r["path"]] = r

    lines: list[str] = []
    if gh_unavailable_reason is not None:
        lines.append(degraded_banner(statuses, gh_unavailable_reason))

    counts: dict = {
        DECISION_REMOVE: 0,
        DECISION_REFUSE: 0,
        DECISION_SKIP_CURRENT: 0,
        EVENEMENT_FAILED: 0,
        EVENEMENT_DEFERRED: 0,
    }
    for s in statuses:
        counts[s.decision] = counts.get(s.decision, 0) + 1
        rendered = render_status(
            s, dry_run=dry_run, applied_by_path=applied_by_path
        )
        if rendered is None:
            continue
        lines.append(rendered.line)
        if rendered.counter:
            counts[rendered.counter] = counts.get(rendered.counter, 0) + 1

    lines.append("---")
    lines.append(summary_line(counts, len(statuses)))
    classes = refusal_classes_line(refusal_reason_breakdown(statuses))
    if classes is not None:
        lines.append(classes)
    return "\n".join(lines)


# --- la voie de purge de la quarantaine --------------------------------------


def purge_report(ok: bool, message: str, info: Optional[dict], root: str) -> dict:
    """Le rapport JSON de la voie de purge de la quarantaine."""
    return {
        "purge_quarantine": {
            "root": str(root),
            "ok": ok,
            "message": message,
            **(info or {}),
        },
    }


def purge_ok_text(info: Optional[dict], root: str) -> str:
    """La ligne de la voie de purge, en mode texte, quand elle a reussi.

    Les archives de tete de PR OUVERTE survivent a la purge : les taire
    ferait lire « quarantaine videe » alors que la seule copie d'une tete
    non poussee est encore la.
    """
    kept = (info or {}).get("preserved", [])
    kept_part = (
        f", {len(kept)} archive(s) preservee(s) : " + ", ".join(kept)
    ) if kept else ""
    return (
        f"quarantine purgee : {root} "
        f"({len((info or {}).get('removed', []))} entree(s), "
        f"{(info or {}).get('bytes', 0)} octets{kept_part})"
    )


def purge_refused_text(message: str) -> str:
    """La ligne de la voie de purge, en mode texte, quand elle a echoue."""
    return f"ERROR: purge de la quarantaine refusee : {message}"


# --- les messages d'ERREUR de la passe ---------------------------------------


def path_unusable_text(path: str, error: BaseException) -> str:
    """Le message du `--path` qui ne peut pas etre resolu."""
    return f"ERROR: --path inutilisable ({path}): {error}"


def path_outside_repo_text(path: str) -> str:
    """Le message du `--path` qui ne vit dans aucun depot git (Maintenance#64).

    Un `--path` hors de tout depot doit echouer TOUT DE SUITE et
    bruyamment : le repli silencieux sur le repo de ce script faisait
    scanner le wrapper fleet N fois sa ferme d'origine en croyant couvrir
    les autres.
    """
    return (
        f"ERROR: --path hors de tout depot git ({path}) -- "
        f"la cible du scan serait retombee sur le repo de ce "
        f"script (Maintenance#64)"
    )


def diagnose_error_text(path: str, error: BaseException) -> str:
    """Le message d'une panne de diagnostic (pas d'un refus)."""
    return f"ERROR diagnosing {path}: {error}"