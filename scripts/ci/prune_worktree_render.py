#!/usr/bin/env python3
"""La couche de RENDU de la purge des worktrees (#26364, tranche T7).

`scripts/ci/prune_merged_worktrees.py` parle au réseau (les lectures `gh`),
au disque (les worktrees, la quarantaine, le cache des verdicts PR), à
l'horloge (l'horodatage du rapport, le nom d'archive) et au journal
(stdout, stderr). Ce module ne parle à aucun des quatre : il reçoit des
DONNÉES DÉJÀ CALCULÉES et rend du texte ou du JSON.

Ce qui est rendu ici
--------------------
* la FORME du rapport JSON de la passe (les clés, leur présence, leur
  ordre) ;
* le RENDU TEXTUEL de la passe (la bannière de dégradation, les lignes par
  verdict, la ligne de résumé, la ventilation des refus par classe) ;
* les LIGNES du rapport (le compte de la passe, l'identité du code et de la
  ferme, le nommage des verrous, le budget API, la confrontation au tip
  distant) ;
* le RENDU de la voie de purge de la quarantaine ;
* les MESSAGES d'ERREUR que l'organe dit à l'opérateur.

Ce qui reste dans l'organe de décision
--------------------------------------
`scripts/ci/prune_worktree_decision.py` garde ce qui se DÉCIDE : l'ORDRE
de traitement d'une passe `--apply` et la BORNE `--max-removals`, les
MOTIFS de refus que le rapport porte, la FORME des entrées de rapport, la
FRONTIÈRE entre un REFUS (une décision, exit 0) et une PANNE (exit 2), le
COMPTE des événements de la passe et le CODE DE SORTIE qui en découle.

Une décision dit CE QUI doit être fait ; l'organe qui l'applique reste le
seul à parler au réseau, au disque et au journal. Ce module ne rend AUCUN
code de sortie et AUCUN verdict de worktree.

La frontière est un CONTRAT, pas une intention : elle est vérifiée sur
l'ARBRE SYNTAXTIQUE de ce fichier par
`scripts/tests/test_prune_worktree_render.py` -- aucun import d'I/O, de
réseau ou d'horloge, aucun appel d'I/O, aucun import de l'organe.
L'équivalence avec l'organe d'AVANT est prouvée hors dépôt par le harnais
`/workspace/eq_t7_78/harnais.py` (comparaison au caractère près du texte
rendu et du rapport JSON).
"""

from __future__ import annotations

import dataclasses
from typing import Any, Optional


# --- le vocabulaire que le rendu relit ---------------------------------------
#
# Un motif est écrit UNE fois. Le rapport JSON le porte dans `stderr`, le
# rendu texte le RELIT (`max-removals-reached:`), et l'exploitant le lit
# dans le journal de la tâche planifiée. Deux écritures du même motif
# finiraient par diverger -- et le lecteur de la ligne de texte verrait
# un motif que le JSON ne porte pas.
#
# Le motif que le RENDU relit est donc écrit là où il est relu : ici. Les
# autres motifs ne sont que PORTÉS par le rapport, ils restent dans le
# module de décision qui les produit.

MOTIF_MAX_REMOVALS_REACHED = "max-removals-reached"


# --- la forme du compte d'evenements -----------------------------------------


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


# --- le rapport JSON et ses lignes -----------------------------------------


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
