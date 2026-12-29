#!/usr/bin/env python3
"""La couche de DIAGNOSTIC des worktrees (#26364, tranche T7, troisieme passage).

`scripts/ci/prune_merged_worktrees.py` parle au disque (les worktrees, les
marqueurs `.lane-owner`), a git (`git status`, `git cherry`,
`git merge-base`) et au reseau (`gh`, l'ancre REST des PR). Ce module ne
parle a PERSONNE : il calcule le VERDICT d'un worktree -- la decision, son
motif, et la forme du statut qui la porte -- a partir de faits recus en
parametre.

Ce qui est decide ici
---------------------
* l'ORDRE des predicats du diagnostic -- l'ordre EST le contrat -- et le
  VERDICT de chacun : `SKIP_CURRENT`, `REFUSE`, `REMOVE` ;
* le MOTIF de chaque refus (`protected_branch:main`, `contains_submodules`,
  `unpushed_commits:N`, `uncommitted_source_changes`,
  `untolerated_untracked:N`, `pr_open:#N`, `recent_activity:Xh`,
  `detached_on_main`, `no_pr_match`, `detached_no_match`,
  `no_gh_unverifiable`, `contains_nested_worktree:<chemin>`) ;
* la FENETRE « agent vivant » (#18494) et les MARQUEURS qui la portent
  (`content_on_main`, `content_on_main_by`, `content_preserved_by`) ;
* la FORME du statut rendu (`WorktreeStatus`), une seule construction par
  verdict (`_diagnose_status`) : un champ absent garde sa valeur par
  defaut ;
* le SEUIL qui autorise le retrait archive d'un worktree a PR OUVERTE
  (`max_pr_open_days`) et l'age mesure qui le justifie.
* la GARDE des worktree IMBRIQUES (#35287) -- post-pass PURE sur les
  statuts de la ferme entiere : tout REMOVE dont le chemin contient celui
  d'un autre worktree enregistre devient REFUSE.

Ce qui reste dans l'organe
--------------------------
Les LECTURES : l'etat du worktree (`get_worktree_info`), l'ascendance de
main, le patch-id, la tete locale, la resolution de PR, l'age d'activite,
l'age d'une PR. Elles sont INJECTEES ici (`DiagnoseProbes`) : ce module ne
fait ni `git`, ni `gh`, ni lecture de disque, et un test peut le poser sur
un entrepot de faux qu'il controle.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie et ne touche AUCUN fichier.
`prune_merged_worktrees.diagnose_worktree` reste le seul a parler au monde
(il lit, puis pose les lectures dans l'entrepot), et
`prune_merged_worktrees.main` le seul a decider du code de sortie de la
passe.
"""
from __future__ import annotations

import dataclasses
from typing import Callable, Optional


# --- le statut diagnostique --------------------------------------------------
#
# Le statut est le RENDU du diagnostic : il porte la decision, son motif, et
# les marqueurs qui la justifient. Il est construit ici (et nulle part
# ailleurs) -- l'organe l'importe, il ne le redefinit pas.


@dataclasses.dataclass


class WorktreeStatus:
    """Résultat du diagnostic d'un worktree."""

    path: str
    branch: Optional[str]
    is_current: bool
    pr_state: Optional[str]      # "OPEN" / "MERGED" / "CLOSED" / None
    pr_number: Optional[int]
    pr_url: Optional[str]
    ahead_count: int             # commits non poussés
    has_source_dirty: bool       # untracked bloquant OU tracked modifie
    untracked_paths: list        # chemins untracked (info seulement)
    decision: str                # "REMOVE" / "REFUSE" / "SKIP_CURRENT"
    refusal_reason: Optional[str]
    # Champs #14509 (additifs, compat JSON amont) :
    has_submodules: bool = False          # submodule initialise present
    blocking_untracked: list = dataclasses.field(default_factory=list)
    ignored_extra: list = dataclasses.field(default_factory=list)
    # Champ #29365 (additif) : les gitignores NOYES dans le bruit de cache
    # (`node_modules/`, `.cache/`...), que le rapport ne affiche pas. Ils
    # ne bloquent pas la decision, mais une JONCTION parmi eux est SUIVIE
    # par `git worktree remove` et vide sa cible -- il faut donc les
    # conaitre pour detacher le lien avant le retrait.
    ignored_cache: list = dataclasses.field(default_factory=list)
    # Champ #14195 (additif) : checkout disparu, enregistrement orphelin.
    # Porte la decision REMOVE *et* le passage a `--force` a l'apply.
    dead_registration: bool = False
    # Champ #17771 (additif) : REMOVE motive par contenu deja integre a
    # main (tete ancetre de origin/main), sans PR rattachable.
    content_on_main: bool = False
    # Champ #20067 (additif) : *quelle jambe* a etabli `content_on_main`.
    # "ancestor" = le predicat 5 (#17771, ascendance) ; "patch_id" = le
    # predicat 6 (#20067, `git cherry` per-commit) ; "branch_patch_id" =
    # la jambe elargie (squash multi-commit, reserve Hermes 09/10). Trois
    # preuves differentes, et le rapport doit dire laquelle a tire -- un
    # squash-merge n'est pas une ascendance, et confondre les deux rend
    # la classe `no_pr_match` indiscernable d'une garde qui n'aurait rien
    # franchi.
    content_on_main_by: Optional[str] = None
    # Champ #14195 (additif) : seuil d'age applique a la voie opt-in
    # `detached_optin`. Il voyage avec le statut plutot qu'avec un argument
    # d'apply : la relecture de preuve, au moment du retrait, doit utiliser
    # le SEUIL qui a produit la decision.
    detached_min_age_days: float = 3.0
    # Champ #26805 (additif) : *ou* le contenu est preserve quand la
    # preservation ne vient PAS de main mais de la BRANCHE DISTANTE
    # (predicat 7). "origin_branch" = la branche distante porte exactement
    # la tete locale. Champ jumeau de `content_on_main_by`, et non alias :
    # le contenu n'est PAS sur main dans ce cas, et le pretendre serait
    # faux -- un lecteur qui confond les deux lit une branche distante
    # comme une ascendance de main.
    content_preserved_by: Optional[str] = None
    # Champ #3895 (additif) : lane proprietaire lue dans le marqueur
    # `.lane-owner` a la racine du worktree (None si absent). Attribue les
    # refus pour le rapport -- jamais une autorite de decision.
    lane_owner: Optional[str] = None
    # Champs v1.3 (protocole Maintenance #113, dae338b, arbitrage 19/10) :
    # verrou `git worktree lock`. `locked_reason` = raison brute lue au
    # porcelain (None = pas de verrou, "" = verrou sans raison) ;
    # `lock_class` = "agent" (forme PURE `claude agent agent-<hex> (pid N)`)
    # ou "optout" (raison libre, honoree indefiniment) ou "unclassified"
    # (verrou nu sans raison : REFUSE, F2 de la revue #21503) ; `lock_pid` =
    # pid capture pour un lock d'agent. `dead_lock_unlocked` porte la
    # decision v1.3 : lock d'agent a pid MORT sur un worktree REMOVE-ready --
    # l'apply execute `git worktree unlock` puis `remove` (jamais -f -f).
    locked_reason: Optional[str] = None
    lock_class: Optional[str] = None
    lock_pid: Optional[int] = None
    dead_lock_unlocked: bool = False
    # Champ --max-pr-open-days (additif, #DISK Maintenance 26/11) : worktree a
    # PR OPEN dont l'age (created_at) depasse le seuil -- le retrait est
    # autorise MAIS seulement apres archivage de HEAD (bundle + MANIFEST) dans
    # la quarantaine. `pr_open_archived` porte la decision, `pr_open_age_days`
    # l'age mesure pour le rapport. Sans le seuil (flag non passe), le
    # predicat 3 reste REFUSE comme avant : comportement par defaut inchange.
    pr_open_archived: bool = False
    pr_open_age_days: Optional[int] = None
    # Champ #28755 (additif) : branche sans homonyme `origin/<branche>` ni
    # `@{u}` utile -- `ahead_count` est alors 0 par defaut, non mesure.
    # Porte le fait brut ; le predicat 1ter decide du verdict.
    no_remote_counterpart: bool = False

    def to_dict(self) -> dict:
        return dataclasses.asdict(self)


@dataclasses.dataclass(frozen=True)


class DiagnoseProbes:
    """Les LECTURES que le diagnostic fait sur le monde.

    Chaque champ est une FONCTION : l'organe y pose ses lectures (git,
    disque, reseau) et le module les consomme, sans jamais les faire
    lui-meme. L'entrepot est fige (`frozen=True`) : un diagnostic ne
    change pas ses lectures en cours de route.

    Les lectures sont NOMMEES comme dans l'organe : un test reconnait
    immediatement la lecture qu'il remplace, et le code de diagnostic se lit
    comme celui d'avant l'extraction.
    """

    #: L'etat du worktree : branche, avance, salete, sous-modules,
    #: enregistrement mort, proprietaire de lane.
    get_worktree_info: Callable[[str, str], dict]
    #: HEAD est-il un ancetre de `origin/main` ?
    head_is_ancestor_of_main: Callable[[str], bool]
    #: Le chemin untracke est-il un artefact TOLERE (nettoyable) ?
    is_untracked_artifact: Callable[[str], bool]
    #: La PR de cette branche (resolue par le reseau), ou None.
    lookup_pr_for_branch: Callable[..., Optional[dict]]
    #: La PR de ce HEAD detache (resolue par sujet), ou None.
    lookup_pr_for_detached_head: Callable[[str], Optional[dict]]
    #: Le nom court de la branche distante qui porte exactement HEAD.
    remote_head_for_head: Callable[..., Optional[str]]
    #: Le HEAD detache est-il un ancetre de `origin/main` ?
    detached_head_is_on_main: Callable[[str], bool]
    #: L'age d'activite du worktree, en heures (infini si illisible).
    recent_activity_age_hours: Callable[[str], float]
    #: L'age en jours d'une PR OUVERTE (None si incalculable).
    pr_open_age_days: Callable[[Optional[dict]], Optional[int]]
    #: `git cherry` commit par commit : (moins, plus), ou None si git echoue.
    content_delivered_by_patch_id: Callable[[str], Optional[tuple]]
    #: `git cherry` sur la branche entiere : (moins, plus), ou None.
    content_delivered_by_branch_patch_id: Callable[[str], Optional[tuple]]
    #: Le SHA de HEAD du worktree, ou None si la lecture echoue.
    local_head_sha: Callable[[str], Optional[str]]
    #: Le contenu est-il preserve par la BRANCHE DISTANTE ?
    content_preserved_on_origin_branch: Callable[..., Optional[bool]]


# --- la fabrique de verdict -------------------------------------------------
#
# Une seule construction pour toutes les sorties du diagnostic : la decision,
# son motif, la PR rattachable, et quelques marqueurs additifs.


def _diagnose_status(wt_path: str, info: dict, decision: str,
                     refusal_reason: Optional[str],
                     pr: Optional[dict] = None, carry_artifacts: bool = True,
                     **extra) -> WorktreeStatus:
    """Verdict d'un worktree NON courant, lu dans `info`.

    Une seule construction pour toutes les sorties de `diagnose_worktree`.
    Seuls varient la decision, le motif, la PR rattachable et quelques
    marqueurs additifs. `carry_artifacts=False` reproduit les deux refus
    historiques prononces AVANT la lecture des artefacts : ils ne la portent
    ni les toleres, ni les caches, ni (pour `untolerated_untracked`) les
    sous-modules -- seul le proprietaire de lane y figure.

    La fabrique n'est pas exhaustive : un champ de `WorktreeStatus` absent
    de ce dictionnaire garde sa valeur par defaut. Elle porte les champs
    que `diagnose_worktree` fournit et ceux que ses sorties transmettent
    par `extra` ; un champ ajoute a la classe sans etre passe ici reste
    `None` sans erreur.
    """
    fields = dict(
        path=wt_path,
        branch=info["branch"],
        is_current=False,
        pr_state=pr.get("state") if pr else None,
        pr_number=pr.get("number") if pr else None,
        pr_url=pr.get("url") if pr else None,
        ahead_count=info["ahead_count"],
        has_source_dirty=info["has_source_dirty"],
        untracked_paths=info["untracked"],
        decision=decision,
        refusal_reason=refusal_reason,
        lane_owner=info.get("lane_owner"),
        no_remote_counterpart=info.get("no_remote_counterpart", False),
    )
    if carry_artifacts:
        fields.update(
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
        )
    fields.update(extra)
    return WorktreeStatus(**fields)


# --- les predicats de contenu ------------------------------------------------
#
# La fenetre « agent vivant » (#18494), le verdict d'une PR OUVERTE et la
# jambe patch-id : trois decisions qui se lisent sur des faits mesures par
# l'organe.


def _activity_age_hours(probes: "DiagnoseProbes", wt_path: str) -> float:
    """Age d'activite borne a zero, pour la comparaison a la fenetre.

    `recent_activity_age_hours` est une lecture d'horloge fidele : elle peut
    rendre un age NEGATIF quand le mtime du worktree est posterieur a
    `time.time()` (pas de temps du runner, granularite du systeme de
    fichiers). Comparer un age negatif a la fenetre par une stricte
    inegalite le fait passer pour « recent » : une fenetre de 0 h ne
    desactiveait donc pas la garde, et le retrait etait refuse malgre la
    mesure. On borne ici l'age a zero ; la protection d'un agent vivant
    reste inchangee (fenetre > 0 -> REFUSE).

    Chemin illisible : l'age reste infini (aucune activite prouvable).
    """
    return max(0.0, probes.recent_activity_age_hours(wt_path))


def _preserved_verdict(probes: "DiagnoseProbes", wt_path: str, info: dict,
                       activity_window_h: float,
                       **markers) -> WorktreeStatus:
    """Verdict d'un contenu juge deja preserve (predicats 5 a 7).

    Fenetre « agent vivant » (#18494) : `markers` dit par quelle jambe le
    contenu est preserve ; un marqueur d'activite recent fait REFUSER, sinon
    REMOVE. Meme marqueurs des deux cotes.
    """
    age_h = _activity_age_hours(probes, wt_path)
    if age_h < activity_window_h:
        return _diagnose_status(
            wt_path, info, "REFUSE", f"recent_activity:{age_h:.1f}h", **markers)
    return _diagnose_status(wt_path, info, "REMOVE", None, **markers)


def _pr_open_verdict(probes: "DiagnoseProbes", wt_path: str, info: dict,
                     pr: dict, activity_window_h: float,
                     max_pr_open_days: Optional[int]) -> WorktreeStatus:
    """Predicat 3 : PR OPEN.

    Au-dela du seuil opt-in `max_pr_open_days` le worktree est retirable,
    marque `pr_open_archived` (l'apply archive HEAD avant le retrait), sauf
    agent actif dans la fenetre. Age incalculable ou sans seuil : le REFUSE
    historique.
    """
    age_days = probes.pr_open_age_days(pr)
    if (max_pr_open_days is not None and age_days is not None
            and age_days > max_pr_open_days):
        age_h = _activity_age_hours(probes, wt_path)
        if age_h < activity_window_h:
            return _diagnose_status(
                wt_path, info, "REFUSE", f"recent_activity:{age_h:.1f}h", pr,
                pr_open_age_days=age_days)
        return _diagnose_status(
            wt_path, info, "REMOVE", None, pr,
            pr_open_archived=True, pr_open_age_days=age_days)
    return _diagnose_status(
        wt_path, info, "REFUSE", f"pr_open:#{pr.get('number')}", pr)


def _patch_id_leg(probes: "DiagnoseProbes", wt_path: str) -> Optional[str]:
    """Predicat 6 : jambe qui etablit le contenu sur main par patch-id.

    Fail-CLOSED : il faut un commit a comparer (`minus > 0`) et AUCUN patch
    hors amont (`plus == 0`). La jambe elargie (squash multi-commits, reserve
    Hermes du 09/10) n'est tentee que s'il reste quelque chose a trancher.
    """
    cherry = probes.content_delivered_by_patch_id(wt_path)
    if cherry is not None and cherry[0] > 0 and cherry[1] == 0:
        return "patch_id"
    branch_cherry = probes.content_delivered_by_branch_patch_id(wt_path)
    if (branch_cherry is not None
            and branch_cherry[0] > 0 and branch_cherry[1] == 0):
        return "branch_patch_id"
    return None


# --- le diagnostic -----------------------------------------------------------
#
# L'ordre des predicats EST le contrat : chaque bloc dit pourquoi il se
# trouve la, et laisse la main au suivant.


def diagnose_worktree(wt_path: str, current_path: str,
                      head_sha: Optional[str] = None,
                      activity_window_h: float = 6.0,
                      gh_unavailable_reason: Optional[str] = None,
                      quarantine_submodules: bool = False,
                      max_pr_open_days: Optional[int] = None,
                      include_detached_on_main: bool = False,
                      min_detached_age_days: float = 3.0,
                      *, probes: "DiagnoseProbes") -> WorktreeStatus:
    """Diagnostic complet d'un worktree.

    `head_sha` (fourni par `list_worktrees`, porcelain) sert uniquement a
    la garde oid du cache de verdicts MERGED (#15369) : sans lui, l'etage
    cache est saute, jamais consulte a l'aveugle.

    `activity_window_h` : fenetre de la garde « agent vivant » (#18494),
    appliquee au retrait par contenu deja integre (predicat content_on_main).

    `quarantine_submodules` (#21743) : opt-in. En mode quarantaine, le
    refus `contains_submodules` n'est pas prononce -- le worktree peut etre
    decontamine a l'apply (le `modules/` de son gitdir est deplace en
    quarantaine, ce qui leve le garde de git sans `--force` et sans perte
    d'objets). Le defaut (False) garde le comportement mesure.

    `gh_unavailable_reason` (#21753) : raison de degradation posee par
    main() quand la sonde d'identite gh echoue. Non-None => aucun appel gh
    n'est tente depuis ce diagnostic : la resolution PR rend None (le
    singleton court-circuite aussi), les predicats git-only (ascendance,
    patch-id) decident seuls, et le refus conservateur terminal se nomme
    `no_gh_unverifiable` -- jamais confondu avec « pas de PR ».

    Chaque predicat rend son verdict ou laisse la main au suivant :
    l'ORDRE est le contrat, chaque bloc dit pourquoi il se trouve la.

    `include_detached_on_main` (#14195) : opt-in. Le refus historique
    `detached_on_main` (#17684) reste le defaut ; ce drapeau autorise le
    retrait d'un worktree **detache**, propre, dont le HEAD est un ancetre
    de `origin/main` et dont l'activite recente est plus vieille que
    `min_detached_age_days`. La preuve est **relue au moment du retrait**
    (cf `apply_removal`), et le retrait reste `git worktree remove` sans
    `--force`.

    `probes` est l'entrepot des LECTURES (git, disque, reseau) :
    l'organe les remplit, ce module les consulte et ne les fait jamais
    lui-meme. Elles sont appelees AU MOMENT OU le predicat en a besoin --
    une lecture inutile n'est pas faite.
    """
    info = probes.get_worktree_info(wt_path, current_path)

    def status(decision: str, reason: Optional[str],
               pr: Optional[dict] = None, **extra) -> WorktreeStatus:
        return _diagnose_status(wt_path, info, decision, reason, pr, **extra)

    # Worktree courant : on ne tente JAMAIS de le retirer
    if info["is_current"]:
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=True,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="SKIP_CURRENT",
            refusal_reason="current_worktree_not_removable",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
            no_remote_counterpart=info.get("no_remote_counterpart", False),
        )

    # Branche main : JAMAIS retirer (le worktree de travail principal).
    # Une PR fermee qui pointe sur `main` ne doit pas faire conclure au
    # retrait : main est la branche de travail vivante, pas une feature
    # terminee.
    if info["branch"] in ("main", "master"):
        return status("REFUSE", "protected_branch:main")

    # Sous-modules : git interdit le retrait par construction -> REFUSE sans
    # meme annoncer REMOVE (#14619 point 4).
    #
    # #21743 : en mode QUARANTAINE (opt-in, `--quarantine-submodules`), ce
    # refus n'est pas prononce : le worktree peut etre decontamine (le
    # `modules/` de son gitdir est deplace en quarantaine, ce qui leve le
    # garde de git SANS `--force` et SANS perte d'objets). Les autres
    # predicats continuent de decider : seuls les worktrees MERGED/CLOSED
    # qui passent tous les autres gardes finiront RETIRES, apres
    # decontamination.
    if info.get("has_submodules") and not quarantine_submodules:
        return status("REFUSE", "contains_submodules",
                      has_submodules=True, carry_artifacts=False)

    # Predicat 1 : commits non poussés -> REFUSE, sauf artefact de
    # bookkeeping #20009 : HEAD ancetre de origin/main = aucun commit
    # propre ici, l'« avance » mesure alors l'ecart a un ref tiers
    # (branche soeur @{u} ou homonyme absent), pas du travail non pousse.
    # On laisse le flot trancher (verdict PR, puis predicat content_on_main
    # et sa fenetre d'activite #18494). Fail-CLOSED : ancetre
    # indeterminable -> refus conserve.
    if (
        info["branch"]
        and info["ahead_count"] > 0
        and not probes.head_is_ancestor_of_main(wt_path)
    ):
        return status(
            "REFUSE", f"unpushed_commits:{info['ahead_count']}")

    # Predicat 1bis : enregistrement mort (#14195). DOIT preceder les
    # predicats de salete : un checkout disparu se presente comme des
    # milliers de fichiers tracks supprimes, donc `has_source_dirty`, donc
    # REFUSE -- c'est ce masquage qui laissait 26 enregistrements morts au
    # registre. L'etat PR n'est pas interroge : il n'y a plus d'arbre a
    # proteger, quel que soit le sort de la branche (que `git worktree
    # remove` ne supprime jamais).
    if info.get("dead_registration"):
        return status("REMOVE", None, dead_registration=True)

    # Predicat 2a : source sale (fichier source untracked non tolere, ou
    # tracked modifie) -> REFUSE (#14509 : pouvoir de refus git reel ;
    # #14619 : les toleres sont nettoyables a l'apply et ne comptent plus).
    if info["has_source_dirty"]:
        return status("REFUSE", "uncommitted_source_changes",
                      has_source_dirty=True)

    # Predicat 2b : residu untracked NON tolere -> REFUSE (#14619 point 2).
    # `git worktree remove` sans --force refuse sur TOUT fichier non suivi,
    # tolere ou non : un worktree qui porte un residu hors liste toleree ne
    # pourra jamais etre retire, il ne doit donc pas etre compte removable.
    # Le nettoyage a l'apply (clean_tolerated_artifacts) ne touche que la
    # liste toleree -- ce REFUSE est le complement fail-closed du couple
    # classification/execution.
    untolerated = [
        p for p in info["untracked"] if not probes.is_untracked_artifact(p)
    ]
    if untolerated:
        return status(
            "REFUSE", f"untolerated_untracked:{len(untolerated)}",
            carry_artifacts=False)

    # Resolution PR
    # #21753 : en mode degrade, aucune recherche n'est tentée -- le
    # singleton court-circuite aussi (main() lui a pose la raison), ce
    # garde evite l'appel depuis tout diagnose direct.
    pr = None
    if info["branch"]:
        if gh_unavailable_reason is None:
            pr = probes.lookup_pr_for_branch(info["branch"], head_sha=head_sha)
            if pr is None:
                # #17771 predicat 1 : la branche locale porte un nom different
                # de la tete de PR. On resout la PR par la branche distante qui
                # porte exactement HEAD (upstream explicite, puis tip exact
                # origin/*). Pas de PR de ce cote non plus -> on continue.
                remote_head = probes.remote_head_for_head(
                    wt_path, info["branch"], head_sha)
                if remote_head:
                    pr = probes.lookup_pr_for_branch(remote_head, head_sha=head_sha)
    elif probes.detached_head_is_on_main(wt_path):
        # Extraction de main (demeure d'organe, lecture de review) : aucune
        # PR ne la porte, le critere « PR MERGED » ne s'y applique pas.
        # #14195 (opt-in, decide par le coordinateur) : le refus
        # `detached_on_main` (#17684) reste le comportement PAR DEFAUT. Un
        # drapeau explicite (`--include-detached-on-main`) autorise le
        # retrait d'un worktree detache dont le contenu est deja sur main,
        # a trois conditions mesurees et toutes relues au moment du retrait :
        #   1. HEAD est toujours un ancetre de `origin/main` (le contenu est
        #      deja livre -- rien n'est unique dans le worktree) ;
        #   2. l'activite recente (`.lane-owner`, a defaut mtime du
        #      dossier) est plus vieille que `--min-age-days` : un poste de
        #      pair encore actif n'est pas touche ;
        #   3. l'arbre est propre (les gardes en amont ont deja refuse
        #      edition source et untracked non tolere ; on re-verifie ici).
        # Le retrait reste `git worktree remove` SANS `--force` : git
        # reste le juge en dernier ressort.
        if include_detached_on_main:
            markers = dict(
                content_on_main=True,
                content_on_main_by="detached_optin",
                detached_min_age_days=min_detached_age_days,
            )
            age_h = probes.recent_activity_age_hours(wt_path)
            min_age_h = max(0.0, min_detached_age_days) * 24.0
            if age_h < min_age_h:
                return status(
                    "REFUSE",
                    f"detached_on_main_young:{age_h:.1f}h",
                    **markers,
                )
            if (
                info["has_source_dirty"]
                or info.get("blocking_untracked")
                or info.get("has_submodules")
            ):
                # Les gardes en amont ont deja juge ces trois cas ; on ne
                # les contourne pas : la voie opt-in ne dispense d'aucun
                # garde, elle en ajoute un (l'age).
                return status(
                    "REFUSE",
                    "detached_on_main_dirty",
                    **markers,
                )
            return status("REMOVE", None, **markers)
        return status("REFUSE", "detached_on_main")
    else:
        # #21753 : en mode degrade, la resolution par sujet de HEAD est
        # gh par construction (voie 1 = pr view, voie 2 = pr list) -- on
        # ne la tente meme pas.
        if gh_unavailable_reason is None:
            pr = probes.lookup_pr_for_detached_head(wt_path)
        else:
            pr = None

    pr_state = pr.get("state") if pr else None

    # Predicat 3 : PR OPEN -> REFUSE
    if pr_state == "OPEN":
        # --max-pr-open-days (opt-in, #DISK Maintenance 26/11) : un worktree a
        # PR OPEN dont l'age depasse le seuil est retirable. Les gardes de
        # PROPRETE amont (commits non poussees, source sale, untracked
        # bloquant, sous-modules, worktree courant) ont deja tire AVANT ce
        # point. Le retrait est alors marque `pr_open_archived` : l'apply
        # archive HEAD (bundle + MANIFEST) AVANT `git worktree remove`.
        # Sans le seuil, ou si l'age est incalculable (created_at absent), on
        # garde le REFUSE historique : le defaut ne bouge pas.
        #
        # #18494, fenetre « agent vivant » (reserve Hermes du 26/11) : la
        # liveness n'est PAS un garde de proprete. Une lane en rework
        # travaille plusieurs jours dans le meme worktree de la meme PR
        # -- « PR ancienne + agent actif » est le cas NOMINAL, pas un
        # bord. La fenetre s'applique donc ici comme aux predicats 5 a 7.
        return _pr_open_verdict(probes, wt_path, info, pr, activity_window_h,
                                max_pr_open_days)

    # Predicat 4 : PR MERGED ou CLOSED -> REMOVE. #28755 defaut B : seulement
    # si la tete LOCALE est celle que la PR a livree. `headRefOid` est la
    # tete de la PR au moment de sa resolution ; quand elle est connue et
    # que le HEAD du worktree differe (commits locaux apres le merge, ou
    # rework sur la meme branche), le nom de branche seul ne prouve plus
    # que le contenu est livre : on tombe sur les predicats de contenu
    # (5 ascendance, 6 patch-id, 7 branche distante), fail-closed -- jamais
    # de retrait sur le nom seul. Sans `headRefOid` (forme historique) ou
    # sans lecture locale, le comportement historique est conserve.
    if pr_state in ("MERGED", "CLOSED"):
        pr_head = pr.get("headRefOid")
        if not pr_head:
            # Forme historique sans headRefOid : le comportement historique
            # est conserve, et la lecture de la tete locale serait inutile
            # (le verdict ne depend pas d'elle) -- on ne la fait pas.
            return status("REMOVE", None, pr)
        local_head = head_sha if head_sha else probes.local_head_sha(wt_path)
        if not local_head or local_head == pr_head:
            return status("REMOVE", None, pr)

    # Predicat 5 (#17771) : contenu deja integre a main. Aucune PR
    # rattachable (ni par nom local, ni par tete distante), mais HEAD est
    # un ancetre de origin/main : chaque commit du worktree est deja sur
    # main. Les gardes en amont garantissent deja les deux autres
    # conditions de l'issue -- 0 commit propre non publie (le predicat 1,
    # ou sa garde ancestor-of-main #20009 quand l'avance est un artefact
    # @{u}) et aucune edition source non
    # committee ni untracked non tolere (sinon ``uncommitted_source_changes``
    # / ``untolerated_untracked`` seraient sortis). Le worktree ne porte
    # plus rien que main ne contienne deja.
    #
    # #18494 -- la fenetre « agent vivant ». `content_on_main` est un
    # critere de CONTENU, pas d'ACTIVITE : un agent vivant traverse
    # necessairement un etat « worktree propre + branche sans commit
    # propre » (sa phase de lecture, avant la premiere edition), et un
    # `--apply` dans cette fenetre detruit son plan de travail en cours.
    # Un marqueur d'activite recent (`.lane-owner` ou mtime du dossier)
    # fait donc REFUSER le retrait ; passe la fenetre, plus rien ne le
    # protege -- le refus couvre la phase de travail, pas la conservation.
    if info["branch"] and probes.head_is_ancestor_of_main(wt_path):
        return _preserved_verdict(
            probes, wt_path, info, activity_window_h,
            content_on_main=True, content_on_main_by="ancestor")

    # Predicat 6 (#20067) : contenu deja integre a main **par patch-id**.
    # Le predicat 5 teste l'ascendance ; il est structurellement aveugle au
    # squash-merge suivi de la suppression de la branche -- la tete n'est
    # alors atteignable depuis aucun ref distant, donc sa jambe
    # « tete atteignable » est fausse par construction, quelle que soit la
    # realite du contenu. `git cherry` compare les *patch-id*, ce qui voit
    # ce cas.
    #
    # Fail-CLOSED, et c'est le point : `minus > 0` garantit qu'il y a un
    # commit a comparer (un worktree vide n'ouvre pas le retrait), et
    # `plus == 0` exige que **tous** les patchs soient en amont -- un seul
    # `+` disqualifie. Mesure du 2026-10-09 : 6 franchissent sur 31 refuses
    # de la classe, 25 restent refuses.
    #
    # Meme fenetre « agent vivant » que le predicat 5 (#18494) : le critere
    # est un critere de CONTENU, pas d'ACTIVITE, et un agent vivant
    # traverse necessairement l'etat « worktree propre, branche sans commit
    # propre ». Comme le predicat 5, ce predicat est **branche-only** : un
    # HEAD detache releve de `detached_head_is_on_main` (#17684).
    if info["branch"]:
        leg = _patch_id_leg(probes, wt_path)
        if leg is not None:
            return _preserved_verdict(
                probes, wt_path, info, activity_window_h,
                content_on_main=True, content_on_main_by=leg)

    # Predicat 1ter (#28755 defaut A) : branche sans pendant distant. Sans
    # homonyme `origin/<branche>` ni `@{u}` utile, `ahead_count` est 0 par
    # defaut -- une mesure absente, pas une preuve d'absence de travail
    # non pousse, et le predicat 1 ne peut donc rien juger. Il ne se
    # prononce qu'ICI, apres les preuves qui le precedent : PR MERGED/
    # CLOSED (predicat 4, avec comparaison de tete #28755 B), ascendance
    # (5) et patch-id (6) -- chacune prouve le contenu par un canal
    # independant de la ref distante. Sans aucune d'elles et HEAD non
    # ancetre de origin/main, le worktree porte peut-etre des commits que
    # ni main ni la PR ne contient : REFUSE avec motif nomme, jamais un
    # retrait sur le seul nom de branche. Le placer avant la resolution PR
    # casserait le cas nominal « branche supprimee apres squash-merge »
    # (homonyme absent, PR MERGED presente) -- mesure : 9 tests d'integration
    # hermetiques rouges.
    if (
        info["branch"]
        and info.get("no_remote_counterpart")
        and not probes.head_is_ancestor_of_main(wt_path)
    ):
        return status("REFUSE", "no_remote_counterpart:not_on_main")

    # Predicat 7 (#26805) : contenu deja preserve par la BRANCHE DISTANTE.
    #
    # Une branche entierement poussee, dont le tip distant est exactement la
    # tete locale, n'a plus rien a preserver dans ce worktree :
    # `git worktree remove` ne supprime NI la branche locale NI la branche
    # distante. La classe `no_pr_match` confondait ce cas avec une branche
    # jamais poussee -- la seule copie du travail -- et refusait la
    # premiere a perpetuite (mesure po-2024 : 33 refus `no_pr_match` sur
    # 92 worktrees, dont beaucoup dans ce cas).
    #
    # Fail-CLOSED : les cinq conditions de l'issue (#26805) sont exigees
    # toutes les cinq -- branche sur le distant, tip distant EQUAL a la tete
    # locale, worktree propre (les predicats 2a/2b ont deja rendu REFUSE
    # au-dessus), aucune activite dans la fenetre, et jamais le worktree
    # courant (traite en SKIP_CURRENT plus haut). Une seule condition
    # manquante -> le refus terminal est conserve.
    if info["branch"] and gh_unavailable_reason is None:
        local_head = probes.local_head_sha(wt_path)
        if local_head:
            preserved = probes.content_preserved_on_origin_branch(
                wt_path, info["branch"], local_head, gh_unavailable_reason,
            )
            if preserved is True:
                # Meme fenetre « agent vivant » que les predicats 5 et 6
                # (#18494) : le critere est un critere de CONTENU, pas
                # d'ACTIVITE, et un agent vivant traverse necessairement
                # l'etat « worktree propre, branche sans commit propre ».
                return _preserved_verdict(
                    probes, wt_path, info, activity_window_h,
                    content_preserved_by="origin_branch")

    # Pas de PR trouvee : HEAD detaché sans correspondance, ou branche
    # non pushée qu'on ne peut pas relier. REFUSE conservatrice.
    # #21753 : en mode degrade, ce refus ne dit pas « pas de PR » (non
    # mesure) mais « non verifiable faute de gh » -- la classe
    # no_gh_unverifiable est aggree comme les autres au breakdown.
    if gh_unavailable_reason is not None:
        final_reason = "no_gh_unverifiable"
    else:
        final_reason = "no_pr_match" if info["branch"] else "detached_no_match"
    return status("REFUSE", final_reason, ignored_cache=[])

# --- la garde des worktrees IMBRIQUES (#35287) -------------------------------
#
# Un worktree enregistre peut vivre SOUS le chemin d'un autre -- le cas
# courant est un worktree de cycle cree dans le `.tmp/` (gitignore) d'un
# worktree parent. `git worktree remove <parent>` ne bloque pas sur du
# contenu ignore : il vide le dossier recursivement, l'enfant compris. Le
# verdict REFUSE de l'enfant ne protegeait donc rien.
#
# Mesure du 2026-12-28 (passe de 03:17:02Z) :
#   REMOVED  D:/dev/CoursIA/.tmp/34019-symbolicai          pr=#34867(MERGED)
#   REFUSE   D:/dev/CoursIA/.tmp/34019-symbolicai/.tmp/35056-mgs-tsp
#            reason=pr_open:#35157
# Le dossier de l'enfant a disparu avec celui du parent ; aucune
# quarantaine ne le portait (le contenu ignore n'est pas archive).
#
# La garde est un POST-PASS sur les statuts de la passe : le diagnostic
# d'UN worktree ne voit pas ses voisins, et l'imbrication est une relation
# ENTRE deux chemins de la ferme. Elle est pure (aucune lecture) et
# fail-CLOSED : tout verdict REMOVE dont le chemin contient le chemin d'un
# autre worktree enregistre devient REFUSE, quel que soit le verdict de
# cet autre -- l'enfant part par une passe ulterieure, le parent par
# celle d'apres.

#: Motif de refus d'un worktree qui contient un worktree enregistre. Le
#: detail apres ':' est le chemin relatif de l'enfant sous le parent.
MOTIF_CONTAINS_NESTED_WORKTREE = "contains_nested_worktree"


def _path_segments(path: str) -> list:
    """Segments d'un chemin de worktree, normalises pour la comparaison.

    Separateurs unifies en '/', segments vides et '.' retires, cas
    rabattue. La comparaison est insensible a la casse SUR TOUTE PLATEFORME :
    sous Windows deux chemins qui ne different que par la casse designent le
    meme dossier, et se tromper par exces ne fait qu'un REFUS de plus -- se
    tromper par defaut detruirait l'enfant.
    """
    return [segment.lower()
            for segment in path.replace("\\", "/").split("/")
            if segment not in ("", ".")]


def nested_worktree_relative(parent_path: str,
                             other_path: str) -> Optional[str]:
    """Chemin relatif de `other_path` sous `parent_path`, ou None.

    Rend None quand les deux chemins sont egaux ou quand `other_path` n'est
    pas sous `parent_path`. La comparaison est par SEGMENTS, jamais par
    prefixe de chaine : `C:/ferme/wt` ne contient pas `C:/ferme/wt2`.
    """
    parent = _path_segments(parent_path)
    other = _path_segments(other_path)
    if len(other) <= len(parent):
        return None
    if other[:len(parent)] != parent:
        return None
    return "/".join(other[len(parent):])


def refuse_nested_worktree_parents(statuses: list) -> list:
    """Requalifie en REFUSE tout REMOVE dont le chemin contient un worktree.

    Modifie les statuts EN PLACE et rend la meme liste : l'organe
    l'appelle a la sortie de sa phase 6 (`_diagnose_worktrees`), avant
    toute application. Seuls les verdicts REMOVE sont touches -- un
    worktree deja refuse, ou le worktree courant, garde son motif, qui dit
    mieux pourquoi il est protege.
    """
    for status in statuses:
        if status.decision != "REMOVE":
            continue
        imbriques = sorted(
            relatif
            for autre in statuses if autre is not status
            for relatif in [nested_worktree_relative(status.path, autre.path)]
            if relatif is not None)
        if imbriques:
            status.decision = "REFUSE"
            status.refusal_reason = (
                f"{MOTIF_CONTAINS_NESTED_WORKTREE}:{imbriques[0]}")
    return statuses
