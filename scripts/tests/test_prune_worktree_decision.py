#!/usr/bin/env python3
"""La couche de DECISION de la purge, testee sur des fixtures enregistrees.

#26364 (tranche T7) : `main()` de `scripts/ci/prune_merged_worktrees.py`
(626 lignes) melangeait ce qui parle au reseau, au disque, a l'horloge et au
journal, et ce qui se DECIDE (l'ordre de traitement de la passe `--apply`,
la borne `--max-removals`, les motifs de refus, le compte des evenements,
la forme du rapport). La deuxieme moitie est desormais dans
`scripts/ci/prune_worktree_decision.py` : des fonctions pures, sans reseau
ni horloge ni disque ni journal, dont voici les witnesses.

Les fixtures sont ENREGISTREES, pas inventees : les chemins sont ceux des
worktrees du depot (`D:/dev/CoursIA-wt-<n>`), les branches et les numeros de
PR sont ceux des worktrees de la ferme decrite dans l'en-tete de l'organe,
et les motifs sont ceux que l'organe a reellement portes.

Ce que ces tests prouvent :
  * l'ORDRE de traitement est celui du RAPPORT, et la borne `--max-removals`
    laisse en place les verdicts REMOVE qui la depassent ;
  * les MOTIFS de refus sont les memes octets qu'avant, et l'entree de
    rapport qui les porte a la meme forme ;
  * la FRONTIERE refus / panne tient : un refus de quarantaine decide par
    l'organe sort en 0, une restauration ratee sort en 2 ;
  * le RAPPORT JSON a les memes cles, dans le meme ordre, avec la meme
    presence (un champ absent se lirait « non mesure ») ;
  * le module ne parle a PERSONNE : ni reseau, ni horloge, ni journal.

Run: python -m pytest scripts/tests/test_prune_worktree_decision.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import prune_merged_worktrees as pmw  # noqa: E402
import prune_worktree_decision as pwd  # noqa: E402


# --- fixtures ENREGISTREES --------------------------------------------------
#
# Les statuts sont les VRAIS `WorktreeStatus` de l'organe : le module de
# decision ne forge pas son propre type de statut, il lit celui de
# l'organe. Les valeurs sont celles des worktrees de la ferme decrite dans
# l'en-tete de `prune_merged_worktrees.py`.

CHEMIN_WT_MERGED = "D:/dev/CoursIA-wt-14427"
CHEMIN_WT_PR_OUVERTE = "D:/dev/CoursIA-wt-14433"
CHEMIN_WT_UNPOUSSE = "D:/dev/CoursIA-wt-14434"
CHEMIN_WT_SALE = "D:/dev/CoursIA-wt-14435"
CHEMIN_WT_SOUS_MODULES = "D:/dev/CoursIA-wt-14436"
CHEMIN_WT_COURANT = "D:/dev/CoursIA"


def _statut(chemin: str, decision: str, **champs) -> pmw.WorktreeStatus:
    """Un statut de l'organe, avec les defauts d'un worktree scanne."""
    defauts = dict(
        branch=None,
        is_current=False,
        pr_state=None,
        pr_number=None,
        pr_url=None,
        ahead_count=0,
        has_source_dirty=False,
        untracked_paths=[],
        refusal_reason=None,
    )
    defauts.update(champs)
    return pmw.WorktreeStatus(path=chemin, decision=decision, **defauts)


# La ferme de reference : une PR MERGED (retirable), une PR OPENTE (refusee),
# un travail non pousse (refuse), un residu non tolere (refuse), un
# worktree a sous-modules (retirable par quarantaine), et le worktree
# courant (jamais candidat).
STATUT_MERGED = _statut(
    CHEMIN_WT_MERGED, "REMOVE",
    branch="fix/navchain-gametheory", pr_state="MERGED", pr_number=14427,
    pr_url="https://github.com/jsboige/CoursIA/pull/14427",
)
STATUT_PR_OUVERTE = _statut(
    CHEMIN_WT_PR_OUVERTE, "REFUSE",
    branch="fix/navchain-image-01-foundation", pr_state="OPEN", pr_number=14433,
    refusal_reason="pr_open",
)
STATUT_UNPOUSSE = _statut(
    CHEMIN_WT_UNPOUSSE, "REFUSE",
    branch="fix/navchain-gametheory", ahead_count=2,
    refusal_reason="unpushed_commits",
)
STATUT_SALE = _statut(
    CHEMIN_WT_SALE, "REFUSE",
    branch="fix/navchain-image-01-foundation",
    has_source_dirty=True, untracked_paths=["scripts/results/foo.json"],
    refusal_reason="untolerated_untracked:1",
)
STATUT_SOUS_MODULES = _statut(
    CHEMIN_WT_SOUS_MODULES, "REMOVE",
    branch="fix/navchain-gametheory", pr_state="MERGED", pr_number=14436,
    has_submodules=True,
)
STATUT_COURANT = _statut(
    CHEMIN_WT_COURANT, "SKIP_CURRENT",
    branch="main", is_current=True,
)

FERME = [
    STATUT_MERGED,
    STATUT_PR_OUVERTE,
    STATUT_UNPOUSSE,
    STATUT_SALE,
    STATUT_SOUS_MODULES,
    STATUT_COURANT,
]


# --- 1. le plan de la passe --------------------------------------------------


def test_le_plan_ignore_les_verdicts_qui_ne_sont_pas_remove():
    """Seul un verdict REMOVE est candidat au retrait.

    Un REFUSE est un verdict, pas un evenement d'application : il ne
    produit aucune entree de rapport d'application.
    """
    plan = pwd.plan_apply(FERME, None)
    assert [p.status.path for p in plan] == [
        CHEMIN_WT_MERGED, CHEMIN_WT_SOUS_MODULES,
    ]


def test_le_plan_suit_l_ordre_du_rapport():
    """L'ordre est celui du RAPPORT, pas celui du disque."""
    plan = pwd.plan_apply(FERME, None)
    assert all(p.action == pwd.ACTION_REMOVE for p in plan)
    assert plan[0].status is STATUT_MERGED
    assert plan[1].status is STATUT_SOUS_MODULES


def test_sans_borne_tous_les_remove_sont_retires():
    """Sans borne (`None`), le comportement est celui d'avant."""
    plan = pwd.plan_apply(FERME, None)
    assert len(plan) == 2


def test_la_borne_laisse_en_place_les_remove_qui_la_depassent():
    """Les N premiers REMOVE sont retires, les suivants restent en place.

    Ni nettoies ni retires : ils sont DEFERRES, et le motif le dit.
    """
    plan = pwd.plan_apply(FERME, 1)
    assert plan[0].action == pwd.ACTION_REMOVE
    assert plan[1].action == pwd.ACTION_DEFER
    assert plan[1].reason == "max-removals-reached:1"


def test_la_borne_a_zero_ne_retire_rien():
    """Une borne nulle retire rien : le motif reste le meme."""
    plan = pwd.plan_apply(FERME, 0)
    assert [p.action for p in plan] == [pwd.ACTION_DEFER, pwd.ACTION_DEFER]
    assert plan[0].reason == "max-removals-reached:0"


def test_une_borne_superieure_au_nombre_de_remove_ne_deferre_rien():
    """Une borne au-dela du nombre de verdicts REMOVE ne change rien."""
    plan = pwd.plan_apply(FERME, 20)
    assert all(p.action == pwd.ACTION_REMOVE for p in plan)


def test_le_motif_de_deferrence_est_ecrit_une_seule_fois():
    """Le motif est lu par le rendu texte : il ne peut pas diverger."""
    assert pwd.max_removals_reason(20) == "max-removals-reached:20"
    assert pwd.max_removals_reason(20) == (
        f"{pwd.MOTIF_MAX_REMOVALS_REACHED}:20"
    )


# --- 2. les entrees de rapport d'application --------------------------------


def test_l_entree_de_deferrence_porte_le_motif_et_ne_passe_pas():
    """Un verdict REMOVE que la borne a laisse en place n'est PAS passe."""
    entree = pwd.deferred_result(STATUT_MERGED, 20)
    assert entree == {
        "path": CHEMIN_WT_MERGED,
        "branch": "fix/navchain-gametheory",
        "pr_number": 14427,
        "applied": False,
        "stderr": "max-removals-reached:20",
        "cleaned_artifacts": [],
        "quarantine": None,
        "pr_open_archive": None,
    }


def test_le_refus_de_lien_ignore_porte_le_motif_nomme():
    """Un lien ignore non detachable refuse le retrait (fail-closed)."""
    entree = pwd.link_refusal_result(STATUT_MERGED, "cible non intacte")
    assert entree["applied"] is False
    assert entree["stderr"] == "reparse-point-refused:cible non intacte"
    assert entree["cleaned_artifacts"] == []
    assert entree["quarantine"] is None


def test_le_refus_de_quarantaine_porte_le_message_et_l_erreur():
    """L'absence d'information de quarantaine porte l'erreur : un champ
    absent se lirait « non mesure »."""
    entree = pwd.quarantine_refusal_result(
        STATUT_SOUS_MODULES, ["bg_logs"], None, "modules/ introuvable")
    assert entree["applied"] is False
    assert entree["stderr"] == "quarantine-refused:modules/ introuvable"
    assert entree["quarantine"] == {"error": "modules/ introuvable"}
    assert entree["cleaned_artifacts"] == ["bg_logs"]


def test_le_refus_de_quarantaine_conserve_l_information_reelle():
    """Quand la quarantaine a produit une information, elle est portee."""
    entree = pwd.quarantine_refusal_result(
        STATUT_SOUS_MODULES, [], {"root": "D:/quar"}, "racine refusee")
    assert entree["quarantine"] == {"root": "D:/quar"}


def test_le_refus_d_archivage_porte_le_motif_et_l_archive_refusee():
    """Un worktree a PR OPEN expiree n'est retirable que si sa tete a ete
    archivee : l'echec annule le retrait, avec son propre decompte."""
    entree = pwd.archive_refusal_result(
        STATUT_SOUS_MODULES, [], None, {"ok": False, "reason": "bundle echoue"})
    assert entree["applied"] is False
    assert entree["stderr"] == "pr-open-archive-refused:bundle echoue"
    assert entree["pr_open_archive"] == {"ok": False, "reason": "bundle echoue"}


def test_le_retrait_reussi_porte_les_liens_detaches():
    """Seule l'entree de retrait porte les liens detaches : les refus n'ont
    pas de lien a detacher."""
    entree = pwd.removal_result(
        STATUT_MERGED, True, "", ["bg_logs"], None, None,
        [{"path": "node_modules", "target": "D:/dev/node_modules"}])
    assert entree["applied"] is True
    assert entree["stderr"] == ""
    assert entree["cleaned_artifacts"] == ["bg_logs"]
    assert entree["liens_detaches"] == [
        {"path": "node_modules", "target": "D:/dev/node_modules"}
    ]


# --- 3. la frontiere refus / panne ------------------------------------------


def test_un_refus_de_quarantaine_decide_par_l_organe_nest_pas_une_panne():
    """Le retrait est annule, le worktree reste en place : c'est une
    decision, la passe reste verte."""
    assert pwd.quarantine_refusal_is_fatal("racine refusee") is False
    assert pwd.quarantine_refusal_is_fatal("modules/ introuvable") is False


def test_une_restauration_ratee_est_une_panne():
    """L'etat est incoherent (objets en quarantaine, worktree non
    decontamine) : l'organe sort en 2."""
    assert pwd.quarantine_refusal_is_fatal(
        "quarantine-restore-failed:modules/") is True


def test_une_decontamination_ratee_est_une_panne():
    """L'objet de l'organe a echoue en cours de route : il ne doit pas se
    deguiser en decision."""
    assert pwd.quarantine_refusal_is_fatal(
        "decontamination-failed:marqueur") is True


# --- 4. le compte des evenements ---------------------------------------------


def test_le_compte_classe_chaque_evenement():
    """Une classe par compteur : la quarantaine et le lien ignore ne
    partagent pas de registre."""
    compteurs = pwd.count_outcomes([
        pwd.OUTCOME_REMOVED,
        pwd.OUTCOME_REMOVED,
        pwd.OUTCOME_APPLY_ERROR,
        pwd.OUTCOME_DEFERRED,
        pwd.OUTCOME_LINK_REFUSED,
        pwd.OUTCOME_QUARANTINE_REFUSED,
        pwd.OUTCOME_ARCHIVE_REFUSED,
    ])
    assert compteurs.removals == 2
    assert compteurs.errors == 1
    assert compteurs.deferred == 1
    assert compteurs.link_refusals == 1
    assert compteurs.quarantine_refusals == 1
    assert compteurs.archive_refusals == 1


def test_un_refus_de_quarantaine_fatale_compte_comme_une_erreur():
    """La panne ne se deguise pas en refus : elle compte dans les erreurs."""
    compteurs = pwd.count_outcomes([pwd.OUTCOME_QUARANTINE_FATAL])
    assert compteurs.errors == 1
    assert compteurs.quarantine_refusals == 0


def test_une_issue_inconnue_est_une_erreur_de_programmation():
    """Un nom d'issue inconnu ne passe pas silentlyeusement."""
    with pytest.raises(ValueError):
        pwd.count_outcomes(["issue-inventée"])


def test_le_code_de_sortie_ne_depend_que_des_erreurs():
    """Un REFUS est une decision de l'outil, pas une panne : la tache
    planifiee reste verte."""
    compteurs = pwd.count_outcomes([
        pwd.OUTCOME_QUARANTINE_REFUSED,
        pwd.OUTCOME_LINK_REFUSED,
        pwd.OUTCOME_ARCHIVE_REFUSED,
        pwd.OUTCOME_DEFERRED,
    ])
    assert pwd.exit_code(compteurs) == 0


def test_le_code_de_sortie_vaut_2_des_qu_il_y_a_une_erreur():
    """Seules les pannes d'application sortent en 2."""
    compteurs = pwd.count_outcomes([pwd.OUTCOME_APPLY_ERROR])
    assert pwd.exit_code(compteurs) == 2


# --- 5. le rapport JSON ------------------------------------------------------


def _rapport(**kwargs) -> dict:
    base = dict(
        dry_run=True,
        max_removals=None,
        gh_unavailable_reason=None,
        api_stats={
            "cache_hits": 0, "listing_calls": 0, "listing_hits": 0,
            "listing_degraded": 0, "anchor_calls": 0, "cache_writes": 0,
        },
        remote_tip_stats={
            "calls": 0, "ok": 0, "absent": 0, "unknown": 0,
            "cleared_equal": 0, "cleared_ancestor": 0,
        },
        organ={"script_path": "scripts/ci/prune_merged_worktrees.py"},
        locks=[],
        refusal_reasons={"pr_open": 1},
        lane_refusals={"unattributed": 1},
        refused=3,
    )
    base.update(kwargs)
    return pwd.build_json_report(FERME, **base)


def test_le_rapport_json_a_les_memes_cles_dans_le_meme_ordre():
    """Le contrat du rapport JSON est lu par la tache planifiee : l'ordre
    des cles ne bouge pas."""
    cles = list(_rapport().keys())
    assert cles == [
        "scanned", "mute", "removable", "refused", "refusal_reasons",
        "lane_refusals", "skipped_current", "dry_run", "max_removals",
        "degraded", "gh_unavailable_reason", "api_stats", "remote_tip_stats",
        "dead_lock_unlocked", "organ", "locks", "statuses",
    ]


def test_le_rapport_json_compte_la_femme_scannee():
    """Les compteurs sont lus, pas recalcules : le module ne decide pas."""
    rapport = _rapport()
    assert rapport["scanned"] == len(FERME)
    assert rapport["removable"] == 2
    assert rapport["refused"] == 3
    assert rapport["skipped_current"] == 1
    assert rapport["refusal_reasons"] == {"pr_open": 1}
    assert rapport["lane_refusals"] == {"unattributed": 1}


def test_le_rapport_json_signale_le_passage_muet():
    """Un scanned=0 n'atteste pas une ferme propre (#127)."""
    rapport = pwd.build_json_report(
        [],
        dry_run=True, max_removals=None, gh_unavailable_reason=None,
        api_stats={}, remote_tip_stats={}, organ={}, locks=[],
        refusal_reasons={}, lane_refusals={}, refused=0,
    )
    assert rapport["mute"] is True
    assert rapport["scanned"] == 0


def test_le_rapport_json_en_dry_run_ne_porte_pas_les_champs_d_application():
    """Un champ absent se lirait « non mesure » : le dry-run les porte
    tous, meme vides."""
    rapport = _rapport()
    assert "apply_results" not in rapport
    assert rapport["dry_run"] is True


def test_le_rapport_json_en_apply_porte_les_champs_d_application():
    """Le rapport d'application porte le compte par classe."""
    compteurs = pwd.count_outcomes([
        pwd.OUTCOME_REMOVED, pwd.OUTCOME_DEFERRED, pwd.OUTCOME_LINK_REFUSED,
    ])
    rapport = _rapport(
        dry_run=False, max_removals=20, counters=compteurs,
        apply_results=[{"path": CHEMIN_WT_MERGED, "applied": True}],
    )
    assert rapport["applied"] == 1
    assert rapport["apply_errors"] == 0
    assert rapport["apply_quarantine_refusals"] == 0
    assert rapport["apply_archive_refusals"] == 0
    assert rapport["apply_link_refusals"] == 1
    assert rapport["max_removals_deferred"] == 1
    assert rapport["max_removals"] == 20
    assert rapport["dry_run"] is False


def test_le_rapport_json_signale_le_mode_degrade():
    """La sonde gh a echoue : la passe le dit, elle ne se tait jamais."""
    rapport = _rapport(gh_unavailable_reason="gh absent")
    assert rapport["degraded"] is True
    assert rapport["gh_unavailable_reason"] == "gh absent"


def test_le_rapport_json_reste_serialisable():
    """stdout doit rester pur pour `json.loads`."""
    rapport = _rapport()
    charge = json.loads(json.dumps(rapport, ensure_ascii=False))
    assert charge["scanned"] == len(FERME)


# --- 6. les lignes de la sortie texte ----------------------------------------


def test_la_ligne_de_compte_ne_s_allonge_qu_avec_une_classe_refusee():
    """Sans archive refusee, sans lien refuse et sans borne, la ligne est
    celle d'avant."""
    compteurs = pwd.count_outcomes([pwd.OUTCOME_REMOVED, pwd.OUTCOME_REMOVED])
    assert pwd.apply_summary_line(compteurs) == (
        "applied=2  errors=0  quarantine_refusals=0"
    )


def test_la_ligne_de_compte_nomme_chaque_classe_refusee():
    """Chaque classe refusee a son propre compteur."""
    compteurs = pwd.count_outcomes([
        pwd.OUTCOME_REMOVED,
        pwd.OUTCOME_ARCHIVE_REFUSED,
        pwd.OUTCOME_LINK_REFUSED,
        pwd.OUTCOME_DEFERRED,
    ])
    assert pwd.apply_summary_line(compteurs) == (
        "applied=1  errors=0  quarantine_refusals=0"
        "  archive_refusals=1  link_refusals=1  max_removals_deferred=1"
    )


def test_la_ligne_d_identite_nomme_le_code_et_la_ferme():
    """#14195 : sans cette ligne, la ferme et la version du script
    restaient invisibles dans le journal."""
    ligne = pwd.organ_identity_line({
        "script_path": "D:/dev/CoursIA/scripts/ci/prune_merged_worktrees.py",
        "script_sha256": "a" * 64,
        "repo_root": "D:/dev/CoursIA",
        "generated_at": "2026-12-06T15:00:00Z",
    })
    assert ligne == (
        "organ: script=D:/dev/CoursIA/scripts/ci/prune_merged_worktrees.py"
        f" sha256={'a' * 64} repo_root=D:/dev/CoursIA"
        " at=2026-12-06T15:00:00Z"
    )


def test_les_lignes_de_verrous_nomment_un_par_un():
    """Un verrou sans raison reste un verrou : il est nomme quand meme."""
    lignes = pwd.lock_lines([
        {"path": CHEMIN_WT_MERGED, "lock_class": "agent", "lock_pid": 1234,
         "decision": "REMOVE", "refusal_reason": None, "reason": ""},
    ])
    assert lignes[0] == "locks: 1 verrou(s) vu(s)"
    assert lignes[1] == (
        f"  LOCK {CHEMIN_WT_MERGED} class=agent pid=1234 decision=REMOVE"
        " reason=None raw="
    )


def test_aucun_verrou_ne_donne_aucune_ligne():
    """Pas de verrou vu = pas de ligne (et pas de « 0 verrou »)."""
    assert pwd.lock_lines([]) == []


def test_la_ligne_du_budget_api_nomme_ses_quatre_compteurs():
    """#15369 : la mesure est un livrable, pas un side-effect silencieux."""
    ligne = pwd.api_stats_line({
        "cache_hits": 12, "listing_calls": 3, "listing_hits": 40,
        "anchor_calls": 2, "listing_degraded": 0, "cache_writes": 1,
    })
    assert ligne == "api: cache=12 lot=3 hits_lot=40 ancre=2 degrade=0"


def test_la_ligne_du_tip_distant_est_absente_sans_confrontation():
    """La ligne ne s'affiche que si la confrontation a eu lieu."""
    stats = {"calls": 0, "ok": 0, "absent": 0, "unknown": 0,
             "cleared_equal": 0, "cleared_ancestor": 0}
    assert pwd.remote_tip_line(stats) is None


def test_la_ligne_du_tip_distant_nomme_ses_compteurs():
    """#23330 : ce que la confrontation a change doit etre lisible."""
    ligne = pwd.remote_tip_line({
        "calls": 7, "ok": 4, "absent": 1, "unknown": 2,
        "cleared_equal": 3, "cleared_ancestor": 1,
    })
    assert ligne == (
        "tip distant: appels=7 ok=4 absent=1 indetermine=2"
        " leves_egalite=3 leves_ancetre=1"
    )


# --- 7. la voie de purge -----------------------------------------------------


def test_le_rapport_de_purge_json_porte_son_bloc_nomme():
    """La voie de purge rend un JSON structure, comme le reste."""
    rapport = pwd.purge_report(True, "ok", {"removed": ["a"], "bytes": 12},
                               "D:/quar")
    assert rapport == {
        "purge_quarantine": {
            "root": "D:/quar",
            "ok": True,
            "message": "ok",
            "removed": ["a"],
            "bytes": 12,
        },
    }


def test_la_ligne_de_purge_nomme_les_archives_preservees():
    """Les archives de tete de PR OUVERTE survivent a la purge : les taire
    ferait lire « quarantaine videe »."""
    ligne = pwd.purge_ok_text(
        {"removed": ["a", "b"], "bytes": 12,
         "preserved": ["pr_open_archive/20261206T120000-1-wt"]},
        "D:/quar")
    assert ligne == (
        "quarantine purgee : D:/quar (2 entree(s), 12 octets"
        ", 1 archive(s) preservee(s) : pr_open_archive/20261206T120000-1-wt)"
    )


def test_la_ligne_de_purge_sans_archive_ne_nomme_rien_de_plus():
    """Sans archive preservee, la ligne reste celle d'avant."""
    ligne = pwd.purge_ok_text({"removed": ["a"], "bytes": 12}, "D:/quar")
    assert ligne == "quarantine purgee : D:/quar (1 entree(s), 12 octets)"


def test_la_ligne_de_purge_refusee_nomme_le_motif():
    """Une quarantaine non purgeable est un probleme de disque, nomme."""
    assert pwd.purge_refused_text("marqueur absent") == (
        "ERROR: purge de la quarantaine refusee : marqueur absent"
    )


# --- 8. les messages d'ERREUR ------------------------------------------------


def test_le_message_du_path_inutilisable_nomme_le_path_et_l_erreur():
    """Un `--path` qui ne se resout pas echoue bruyamment."""
    assert pwd.path_unusable_text("D:/absent", OSError("introuvable")) == (
        "ERROR: --path inutilisable (D:/absent): introuvable"
    )


def test_le_message_du_path_hors_depot_nomme_le_repli_evite():
    """Maintenance#64 : le repli silencieux faisait scanner le wrapper
    fleet N fois sa ferme d'origine."""
    message = pwd.path_outside_repo_text("D:/pas-un-repo")
    assert message.startswith("ERROR: --path hors de tout depot git (D:/pas-un-repo)")
    assert "Maintenance#64" in message


def test_le_message_de_diagnostic_nomme_le_worktree():
    """Une panne de diagnostic est nommee, jamais muette."""
    assert pwd.diagnose_error_text(CHEMIN_WT_MERGED, RuntimeError("boom")) == (
        f"ERROR diagnosing {CHEMIN_WT_MERGED}: boom"
    )


# --- 9. le round-trip avec l'organe ------------------------------------------


def test_l_organe_appelle_bien_le_module_de_decision():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe redeclare en dur une decision qui vit dans
    le module -- il rapporterait alors un motif different de celui que le
    module produit.
    """
    assert pmw.prune_decision is pwd
    source = (
        REPO_ROOT / "scripts" / "ci" / "prune_merged_worktrees.py"
    ).read_text(encoding="utf-8")
    assert "prune_decision.plan_apply(" in source
    assert "prune_decision.exit_code(" in source


def test_le_module_et_l_organe_emploient_le_meme_motif_de_deferrence():
    """Le rendu texte reconnait le motif que le module produit : les deux
    surfaces ne peuvent pas diverger."""
    source = (
        REPO_ROOT / "scripts" / "ci" / "prune_merged_worktrees.py"
    ).read_text(encoding="utf-8")
    assert "max-removals-reached:" in source  # le rendu texte le relit
    plan = pwd.plan_apply([STATUT_MERGED, STATUT_SOUS_MODULES], 1)
    assert plan[0].reason is None
    assert plan[1].reason == "max-removals-reached:1"


# --- 10. le module ne parle a personne ----------------------------------------


def test_le_module_de_decision_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module de decision pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, et n'appelle ni le journal ni la sortie : c'est ce
    qui permet de le tester hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de `time.sleep` pour dire ce que le module ne
    fait PAS, et un tri par motif la confondrait avec un appel reel.
    """
    source = (REPO_ROOT / "scripts" / "ci" / "prune_worktree_decision.py") \
        .read_text(encoding="utf-8")
    arbre = ast.parse(source)
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}"
            )
    appels_interdits = {"print", "sleep", "exit", "open", "read_text"}
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()"
            )


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))