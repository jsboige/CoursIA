#!/usr/bin/env python3
"""Le RENDU texte de la purge, teste sur des fixtures enregistrees.

#26364 (tranche T7) : le rendu texte de la passe sort de
`scripts/ci/prune_merged_worktrees.py` vers
`scripts/ci/prune_worktree_decision.py`, ou il rejoint la couche de
DECISION deja extraite. Le rendu est PUR comme le module qui l'accueil :
il lit des statuts et des resultats d'application, et rend une chaine.

Les fixtures sont ENREGISTREES, pas inventees : les chemins sont ceux des
worktrees du depot, les branches et les numeros de PR sont ceux de la ferme
decrite dans l'en-tete de l'organe.

Ce que ces tests prouvent :
  * une liste vide rend un resume vide, sans ligne de worktree ;
  * le mode `dry_run` dit ce qui SERAIT retire, le mode apply dit ce qui a
    QUITTE le disque -- jamais l'inverse ;
  * un retrait laisse en place par la borne est `DEFERRED`, un retrait
    echoue est `FAILED` et nomme sa cause : les deux sont distincts ;
  * la banniere de degradation ouvre la sortie quand la sonde gh echoue ;
  * les refus sont ventiles par classe, dans un ordre stable ;
  * les sections sortent dans l'ordre : banniere, lignes, separateur,
    resume, refus ;
  * le rendu ne parle a personne : ni journal, ni disque, ni processus.

Run: python -m pytest scripts/tests/test_prune_worktree_render.py
"""
from __future__ import annotations

import builtins
import os
import subprocess
import sys
from pathlib import Path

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
CHEMIN_WT_DEGRADE = "D:/dev/CoursIA-wt-14440"
CHEMIN_WT_SANS_PR = "D:/dev/CoursIA-wt-14450"
CHEMIN_WT_SUR_MAIN = "D:/dev/CoursIA-wt-14451"
CHEMIN_WT_PRESERVE = "D:/dev/CoursIA-wt-14453"
CHEMIN_WT_IGNORES = "D:/dev/CoursIA-wt-14455"
CHEMIN_WT_DEVERROUILLE = "D:/dev/CoursIA-wt-14457"
CHEMIN_WT_ARCHIVE = "D:/dev/CoursIA-wt-14458"
CHEMIN_WT_LANE = "D:/dev/CoursIA-wt-14459"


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


STATUT_MERGED = _statut(
    CHEMIN_WT_MERGED, "REMOVE",
    branch="fix/navchain-gametheory", pr_state="MERGED", pr_number=14427,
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
STATUT_DEGRADE = _statut(
    CHEMIN_WT_DEGRADE, "REFUSE",
    branch="fix/navchain-image-01-foundation",
    refusal_reason="no_gh_unverifiable",
)

FERME = [
    STATUT_MERGED,
    STATUT_PR_OUVERTE,
    STATUT_UNPOUSSE,
    STATUT_SALE,
    STATUT_SOUS_MODULES,
    STATUT_COURANT,
]


# --- 1. une liste vide -------------------------------------------------------


def test_le_rendu_d_une_liste_vide_ne_nomme_que_le_resume():
    """Aucun worktree scanne : pas de ligne de worktree, pas de refus."""
    rendu = pwd.render_text([], dry_run=True)
    assert rendu == (
        "---\n"
        "total=0  removable=0  refused=0  failed=0  skipped=0"
    )


def test_le_rendu_d_une_liste_vide_en_apply_est_le_meme():
    """Le mode apply ne change rien quand il n'y a rien a appliquer."""
    assert pwd.render_text([], dry_run=False) == pwd.render_text(
        [], dry_run=True)


# --- 2. le mode dry run et le mode apply -------------------------------------


def test_le_dry_run_dit_ce_qui_serait_retire():
    """En dry run, la ligne annonce le retrait, elle ne le raconte pas."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"WOULD REMOVE {CHEMIN_WT_MERGED}  branch=fix/navchain-gametheory"
        "  pr=#14427(MERGED)"
    )


def test_le_dry_run_ne_dit_jamais_removed():
    """Un retrait qui n'a pas eu lieu ne se lit pas comme un retrait fait."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=True)
    assert "REMOVED" not in rendu


def test_l_apply_dit_ce_qui_a_quitte_le_disque():
    """La ligne REMOVED n'est posee que pour un resultat passe."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "branch": "fix/navchain-gametheory",
            "pr_number": 14427,
            "applied": True,
            "stderr": "",
        }],
    )
    assert rendu.splitlines()[0] == (
        f"REMOVED     {CHEMIN_WT_MERGED}  branch=fix/navchain-gametheory"
        "  pr=#14427(MERGED)"
    )


def test_un_resultat_absent_ne_dit_pas_echec():
    """Sans entree de rapport, le retrait n'est pas un echec : il est pose."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=False, apply_results=[])
    assert rendu.splitlines()[0].startswith("REMOVED     ")
    assert "failed=0" in rendu


# --- 3. le retrait laisse en place, le retrait echoue ------------------------


def test_un_retrait_laisse_en_place_par_la_borne_est_deferred():
    """La borne a arrete la passe : le verdict reste en place pour la suite."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": "max-removals-reached:2",
        }],
    )
    assert rendu.splitlines()[0] == (
        f"DEFERRED    {CHEMIN_WT_MERGED}  branch=fix/navchain-gametheory"
        "  pr=#14427(MERGED)  max-removals-reached"
    )


def test_un_retrait_echoue_est_failed_et_nomme_sa_cause():
    """Le retrait a echoue : la ligne le dit et nomme la cause."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": "worktree sale",
        }],
    )
    assert rendu.splitlines()[0] == (
        f"FAILED      {CHEMIN_WT_MERGED}  branch=fix/navchain-gametheory"
        "  pr=#14427(MERGED)  apply_error=worktree sale"
    )


def test_un_echec_sans_cause_nomme_pas_une_cause():
    """Un echec sans stderr ne se fait pas passer pour un echecmuet."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": "",
        }],
    )
    assert "apply_error=unknown error" in rendu


def test_la_cause_longue_est_tronquee():
    """Une cause enorme ne deborde pas sur la ligne : elle est coupee."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": "x" * 400,
        }],
    )
    assert "x" * 121 not in rendu
    assert f"apply_error={'x' * 120}" in rendu


def test_le_deferred_ne_compte_pas_comme_un_echec():
    """Un verdict laisse en place n'est pas un echec d'application."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": "max-removals-reached:2",
        }],
    )
    assert "failed=0" in rendu
    assert "deferred=1" in rendu


def test_l_echec_ne_compte_pas_comme_un_deferred():
    """Un echec d'application ne se deguise pas en verdict laisse en place."""
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": "worktree sale",
        }],
    )
    assert "failed=1" in rendu
    assert "deferred" not in rendu


# --- 4. la banniere de degradation -------------------------------------------


def test_la_banniere_de_degradation_ouvre_la_sortie():
    """Une passee degradee ne doit jamais se lire comme un constat de PRs
    ouvertes : la banniere est la premiere ligne."""
    rendu = pwd.render_text(
        [STATUT_MERGED, STATUT_DEGRADE],
        dry_run=True,
        gh_unavailable_reason="gh absent (401 Unauthorized)",
    )
    assert rendu.splitlines()[0] == (
        "gh unavailable on this seat — PR lookups skipped, "
        "1 worktrees in degraded mode (gh absent (401 Unauthorized))"
    )


def test_la_banniere_compte_les_worktrees_degrades():
    """La banniere nomme le nombre de worktrees passes en mode degrade."""
    rendu = pwd.render_text(
        [STATUT_MERGED, STATUT_DEGRADE, STATUT_DEGRADE],
        dry_run=True,
        gh_unavailable_reason="gh absent",
    )
    assert "2 worktrees in degraded mode" in rendu


def test_pas_de_banniere_quand_gh_repond():
    """Sans degradation annoncee, la sortie commence par les lignes."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=True)
    assert not rendu.startswith("gh unavailable")


# --- 5. la ventilation des refus ---------------------------------------------


def test_la_ventilation_des_refus_nomme_les_classes():
    """Les refus sont ventiles par classe, pas par worktree."""
    rendu = pwd.render_text([STATUT_UNPOUSSE, STATUT_SALE], dry_run=True)
    assert "refusals: unpushed_commits=1  untolerated_untracked=1" in rendu


def test_la_ventilation_agrege_les_details_d_une_meme_classe():
    """Le detail d'un refus est variable : seule la classe s'agregate."""
    autre = _statut(
        "D:/dev/CoursIA-wt-14434-bis", "REFUSE",
        branch="fix/navchain-gametheory",
        refusal_reason="unpushed_commits:3",
    )
    rendu = pwd.render_text([STATUT_UNPOUSSE, autre], dry_run=True)
    assert "refusals: unpushed_commits=2" in rendu


def test_la_ventilation_est_triee_par_compte_decroissant_puis_cle():
    """Le meme etat rend toujours la meme sortie : le tri est stable."""
    rendu = pwd.render_text(
        [STATUT_UNPOUSSE, STATUT_SALE, STATUT_PR_OUVERTE, STATUT_DEGRADE],
        dry_run=True,
    )
    assert "refusals: no_gh_unverifiable=1  pr_open=1  unpushed_commits=1" in (
        rendu
    )


def test_pas_de_ligne_de_refus_sans_refus():
    """Sans refus, la ventilation n'apparait pas."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=True)
    assert "refusals:" not in rendu


# --- 6. l'ordre des sections et le resume ------------------------------------


def test_l_ordre_des_sections_est_stable():
    """La sortie se lit dans un ordre connu : banniere, lignes, separateur,
    resume, refus."""
    rendu = pwd.render_text(
        [STATUT_UNPOUSSE, STATUT_MERGED],
        dry_run=True,
        gh_unavailable_reason="gh absent",
    )
    lignes = rendu.splitlines()
    assert lignes[0].startswith("gh unavailable")
    assert lignes[1].startswith("REFUSE")
    assert lignes[2].startswith("WOULD REMOVE")
    assert lignes[3] == "---"
    assert lignes[4].startswith("total=2")
    assert lignes[5].startswith("refusals:")


def test_le_resume_compte_chaque_verdict():
    """Le resume compte les verdicts et les evenements d'application."""
    rendu = pwd.render_text(FERME, dry_run=True)
    assert "total=6  removable=2  refused=3  failed=0  skipped=1" in rendu


def test_le_resume_nomme_le_deferred_seulement_quand_il_y_en_a():
    """Sans borne, le resume ne porte pas de terme deferred : la ligne
    reste celle d'avant."""
    rendu = pwd.render_text(FERME, dry_run=True)
    assert "deferred" not in rendu


def test_le_separateur_pose_une_seule_ligne():
    """Le separateur est une ligne a part entière."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=True)
    assert rendu.splitlines().count("---") == 1


# --- 7. les lignes par verdict ------------------------------------------------


def test_le_refuse_nomme_sa_raison():
    """La raison est nommee : c'est elle qui rend le refus actionnable."""
    rendu = pwd.render_text([STATUT_PR_OUVERTE], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"REFUSE      {CHEMIN_WT_PR_OUVERTE}"
        "  branch=fix/navchain-image-01-foundation  reason=pr_open"
    )


def test_le_refuse_nomme_sa_lane_quand_elle_existe():
    """La lane qui attribue le refus est nommee quand le marqueur existe."""
    statut = _statut(
        CHEMIN_WT_LANE, "REFUSE",
        branch="w", refusal_reason="untolerated_untracked:3",
        lane_owner="po-2023",
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"REFUSE      {CHEMIN_WT_LANE}  branch=w"
        "  reason=untolerated_untracked:3  lane=po-2023"
    )


def test_le_worktree_courant_est_skip():
    """Le worktree courant n'est jamais candidat : il se dit SKIP."""
    rendu = pwd.render_text([STATUT_COURANT], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"SKIP        {CHEMIN_WT_COURANT}  reason=current_worktree"
    )


def test_un_verdict_inconnu_ne_produit_pas_de_ligne():
    """Un verdict qui n'est ni retrait, ni refus, ni worktree courant
    compte, mais ne se dit pas."""
    statut = _statut("D:/dev/CoursIA-wt-14460", "INCONNU", branch="w")
    rendu = pwd.render_text([statut], dry_run=True)
    assert rendu.splitlines()[0] == "---"
    assert "total=1" in rendu


def test_la_ligne_de_retrait_nomme_la_pr():
    """La PR rattachee est nommee avec son etat."""
    rendu = pwd.render_text([STATUT_MERGED], dry_run=True)
    assert "pr=#14427(MERGED)" in rendu


def test_la_ligne_de_retrait_nomme_la_jambe_du_contenu_sur_main():
    """Dire quelle jambe a franchi la garde : une ascendance et un patch-id
    sont deux faits distincts."""
    statut = _statut(
        CHEMIN_WT_SUR_MAIN, "REMOVE",
        branch="w", content_on_main=True, content_on_main_by="patch_id",
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert "content_on_main(patch_id)" in rendu


def test_la_ligne_de_retrait_nomme_une_jambe_inconnue():
    """Sans jambe connue, la ligne le dit plutot que de taire le fait."""
    statut = _statut(
        CHEMIN_WT_SUR_MAIN, "REMOVE",
        branch="w", content_on_main=True,
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert "content_on_main(?)" in rendu


def test_la_ligne_de_retrait_nomme_la_preservation_sur_origin():
    """La preservation venue de la branche distante se dit, et se distingue
    de l'integration a main."""
    statut = _statut(
        CHEMIN_WT_PRESERVE, "REMOVE",
        branch="w", content_preserved_by="origin_branch",
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert "preserved_on_origin(origin_branch)" in rendu


def test_la_ligne_de_retrait_nomme_les_gitignores_ignores():
    """Les gitignores ignores sont informatifs : ils se nomment, au plus
    trois."""
    statut = _statut(
        CHEMIN_WT_IGNORES, "REMOVE",
        branch="w",
        ignored_extra=["node_modules", ".cache", ".pytest_cache",
                       "bg_logs", "logs/relaunch"],
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert "ignored=node_modules, .cache, .pytest_cache, ..." in rendu


def test_la_ligne_de_retrait_nomme_le_deverrouillage():
    """Le suffixe de visibilite n'apparait que quand le retrait passera
    par un deverrouillage."""
    statut = _statut(
        CHEMIN_WT_DEVERROUILLE, "REMOVE",
        branch="w", dead_lock_unlocked=True, lock_pid=4242,
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert "dead_lock_unlocked(pid=4242)" in rendu


def test_la_ligne_de_retrait_nomme_l_archive_de_tete():
    """Un retrait qui depose une archive se lit comme reversible."""
    statut = _statut(
        CHEMIN_WT_ARCHIVE, "REMOVE",
        branch="w", pr_open_archived=True, pr_open_age_days=12,
    )
    rendu = pwd.render_text([statut], dry_run=True)
    assert "archive=pr_open(12j)" in rendu


# --- 8. le contrat avec l'organe ----------------------------------------------


def test_l_organe_appelle_le_rendu_du_module():
    """Le rendu vit dans le module : l'organe ne le redeclare pas.

    Ce test echoue si l'organe redeclare le rendu en dur -- il
    rapporterait alors autre chose que le module.
    """
    source = (
        REPO_ROOT / "scripts" / "ci" / "prune_merged_worktrees.py"
    ).read_text(encoding="utf-8")
    assert "prune_decision.render_text(" in source


def test_le_motif_de_deferrence_est_ecrit_une_seule_fois():
    """Le rendu reconnait le motif que le module produit : les deux
    surfaces ne peuvent pas diverger."""
    assert pwd.MOTIF_MAX_REMOVALS_REACHED == "max-removals-reached"
    rendu = pwd.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": pwd.max_removals_reason(2),
        }],
    )
    assert "DEFERRED" in rendu


def test_le_rendu_ne_parle_a_personne(monkeypatch):
    """Le rendu est pur : ni journal, ni shell, ni processus.

    Les sorties et les appels de processus sont remplaces par des
    explosiveurs : un rendu qui ecrit ou qui appelle quelque chose
    echoue ici.
    """

    def exploser(*args, **kwargs):
        raise AssertionError("le rendu ne doit appeler personne")

    monkeypatch.setattr(builtins, "print", exploser)
    monkeypatch.setattr(os, "system", exploser)
    monkeypatch.setattr(os, "popen", exploser)
    monkeypatch.setattr(subprocess, "run", exploser)
    monkeypatch.setattr(subprocess, "Popen", exploser)

    rendu = pwd.render_text(
        FERME,
        dry_run=True,
        gh_unavailable_reason="gh absent",
    )
    assert "WOULD REMOVE" in rendu
    assert pwd.refusal_reason_breakdown(FERME) == {
        "pr_open": 1,
        "unpushed_commits": 1,
        "untolerated_untracked": 1,
    }


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
