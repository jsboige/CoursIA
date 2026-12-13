#!/usr/bin/env python3
"""Le RENDU de la purge, testé sur des fixtures enregistrées.

#26364 (tranche T7) : la couche de RENDU de la purge sort de
`scripts/ci/prune_worktree_decision.py` vers
`scripts/ci/prune_worktree_render.py`, un module PUR qui reçoit des données
déjà calculées et rend du texte ou du JSON. L'organe de décision garde les
NOMS publics du rendu (`prune_decision.render_text`, ...) : les appelants
d'AVANT ne changent pas d'une ligne.

Les fixtures sont ENREGISTRÉES, pas inventées : les chemins sont ceux des
worktrees du dépôt, les branches et les numéros de PR sont ceux de la ferme
décrite dans l'en-tête de l'organe.

Ce que ces tests prouvent :
  * une liste vide rend un résumé vide, sans ligne de worktree ;
  * le mode `dry_run` dit ce qui SERAIT retiré, le mode apply dit ce qui a
    QUITTÉ le disque -- jamais l'inverse ;
  * un retrait laissé en place par la borne est `DEFERRED`, un retrait
    échoué est `FAILED` et nomme sa cause : les deux sont distincts ;
  * la bannière de dégradation ouvre la sortie quand la sonde gh échoue ;
  * les refus sont ventilés par classe, dans un ordre stable ;
  * les sections sortent dans l'ordre : bannière, lignes, séparateur,
    résumé, refus ;
  * le rendu ne parle à personne : ni journal, ni disque, ni processus ;
  * la FRONTIÈRE tient sur l'ARBRE SYNTAXTIQUE du module : ni import
    d'I/O, ni appel d'I/O, ni import de l'organe -- avec un TÉMOIN NÉGATIF
    qui prouve que le détecteur mord ;
  * l'organe de décision DÉLÈGUE les noms du rendu : la surface publique
    des appelants d'AVANT est intacte, et le rendu n'est plus déclaré dans
    l'organe.

Run: python -m pytest scripts/tests/test_prune_worktree_render.py
"""
from __future__ import annotations

import ast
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
import prune_worktree_render as pwr  # noqa: E402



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
    rendu = pwr.render_text([], dry_run=True)
    assert rendu == (
        "---\n"
        "total=0  removable=0  refused=0  failed=0  skipped=0"
    )


def test_le_rendu_d_une_liste_vide_en_apply_est_le_meme():
    """Le mode apply ne change rien quand il n'y a rien a appliquer."""
    assert pwr.render_text([], dry_run=False) == pwr.render_text(
        [], dry_run=True)


# --- 2. le mode dry run et le mode apply -------------------------------------


def test_le_dry_run_dit_ce_qui_serait_retire():
    """En dry run, la ligne annonce le retrait, elle ne le raconte pas."""
    rendu = pwr.render_text([STATUT_MERGED], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"WOULD REMOVE {CHEMIN_WT_MERGED}  branch=fix/navchain-gametheory"
        "  pr=#14427(MERGED)"
    )


def test_le_dry_run_ne_dit_jamais_removed():
    """Un retrait qui n'a pas eu lieu ne se lit pas comme un retrait fait."""
    rendu = pwr.render_text([STATUT_MERGED], dry_run=True)
    assert "REMOVED" not in rendu


def test_l_apply_dit_ce_qui_a_quitte_le_disque():
    """La ligne REMOVED n'est posee que pour un resultat passe."""
    rendu = pwr.render_text(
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
    rendu = pwr.render_text([STATUT_MERGED], dry_run=False, apply_results=[])
    assert rendu.splitlines()[0].startswith("REMOVED     ")
    assert "failed=0" in rendu


# --- 3. le retrait laisse en place, le retrait echoue ------------------------


def test_un_retrait_laisse_en_place_par_la_borne_est_deferred():
    """La borne a arrete la passe : le verdict reste en place pour la suite."""
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(
        [STATUT_MERGED, STATUT_DEGRADE, STATUT_DEGRADE],
        dry_run=True,
        gh_unavailable_reason="gh absent",
    )
    assert "2 worktrees in degraded mode" in rendu


def test_pas_de_banniere_quand_gh_repond():
    """Sans degradation annoncee, la sortie commence par les lignes."""
    rendu = pwr.render_text([STATUT_MERGED], dry_run=True)
    assert not rendu.startswith("gh unavailable")


# --- 5. la ventilation des refus ---------------------------------------------


def test_la_ventilation_des_refus_nomme_les_classes():
    """Les refus sont ventiles par classe, pas par worktree."""
    rendu = pwr.render_text([STATUT_UNPOUSSE, STATUT_SALE], dry_run=True)
    assert "refusals: unpushed_commits=1  untolerated_untracked=1" in rendu


def test_la_ventilation_agrege_les_details_d_une_meme_classe():
    """Le detail d'un refus est variable : seule la classe s'agregate."""
    autre = _statut(
        "D:/dev/CoursIA-wt-14434-bis", "REFUSE",
        branch="fix/navchain-gametheory",
        refusal_reason="unpushed_commits:3",
    )
    rendu = pwr.render_text([STATUT_UNPOUSSE, autre], dry_run=True)
    assert "refusals: unpushed_commits=2" in rendu


def test_la_ventilation_est_triee_par_compte_decroissant_puis_cle():
    """Le meme etat rend toujours la meme sortie : le tri est stable."""
    rendu = pwr.render_text(
        [STATUT_UNPOUSSE, STATUT_SALE, STATUT_PR_OUVERTE, STATUT_DEGRADE],
        dry_run=True,
    )
    assert "refusals: no_gh_unverifiable=1  pr_open=1  unpushed_commits=1" in (
        rendu
    )


def test_pas_de_ligne_de_refus_sans_refus():
    """Sans refus, la ventilation n'apparait pas."""
    rendu = pwr.render_text([STATUT_MERGED], dry_run=True)
    assert "refusals:" not in rendu


# --- 6. l'ordre des sections et le resume ------------------------------------


def test_l_ordre_des_sections_est_stable():
    """La sortie se lit dans un ordre connu : banniere, lignes, separateur,
    resume, refus."""
    rendu = pwr.render_text(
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
    rendu = pwr.render_text(FERME, dry_run=True)
    assert "total=6  removable=2  refused=3  failed=0  skipped=1" in rendu


def test_le_resume_nomme_le_deferred_seulement_quand_il_y_en_a():
    """Sans borne, le resume ne porte pas de terme deferred : la ligne
    reste celle d'avant."""
    rendu = pwr.render_text(FERME, dry_run=True)
    assert "deferred" not in rendu


def test_le_separateur_pose_une_seule_ligne():
    """Le separateur est une ligne a part entière."""
    rendu = pwr.render_text([STATUT_MERGED], dry_run=True)
    assert rendu.splitlines().count("---") == 1


# --- 7. les lignes par verdict ------------------------------------------------


def test_le_refuse_nomme_sa_raison():
    """La raison est nommee : c'est elle qui rend le refus actionnable."""
    rendu = pwr.render_text([STATUT_PR_OUVERTE], dry_run=True)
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
    rendu = pwr.render_text([statut], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"REFUSE      {CHEMIN_WT_LANE}  branch=w"
        "  reason=untolerated_untracked:3  lane=po-2023"
    )


def test_le_worktree_courant_est_skip():
    """Le worktree courant n'est jamais candidat : il se dit SKIP."""
    rendu = pwr.render_text([STATUT_COURANT], dry_run=True)
    assert rendu.splitlines()[0] == (
        f"SKIP        {CHEMIN_WT_COURANT}  reason=current_worktree"
    )


def test_un_verdict_inconnu_ne_produit_pas_de_ligne():
    """Un verdict qui n'est ni retrait, ni refus, ni worktree courant
    compte, mais ne se dit pas."""
    statut = _statut("D:/dev/CoursIA-wt-14460", "INCONNU", branch="w")
    rendu = pwr.render_text([statut], dry_run=True)
    assert rendu.splitlines()[0] == "---"
    assert "total=1" in rendu


def test_la_ligne_de_retrait_nomme_la_pr():
    """La PR rattachee est nommee avec son etat."""
    rendu = pwr.render_text([STATUT_MERGED], dry_run=True)
    assert "pr=#14427(MERGED)" in rendu


def test_la_ligne_de_retrait_nomme_la_jambe_du_contenu_sur_main():
    """Dire quelle jambe a franchi la garde : une ascendance et un patch-id
    sont deux faits distincts."""
    statut = _statut(
        CHEMIN_WT_SUR_MAIN, "REMOVE",
        branch="w", content_on_main=True, content_on_main_by="patch_id",
    )
    rendu = pwr.render_text([statut], dry_run=True)
    assert "content_on_main(patch_id)" in rendu


def test_la_ligne_de_retrait_nomme_une_jambe_inconnue():
    """Sans jambe connue, la ligne le dit plutot que de taire le fait."""
    statut = _statut(
        CHEMIN_WT_SUR_MAIN, "REMOVE",
        branch="w", content_on_main=True,
    )
    rendu = pwr.render_text([statut], dry_run=True)
    assert "content_on_main(?)" in rendu


def test_la_ligne_de_retrait_nomme_la_preservation_sur_origin():
    """La preservation venue de la branche distante se dit, et se distingue
    de l'integration a main."""
    statut = _statut(
        CHEMIN_WT_PRESERVE, "REMOVE",
        branch="w", content_preserved_by="origin_branch",
    )
    rendu = pwr.render_text([statut], dry_run=True)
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
    rendu = pwr.render_text([statut], dry_run=True)
    assert "ignored=node_modules, .cache, .pytest_cache, ..." in rendu


def test_la_ligne_de_retrait_nomme_le_deverrouillage():
    """Le suffixe de visibilite n'apparait que quand le retrait passera
    par un deverrouillage."""
    statut = _statut(
        CHEMIN_WT_DEVERROUILLE, "REMOVE",
        branch="w", dead_lock_unlocked=True, lock_pid=4242,
    )
    rendu = pwr.render_text([statut], dry_run=True)
    assert "dead_lock_unlocked(pid=4242)" in rendu


def test_la_ligne_de_retrait_nomme_l_archive_de_tete():
    """Un retrait qui depose une archive se lit comme reversible."""
    statut = _statut(
        CHEMIN_WT_ARCHIVE, "REMOVE",
        branch="w", pr_open_archived=True, pr_open_age_days=12,
    )
    rendu = pwr.render_text([statut], dry_run=True)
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

    rendu = pwr.render_text(
        FERME,
        dry_run=True,
        gh_unavailable_reason="gh absent",
    )
    assert "WOULD REMOVE" in rendu
    assert pwr.refusal_reason_breakdown(FERME) == {
        "pr_open": 1,
        "unpushed_commits": 1,
        "untolerated_untracked": 1,
    }




# --- 9. la frontière du module, sur l'arbre syntaxique ------------------------
#
# La frontière est un CONTRAT : il est vérifié sur l'ARBRE SYNTAXTIQUE du
# module, pas sur son texte (une docstring qui parle de `open` pour dire ce
# que le module ne fait PAS ne doit pas confondre le détecteur).

MODULE_PUR = REPO_ROOT / "scripts" / "ci" / "prune_worktree_render.py"
ORGANE = REPO_ROOT / "scripts" / "ci" / "prune_worktree_decision.py"

#: Les seuls imports que le module de rendu a le droit de faire : le
#: `from __future__`, le décorateur de classe, et les annotations.
IMPORTS_AUTORISES = {"__future__", "dataclasses", "typing"}
#: Les modules qui parlent au monde : aucun n'a le droit d'entrer ici.
MODULES_INTERDITS = {
    "os", "subprocess", "sys", "time", "datetime", "socket", "requests",
    "urllib", "http", "logging", "pathlib", "shutil", "tempfile", "json",
    "sqlite3", "pickle", "ctypes", "multiprocessing",
}
#: Les appels qui parlent à quelqu'un : aucun n'a le droit d'être appelé.
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit",
}


def _violations(source: str) -> list[str]:
    """Tout ce qui romprait la pureté du module, lu sur l'AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("import %s" % (noeud.module or "."))
        elif isinstance(noeud, ast.Call):
            called = noeud.func
            if isinstance(called, ast.Name) and called.id in APPELS_INTERDITS:
                fautes.append("appel %s()" % called.id)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(noeud, (ast.Import, ast.ImportFrom, ast.Assign,
                                    ast.AnnAssign, ast.FunctionDef,
                                    ast.AsyncFunctionDef, ast.ClassDef)):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_de_rendu_n_importe_que_des_formes_pures():
    """La frontière tient par les IMPORTS : le module ne peut pas lire le
    disque sans importer un module de système de fichiers."""
    fautes = _violations(MODULE_PUR.read_text(encoding="utf-8"))
    assert not fautes, (
        "le module de rendu n'est plus pur : %s" % ", ".join(fautes))


def test_le_module_de_rendu_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dépendance du module de rendu : ce
    serait une boucle (l'organe importe le module, le module importe
    l'organe).

    La règle porte sur les IMPORTS, lus sur l'AST : une mention de l'organe
    dans la prose du module est légitime (elle dit qui l'appelle), une
    importation ne l'est pas.
    """
    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "prune_worktree_decision" not in alias.name, (
                    "le module de rendu importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "prune_worktree_decision" not in (noeud.module or ""), (
                "le module de rendu importe %s" % noeud.module)


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test précédent ne distingue pas « une seule occurrence »
    de « détecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert len(fautes) == 5, fautes
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "appel print()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_le_rendu_n_est_plus_declare_dans_l_organe():
    """L'organe ne redéclare pas le rendu en dur : il le délègue au module.

    Ce test échoue si l'organe conserve une copie du rendu -- elle
    rapporterait alors autre chose que le module.
    """
    source = ORGANE.read_text(encoding="utf-8")
    for nom in ("def render_text(", "def build_json_report(",
                "def render_remove(", "def render_status(",
                "def render_refuse("):
        assert nom not in source, (
            f"l'organe redéclare encore le rendu : {nom}")


# --- 10. l'organe délègue les noms du rendu -----------------------------------

#: Les noms du rendu que l'organe et les tests d'AVANT appellent par
#: `prune_decision.<nom>`.
NOMS_RENDU = (
    "build_json_report",
    "apply_summary_line",
    "organ_identity_line",
    "lock_lines",
    "api_stats_line",
    "remote_tip_line",
    "render_text",
    "refusal_reason_breakdown",
    "purge_report",
    "purge_ok_text",
    "purge_refused_text",
    "path_unusable_text",
    "path_outside_repo_text",
    "diagnose_error_text",
)


def test_l_organe_delegue_les_noms_du_rendu():
    """La surface publique des appelants d'AVANT est intacte, et elle
    pointe sur le module : les mêmes objets, pas une copie.
    """
    for nom in NOMS_RENDU:
        assert getattr(pwd, nom) is getattr(pwr, nom), nom


def test_l_organe_delegue_le_vocabulaire_du_rendu():
    """Le motif que le rendu relit et la FORME du compte d'événements
    viennent du module de rendu : une seule écriture, deux surfaces.
    """
    assert pwd.MOTIF_MAX_REMOVALS_REACHED is pwr.MOTIF_MAX_REMOVALS_REACHED
    assert pwd.ApplyCounters is pwr.ApplyCounters


def test_le_motif_de_deferrence_est_le_meme_des_deux_cotes():
    """Le rendu reconnaît le motif que la décision produit : les deux
    surfaces ne peuvent pas diverger.
    """
    assert pwr.MOTIF_MAX_REMOVALS_REACHED == "max-removals-reached"
    assert pwd.max_removals_reason(2) == "max-removals-reached:2"
    rendu = pwr.render_text(
        [STATUT_MERGED],
        dry_run=False,
        apply_results=[{
            "path": CHEMIN_WT_MERGED,
            "applied": False,
            "stderr": pwd.max_removals_reason(2),
        }],
    )
    assert "DEFERRED" in rendu


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
