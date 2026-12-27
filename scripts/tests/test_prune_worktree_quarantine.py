#!/usr/bin/env python3
"""La couche de DECISION de la quarantaine, testee sur des fixtures enregistrees.

#26364 (tranche T7, second passage) : `quarantine_worktree_modules` de
`scripts/ci/prune_merged_worktrees.py` melangeait ce qui parle au disque
(le gitdir, le deplacement, la restauration, la decontamination) et ce qui
se DECIDE (le motif du refus, la forme de l'information qui accompagne le
verdict, la forme de la preuve de preservation, la frontiere entre un
refus et une panne). La decision sort desormais dans
`scripts/ci/prune_worktree_quarantine.py` : des fonctions PURES, sans
reseau ni horloge ni disque ni journal, dont voici les witnesses.

Les fixtures sont ENREGISTREES, pas inventees : les chemins sont ceux des
worktrees du depot, et les motifs sont ceux que l'organe a reellement
portes.

Ce que ces tests prouvent :
  * le VOCABULAIRE des motifs est ecrit UNE fois, et les deux qui
    portent une panne sont exactement ceux que
    `prune_worktree_decision` reconnait comme tels ;
  * la FORME de l'information est FIXE : memes cles, meme ordre, meme
    presence (un champ absent se lirait « non mesure ») ;
  * l'ESCALADE de la restauration tient : une restauration ratee
    remplace le refus nominal par le motif fatal, qui ne porte aucune
    information ;
  * la preuve de preservation porte toujours ses trois champs ;
  * l'organe delegue : les motifs ne sont plus ecrits dans l'organe ;
  * le module ne parle a PERSONNE : ni reseau, ni horloge, ni disque,
    ni journal.

Run: python -m pytest scripts/tests/test_prune_worktree_quarantine.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import prune_merged_worktrees as pmw  # noqa: E402
import prune_worktree_decision as pwd  # noqa: E402
import prune_worktree_quarantine as pwq  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "prune_worktree_quarantine.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "ci" / "prune_merged_worktrees.py"


# --- fixtures ENREGISTREES --------------------------------------------------
#
# Les chemins sont ceux des worktrees du depot (le meme ferme que
# l'en-tete de l'organe decrit), et les motifs sont ceux que la voie de
# quarantaine a reellement portes.

CHEMIN_WT_SOUS_MODULES = "D:/dev/CoursIA-wt-14436"
CHEMIN_WT_QUARANTAINE = "D:/dev/CoursIA-wt-14437"
CHEMIN_RACINE = "D:/quarantine/prune_quarantine"
CHEMIN_DEST = "D:/quarantine/prune_quarantine/20260101T000000-1-CoursIA-wt-14436"

GITDIR_SOUS_MODULE = (
    "D:/quarantine/prune_quarantine/20260101T000000-1-CoursIA-wt-14436"
    "/modules/Argumentum"
)

#: La preuve d'un sous-module dont les objets ont ete relus apres le
#: deplacement : les trois champs, dans cet ordre.
PREUVE_LISIBLE = {
    "gitdir": GITDIR_SOUS_MODULE,
    "readable": True,
    "reason": "",
}

#: La preuve d'un sous-module dont la lecture a echoue : le motif de
#: l'echec est nomme, et il ne l'est jamais deux fois.
PREUVE_ILLISIBLE = {
    "gitdir": GITDIR_SOUS_MODULE,
    "readable": False,
    "reason": "objects-alternates",
}


# --- le vocabulaire des motifs ------------------------------------------------


def test_chaque_motif_est_ecrit_une_seule_fois():
    """Un motif porte une cause ; deux ecritures divergeraient."""
    assert pwq.MOTIF_GITDIR_UNREADABLE == "gitdir-unreadable"
    assert pwq.MOTIF_DESTINATION_EXISTS == "quarantine-destination-exists"
    assert pwq.MOTIF_CREATE_FAILED == "quarantine-create-failed"
    assert pwq.MOTIF_MOVE_FAILED == "quarantine-move-failed"
    assert pwq.MOTIF_RESTORE_FAILED == "quarantine-restore-failed"
    assert pwq.MOTIF_EMPTY_MODULES == "quarantine-empty-modules"
    assert pwq.MOTIF_UNREADABLE == "quarantine-unreadable"
    assert pwq.MOTIF_DECONTAMINATION_FAILED == "decontamination-failed"


def test_les_motifs_fatals_sont_ceux_de_la_decision_de_la_passe():
    """Les deux modules qui classent les refus doivent dire la meme chose.

    `prune_worktree_decision` reconnait une panne par PREFIXE du
    message : si la voie de quarantaine nommailt un autre motif fatal,
    l'appelant classerait une panne comme un refus -- et la passe
    sortirait en 0 au lieu de 2.
    """
    assert set(pwq.MOTIFS_FATAL) == set(pwd.MOTIFS_QUARANTINE_FATALS)


def test_un_motif_fatal_est_reconnu_par_la_decision_de_la_passe():
    """Le classement de la passe voit bien la panne que le module nomme."""
    for motif in pwq.MOTIFS_FATAL:
        assert pwd.quarantine_refusal_is_fatal(f"{motif}:detail"), motif


def test_un_motif_de_refus_n_est_pas_lu_comme_une_panne():
    """Un refus ordinaire reste un refus : la passe sort en 0."""
    for motif in (
        pwq.MOTIF_GITDIR_UNREADABLE,
        pwq.MOTIF_DESTINATION_EXISTS,
        pwq.MOTIF_CREATE_FAILED,
        pwq.MOTIF_MOVE_FAILED,
        pwq.MOTIF_EMPTY_MODULES,
        pwq.MOTIF_UNREADABLE,
    ):
        assert not pwd.quarantine_refusal_is_fatal(motif), motif


# --- la forme de l'information ------------------------------------------------


def test_la_forme_de_l_information_est_fixe():
    """Memes cles, meme ordre : le rapport JSON en depend."""
    assert list(pwq.payload_already_quarantined([])) == [
        "quarantine", "modules", "decontaminated", "preserved",
    ]
    assert list(pwq.payload_empty_modules()) == [
        "quarantine", "modules", "preserved", "restored",
    ]
    assert list(pwq.payload_unreadable([])) == [
        "quarantine", "modules", "preserved", "restored",
    ]
    assert list(pwq.payload_decontamination_failed(CHEMIN_DEST, [])) == [
        "quarantine", "modules", "decontaminated", "preserved",
    ]
    assert list(pwq.payload_quarantined(CHEMIN_DEST, [], [])) == [
        "quarantine", "modules", "decontaminated", "preserved",
    ]


def test_une_information_qui_ne_porte_aucune_mesure_ne_declenche_pas_de_champ_vide():
    """Un champ absent se lirait « non mesure » : il ne doit pas etre vide."""
    assert pwq.payload_empty_modules()["modules"] == []
    assert pwq.payload_already_quarantined([])["modules"] == []


def test_le_chemin_de_quarantaine_est_nomme_tel_quel():
    """Le chemin ou sont les objets est une mesure, pas un resume."""
    infos = pwq.payload_quarantined(CHEMIN_DEST, [PREUVE_LISIBLE], ["A/B"])
    assert infos["quarantine"] == CHEMIN_DEST
    assert infos["decontaminated"] == ["A/B"]
    assert infos["preserved"] is True


def test_les_preuves_sont_copiees_et_non_partagees():
    """L'information ne doit pas.share la liste qu'elle recoit.

    Une liste partagee laisserait l'appelant modifier le rapport apres
    coup : la preuve rendue serait alors differente de la preuve
    mesuree.
    """
    proofs = [PREUVE_LISIBLE]
    infos = pwq.payload_unreadable(proofs)
    proofs.append(PREUVE_ILLISIBLE)
    assert len(infos["modules"]) == 1


def test_une_prise_dequarantaine_anterieure_ne_porte_que_ses_mesures():
    """La ou la quarantaine est ne peut pas etre devine : rien ne le dit."""
    infos = pwq.payload_already_quarantined(["A/B"])
    assert infos["quarantine"] is None
    assert infos["decontaminated"] == ["A/B"]
    assert infos["preserved"] is True


def test_un_modules_vide_ne_pretend_rien_preserver():
    """Rien n'a ete preserve : le dire est le point."""
    infos = pwq.payload_empty_modules()
    assert infos["preserved"] is False
    assert infos["restored"] is True


def test_une_preuve_non_tenue_nomme_les_preuves_reussies():
    """Le lecteur voit jusqu'ou la preservation tenait."""
    infos = pwq.payload_unreadable([PREUVE_LISIBLE, PREUVE_ILLISIBLE])
    assert infos["modules"] == [PREUVE_LISIBLE, PREUVE_ILLISIBLE]
    assert infos["preserved"] is False
    assert infos["restored"] is True


# --- le verdict de la preuve de preservation --------------------------------------


def test_sans_releve_un_magasin_vide_est_un_refus():
    """Sans rele avant, le contrat STRICT tient : on ne peut pas distinguer
    "deja vide" de "vide par le deplacement"."""
    assert pwq.judge_preservation(None, 0) == (False, "objects-empty")


def test_sans_releve_un_magasin_plein_est_accepte():
    """Sans rele avant, un magasin qui porte des objets est lu comme
    preserve."""
    assert pwq.judge_preservation(None, 12) == (True, "")


def test_un_magasin_qui_a_retreci_est_refuse():
    """Avec rele, le deplacement est un MOUVEMENT : seul un magasin qui a
    RETRECI est refuse."""
    assert pwq.judge_preservation(12, 11) == (False, "objects-shrank")


def test_un_magasin_qui_a_grossi_est_accepte():
    """Le geste n a rien perdu : le magasin a meme grossi."""
    assert pwq.judge_preservation(12, 20) == (True, "")


def test_un_magasin_stable_est_accepte():
    """Meme compte avant et apres : rien n a bouge."""
    assert pwq.judge_preservation(12, 12) == (True, "")


def test_un_magasin_deja_vide_avant_est_accepte_et_nomme():
    """Le magasin etait deja vide : le geste est convergent, rien n est
    perdu -- on l accepte et on le nomme, au lieu de le refuser a chaque
    passe."""
    assert pwq.judge_preservation(0, 0) == (True, "already-empty-before-move")


def test_un_magasin_vide_apres_remplissage_est_accepte():
    """Avant vide, apres plein : le geste a depose des objets, il n en a
    pas perdu."""
    assert pwq.judge_preservation(0, 5) == (True, "")


def test_les_motifs_de_preservation_sont_ceux_de_l_organe():
    """La raison d une preuve non tenue est ecrite UNE fois.

    On regarde les CHAINES du code de l organe : une docstring peut nommer
    un motif pour l expliquer, mais un litteral qui le reproduirait serait
    une seconde definition -- et les deux divergeraient.
    """
    litteraux = {
        noeud.value
        for noeud in ast.walk(ast.parse(ORGAN_PATH.read_text(encoding="utf-8")))
        if isinstance(noeud, ast.Constant) and isinstance(noeud.value, str)
    }
    assert pwq.MOTIF_OBJECTS_ABSENT == "objects-absent"
    assert pwq.MOTIF_OBJECTS_ALTERNATES == "objects-alternates"
    assert pwq.MOTIF_OBJECTS_EMPTY == "objects-empty"
    assert pwq.MOTIF_OBJECTS_SHRANK == "objects-shrank"
    assert pwq.MOTIF_ALREADY_EMPTY_BEFORE_MOVE == "already-empty-before-move"
    for motif in (
        pwq.MOTIF_OBJECTS_ABSENT,
        pwq.MOTIF_OBJECTS_ALTERNATES,
        pwq.MOTIF_OBJECTS_EMPTY,
        pwq.MOTIF_OBJECTS_SHRANK,
        pwq.MOTIF_ALREADY_EMPTY_BEFORE_MOVE,
    ):
        assert motif not in litteraux, motif


# --- la preuve de preservation ------------------------------------------------


def test_la_preuve_porte_ses_trois_champs_dans_le_meme_ordre():
    """La forme est FIXE : le lecteur du rapport y retrouve ses champs."""
    preuve = pwq.proof(GITDIR_SOUS_MODULE, True, "")
    assert list(preuve) == ["gitdir", "readable", "reason"]
    assert preuve == PREUVE_LISIBLE


def test_une_preuve_tenue_ne_nomme_pas_de_raison():
    """La raison est le motif de l'ECHEC : vide quand la preuve tient."""
    assert pwq.proof(GITDIR_SOUS_MODULE, True, "")["reason"] == ""


def test_une_preuve_non_tenue_nomme_sa_raison():
    """Une preuve non tenue doit dire pourquoi."""
    preuve = pwq.proof(GITDIR_SOUS_MODULE, False, "objects-alternates")
    assert preuve["readable"] is False
    assert preuve["reason"] == "objects-alternates"


# --- les verdicts -------------------------------------------------------------


def test_un_gitdir_illisible_est_un_refus_sans_information():
    """Rien n'est mesure : l'issue ne porte aucune information."""
    assert pwq.gitdir_unreadable() == (False, "gitdir-unreadable", None)


def test_un_refus_de_racine_reprend_le_motif_de_l_organe():
    """La racine est jugee par l'organe : le module rend le refus tel quel."""
    motif = f"{pwq.MOTIF_CREATE_FAILED}:detail"
    assert pwq.root_refused(motif) == (False, motif, None)


def test_une_destination_occupee_est_un_refus_nomme():
    """On ne marche pas sur une destination etrangere."""
    assert pwq.destination_exists() == (
        False, "quarantine-destination-exists", None)


def test_un_echec_de_creation_nomme_son_detail():
    """Le motif porte la cause brute : le lecteur sait quoi corriger."""
    verdict = pwq.create_failed("Permission denied")
    assert verdict == (False, "quarantine-create-failed:Permission denied", None)


def test_un_echec_de_deplacement_nomme_son_detail():
    """Idem pour le deplacement : le motif porte l'erreur brute."""
    verdict = pwq.move_failed("EXDEV")
    assert verdict == (False, "quarantine-move-failed:EXDEV", None)


def test_un_echec_de_restauration_est_une_panne_sans_information():
    """L'etat est incoherent : le motif FATAL ne porte aucune mesure."""
    verdict = pwq.restore_failed("restore-move-failed:x")
    assert verdict == (False, "quarantine-restore-failed:restore-move-failed:x", None)
    assert verdict[2] is None


def test_une_quarantaine_deja_faite_aboutit_avec_ses_preuves():
    """La voie aboutit : les objets sont preserves, les marqueurs sortis."""
    verdict = pwq.already_quarantined(["A/B"])
    assert verdict[0] is True
    assert verdict[1] == ""
    assert verdict[2] == {
        "quarantine": None,
        "modules": [],
        "decontaminated": ["A/B"],
        "preserved": True,
    }


def test_un_modules_vide_est_un_refus_qui_annule_le_geste():
    """Le geste est ANNULE : le depot reste dans l'etat ou la passe l'a
    trouve."""
    verdict = pwq.empty_modules()
    assert verdict[0] is False
    assert verdict[1] == "quarantine-empty-modules"
    assert verdict[2]["restored"] is True
    assert verdict[2]["preserved"] is False


def test_une_preuve_non_tenue_nomme_la_raison():
    """Le refus nomme la cause de la preuve non tenue."""
    verdict = pwq.unreadable("objects-alternates", [PREUVE_ILLISIBLE])
    assert verdict[0] is False
    assert verdict[1] == "quarantine-unreadable:objects-alternates"
    assert verdict[2]["modules"] == [PREUVE_ILLISIBLE]


def test_une_decontamination_ratee_garde_le_motif_de_l_echec():
    """Le motif reste celui de l'echec, et l'ou sont les objets est nomme."""
    message = f"{pwq.MOTIF_DECONTAMINATION_FAILED}:A/B:dest-exists"
    verdict = pwq.decontamination_failed(message, CHEMIN_DEST, [PREUVE_LISIBLE])
    assert verdict[0] is False
    assert verdict[1] == message
    assert verdict[2]["quarantine"] == CHEMIN_DEST
    assert verdict[2]["decontaminated"] == []
    assert verdict[2]["preserved"] is True


def test_une_decontamination_ratee_sur_marqueur_pendant_ne_porte_pas_d_information():
    """Aucun objet n'a bouge dans cette voie : rien n'est mesure."""
    message = f"{pwq.MOTIF_DECONTAMINATION_FAILED}:A/B:dest-exists"
    assert pwq.dangling_decontamination_failed(message) == (False, message, None)


def test_une_quarantaine_aboutie_porte_ses_trois_mesures():
    """Le succes porte l'ou sont les objets, la preuve, et les marqueurs
    sortis."""
    verdict = pwq.quarantined(CHEMIN_DEST, [PREUVE_LISIBLE], ["A/B"])
    assert verdict[0] is True
    assert verdict[1] == ""
    assert verdict[2] == {
        "quarantine": CHEMIN_DEST,
        "modules": [PREUVE_LISIBLE],
        "decontaminated": ["A/B"],
        "preserved": True,
    }


# --- l'escalade de la restauration ---------------------------------------------


def test_une_restauration_reussie_laisse_le_refus_nominal():
    """Le depot est revenu dans son etat : le refus nominal tient."""
    nominal = pwq.empty_modules()
    verdict = pwq.after_restore(True, "", nominal)
    assert verdict is nominal


def test_une_restauration_ratee_remplace_le_refus_par_le_motif_fatal():
    """L'etat est incoherent : le refus nominal ne suffit plus.

    Les objets sont en quarantaine ET le worktree n'est pas decontamine :
    une passe ulterieure, meme sans le drapeau, retirerait le worktree --
    et la purge detruirait les seuls objets restants.
    """
    nominal = pwq.empty_modules()
    verdict = pwq.after_restore(False, "restore-move-failed:x", nominal)
    assert verdict == (
        False, "quarantine-restore-failed:restore-move-failed:x", None)
    assert verdict[2] is None


def test_une_restauration_ratee_est_classee_panne_par_la_passe():
    """Le seul motif que le module escalade est bien une panne pour
    l'appelant."""
    verdict = pwq.after_restore(
        False, "restore-move-failed:x", pwq.unreadable("objects-shrank", []))
    assert pwd.quarantine_refusal_is_fatal(verdict[1])


def test_l_escalade_ne_touche_que_le_verdict_nominal():
    """L'escalade remplace le VERDICT, elle ne le complete pas."""
    nominal = pwq.unreadable("objects-shrank", [PREUVE_ILLISIBLE])
    verdict = pwq.after_restore(True, "ignored", nominal)
    assert verdict == nominal
    assert verdict[2]["modules"] == [PREUVE_ILLISIBLE]


# --- la couture avec l'organe --------------------------------------------------


def test_l_organe_delegue_les_verdicts_au_module():
    """L'organe ne redige plus les verdicts : il les demande.

    Un verdict reecrit dans l'organe divergence du module -- et le
    module ne decide plus de rien.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "prune_quarantine.gitdir_unreadable()" in source
    assert "prune_quarantine.already_quarantined(" in source
    assert "prune_quarantine.after_restore(" in source
    assert "prune_quarantine.quarantined(" in source


def test_les_motifs_ne_sont_plus_ecrits_dans_l_organe():
    """Un motif est ecrit UNE fois : dans le module qui le decide.

    On regarde les CHAINES du code de l'organe, pas sa prose : une
    docstring peut nommer un motif pour l'expliquer, mais un litteral
    qui le reproduirait serait une seconde definition -- et les deux
    divergeraient.
    """
    litteraux = {
        noeud.value
        for noeud in ast.walk(ast.parse(ORGAN_PATH.read_text(encoding="utf-8")))
        if isinstance(noeud, ast.Constant) and isinstance(noeud.value, str)
    }
    for motif in (
        pwq.MOTIF_GITDIR_UNREADABLE,
        pwq.MOTIF_DESTINATION_EXISTS,
        pwq.MOTIF_CREATE_FAILED,
        pwq.MOTIF_MOVE_FAILED,
        pwq.MOTIF_RESTORE_FAILED,
        pwq.MOTIF_EMPTY_MODULES,
        pwq.MOTIF_UNREADABLE,
        pwq.MOTIF_DECONTAMINATION_FAILED,
    ):
        assert motif not in litteraux, motif
        assert motif in MODULE_PATH.read_text(encoding="utf-8"), motif


def test_l_organe_importe_le_module_de_decision():
    """Le module est resolu comme son frère : le shim est le meme."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import prune_worktree_quarantine as prune_quarantine" in source


def test_le_organe_garde_la_frontiere_refus_panne():
    """La classification des refus reste dans le module de decision.

    Le module de quarantaine produit les messages ; c'est
    `prune_worktree_decision` qui dit de lui si c'est une panne. Deux
    modules, une frontiere, une seule table.
    """
    assert pwd.quarantine_refusal_is_fatal("quarantine-restore-failed:x")
    assert not pwd.quarantine_refusal_is_fatal("quarantine-move-failed:x")
    assert not pwd.quarantine_refusal_is_fatal("quarantine-empty-modules")


def test_le_module_est_importable_par_l_organe():
    """L'organe voit le module : le shim de resolution fonctionne."""
    assert pmw.prune_quarantine is pwq


# --- la purete du module -------------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE
    SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}")


def test_le_module_ne_lit_pas_l_horloge():
    """Le module ne LIT pas l'heure : il ne fait que decider."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de decision ne lit pas l'horloge ({nom}())"


def test_le_module_ne_touche_pas_le_disque():
    """Le module ne LIT ni n'ECRIT aucun fichier."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
        "mkdir", "rmdir", "unlink", "rename", "replace", "iterdir",
        "rglob", "glob", "stat", "exists", "is_dir", "is_file",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision ne touche pas le disque ({nom}())")


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne se relit pas lui-meme : la fleche est a sens unique."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "prune_merged_worktrees" not in alias.name, (
                    "le module de decision ne doit pas importer l'organe")
        elif isinstance(noeud, ast.ImportFrom):
            assert "prune_merged_worktrees" not in (noeud.module or ""), (
                "le module de decision ne doit pas importer l'organe")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorite : il ne rend aucun code
    de sortie, et l'organe reste le seul a decider du sien.

    Le verdict porte un booleen de REUSSITE et un motif : le troisieme
    element est une information, jamais un entier de sortie.
    """
    for verdict in (
        pwq.gitdir_unreadable(),
        pwq.destination_exists(),
        pwq.empty_modules(),
        pwq.unreadable("objects-alternates", []),
        pwq.quarantined(CHEMIN_DEST, [], []),
    ):
        assert isinstance(verdict[0], bool)
        assert isinstance(verdict[1], str)
        assert verdict[2] is None or isinstance(verdict[2], dict)


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
