#!/usr/bin/env python3
"""La couche de DECISION de la boucle du tapis, testee sur fixtures.

#26364 (T7) : la fonction `belt_pick_with_replacements` de
`scripts/pick_idle_grain.py` melangeait deux choses -- ce qui parle au
reseau, a l'horloge, au disque et au journal (les sondes de livraison,
de couverture, de claim, de gel, de marqueur et d'evenement, la lecture de
l'instantane, le mur de temps, le budget de sondes) et ce qui se DECIDE
(ce qu'un candidat devient -- servi, remplace dans la meme urne, ou signale
comme lecture non aboutie --, les predicats qui le disent, et la FORME
des entrees de rapport que ces decisions produisent).

La deuxieme moitie est desormais dans `scripts/ci/picker_belt_replacements.py` :
des fonctions PURES, dont voici les witnesses.

Ce que ces tests prouvent :
  * un CLAIM TENU ecarte le candidat et le motif rendu est la PHRASE
    HUMAINE du claim ; un claim ILLISIBLE est servi en fail-OPEN, mais
    l'echec de lecture est DIT ;
  * un GEL pose ecarte le candidat (toutes classes confondues) et le motif
    dit les DEUX regles qui posent un gel ; une lecture de gel en echec est
    un fail-OPEN assume et DIT ;
  * le PLAFOND EPIC ecarte et NOMME les sous-grains ouverts (au plus deux) ;
  * la LIVRAISON a quatre formes distinctes (marqueur RECENT, cloture
    TERMINALE, signal, PR couvrante) et le CONTENEUR une cinquieme --
    chacune avec sa forme exacte ;
  * les SONDES non emises ecartent avec leur motif nomme (mur de temps,
    plafond de sondes) ;
  * la FENETRE de service s'etend ou s'arrete, et la CONSOLIDATION expire
    ou non son marqueur ;
  * le module ne parle a PERSONNE : ni reseau, ni horloge, ni disque, ni
    journal (verifie sur son ARBRE SYNTAXTIQUE), et il n'importe JAMAIS
    l'organe.

Run: python -m pytest scripts/tests/test_picker_belt_replacements.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import picker_belt_replacements as pbr  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "picker_belt_replacements.py"
ORGANE_PATH = REPO_ROOT / "scripts" / "pick_idle_grain.py"

#: Les formes EXACTES que l'organe rend -- ecrites ici a la main, pas
#: reprises du module : ce sont les ANCRES du test. Une forme qui bouge
#: doit faire echouer CE test, pas passer en silence.
FORME_GEL = (
    "GEL (body) : l'item est gele. Regle A = ligne "
    "`[FROZEN] ...` dans le corps ; regle B = en-tete "
    "`[FROZEN]` dans le fil. Le degel consiste a retirer la "
    "ligne du corps, ou a poster `[UNFROZEN]` depuis une lane "
    "habilitee. Un `[RELEASED]` ne leve pas un gel. "
    "Candidat remplace dans la meme urne."
)

FORME_LIVRAISON_RECENT = (
    "LIVRAISON (recent) : marqueur de cloture sur le "
    "dernier commentaire ([DELIVERED] / "
    "[FROZEN] / [INFO] candidate-delivered)."
    " -- motif : un motif lu"
    " Candidat remplace hors budget de sonde."
)

FORME_LIVRAISON_CLOSE = (
    "LIVRAISON (dossier de cloture CLOSE) : le dossier "
    "`[CLOSURE PREFLIGHT]` de cette issue porte un "
    "verdict CLOSE -- elle est resolue, aucun grain a "
    "servir. Signal terminal : la regle des 48 h ne "
    "l'expire pas. Candidat remplace hors budget de "
    "sonde."
)

FORME_LIVRAISON_SIGNAL = (
    "LIVRAISON : SIGNAL LIVRAISON (label `candidate-delivered`) : "
    "le travail de cette issue est deja livre."
    " -- motif : un motif lu"
    " Candidat remplace dans la meme urne."
)

FORME_EN_COURS = (
    "EN COURS : PR #1234 [draft]"
    " Candidat remplace dans la meme urne."
)

FORME_CONTENEUR = (
    "LIVRAISON (conteneur) : le dernier commentaire "
    "porte le marqueur `[INFO] candidate-delivered` -- "
    "l'umbrella est livree, plus rien a faire dedans. "
    "Reservee au coordinateur/adjoint (urne `delivered`, "
    "#15069). Candidat remplace hors budget de sonde."
)

FORME_GPU = "GPU : [DEFER gpu-reservation hold] device tenu."

FORME_MUR_DE_TEMPS = (
    "mur de temps atteint : sonde non emise -- candidat ecarte, pas servi"
)

FORME_PLAFOND_SONDES = (
    "a sonder : plafond de sondes de livraison atteint -- livraison NON "
    "verifiee, candidat ecarte, pas servi"
)

FORME_CLAIM_TIMEOUT = (
    "budget de temps epuise : claim non verifie -- candidat ecarte, "
    "pas servi"
)

#: Le separateur de MOTIF : il vit chez son proprietaire (la grammaire de
#: livraison), le module ne le RECOPIE pas -- il le recoit en parametre.
MOTIF_SUFFIX = "-- motif : "


# --- 1. le CLAIM -------------------------------------------------------------


def test_un_claim_tenu_ecarte_le_candidat_avec_la_phrase_du_claim():
    """Le claim TENU retire le candidat, et le motif rendu est la PHRASE
    HUMAINE du claim -- elle dit QUI bloque et POURQUOI."""
    decision = pbr.claim_decision(
        "BLOCKED", "BLOQUE par une autre lane", code_tenu="BLOCKED")
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == "BLOQUE par une autre lane"


def test_un_claim_libre_laisse_servir_le_candidat():
    """Tout autre code que le claim TENU laisse passer : on ne refuse pas
    un grain faute de l'avoir verifie."""
    for code in ("FREE", "FREE_STALE", "OWNED_BY_ME", "ERROR"):
        decision = pbr.claim_decision(code, "libre", code_tenu="BLOCKED")
        assert decision.verdict == pbr.VERDIKT_SERVI
        assert decision.motif == ""


def test_un_claim_illisible_est_servi_mais_le_silence_est_interdit():
    """Le fail-OPEN est assume, le SILENCE ne l'est pas : une lecture en
    echec est DITE a la lane (#20265)."""
    assert pbr.claim_illisible(
        "ERROR", code_illisible="ERROR", lane="myia-po-2026:CoursIA")
    assert not pbr.claim_illisible(
        "ERROR", code_illisible="ERROR", lane=None)
    assert not pbr.claim_illisible(
        "FREE", code_illisible="ERROR", lane="myia-po-2026:CoursIA")


def test_la_forme_du_claim_lu_par_le_mur_de_temps_est_anchor():
    """Le mur de temps ne sert plus un grain dont le claim n'a jamais ete
    lu : le motif est nomme."""
    assert pbr.claim_timeout_entry() == FORME_CLAIM_TIMEOUT


# --- 2. le GEL --------------------------------------------------------------


def test_un_gel_pose_ecarte_le_candidat():
    """Le gel est un veto transversal, valable pour TOUTES les classes."""
    decision = pbr.gel_decision("body")
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_GEL
    assert not decision.illisible


def test_la_forme_du_gel_nomme_les_deux_regles_qui_le_posent():
    """Le motif dit les DEUX regles (corps et fil) et la seule voie qui
    leve le gel."""
    motif = pbr.gel_entry("body")
    assert "Regle A" in motif and "regle B" in motif
    assert "[UNFROZEN]" in motif
    assert "[RELEASED]" in motif
    assert motif == FORME_GEL


def test_une_lecture_de_gel_en_echec_est_servie_mais_dite():
    """Une lecture en echec est un fail-OPEN assume, mais DIT : un gel
    qu'on n'a pas mesure ne se devine pas."""
    decision = pbr.gel_decision(None)
    assert decision.verdict == pbr.VERDIKT_SERVI
    assert decision.illisible


def test_un_item_pas_gele_est_servi_sans_rien_signaler():
    """Pas de gel mesure : rien a dire."""
    decision = pbr.gel_decision(False)
    assert decision.verdict == pbr.VERDIKT_SERVI
    assert not decision.illisible


# --- 3. le PLAFOND EPIC -----------------------------------------------------


def test_le_plafond_epic_ecarte_et_nomme_le_sous_grain_ouvert():
    """Le motif nomme le sous-grain ouvert : « passe au candidat suivant »
    sans dire lequel revient a laisser la lane re-decouvrir."""
    decision = pbr.epic_decision("PLAFOND EPIC (#22500) : cause", [152])
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == (
        "PLAFOND EPIC (#22500) : cause Sous-grains ouverts : #152.")


def test_le_plafond_epic_nomme_au_plus_deux_sous_grains():
    """La forme du motif ne doit pas devenir un inventaire."""
    motif = pbr.epic_entry("PLAFOND EPIC (#22500) : cause", [1, 2, 3])
    assert motif.endswith("Sous-grains ouverts : #1, #2.")
    assert "#3" not in motif


def test_le_plafond_epic_sans_sous_grain_ouvre_dit_le_cause_seule():
    """Sans sous-grain ouvert, la cause suffit."""
    assert pbr.epic_entry("PLAFOND EPIC (#22500) : cause", []) == (
        "PLAFOND EPIC (#22500) : cause")


def test_hors_plafond_epic_aucune_decision_nest_prise():
    """Sans cause, le module ne decide rien : le candidat passe."""
    decision = pbr.epic_decision(None, [152])
    assert decision.verdict == pbr.VERDIKT_SERVI


# --- 4. la LIVRAISON --------------------------------------------------------


def test_le_marqueur_recent_ecarte_avec_sa_forme_nommee():
    """Le marqueur RECENT dit que le travail est deja fait."""
    decision = pbr.delivery_marker_decision(
        recent=True, expired=False, terminal=False, motif="un motif lu",
        motif_suffix=MOTIF_SUFFIX)
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_LIVRAISON_RECENT


def test_le_marqueur_recent_sans_motif_ne_dit_pas_de_motif():
    """Un motif fabrique serait pire qu'un motif absent : fail-OPEN, on
    ne l'invente pas."""
    decision = pbr.delivery_marker_decision(
        recent=True, expired=False, terminal=False, motif=None,
        motif_suffix=MOTIF_SUFFIX)
    assert "-- motif :" not in decision.motif


def test_un_marqueur_expire_ne_ecarte_plus():
    """Un marqueur de plus de 48 h ne dit plus que le travail est fait."""
    decision = pbr.delivery_marker_decision(
        recent=True, expired=True, terminal=False, motif="un motif lu",
        motif_suffix=MOTIF_SUFFIX)
    assert decision.verdict == pbr.VERDIKT_SERVI


def test_la_cloture_terminale_a_sa_propre_forme():
    """Une CLOTURE TERMINALE est un signal SANS HEURE : la regle des 48 h
    ne peut pas l'expirer, et la sortie le dit (#19253)."""
    decision = pbr.delivery_marker_decision(
        recent=True, expired=False, terminal=True, motif="un motif lu",
        motif_suffix=MOTIF_SUFFIX)
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_LIVRAISON_CLOSE
    assert "-- motif :" not in decision.motif


def test_le_signal_de_livraison_ecarte_avec_sa_forme():
    """Un travail deja livre prime sur un travail en cours."""
    decision = pbr.delivery_signal_decision(
        "SIGNAL LIVRAISON (label `candidate-delivered`) : le travail de "
        "cette issue est deja livre.", "un motif lu", MOTIF_SUFFIX)
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_LIVRAISON_SIGNAL


def test_sans_signal_de_livraison_la_decision_ne_precive_rien():
    """Pas de signal : pas d'ecartement de ce chef."""
    decision = pbr.delivery_signal_decision(None, "un motif lu", MOTIF_SUFFIX)
    assert decision.verdict == pbr.VERDIKT_SERVI


def test_la_pr_couvrante_ecarte_avec_sa_forme():
    """Le claim serait VOID au moment ou la lane le poserait : le motif
    nomme la PR."""
    decision = pbr.cover_decision("PR #1234 [draft]")
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_EN_COURS


def test_sans_pr_couvrante_la_decision_ne_precive_rien():
    """Aucune PR ouverte : le candidat passe."""
    assert pbr.cover_decision(None).verdict == pbr.VERDIKT_SERVI


def test_le_conteneur_livre_ecarte_avec_sa_forme():
    """Le marqueur [INFO] candidate-delivered sur une umbrella dit
    « plus rien a faire DEDANS »."""
    decision = pbr.container_decision(True)
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_CONTENEUR


def test_un_conteneur_illisible_est_servi_mais_le_silence_est_interdit():
    """L'etat de livraison du CONTENEUR est INCONNU, pas « libre » : le
    fail-OPEN est assume, l'echec est DIT (#17528)."""
    decision = pbr.container_decision(None)
    assert decision.verdict == pbr.VERDIKT_SERVI
    assert decision.illisible


def test_un_conteneur_libre_est_servi_sans_rien_signaler():
    """Conteneur non livre : rien a dire."""
    decision = pbr.container_decision(False)
    assert decision.verdict == pbr.VERDIKT_SERVI
    assert not decision.illisible


# --- 5. le GATE GPU ---------------------------------------------------------


def test_le_gate_gpu_ecarte_avec_son_marqueur_nomme():
    """Le verdict du gate est lu dans le JSON, jamais dans le code de
    sortie : le refus est NOMME."""
    decision = pbr.gpu_decision("[DEFER gpu-reservation hold] device tenu.")
    assert decision.verdict == pbr.VERDIKT_ECARTE
    assert decision.motif == FORME_GPU


def test_sans_verdict_gpu_la_decision_ne_precive_rien():
    """Aucun device tenu : le grain est servi."""
    assert pbr.gpu_decision(None).verdict == pbr.VERDIKT_SERVI


# --- 6. les SONDES non emises ----------------------------------------------


def test_le_mur_de_temps_ecarte_avec_son_motif_nomme():
    """Un candidat non lu n'est jamais servi : il est ecarte, et la raison
    est nommee (#22983)."""
    assert pbr.deadline_entry() == FORME_MUR_DE_TEMPS


def test_le_plafond_de_sondes_ecarte_avec_son_motif_nomme():
    """Le plafond ne peut plus servir un candidat NON VERIFIE : il est
    ecarte comme le mur, avec un motif nomme (c2817)."""
    assert pbr.probe_budget_entry() == FORME_PLAFOND_SONDES


def test_une_sonde_illisible_est_signalee():
    """Une sonde qui rend `None` n'a pas repondu : le fail-OPEN est assume,
    mais l'echec est DIT."""
    assert pbr.sonde_illisible(None)
    assert not pbr.sonde_illisible(False)


def test_l_admission_d_une_sonde_place_le_mur_avant_le_plafond():
    """L'echeance passe AVANT le plafond de sondes : les deux sont
    fail-CLOSED, et un candidat non lu n'est jamais servi."""
    assert pbr.probe_admission(expired=True, budget_left=0) == (
        pbr.SONDE_MUR_ATTEINT)
    assert pbr.probe_admission(expired=False, budget_left=0) == (
        pbr.SONDE_PLAFOND_EPUISE)
    assert pbr.probe_admission(expired=False, budget_left=3) == pbr.SONDE_EMISE


# --- 7. la FENETRE de service ----------------------------------------------


def test_la_tranche_vaut_la_fenetre_entiere_sauf_fenetre_vide():
    """Une tranche vaut la fenetre parcourue, sauf quand la fenetre est
    vide : alors une seule position, pour que la boucle avance malgre
    tout."""
    assert pbr.service_tranche(70) == 70
    assert pbr.service_tranche(0) == 1


def test_la_fenetre_ne_s_etend_pas_quand_le_quota_est_atteint():
    """Le quota atteint : plus rien a chercher, la boucle s'arrete."""
    assert pbr.service_window_extension(
        grains_atteints=True, expire=False, window=10, tranche=10,
        pool_size=40, pool=[], claims={}) is None


def test_la_fenetre_ne_s_etend_pas_apres_le_mur_de_temps():
    """Le mur de temps borne l'extension : plus aucune sonde n'est emise."""
    assert pbr.service_window_extension(
        grains_atteints=False, expire=True, window=10, tranche=10,
        pool_size=40, pool=[], claims={}) is None


def test_la_fenetre_ne_s_etend_pas_quand_elle_a_atteint_le_pool():
    """L'extension ne sert jamais un candidat que la lane n'aurait pas pu
    voir sans elle."""
    assert pbr.service_window_extension(
        grains_atteints=False, expire=False, window=40, tranche=10,
        pool_size=40, pool=[], claims={}) is None


def test_la_fenetre_s_etend_de_une_tranche_et_amene_les_numeros_frais():
    """La tranche neuve apporte les numeros qui n'etaient pas claims : ils
    doivent etre PRIMES avant d'etre servis (#22983)."""
    # La fenetre se compte en POSITIONS dans le pool : le numero 10 est
    # le dixieme candidat, pas le premier.
    pool = [{"number": n} for n in range(20)]
    extension = pbr.service_window_extension(
        grains_atteints=False, expire=False, window=10, tranche=5,
        pool_size=20, pool=pool, claims={10: ("FREE", "libre")})
    assert extension is not None
    fenetre, frais = extension
    assert fenetre == 15
    assert frais == [11, 12, 13, 14]


def test_la_fenetre_ne_cherche_pas_un_numero_deja_claim():
    """Un numero deja claim n'a pas besoin d'etre re-prime."""
    pool = [{"number": n} for n in range(13)]
    extension = pbr.service_window_extension(
        grains_atteints=False, expire=False, window=10, tranche=3,
        pool_size=13, pool=pool,
        claims={10: ("FREE", "libre"), 11: ("FREE", "libre")})
    assert extension is not None
    assert extension[1] == [12]


# --- 8. la CONSOLIDATION ----------------------------------------------------


def test_le_marqueur_d_une_consolidation_expire_apres_48h():
    """Une tranche peut etre livree depuis plus de 48 h sans que la
    consolidation soit finie (#22500)."""
    assert pbr.consolidation_expiry(
        delivered=True, recent=True, has_stamp=True, age_hours=72.0,
        lag_hours=48)
    assert not pbr.consolidation_expiry(
        delivered=True, recent=True, has_stamp=True, age_hours=10.0,
        lag_hours=48)


def test_un_marqueur_sans_heure_ne_peut_pas_expirer():
    """Une CLOTURE TERMINALE (pas d'heure) est inexpirable : c'est le
    contrat #19253."""
    assert not pbr.consolidation_expiry(
        delivered=True, recent=True, has_stamp=False, age_hours=None,
        lag_hours=48)


def test_la_cloture_terminale_est_reconnue():
    """Un dossier CLOSE porte un signal SANS HEURE : la regle des 48 h ne
    peut pas l'expirer."""
    assert pbr.consolidation_terminal_closure(delivered=True, has_stamp=False)
    assert not pbr.consolidation_terminal_closure(delivered=True,
                                                   has_stamp=True)
    assert not pbr.consolidation_terminal_closure(delivered=False,
                                                   has_stamp=False)


def test_la_derniere_livraison_par_pr_au_dela_de_48h_ne_ecarte_plus():
    """Une consolidation accumule les PRs : une tranche mergee depuis
    plus de 48 h ne dit plus que la consolidation est finie."""
    assert pbr.merged_pr_expiry(age_hours=72.0, lag_hours=48)
    assert not pbr.merged_pr_expiry(age_hours=10.0, lag_hours=48)
    assert not pbr.merged_pr_expiry(age_hours=None, lag_hours=48)


# --- 9. le COMPTE des livraisons en attente ---------------------------------


def test_le_compte_des_livraisons_en_attente_ignore_les_autres_causes():
    """Seules les causes de LIVRAISON comptent : un gel n'est pas une
    livraison en attente."""
    withheld = [
        ({"number": 1}, "LIVRAISON (recent) : marqueur de cloture"),
        ({"number": 2}, "LIVRAISON : SIGNAL LIVRAISON"),
        ({"number": 3}, "GEL (body) : l'item est gele"),
        ({"number": 4}, "EN COURS : PR #1"),
    ]
    assert pbr.count_pending_deliveries(withheld) == 2
    assert pbr.count_pending_deliveries([]) == 0


# --- 10. la purete du module ------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE
    SYNTAXTIQUE.

    La lecture se fait sur l'arbre et non sur le texte : la docstring du
    module parle de reseau et d'horloge pour dire ce que le module ne fait
    PAS, et un tri par motif la confondrait avec un appel reel.
    """
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent", "argparse", "datetime", "random", "http", "ftplib",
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


def test_le_module_n_appelle_ni_le_journal_ni_le_disque():
    """Aucun `print`, aucune `open`, aucun `sleep` : le module se teste
    hors ligne, sur des fixtures enregistrees."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
        "input", "eval", "exec", "compile", "__import__",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que decider sur des
    donnees recues."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de decision ne lit pas l'horloge ({nom}())"


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme.

    Un module de decision qui importerait l'organe formerait un cycle :
    l'organe importerait le module, qui importerait l'organe.
    """
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            noms = [alias.name for alias in noeud.names]
        elif isinstance(noeud, ast.ImportFrom):
            noms = [noeud.module or ""]
        else:
            continue
        for nom in noms:
            assert nom not in ("pick_idle_grain", "scripts"), (
                f"le module de decision ne doit pas importer l'organe ({nom})")


def test_le_module_ne_decide_pas_de_verdict_tout_seul():
    """Un module de decision ne rend AUCUN code de sortie a la ligne de
    commande : il rend des decisions, l'organe les applique."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "def main(" not in source
    assert "sys.exit" not in source
    assert "__main__" not in source


# --- 11. la frontiere avec l'organe -----------------------------------------


def test_le_vocabulaire_du_claim_reste_a_son_proprietaire():
    """Une seule definition, jamais deux : les codes de claim et le
    separateur de motif restent chez l'organe et la grammaire, le module
    les recoit en parametre."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "CLAIM_CODE_BLOCKED" not in source
    assert "CLAIM_CODE_ERROR" not in source
    assert "MOTIF_SUFFIX" not in source
    assert "CONSOLIDATION_LAG_H" not in source


def test_l_organe_appelle_le_module_pour_la_decision():
    """La decision ne se decide pas a deux endroits : l'organe appelle le
    module, et le module ne connait que des observations."""
    source = ORGANE_PATH.read_text(encoding="utf-8")
    assert "picker_belt_replacements.claim_decision(" in source
    assert "picker_belt_replacements.gel_decision(" in source
    assert "picker_belt_replacements.epic_decision(" in source
    assert "picker_belt_replacements.delivery_marker_decision(" in source
    assert "picker_belt_replacements.delivery_signal_decision(" in source
    assert "picker_belt_replacements.cover_decision(" in source
    assert "picker_belt_replacements.container_decision(" in source
    assert "picker_belt_replacements.gpu_decision(" in source
    assert "picker_belt_replacements.service_window_extension(" in source
    assert "picker_belt_replacements.count_pending_deliveries(" in source


def test_l_organe_garde_les_effets_et_le_module_garde_la_decision():
    """Le module ne parle a personne : l'organe garde le reseau, l'horloge,
    l'instantane et le journal. Aucune sonde n'est appelee depuis le
    module, et le module ne lit pas l'heure."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    for interdit in ("time.monotonic", "datetime.now", "subprocess",
                      "requests", "gh_api"):
        assert interdit not in source, (
            f"le module de decision ne doit pas parler au reseau ({interdit})")


def test_le_prefixe_des_livraisons_vit_dans_le_module():
    """Le prefixe qui fait compter une livraison en attente vit dans le
    module, chez lui : l'organe le re-expose sans le recopier."""
    assert pbr.LIVRAISON == "LIVRAISON"
    assert pbr.count_pending_deliveries(
        [({"number": 1}, "LIVRAISON : x")]) == 1
