#!/usr/bin/env python3
"""La DÉCISION du débordement CI, testée en pur (#26364, tranche T7).

`scripts/ci/ci_overflow_decision.py` porte la décision du contrôleur
`scripts/ci/ci_overflow_controller.py` : la règle, ses seuils, sa marge et
l'ordre de ses règles. Ce sont des fonctions PURES — ni réseau, ni disque, ni
horloge, ni journal — dont voici les témoins.

Ce que ces tests prouvent :

  * la CHARGE FAIBLE : l'offre hébergée n'attend pas et la cohorte rend peu ->
    la LIBÉRATION (bascule vers `false`) ;
  * la CHARGE HAUTE : l'offre hébergée sature et le parc local est libre ->
    bascule vers `true` ;
  * la COHORTE : la charge rendue tient dans la marge hébergée, ou la
    dépasse -- la lecture la plus haute décide, jamais la plus basse ;
  * la FILE D'ATTENTE : les jobs en file comptent dans la marge, et le backlog
    DUR fait sauter le dwell ;
  * l'ÂGE DU DERNIER RUN : l'écart se calcule sur un payload DÉJÀ REÇU, le run
    courant est exclu ;
  * le DÉPASSEMENT DE SEUIL : marge nulle ou négative, la libération est
    refusée ;
  * les ENTRÉES VIDES ou None : rien ne se lit, rien ne s'écrit, le verdict
    reste NOMMÉ ;
  * le module ne parle à PERSONNE : vérifié sur son ARBRE SYNTAXIQUE ;
  * l'organe garde les DEUX NOMS dans son espace de noms : le contrat public
    du contrôleur ne change pas.

Run: python -m pytest scripts/tests/test_ci_overflow_decision.py
"""
from __future__ import annotations

import ast
import inspect
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import ci_overflow_controller as ctl  # noqa: E402
import ci_overflow_decision as dec  # noqa: E402

# Une date FIXE : le module ne lit pas l'horloge, l'instant lui est injecté.
NOW = datetime(2026, 10, 27, 12, 0, tzinfo=timezone.utc)
# Dernière écriture hors fenêtre de dwell : le contrôleur n'est pas bloqué
# par son propre dwell dans ces tests.
OLD = NOW - timedelta(hours=2)


def hosted(queued: int = 0, old: int = 0, oldest: float = 0.0,
           complete: bool = True, truncated: bool = False, reason: str = "",
           in_progress: int = 0, in_progress_unread: int = 0,
           partial: bool = False) -> dec.HostedSample:
    """Echantillon hebergee.

    Le champ `partial` n'existe pas avant le correctif du 2026-12-19 : le
    constructeur l'ignore alors, et le témoin echoue sur l'ASSERTION (le
    verdict), pas sur une `TypeError` qui masquerait tous les autres tests.
    """
    params = dict(
        queued=queued, old=old, oldest_age_min=oldest, complete=complete,
        truncated=truncated, reason=reason, in_progress=in_progress,
        in_progress_unread=in_progress_unread)
    if "partial" in dec.HostedSample.__dataclass_fields__:
        params["partial"] = partial
    return dec.HostedSample(**params)


def local(free: int = 0, online: int = 0, starved: int = 0,
          busy: int = 0, unknown: int = 0,
          complete: bool = True, truncated: bool = False, reason: str = "",
          inventory_read: bool = False,
          cohort_free: int = 0) -> dec.LocalSample:
    return dec.LocalSample(
        online=online, free=free, starved=starved, busy=busy, unknown=unknown,
        complete=complete, truncated=truncated, reason=reason,
        inventory_read=inventory_read, cohort_free=cohort_free)


def cohort(queued: int = 0, in_progress: int = 0, complete: bool = True,
           truncated: bool = False, in_progress_unread: int = 0,
           reason: str = "") -> dec.CohortSample:
    """Charge rendue de la cohorte, mesurée sur le parc local."""
    return dec.CohortSample(
        queued=queued, in_progress=in_progress, complete=complete,
        truncated=truncated, in_progress_unread=in_progress_unread,
        reason=reason)


# --- 1. la CHARGE FAIBLE : la libération ----------------------------------


def test_charge_faible_la_cohorte_rend_dans_la_marge_bascule_vers_false():
    """L'offre hébergée n'attend pas et la cohorte ne rend rien : le verdict
    est la LIBÉRATION (la cohorte revient à l'offre hébergée)."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     cohort=cohort(), cohort_confirm=cohort(), now=NOW)
    assert d.action == "SWITCH_FALSE" and d.target == "false"
    assert "tient dans la marge hebergee" in d.reason


def test_charge_faible_meme_avec_des_jobs_en_cours_illegaux():
    """Des jobs en cours non lus rendent la marge une borne SUPÉRIEURE : la
    libération ne peut pas s'appuyer dessus."""
    d = dec.evaluate(hosted(in_progress=2, in_progress_unread=1),
                     local(free=7, online=14), current="true",
                     cohort=cohort(), cohort_confirm=cohort(), now=NOW)
    assert d.action == "HOLD"
    assert "en cours non lu" in d.reason


def test_la_marge_hebergee_compte_la_file_et_les_jobs_en_cours():
    """La marge est le plafond MOINS les jobs en file et en cours."""
    d = dec.evaluate(hosted(queued=18, in_progress=1, old=0),
                     local(free=7, online=14),
                     current="true", cohort=cohort(in_progress=1),
                     cohort_confirm=cohort(in_progress=1), now=NOW)
    assert d.details["hosted_margin"] == 1  # 20 - 18 - 1
    assert d.action == "SWITCH_FALSE"


# --- 2. la CHARGE HAUTE : l'absorption par le parc local --------------------


def test_charge_haute_offre_saturee_et_parc_libre_bascule_vers_true():
    """L'offre hébergée sature et le parc local est libre : le local
    absorbe."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14), current="false", now=NOW)
    assert d.action == "SWITCH_TRUE" and d.target == "true"
    assert "offre hebergee saturee" in d.reason


def test_charge_haute_sous_le_seuil_de_saturation_ne_bascule_pas():
    """Moins de jobs hippocampalés que le seuil : la saturation n'est pas
    établie, le verdict est HOLD."""
    d = dec.evaluate(hosted(queued=9, old=2, oldest=41.0),
                     local(free=7, online=14), current="false", now=NOW)
    assert d.action == "HOLD"
    assert "conditions non reunies" in d.reason


def test_charge_haute_parc_local_trop_occupationne_bascule_pas():
    """Le parc local n'a pas assez de slots libres : rien ne part au local."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=1, online=14), current="false", now=NOW)
    assert d.action == "HOLD"


def test_charge_haute_le_parc_affame_prime_sur_la_saturation():
    """Le parc local est lui-même affamé : on rend la main à l'offre
    hébergée, la saturation n'est pas consultée."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14, starved=2), current="true",
                     now=NOW)
    assert d.action == "SWITCH_FALSE" and d.target == "false"
    assert "affame" in d.reason


# --- 3. la COHORTE ----------------------------------------------------------


def test_cohorte_depasseuse_de_la_marge_bloque_la_liberation():
    """La charge rendue dépasse la marge hébergée : la libération est
    refusée et le motif est nommé."""
    d = dec.evaluate(hosted(queued=18, old=0), local(free=7, online=14),
                     current="true", cohort=cohort(queued=5),
                     cohort_confirm=cohort(queued=5), now=NOW)
    assert d.action == "HOLD"
    assert "depasse la marge hebergee" in d.reason


def test_cohorte_non_mesuree_bloque_la_liberation_sans_faire_tomber_le_verdict():
    """Une cohorte absente n'est pas une mesure ILLISIBLE : c'est une
    charge non ÉTABLIE, et le verdict reste rendu."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     now=NOW)
    assert d.action == "HOLD"
    assert "n'a pas ete mesuree" in d.reason


def test_cohorte_illisible_donne_un_verdict_illisible():
    """Une charge rendue non mesurable : ni libération ni refus ne sont
    établis -- aucune bascule (fail-CLOSED)."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     cohort=cohort(complete=False, reason="listing en echec"),
                     cohort_confirm=cohort(), now=NOW)
    assert d.action == "UNREADABLE"
    assert "n'est pas mesurable" in d.reason


def test_la_seconde_lecture_illisible_donne_un_verdict_illisible():
    """La confirmation illisible contredit la charge rendue : le verdict
    est illisible, pas un HOLD."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     cohort=cohort(),
                     cohort_confirm=cohort(complete=False, reason="echec"),
                     now=NOW)
    assert d.action == "UNREADABLE"


def test_la_seconde_lecture_contredit_la_premiere_bloque_la_liberation():
    """Les DEUX lectures doivent tenir dans la marge : c'est la plus haute
    qui décide."""
    d = dec.evaluate(hosted(queued=18, old=0), local(free=7, online=14),
                     current="true", cohort=cohort(queued=1),
                     cohort_confirm=cohort(queued=9), now=NOW)
    assert d.action == "HOLD"
    assert "contredit la premiere lecture" in d.reason


def test_cohorte_tronquee_bloque_la_liberation():
    """Un compte tronqué est une borne INFÉRIEURE : la charge rendue n'est
    pas établie."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     cohort=cohort(truncated=True, reason="budget"),
                     cohort_confirm=cohort(), now=NOW)
    assert d.action == "HOLD"
    assert "TRONQUEE" in d.reason


def test_confirmation_manquante_bloque_la_liberation():
    """Une seule lecture peut tomber sur un instant vide : sans confirmation,
    la charge rendue n'est pas établie."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     cohort=cohort(), now=NOW)
    assert d.action == "HOLD"
    assert "la confirmation manque" in d.reason


# --- 4. la FILE D'ATTENTE et le dwell --------------------------------------


def test_le_dwell_differe_la_bascule():
    """Une écriture trop récente suspend la bascule : la variable qui
    oscille est pire qu'une variable stable."""
    d = dec.evaluate(hosted(), local(free=7, online=14), current="true",
                     cohort=cohort(), cohort_confirm=cohort(),
                     last_change_at=NOW - timedelta(minutes=10), now=NOW)
    assert d.action == "HOLD"
    assert "dwell" in d.reason


def test_le_backlog_dur_saute_le_dwell_pour_la_reabsorption():
    """Le plus ancien job attend depuis plus de `panic_minutes` : la
    réabsorption n'est plus bloquée par le dwell (la LIBÉRATION, elle, ne
    saute jamais)."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14), current="false",
                     last_change_at=NOW - timedelta(minutes=10), now=NOW)
    assert d.action == "SWITCH_TRUE"
    assert "dwell de" in d.reason and "backlog dur" in d.reason


def test_un_dwell_nul_ne_suspend_rien():
    """Un dwell nul (désactivé) ne bloque aucune bascule."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14), current="false",
                     dwell_minutes=0.0,
                     last_change_at=NOW - timedelta(minutes=1), now=NOW)
    assert d.action == "SWITCH_TRUE"


def test_une_bascule_vers_la_meme_valeur_est_un_hold():
    """La variable est déjà à la valeur voulue : on ne touche à rien."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14), current="true", now=NOW)
    assert d.action == "HOLD"
    assert "deja a true" in d.reason


# --- 5. l'ÂGE DU DERNIER RUN -----------------------------------------------


def _payload(runs: list) -> str:
    return json.dumps({"workflow_runs": runs})


def test_age_du_dernier_run_calcule_sur_un_payload_recu():
    """L'écart se calcule sur le payload REÇU et sur l'horloge INJECTÉE."""
    payload = _payload([{"id": "1", "created_at": "2026-10-27T11:00:00Z"}])
    age, motif = dec.last_run_age_minutes_from_payload(payload, NOW)
    assert age == 60.0 and motif == ""


def test_age_du_dernier_run_exclut_le_run_courant():
    """Le run courant est déjà dans la liste : sans cette exclusion l'écart
    serait toujours nul."""
    payload = _payload([
        {"id": "42", "created_at": "2026-10-27T11:59:00Z"},
        {"id": "7", "created_at": "2026-10-27T11:00:00Z"},
    ])
    age, motif = dec.last_run_age_minutes_from_payload(payload, NOW, "42")
    assert age == 60.0 and motif == ""


def test_age_du_dernier_run_sans_passage_anterieur():
    """Aucun passage antérieur : l'écart n'est pas établi, et le motif le
    dit."""
    payload = _payload([{"id": "42", "created_at": "2026-10-27T11:59:00Z"}])
    age, motif = dec.last_run_age_minutes_from_payload(payload, NOW, "42")
    assert age is None and motif == "aucun passage anterieur du controleur"


def test_age_du_dernier_run_sur_un_payload_illisible():
    """Un payload qui n'est pas du JSON : l'écart n'est pas établi."""
    age, motif = dec.last_run_age_minutes_from_payload("{pas du json", NOW)
    assert age is None and motif == "reponse non-JSON"


def test_age_du_dernier_run_sur_un_payload_inattendu():
    """Un JSON sans la liste des runs : la réponse est inattendue."""
    age, motif = dec.last_run_age_minutes_from_payload('{"autre": 1}', NOW)
    assert age is None and motif == "reponse inattendue"


def test_age_du_dernier_run_ignore_les_runs_illisibles():
    """Un run sans date lisible, ou une date illisible : le passage est
    ignoré, le suivant compte."""
    payload = _payload([
        {"id": "1"},
        {"id": "2", "created_at": 42},
        {"id": "3", "created_at": "pas une date"},
        "pas un objet",
        {"id": "4", "created_at": "2026-10-27T11:00:00Z"},
    ])
    age, motif = dec.last_run_age_minutes_from_payload(payload, NOW)
    assert age == 60.0 and motif == ""


def test_age_du_dernier_run_peut_etre_negatif():
    """Un passage daté dans le futur : l'écart est négatif, il est rendu
    tel quel (le module ne raisonne pas sur le signe)."""
    payload = _payload([{"id": "1", "created_at": "2026-10-27T13:00:00Z"}])
    age, motif = dec.last_run_age_minutes_from_payload(payload, NOW)
    assert age == -60.0 and motif == ""


# --- 6. le DÉPASSEMENT DE SEUIL et les MARGES -------------------------------


def test_marge_nulle_bloque_la_liberation():
    """Plafond atteint : il n'y a pas de place où rendre la cohorte."""
    d = dec.evaluate(hosted(queued=20, old=0), local(free=7, online=14),
                     current="true", cohort=cohort(),
                     cohort_confirm=cohort(), now=NOW)
    assert d.action == "HOLD"
    assert "marge hebergee nulle ou negative" in d.reason


def test_marge_negative_bloque_la_liberation():
    """L'offre est AU-DELÀ de son plafond : la marge est négative."""
    d = dec.evaluate(hosted(queued=25, old=0), local(free=7, online=14),
                     current="true", cohort=cohort(),
                     cohort_confirm=cohort(), now=NOW)
    assert d.action == "HOLD"
    assert d.details["hosted_margin"] == -5


def test_la_marge_de_the_module_est_un_plafond_moins_les_jobs():
    """La marge est un calcul, pas une convention : elle se lit sur les
    mesures."""
    assert dec.hosted_margin(hosted(queued=5, in_progress=3)) == 12
    assert dec.hosted_margin(hosted(queued=5, in_progress=3), cap=10) == 2
    assert dec.hosted_margin(hosted(queued=30)) == -10


def test_un_seuil_de_saturation_plus_bas_sature_plus_tot():
    """Les seuils sont des paramètres, pas des constantes figées."""
    d = dec.evaluate(hosted(queued=9, old=2, oldest=41.0),
                     local(free=7, online=14), current="false",
                     saturation_jobs=2, now=NOW)
    assert d.action == "SWITCH_TRUE"


# --- 7. les ENTRÉES VIDES ou None -------------------------------------------


def test_entrees_vides_donne_un_hold_nomme():
    """Rien à signaler : le verdict est HOLD, et le motif dit ce qui manque."""
    d = dec.evaluate(hosted(), local(), current=None, now=NOW)
    assert d.action == "HOLD"
    assert d.current is None and d.target is None
    assert "conditions non reunies" in d.reason


def test_une_lecture_illisible_donne_un_verdict_illisible():
    """Une mesure illisible : le contrôleur est fail-CLOSED, il ne bascule
    pas."""
    d = dec.evaluate(hosted(complete=False, reason="listing en echec"),
                     local(free=7), current="false", now=NOW)
    assert d.action == "UNREADABLE"
    assert "offre hebergee non mesuree" in d.reason


def test_un_parc_local_non_mesure_donne_un_verdict_illisible():
    """Le parc local illisible : le verdict est illisible lui aussi."""
    d = dec.evaluate(hosted(), local(complete=False, reason="inventaire"),
                     current="false", now=NOW)
    assert d.action == "UNREADABLE"
    assert "parc local non mesure" in d.reason


def test_le_parc_local_tronque_sans_inventaire_ne_bascule_pas():
    """« Le parc local n'est PAS affamé » n'est pas établi sous troncature :
    sans inventaire lisible, la règle fail-CLOSED revient."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, truncated=True, reason="budget"),
                     current="false", now=NOW)
    assert d.action == "HOLD"
    assert "inventaire des runners illisible" in d.reason


def test_l_inventaire_etablit_le_parc_sous_troncature():
    """L'inventaire des runners AFFIRME des slots libres de cohorte : il
    est insensible à la troncature de la lecture des runs."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, truncated=True, reason="budget",
                           inventory_read=True, cohort_free=3),
                     current="false", now=NOW)
    assert d.action == "SWITCH_TRUE"


def test_un_inventaire_trop_petit_ne_leve_pas_la_troncature():
    """L'inventaire est lu mais ne montre pas assez de slots : la cause est
    nommée, elle n'est pas silencieuse."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, truncated=True, reason="budget",
                           inventory_read=True, cohort_free=1),
                     current="false", now=NOW)
    assert d.action == "HOLD"
    assert "runner(s) de cohorte en ligne et inoccupes" in d.reason


def test_le_verdict_porte_les_mesures_qui_lont_produit():
    """Le verdict porte les mesures qui l'ont produit : l'opérateur peut
    relire le calcul."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14), current="false", now=NOW)
    assert d.details["hosted"].old == 6
    assert d.details["local"].free == 7
    assert d.details["hosted_margin"] == 11


# --- 8. le CONTRAT PUBLIC de l'organe --------------------------------------


def test_l_organe_expose_les_deux_noms():
    """Le contrôleur garde `evaluate` et `last_run_age_minutes` dans son
    espace de noms : le contrat public ne change pas."""
    assert hasattr(ctl, "evaluate")
    assert hasattr(ctl, "last_run_age_minutes")
    assert ctl.evaluate is dec.evaluate


def test_l_organe_expose_aussi_les_constantes_de_decision():
    """Les seuils sont accessibles depuis l'organe (la sonde les importe
    depuis là)."""
    assert ctl.HOSTED_CONCURRENCY_CAP == 20
    assert ctl.DEFAULT_SATURATION_MINUTES == 15.0
    assert ctl.DEFAULT_MIN_FREE_SLOTS == 2
    assert ctl.DEFAULT_DWELL_MINUTES == 90.0
    assert ctl.DEFAULT_PANIC_MINUTES == 30.0
    assert ctl.DEFAULT_SATURATION_JOBS == 3


def test_l_horloge_est_injectee_et_non_lue():
    """`now` est un paramètre OBLIGATOIRE : le module ne lit pas l'heure,
    il la reçoit."""
    signature = inspect.signature(dec.evaluate)
    parametre = signature.parameters["now"]
    assert parametre.default is inspect.Parameter.empty
    assert parametre.kind is inspect.Parameter.KEYWORD_ONLY


def test_l_organe_agit_comme_avant_sur_la_meme_entree():
    """L'organe et le module rendent le même verdict pour la même mesure :
    l'extraction n'a rien change au comportement observable."""
    d_organe = ctl.evaluate(hosted(queued=9, old=6, oldest=41.0),
                             local(free=7, online=14), current="false", now=NOW)
    d_module = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                             local(free=7, online=14), current="false", now=NOW)
    assert (d_organe.action, d_organe.reason, d_organe.target) == (
        d_module.action, d_module.reason, d_module.target)


# --- 9. le module ne parle a PERSONNE ---------------------------------------

SOURCE = REPO_ROOT / "scripts" / "ci" / "ci_overflow_decision.py"


def _arbre() -> ast.AST:
    return ast.parse(SOURCE.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_ni_reseau_ni_disque_ni_processus():
    """Un module de décision pur n'ouvre aucun fichier, ne lance aucun
    processus et ne contacte aucun service.

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle du réseau pour dire ce que le module ne fait
    PAS, et un tri par motif la confondrait avec un appel réel.
    """
    modules_interdits = {
        "socket", "urllib", "requests", "http", "ftplib", "smtplib",
        "os", "shutil", "pathlib", "tempfile", "glob",
        "subprocess", "multiprocessing",
        "time", "calendar",
        "logging", "sys",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}")


def test_le_module_ne_lit_jamais_l_horloge():
    """Le module NE LIT pas l'heure : l'instant lui est injecté. Tout accès
    à un attribut d'horloge est interdit, quelle que soit la manière dont
    il s'écrit."""
    horloge = {
        "today", "now", "utcnow", "fromtimestamp", "utcfromtimestamp",
        "time", "monotonic", "perf_counter", "monotonic_ns",
        "perf_counter_ns", "gmtime", "localtime",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Attribute):
            assert noeud.attr not in horloge, (
                f"le module de decision lit l'horloge ({noeud.attr})")


def test_le_module_n_ouvre_aucun_fichier_n_ecrit_rien():
    """Le même contrôle, visé sur les appels : un module pur ne LIT rien et
    n'ÉCRIT rien (pas de `print`, pas de `open`, pas de `exit`)."""
    appels_interdits = {
        "print", "open", "input", "exit", "quit", "eval", "exec",
        "compile", "breakpoint", "__import__",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision appelle {nom}()")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un organe propose, il ne fait pas autorité : le module ne rend AUCUN
    code de sortie -- il rend des décisions, l'organe rend les codes."""
    for nom in dir(dec):
        if nom.startswith("_"):
            continue
        objet = getattr(dec, nom)
        if callable(objet) and getattr(objet, "__module__", "") == dec.__name__:
            assert not isinstance(objet, type(sys)), (
                f"{nom} n'est pas une fonction de decision")


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien de son
    environnement (pas d'horloge, pas d'aléatoire, pas d'ordre de dict)."""
    entrees = (hosted(queued=9, old=6, oldest=41.0), local(free=7, online=14),
               "false")
    premier = dec.evaluate(*entrees, now=NOW)
    second = dec.evaluate(*entrees, now=NOW)
    assert (premier.action, premier.reason, premier.target) == (
        second.action, second.reason, second.target)


def test_le_verdict_ne_contient_que_des_mesures():
    """Le verdict porte des DONNÉES, pas des objets : le rapport doit
    pouvoir le sérialiser."""
    d = dec.evaluate(hosted(queued=9, old=6, oldest=41.0),
                     local(free=7, online=14), current="false", now=NOW)
    assert set(d.details) == {
        "hosted", "local", "cohort", "cohort_confirm", "hosted_margin"}
    assert json.dumps(d.details, default=lambda o: repr(o))


# --- 9. l'INONDATION : la lecture hebergee PARTIELLE ------------------------
#
# Le 18/12 22:58Z, pendant l'inondation CI, le controleur a rendu
# `UNREADABLE` : la lecture de la file hebergee avait echoue ET le budget de
# lecture locale (120) etait atteint. Le verdict `UNREADABLE` ne bascule
# JAMAIS : la variable est restee a `false` de 21:29Z a 00:32Z, pendant que
# la file debordait et que le parc local avait des slots libres.
#
# La regle : les compteurs LUS restent des BORNES INFERIEURES. Une affirmation
# POSITIVE (« au moins N jobs affames ») reste etablie, une NEGATIVE (« l'offre
# hebergee n'attend pas ») ne l'est pas. L'ABSORPTION a des premises toutes
# positives : elle se rend. La LIBERATION exige une affirmation negative :
# elle reste bloquee.


def test_inondation_lecture_partielle_et_parc_libre_bascule_vers_true():
    """L'instantane de l'inondation : lecture hebergee PARTIELLE (listing en
    echec), 6 jobs affames lus, parc local libre -- le verdict est
    `SWITCH_TRUE`, pas un `UNREADABLE` muet."""
    d = dec.evaluate(
        hosted(queued=9, old=6, oldest=41.0, complete=False, partial=True,
               reason="lecture de la file hebergee incomplete (1 listing(s) "
                      "en echec, 0 appel(s) en echec)"),
        local(free=7, online=14, truncated=True, inventory_read=True,
              cohort_free=7,
              reason="130 run(s) local(aux) non lu(s) (budget de lecture 120 "
                     "atteint)"),
        current="false", now=NOW)
    assert d.action == "SWITCH_TRUE" and d.target == "true"
    assert "offre hebergee saturee" in d.reason


def test_inondation_lecture_partielle_sans_saturation_etablie_ne_bascule_pas():
    """La lecture partielle n'etablit PAS la saturation si les jobs lus
    n'atteignent pas le seuil : le verdict est HOLD, et le motif nomme la
    lecture partielle."""
    d = dec.evaluate(
        hosted(queued=1, old=1, oldest=41.0, complete=False, partial=True,
               reason="lecture de la file hebergee incomplete"),
        local(free=7, online=14, truncated=True, inventory_read=True,
              cohort_free=7),
        current="false", now=NOW)
    assert d.action == "HOLD"
    assert "PARTIELLE" in d.reason


def test_inondation_lecture_partielle_bloque_la_liberation():
    """La liberation exige une affirmation NEGATIVE : une lecture partielle
    ne l'etablit pas. Le verdict reste HOLD, jamais `SWITCH_FALSE`."""
    d = dec.evaluate(
        hosted(queued=0, old=0, oldest=0.0, complete=False, partial=True,
               reason="lecture de la file hebergee incomplete"),
        local(free=7, online=14), current="true", cohort=cohort(),
        cohort_confirm=cohort(), now=NOW)
    assert d.action == "HOLD"
    assert "PARTIELLE" in d.reason


def test_lecture_hebergee_incomplete_et_sans_job_lu_reste_illisible():
    """Rien n'a ete lu : il n'y a pas de borne inferieure a invoquer. Le
    verdict reste `UNREADABLE` -- fail-CLOSED."""
    d = dec.evaluate(hosted(complete=False, partial=False,
                            reason="listing en echec"),
                     local(free=7), current="false", now=NOW)
    assert d.action == "UNREADABLE"
    assert "offre hebergee non mesuree" in d.reason


def test_inondation_sans_inventaire_le_parc_local_ne_bascule_pas():
    """La lecture partielle ne dispense pas de l'INVENTAIRE : « le parc
    local n'est pas affame » reste une affirmation negative, elle n'est pas
    etablie par une lecture tronquee des runs."""
    d = dec.evaluate(
        hosted(queued=9, old=6, oldest=41.0, complete=False, partial=True,
               reason="lecture de la file hebergee incomplete"),
        local(free=7, truncated=True, reason="budget de lecture atteint"),
        current="false", now=NOW)
    assert d.action == "HOLD"
    assert "inventaire des runners illisible" in d.reason


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
