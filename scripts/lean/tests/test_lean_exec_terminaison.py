#!/usr/bin/env python3
"""La terminaison et la supervision d'un run de l'organe d'execution Lean --
module pur et temoin de contrat.

Avant cette tranche, la decision de terminaison vivait dans l'organe
`scripts/lean/lean_exec.py` : le moment ou un run se termine (delai de
run, budget de concurrence, interruption), la maniere dont il se termine
(les signaux, les delais de grace, l'ordre de tuee), le verdict qu'il rend
(code de sortie, statut, message) et la forme du message rendu sur stderr.
Elle est desormais dans `scripts/lean/lean_exec_terminaison.py`, qui ne lit
aucun etat, ne tue aucun processus et ne rend aucun code de sortie.

Ce fichier porte quatre temoins :

* le module est **PUR** -- son ARBRE SYNTAXTIQUE ne laisse passer ni
  reseau, ni disque, ni horloge, ni journal (avec un temoin NEGATIF : le
  detecteur doit voir un second hote s'il y en a un) ;
* les **FONCTIONS PURES**, une par une : chaque palier du verdict, chaque
  forme de message, chaque plan de tuee ;
* le **TEMOIN DE CONTRAT** (enregistre dans ce fichier, voir `TEMOIN`) :
  le verdict OBSERVE sur l'organe d'AVANT (`origin/main`), produit par un
  faux enfant -- apres, il se rejoue et doit rendre la meme chose, au
  caractere pres ;
* le **LIEN** : l'organe appelle le module, il ne duplique pas la decision.

Aucun Lean, aucun Lake, aucun reseau, aucun toolchain : le module ne lit
que des faits qu'on lui donne.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent))

import lean_exec as le  # noqa: E402
import lean_exec_terminaison as term  # noqa: E402

#: Le TEMOIN DE CONTRAT : le verdict OBSERVE sur l'organe d'AVANT
#: (§origin/main§, commit 040ea478a4), produit par un faux enfant -- le
#: generateur est hors depot (§/workspace/eq_t7_57/genere_temoin.py§).
#: Apres le deplacement des decisions, il se rejoue et doit rendre la meme
#: chose, au caractere pres.
TEMOIN = {'origine': "organe d'AVANT (origin/main, 040ea478a4), produit par "
            'genere_temoin.py',
 'cas': [{'nom': 'enfant_ok',
          'fait': {'status': 'ok', 'child_exit': 0, 'orphans': []},
          'attendu': {'exit_code': 0,
                      'status': 'ok',
                      'reason': None,
                      'lignes': ['[lean_exec] ok exit=0 duration=0.0s '
                                 'orphans=0',
                                 '[lean_exec] child_exit_code: 0'],
                      'cles': ['run_id',
                               'cmd',
                               'backend',
                               'cap',
                               'budget',
                               'jobs',
                               'caller',
                               'lean_backend',
                               'queue_wait_s',
                               'orphans',
                               'child_exit_code',
                               'budget_violation',
                               'reason',
                               'duration_s',
                               'population_before',
                               'pid',
                               'status',
                               'killed',
                               'exit_code']}},
         {'nom': 'enfant_ko',
          'fait': {'status': 'ok', 'child_exit': 3, 'orphans': []},
          'attendu': {'exit_code': 1,
                      'status': 'child_failed',
                      'reason': None,
                      'lignes': ['[lean_exec] child_failed exit=1 '
                                 'duration=0.0s orphans=0',
                                 '[lean_exec] child_exit_code: 3'],
                      'cles': ['run_id',
                               'cmd',
                               'backend',
                               'cap',
                               'budget',
                               'jobs',
                               'caller',
                               'lean_backend',
                               'queue_wait_s',
                               'orphans',
                               'child_exit_code',
                               'budget_violation',
                               'reason',
                               'duration_s',
                               'population_before',
                               'pid',
                               'status',
                               'killed',
                               'exit_code']}},
         {'nom': 'delai',
          'fait': {'status': 'timeout',
                   'child_exit': None,
                   'orphans': []},
          'attendu': {'exit_code': 124,
                      'status': 'timeout',
                      'reason': None,
                      'lignes': ['[lean_exec] timeout exit=124 '
                                 'duration=100.0s orphans=0'],
                      'cles': ['run_id',
                               'cmd',
                               'backend',
                               'cap',
                               'budget',
                               'jobs',
                               'caller',
                               'lean_backend',
                               'queue_wait_s',
                               'orphans',
                               'child_exit_code',
                               'budget_violation',
                               'reason',
                               'duration_s',
                               'population_before',
                               'pid',
                               'status',
                               'killed',
                               'exit_code']}},
         {'nom': 'interruption',
          'fait': {'status': 'interrupted',
                   'child_exit': None,
                   'orphans': []},
          'attendu': {'exit_code': 130,
                      'status': 'interrupted',
                      'reason': None,
                      'lignes': ['[lean_exec] interrupted exit=130 '
                                 'duration=0.0s orphans=0'],
                      'cles': ['run_id',
                               'cmd',
                               'backend',
                               'cap',
                               'budget',
                               'jobs',
                               'caller',
                               'lean_backend',
                               'queue_wait_s',
                               'orphans',
                               'child_exit_code',
                               'budget_violation',
                               'reason',
                               'duration_s',
                               'population_before',
                               'pid',
                               'status',
                               'killed',
                               'exit_code']}},
         {'nom': 'orphelins',
          'fait': {'status': 'ok',
                   'child_exit': 0,
                   'orphans': [111, 222]},
          'attendu': {'exit_code': 126,
                      'status': 'ok',
                      'reason': 'cleanup incomplete: survivors [111, '
                                '222]',
                      'lignes': ['[lean_exec] ok exit=126 duration=0.0s '
                                 'orphans=2',
                                 '[lean_exec] child_exit_code: 0',
                                 '[lean_exec] reason: cleanup '
                                 'incomplete: survivors [111, 222]'],
                      'cles': ['run_id',
                               'cmd',
                               'backend',
                               'cap',
                               'budget',
                               'jobs',
                               'caller',
                               'lean_backend',
                               'queue_wait_s',
                               'orphans',
                               'child_exit_code',
                               'budget_violation',
                               'reason',
                               'duration_s',
                               'population_before',
                               'pid',
                               'status',
                               'killed',
                               'exit_code']}},
         {'nom': 'orphelins_et_enfant_ko',
          'fait': {'status': 'ok', 'child_exit': 3, 'orphans': [333]},
          'attendu': {'exit_code': 126,
                      'status': 'ok',
                      'reason': 'cleanup incomplete: survivors [333]',
                      'lignes': ['[lean_exec] ok exit=126 duration=0.0s '
                                 'orphans=1',
                                 '[lean_exec] child_exit_code: 3',
                                 '[lean_exec] reason: cleanup '
                                 'incomplete: survivors [333]'],
                      'cles': ['run_id',
                               'cmd',
                               'backend',
                               'cap',
                               'budget',
                               'jobs',
                               'caller',
                               'lean_backend',
                               'queue_wait_s',
                               'orphans',
                               'child_exit_code',
                               'budget_violation',
                               'reason',
                               'duration_s',
                               'population_before',
                               'pid',
                               'status',
                               'killed',
                               'exit_code']}}]}


# ---------------------------------------------------------------------------
# Le module est pur
# ---------------------------------------------------------------------------


def _imports_de_premier_niveau(src: str) -> list[str]:
    modules: list[str] = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            modules.extend(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            modules.append(node.module or "")
    return modules


def test_le_module_pur_ne_parle_a_personne():
    """Le module ne fait AUCUN appel exterieur : ni reseau, ni disque, ni
    horloge, ni journal, ni import de l'organe.

    Le garde est sur la SOURCE ; le temoin negatif verifie que le
    detecteur voit un second hote s'il y en a un.
    """
    src = (_HERE.parent / "lean_exec_terminaison.py").read_text(
        encoding="utf-8")
    imports = _imports_de_premier_niveau(src)
    # Liste BLANCHE : le module pur n'a le droit d'importer QUE le futur
    # et les dataclasses. Une liste NOIRE laisserait passer un `import os`
    # qui sortait des imports inspectes ; comme `pathlib` est hors liste,
    # la lecture d'un fichier ne peut pas apparaitre non plus.
    assert set(imports) <= {"__future__", "dataclasses"}, imports
    assert "open(" not in src
    # Aucun import de l'organe : le module ne tire rien de lui (ni ses
    # fonctions, ni ses constantes, ni son etat).
    assert not [m for m in imports if m.startswith("lean_exec")], imports
    # Temoin negatif : le detecteur doit VOIR un hote de trop.
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]
    assert not set(_imports_de_premier_niveau(temoin)) <= {
        "__future__", "dataclasses"}


def test_le_module_ne_definit_aucune_horloge_ni_aucun_signal():
    """Le module ne connait ni le temps, ni les signaux, ni les processus.

    Les delais y sont des NOMBRES, pas des appels : c'est l'organe qui
    attend. Les signaux y sont des NOMS d'actions, pas des appels
    systeme : c'est l'organe qui tue.
    """
    src = (_HERE.parent / "lean_exec_terminaison.py").read_text(
        encoding="utf-8")
    for interdit in ("time.sleep", "os.kill", "subprocess.", "signal.",
                      "datetime", "Path("):
        assert interdit not in src, interdit


# ---------------------------------------------------------------------------
# La supervision : quand tuer
# ---------------------------------------------------------------------------


def test_un_delai_absent_n_expire_jamais():
    assert term.delai_depasse(None, 0.0) is False
    assert term.delai_depasse(None, 10_000.0) is False


def test_un_delai_egal_n_expire_pas_encore():
    """La comparaison est STRICTE : un run dont la duree egale le delai
    n'est pas encore en retard."""
    assert term.delai_depasse(10.0, 10.0) is False
    assert term.delai_depasse(10.0, 9.999) is False


def test_un_delai_depasse_expire():
    assert term.delai_depasse(10.0, 10.001) is True
    assert term.delai_depasse(0.0, 0.5) is True


def test_la_supervision_continue_quand_rien_ne_viole():
    verdict = term.decider_supervision(expire=False, workers=1, granted=2,
                                       budget=2)
    assert verdict.action == term.SUPERVISION_CONTINUE
    assert verdict.tuer is False
    assert verdict.status is None
    assert verdict.reason is None


def test_la_supervision_ne_sonde_le_budget_qu_and_null():
    """`workers=None` signifie : le budget n'a pas ete sonde."""
    verdict = term.decider_supervision(expire=False, workers=None,
                                       granted=2, budget=2)
    assert verdict.action == term.SUPERVISION_CONTINUE
    assert verdict.tuer is False


def test_un_delai_expire_tue_le_run():
    verdict = term.decider_supervision(expire=True, workers=None)
    assert verdict.action == term.SUPERVISION_DELAI
    assert verdict.tuer is True
    assert verdict.status == term.STATUT_TIMEOUT
    assert verdict.reason is None


def test_une_violation_de_budget_tue_le_run_et_nomme_sa_cause():
    verdict = term.decider_supervision(expire=False, workers=5, granted=2,
                                       budget=3)
    assert verdict.action == term.SUPERVISION_BUDGET
    assert verdict.tuer is True
    assert verdict.status == term.STATUT_TIMEOUT
    assert verdict.reason is not None
    assert "5 compilations lean" in verdict.reason


def test_le_delai_l_emporte_sur_la_violation_de_budget():
    """L'ORDRE des paliers est une REGLE : un run qui a depasse son delai
    ET son budget est un `timeout`, pas une violation de budget."""
    verdict = term.decider_supervision(expire=True, workers=5, granted=2,
                                       budget=3)
    assert verdict.action == term.SUPERVISION_DELAI
    assert verdict.reason is None


def test_une_interruption_tue_le_run_et_le_nomme():
    verdict = term.decider_interruption()
    assert verdict.action == term.SUPERVISION_INTERROMPUE
    assert verdict.tuer is True
    assert verdict.status == term.STATUT_INTERRUPTED
    assert verdict.reason is None


# ---------------------------------------------------------------------------
# La raison d'une violation du budget
# ---------------------------------------------------------------------------


def test_le_niveau_du_seuil_n_est_pas_une_violation():
    """Un run qui heberge exactement la parallélisme accordee n'est pas un
    violateur (#26480)."""
    assert term.budget_violation_reason(2, 2, 2) is None
    assert term.budget_violation_reason(0, 2, 2) is None


def test_la_raison_de_violation_nomme_la_cause():
    raison = term.budget_violation_reason(5, 2, 3)
    assert raison is not None
    assert raison == ("5 compilations lean > parallélisme accordée 2 "
                      "(places reservees 3)")


# ---------------------------------------------------------------------------
# Comment l'arborescence est tuee
# ---------------------------------------------------------------------------


def test_le_plan_posix_tue_le_groupe_puis_la_liste_nommee():
    plan = term.plan_terminaison(windows=False, confine=True,
                                 job_actif=False)
    assert plan.actions == ((term.ACTION_KILLPG, 0.0),
                            (term.ACTION_ARBRE, 0.0))


def test_le_plan_windows_confine_ferme_le_job_puis_la_liste_nommee():
    plan = term.plan_terminaison(windows=True, confine=True, job_actif=True)
    assert plan.actions == ((term.ACTION_JOB, term.DELAI_JOB_S),
                            (term.ACTION_ARBRE, 0.0))
    assert plan.actions[0][1] == 1.0


def test_le_plan_windows_sans_job_ne_tue_que_la_liste_nommee():
    plan = term.plan_terminaison(windows=True, confine=True, job_actif=False)
    assert plan.actions == ((term.ACTION_ARBRE, 0.0),)


def test_le_plan_windows_hors_confinement_ne_tue_que_la_liste_nommee():
    plan = term.plan_terminaison(windows=True, confine=False, job_actif=True)
    assert plan.actions == ((term.ACTION_ARBRE, 0.0),)


def test_le_plan_balaye_les_orphelins_quatre_fois():
    plan = term.plan_terminaison(windows=False, confine=True,
                                 job_actif=False)
    assert plan.tours_balayage == 4
    assert plan.delai_balayage_s == 1.5


def test_l_ordre_de_tuee_est_le_plus_grand_pid_d_abord():
    assert term.ordre_descendance([3, 1, 2]) == [3, 2, 1]
    assert term.ordre_descendance([]) == []


# ---------------------------------------------------------------------------
# La postcondition : zero descendant orphelin
# ---------------------------------------------------------------------------


def test_le_plan_de_postcondition_tient_deux_tours():
    plan = term.plan_postcondition()
    assert plan.tours == 2
    assert plan.delai_tour_s == 1.0


def test_les_delais_de_grace_de_la_postcondition():
    plan = term.plan_postcondition()
    assert plan.delai_final_s == 1.0
    assert plan.delai_apres_tuee_s == 1.5


# ---------------------------------------------------------------------------
# Le verdict de fin
# ---------------------------------------------------------------------------


def test_un_orphelin_survivant_prime_sur_tout():
    verdict = term.verdict_fin(status="ok", child_exit=0, orphans=[7, 9])
    assert verdict.exit_code == 126
    assert verdict.status is None
    assert verdict.reason == "cleanup incomplete: survivors [7, 9]"


def test_un_orphelin_prime_meme_sur_un_delai():
    verdict = term.verdict_fin(status="timeout", child_exit=None,
                               orphans=[7])
    assert verdict.exit_code == 126


def test_un_delai_rend_124():
    verdict = term.verdict_fin(status="timeout", child_exit=None, orphans=[])
    assert verdict.exit_code == 124
    assert verdict.status is None
    assert verdict.reason is None


def test_une_interruption_rend_130():
    verdict = term.verdict_fin(status="interrupted", child_exit=None,
                               orphans=[])
    assert verdict.exit_code == 130
    assert verdict.status is None


def test_un_echec_d_enfant_rend_1_et_child_failed():
    verdict = term.verdict_fin(status="ok", child_exit=3, orphans=[])
    assert verdict.exit_code == 1
    assert verdict.status == "child_failed"


def test_un_enfant_sans_code_n_est_pas_un_echec():
    verdict = term.verdict_fin(status="ok", child_exit=None, orphans=[])
    assert verdict.exit_code == 0
    assert verdict.status is None


def test_une_reussite_rend_0():
    verdict = term.verdict_fin(status="ok", child_exit=0, orphans=[])
    assert verdict.exit_code == 0
    assert verdict.reason is None


def test_le_verdict_ajoute_ses_cles_sans_boucler_les_anciennes():
    """La FORME du resultat est un CONTRAT : le JSON est rendu dans
    l'ordre de ses cles, une cle deja presente ne bouge pas."""
    resultat = {"status": "ok", "reason": None, "exit_code": 0}
    maj = term.VerdictFin(exit_code=1, status="child_failed").maj_resultat()
    assert list(maj) == ["exit_code", "status"]
    resultat.update(maj)
    assert list(resultat) == ["status", "reason", "exit_code"]
    assert resultat["status"] == "child_failed"


# ---------------------------------------------------------------------------
# La forme du message
# ---------------------------------------------------------------------------


def test_le_message_de_cleanup_incomplet_est_forme():
    assert term.message_cleanup_incomplet([111, 222]) == (
        "cleanup incomplete: survivors [111, 222]")
    assert term.message_cleanup_incomplet([]) == (
        "cleanup incomplete: survivors []")


def test_la_ligne_de_resume_est_formee():
    resultat = {"status": "ok", "exit_code": 0, "duration_s": 1.25,
                "orphans": [3]}
    assert term.ligne_verdict(resultat) == (
        "[lean_exec] ok exit=0 duration=1.2s orphans=1")


def test_les_lignes_de_detail_ne_rendent_que_les_champs_presents():
    resultat = {"status": "ok", "exit_code": 0, "duration_s": 0.0,
                "orphans": [], "child_exit_code": 0, "reason": None,
                "budget_violation": None}
    assert term.lignes_verdict(resultat) == [
        "[lean_exec] ok exit=0 duration=0.0s orphans=0",
        "[lean_exec] child_exit_code: 0",
    ]
    resultat["reason"] = "cleanup incomplete: survivors [1]"
    assert term.lignes_verdict(resultat)[-1] == (
        "[lean_exec] reason: cleanup incomplete: survivors [1]")


# ---------------------------------------------------------------------------
# Le temoin de contrat
# ---------------------------------------------------------------------------


def _temoin() -> dict:
    return TEMOIN


def test_le_temoin_de_contrat_est_lisible():
    temoin = _temoin()
    assert temoin["cas"], "le temoin ne porte aucun cas"
    assert "origin/main" in temoin["origine"]


@pytest.mark.parametrize("cas", _temoin()["cas"], ids=lambda c: c["nom"])
def test_le_temoin_de_contrat_se_rejoue(cas):
    """Le verdict observe sur l'organe d'AVANT doit etre rendu a
    l'identique par le module."""
    fait = cas["fait"]
    attendu = cas["attendu"]
    verdict = term.verdict_fin(
        status=fait["status"],
        child_exit=fait["child_exit"],
        orphans=list(fait["orphans"]),
    )
    assert verdict.exit_code == attendu["exit_code"]
    assert (verdict.status or fait["status"]) == attendu["status"]
    assert verdict.reason == attendu["reason"]
    # Les lignes rendues sur stderr sont la FORME du message.
    resultat = {
        "status": attendu["status"],
        "exit_code": attendu["exit_code"],
        "duration_s": 0.0,
        "orphans": list(fait["orphans"]),
        "child_exit_code": fait["child_exit"],
        "reason": verdict.reason,
        "budget_violation": None,
    }
    lignes = term.lignes_verdict(resultat)
    if attendu["lignes"][0].endswith("duration=100.0s orphans=0"):
        # Le cas du delai a ete observe avec une horloge avancee.
        resultat["duration_s"] = 100.0
        lignes = term.lignes_verdict(resultat)
    assert lignes == attendu["lignes"]


# ---------------------------------------------------------------------------
# L'organe appelle le module, il ne duplique pas la decision
# ---------------------------------------------------------------------------


def test_l_organe_appelle_bien_le_module_pur():
    assert le.term.verdict_fin is term.verdict_fin
    assert le.term.decider_supervision is term.decider_supervision
    assert le.term.decider_interruption is term.decider_interruption
    assert le.term.plan_terminaison is term.plan_terminaison
    assert le.term.plan_postcondition is term.plan_postcondition
    assert le.term.lignes_verdict is term.lignes_verdict
    assert le.budget_violation_reason is term.budget_violation_reason


def test_les_codes_de_sortie_viennent_du_module():
    assert le.EXIT_OK == term.EXIT_OK == 0
    assert le.EXIT_CHILD == term.EXIT_CHILD == 1
    assert le.EXIT_TIMEOUT == term.EXIT_TIMEOUT == 124
    assert le.EXIT_ORPHANS == term.EXIT_ORPHANS == 126
    assert le.EXIT_INTERRUPTED == term.EXIT_INTERRUPTED == 130
    # Les codes d'un run qui n'a jamais demarre restent a l'organe.
    assert le.EXIT_REFUSED == 125
    assert le.EXIT_INTERNAL == 127
