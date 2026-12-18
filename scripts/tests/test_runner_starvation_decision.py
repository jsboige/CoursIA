"""Tests du module PUR de decision de la famine des runners (#26364, T7).

`scripts/ci/runner_starvation_decision.py` porte ce qui se DECIDE une fois
la mesure faite : le verdict du passage, le predicat par hote, le verdict
du miroir et la porte de mesure. Il ne parle a PERSONNE -- ni reseau, ni
disque, ni horloge, ni journal, ni code de sortie.

Ce fichier verifie trois choses :

  - la DECISION elle-meme : chaque predicat, chaque cas limite, chaque
    entree vide ou absente ;
  - la PURETE du module, sur son ARBRE SYNTAXTIQUE (un temoin negatif
    verifie que la garde mord vraiment) ;
  - le CONTRAT d'alias : l'organe expose toujours les noms historiques,
    qui sont des POINTEURS vers le module pur.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))

import check_runner_starvation as rs  # noqa: E402
import runner_starvation_decision as decision  # noqa: E402

LABEL = "coursia-linux"


def _inventaire(online=None, offline=None, busy=None) -> rs.RunnerInventory:
    return rs.RunnerInventory(online=list(online or []),
                              offline=list(offline or []),
                              busy=list(busy or []))


def _job(age_min: float | None = 30.0, workflow: str = "Guard A",
         number: int = 1) -> rs.JobRow:
    return rs.JobRow(workflow=workflow, run_number=number, run_id=1000 + number,
                     job_name="guard", status="queued", age_min=age_min)


def _en_cours(workflow: str = "Guard B", number: int = 2) -> rs.JobRow:
    return rs.JobRow(workflow=workflow, run_number=number, run_id=2000 + number,
                     job_name="guard", status="in_progress", age_min=1.0)


def _famine(**kwargs) -> rs.Starvation:
    """Une famine mesuree, vide par defaut (chaque test n'ajoute que ce
    qui lui sert)."""
    return rs.Starvation(**kwargs)


def _declare(hosts: dict[str, int], source: str = "d.json") -> rs.DeclaredHosts:
    return rs.DeclaredHosts(hosts=dict(hosts), source=source, available=True)


# --- 1. Le verdict du passage : l'inventaire ------------------------------


def test_extinction_aucun_runner_online_est_un_rouge():
    """Le predicat EXTINCTION : zero runner online, des slots offline."""
    inv = _inventaire(offline=["h-1", "h-2"])
    v = decision.evaluate(inv, _famine(), warn_floor=2)
    assert v.status == "ERROR"
    assert any("EXTINCTION" in e for e in v.errors), v.errors
    assert any("h-1, h-2" in e for e in v.errors), v.errors


def test_label_inconnu_n_est_qu_un_warning_pas_un_rouge():
    """Aucun runner enregistre pour ce label : le pool a migre, la sonde
    est restee. Rougir dessus serait le rouge permanent que la garde
    anti-faux-positif interdit."""
    v = decision.evaluate(_inventaire(), _famine(), warn_floor=2)
    assert v.status == "OK", v.errors
    assert any("LABEL INCONNU" in w for w in v.warnings), v.warnings


def test_perte_partielle_de_capacite_est_un_warning():
    """Moins de runners online que le plancher : une alerte, pas un rouge."""
    inv = _inventaire(online=["h-1"])
    v = decision.evaluate(inv, _famine(), warn_floor=2)
    assert v.status == "OK", v.errors
    assert any("perte partielle de capacite" in w for w in v.warnings), v.warnings


def test_capacite_saine_est_une_note():
    inv = _inventaire(online=["h-1", "h-2"])
    v = decision.evaluate(inv, _famine(), warn_floor=2)
    assert v.status == "OK"
    assert any("2 runner(s) online: h-1, h-2" in n for n in v.notes), v.notes


def test_inventaire_non_lisible_ne_conclut_rien():
    """Sans inventaire, la garde se rabat sur le seul symptome."""
    inv = rs.InventoryUnavailable(reason="pas de PAT admin")
    v = decision.evaluate(inv, _famine(), warn_floor=2)
    assert v.status == "OK", v.errors
    assert any("inventaire non lisible (pas de PAT admin)" in n for n in v.notes)


def test_le_label_par_defaut_est_le_label_de_la_sonde():
    """Le defaut est le LABEL de la decision, pas une chaine vide."""
    assert decision.DEFAULT_LABEL == LABEL
    v = decision.evaluate(_inventaire(), _famine(), warn_floor=2)
    assert any(f"« {LABEL} »" in w for w in v.warnings), v.warnings


# --- 2. Le verdict du passage : la famine mesuree -------------------------


def test_starvation_sans_job_en_cours_est_un_rouge():
    """Le predicat STARVATION : des jobs affames, aucun slot qui sert."""
    st = _famine(starved=[_job(30.0)])
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert v.status == "ERROR"
    assert any("STARVATION" in e for e in v.errors), v.errors
    assert any("plus vieux: 30 min" in e for e in v.errors), v.errors
    assert any("Guard A #1" in e for e in v.errors), v.errors


def test_starvation_avec_job_en_cours_est_une_note_de_capacite():
    """La file est profonde mais elle DRAINE : ce n'est pas une famine."""
    st = _famine(starved=[_job(30.0)], in_progress=[_en_cours()])
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert v.status == "OK", v.errors
    assert any("file profonde mais saine" in n for n in v.notes), v.notes


def test_un_slot_occupe_prouve_le_service_sans_lecture_de_jobs():
    """L'inventaire prouve qu'un job tourne : pas de STARVATION (#28813)."""
    st = _famine(starved=[_job(30.0)])
    inv = _inventaire(online=["h-1", "h-2"], busy=["h-1"])
    v = decision.evaluate(inv, st, warn_floor=2)
    assert v.status == "OK", v.errors
    assert any("1 slot(s) du label occupes (inventaire)" in n for n in v.notes), v.notes


def test_une_lecture_echouee_empêche_de_conclure_a_la_famine():
    """Des appels en echec : le silence n'est PAS une absence (#22215)."""
    stats = rs.CallStats(calls=3)
    stats.record("repos/o/r/actions/runs", 1, "rate limit")
    st = _famine(starved=[_job(30.0)], stats=stats)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("LECTURE API INCOMPLETE" in e for e in v.errors), v.errors
    assert any("NON CONCLU" in w for w in v.warnings), v.warnings
    assert not any(e.startswith("STARVATION") for e in v.errors), v.errors


def test_un_in_progress_non_lu_empêche_de_conclure_a_la_famine():
    st = _famine(starved=[_job(30.0)], in_progress_unread=2)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("NON CONCLU" in w for w in v.warnings), v.warnings
    assert any("hors echantillon" in w for w in v.warnings), v.warnings


def test_un_listing_illisible_empêche_de_conclure_a_la_famine():
    st = _famine(starved=[_job(30.0)], listing_failed={"listing-x"})
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("LISTING INCOMPLET" in e for e in v.errors), v.errors
    assert any("NON CONCLU" in w for w in v.warnings), v.warnings


def test_le_compte_des_jobs_en_cours_est_une_borne_inferieure():
    """Une sortie prouvee par la lecture : le compte est « au moins N »."""
    st = _famine(starved=[_job(30.0)], in_progress=[_en_cours()],
                 in_progress_satisfied_exit=3)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("au moins 1 job(s) in_progress" in n for n in v.notes), v.notes


def test_la_portee_du_decompte_est_annoncee_quand_des_runs_restent_non_lus():
    st = _famine(in_progress_unread=1)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("decompte etabli dans l'echantillon seulement" in n for n in v.notes)


def test_un_budget_depasse_est_un_warning_qui_demande_de_l_augmenter():
    st = _famine(budget_unread=[("wf", 7, 90.0), ("wf", 8, 120.0)])
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("BUDGET DE LECTURE" in w for w in v.warnings), v.warnings
    assert any("plus vieux: 120 min" in w for w in v.warnings), v.warnings


def test_les_runs_abandonnes_sont_notes_et_jamais_rouges():
    """La classe ABANDONNEE est une hygiene de file, pas une extinction."""
    st = _famine(unexamined={"queued": 4})
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert v.status == "OK", v.errors
    assert any("ABANDONNEE" in n for n in v.notes), v.notes


def test_le_cout_de_la_lecture_est_publie():
    st = _famine(job_reads=12, skipped_young=34)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("12 run(s) inspecte(s)" in n for n in v.notes), v.notes
    assert any("34 run(s) queued trop jeune(s)" in n for n in v.notes), v.notes


def test_les_echecs_d_appel_sont_nommes():
    stats = rs.CallStats(calls=2)
    stats.record("repos/o/r/actions/runs", 1, "boom")
    st = _famine(stats=stats)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st, warn_floor=2)
    assert any("repos/o/r/actions/runs rc=1 (boom)" in e for e in v.errors), v.errors


# --- 3. Le verdict du passage : la profondeur VIVANTE (#26719) -------------


def test_la_profondeur_vivante_est_publiee_telle_quelle():
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), _famine(),
                          warn_floor=2, live_depth=5)
    assert any("profondeur VIVANTE de la file: 5 run(s)" in n for n in v.notes)


def test_la_divergence_des_profondeurs_nomme_les_deux_chiffres():
    """Quand les deux chiffres divergent, le rapport nomme les DEUX :
    un seul ferait croire a une file saine ou a une famine selon qui lit."""
    st = _famine(queued_runs_seen=9)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st,
                          warn_floor=2, live_depth=5)
    divergente = [n for n in v.notes if "profondeur de file divergente" in n]
    assert divergente, v.notes
    assert "9 run(s)" in divergente[0] and "5 run(s)" in divergente[0], divergente[0]
    assert "ecart +4" in divergente[0], divergente[0]
    assert "classe de fantomes" in divergente[0], divergente[0]


def test_un_ecart_negatif_est_nomme_sans_inventer_de_fantome():
    st = _famine(queued_runs_seen=3)
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), st,
                          warn_floor=2, live_depth=8)
    divergente = [n for n in v.notes if "profondeur de file divergente" in n]
    assert divergente and "ecart -5" in divergente[0], divergente
    assert "ecart NEGATIF" in divergente[0], divergente[0]


def test_la_profondeur_non_payee_est_un_majorant_pas_une_profondeur():
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), _famine(),
                          warn_floor=2, live_depth_bound=40)
    assert any("profondeur VIVANTE NON MESUREE: au plus 40 run(s) vivants"
               in n for n in v.notes), v.notes


def test_une_profondeur_essaivee_et_echouee_reste_un_warning():
    """Un instrument indisponible ne rend ni la file saine ni la famine
    prouvee : c'est un warning, pas un rouge."""
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), _famine(),
                          warn_floor=2, live_depth_error="quotatura epuise")
    assert v.status == "OK", v.errors
    assert any("PROFONDEUR VIVANTE non mesuree (quotatura epuise)" in w
               for w in v.warnings), v.warnings


def test_une_profondeur_sans_raison_ne_dit_rien():
    """L'appelant historique ne mesure pas : silence, pas d'affirmation."""
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), _famine(),
                          warn_floor=2, live_depth_error="")
    assert not any("PROFONDEUR VIVANTE" in w for w in v.warnings), v.warnings


# --- 4. Le verdict du passage : l'inventaire DECLARE ----------------------


def test_un_inventaire_declare_illisible_est_une_note_pas_un_rouge():
    declared = rs.DeclaredHosts(available=False, error="fichier illisible")
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), _famine(),
                          warn_floor=2, declared=declared)
    assert v.status == "OK", v.errors
    assert any("inventaire declare non lu (fichier illisible)" in n for n in v.notes)


def test_le_verdict_aggrege_les_warnings_du_predicat_par_hote():
    """Le predicat POOL ABSENT remonte dans le verdict du passage."""
    declared = _declare({"autre-hote": 4})
    v = decision.evaluate(_inventaire(online=["h-1", "h-2"]), _famine(),
                          warn_floor=2, declared=declared)
    assert any("POOL ABSENT" in w for w in v.warnings), v.warnings


# --- 5. Le predicat par hote (#20697 point 4) ----------------------------


def test_un_hote_sans_runner_online_est_un_pool_loss():
    """Les conteneurs existent (offline) mais aucun ne s'inscrit."""
    inv = _inventaire(online=["autre-1"], offline=["h-1", "h-2"])
    warnings = decision.evaluate_host_loss(inv)
    assert len(warnings) == 1, warnings
    assert "POOL LOSS" in warnings[0]
    assert "host h" in warnings[0]
    assert "2 offline" in warnings[0]


def test_un_hote_partiellement_en_ligne_ne_crie_pas():
    """La garde anti-faux-positif : un slot qui redemarre n'est pas une
    disparition."""
    inv = _inventaire(online=["h-1"], offline=["h-2"])
    assert decision.evaluate_host_loss(inv) == []


def test_un_inventaire_indisponible_ne_conclut_rien():
    inv = rs.InventoryUnavailable(reason="pas de PAT")
    assert decision.evaluate_host_loss(inv) == []


def test_un_hote_declare_absent_de_l_inventaire_est_un_pool_absent():
    """Le cas fondateur : zero runner inscrit, dix conteneurs vivants."""
    declared = _declare({"hote-absent": 10}, source="d.json")
    warnings = decision.evaluate_host_loss(_inventaire(online=["h-1"]), declared)
    pool_absent = [w for w in warnings if "POOL ABSENT" in w]
    assert len(pool_absent) == 1, warnings
    assert "hote-absent" in pool_absent[0]
    assert "10 slot(s) attendu(s)" in pool_absent[0]
    assert "d.json" in pool_absent[0], "le message nomme le fichier a corriger"


def test_un_hote_declare_present_meme_offline_ne_double_pas_le_message():
    declared = _declare({"h": 10})
    warnings = decision.evaluate_host_loss(_inventaire(offline=["h-1"]), declared)
    assert any("POOL LOSS" in w for w in warnings)
    assert not any("POOL ABSENT" in w for w in warnings), warnings


def test_un_hote_declare_sans_nombre_de_slots_le_dit():
    declared = _declare({"hote-absent": 0})
    warnings = decision.evaluate_host_loss(_inventaire(online=["h-1"]), declared)
    assert any("nombre de slots non chiffre" in w for w in warnings), warnings


def test_sans_inventaire_declare_le_predicat_absent_est_inerte():
    inv = _inventaire(online=["h-1"])
    assert decision.evaluate_host_loss(inv, None) == []
    assert decision.evaluate_host_loss(inv, rs.DeclaredHosts(available=False)) == []


def test_le_suffixe_de_slot_est_jete_pour_nommer_l_hote():
    assert decision._host_of("myia-ai-01-wsl-1") == "myia-ai-01-wsl"
    assert decision._host_of("myia-po-2024-linux-docker-10") == "myia-po-2024-linux-docker"
    assert decision._host_of("po-2024-docker") == "po-2024-docker"
    assert decision._host_of("") == ""


# --- 6. Le verdict du miroir (#26453) -- il vit dans l'ORGANE ---------
# (contrat d'autonomie : le job « Miroir d'objets » exécute l'organe seul)


def _miroir(**kwargs) -> rs.MirrorState:
    return rs.MirrorState(**kwargs)


def test_un_miroir_illisible_est_une_note_jamais_un_rouge():
    """Hors de l'hote du miroir, l'absence du miroir ne prouve rien."""
    state = _miroir(available=False, reason="fichiers absents")
    errors, warnings, notes = rs.mirror_verdict(state)
    assert errors == [] and warnings == []
    assert any("ne conclut rien sur le miroir" in n for n in notes), notes


def test_un_compteur_illisible_est_une_note():
    state = _miroir(available=True, fails=None, fails_path="/x/fails")
    errors, _warnings, notes = rs.mirror_verdict(state)
    assert errors == []
    assert any("compteur d'echecs illisible (/x/fails)" in n for n in notes), notes


def test_un_compteur_sous_le_seuil_ne_dit_pas_de_gel():
    state = _miroir(available=True, fails=1, threshold=3,
                    counter_age_s=10.0)
    errors, _warnings, notes = rs.mirror_verdict(state)
    assert errors == []
    assert any("aucun gel constate" in n for n in notes), notes


def test_un_compteur_frais_au_seuil_est_un_rouge_qui_cite_la_ligne_verbatim():
    """La boucle tourne et le miroir echoue : c'est le cas fondateur."""
    state = _miroir(available=True, fails=3, threshold=3, counter_age_s=30.0,
                    warn_line="[WARN][mirror] refresh en echec 3 fois de suite")
    errors, _warnings, _notes = rs.mirror_verdict(state)
    assert len(errors) == 1, errors
    assert "MIROIR FIGE" in errors[0]
    assert "[WARN][mirror] refresh en echec 3 fois de suite" in errors[0]
    assert "3 echec(s) consecutifs" in errors[0]


def test_un_compteur_vieux_au_seuil_est_une_note_pas_un_rouge_permanent():
    """Un compteur FIGE prouve que la boucle est arretee : cause differente
    d'un miroir qui echoue -- un rouge permanent s'apprend a etre ignore."""
    state = _miroir(available=True, fails=3, threshold=3, counter_age_s=7200.0)
    errors, _warnings, notes = rs.mirror_verdict(state)
    assert errors == []
    assert any("n'est plus reecrit" in n for n in notes), notes


def test_un_compteur_au_seuil_sans_age_connu_est_une_note():
    state = _miroir(available=True, fails=3, threshold=3, counter_age_s=None)
    errors, _warnings, notes = rs.mirror_verdict(state)
    assert errors == []
    assert any("age du compteur inconnu" in n for n in notes), notes


def test_sans_ligne_de_journal_la_decision_en_ecrit_une_elle():
    state = _miroir(available=True, fails=3, threshold=3, counter_age_s=5.0)
    errors, _warnings, _notes = rs.mirror_verdict(state)
    assert len(errors) == 1
    assert "[WARN][mirror] refresh en echec 3 fois de suite" in errors[0]


def test_le_dernier_rafraichissement_reussi_est_publie():
    state = _miroir(available=True, fails=0, threshold=3, ok_age_s=12.4)
    _errors, _warnings, notes = rs.mirror_verdict(state)
    assert any("dernier rafraichissement reussi il y a 12s" in n for n in notes), notes


def test_la_fraicheur_du_compteur_est_un_parametre_du_verdict():
    """Un compteur plus vieux que la seuil de fraicheur : la panne n'est
    plus ACTIVE."""
    state = _miroir(available=True, fails=3, threshold=3, counter_age_s=100.0)
    errors, _warnings, _notes = rs.mirror_verdict(state, counter_fresh_s=10.0)
    assert errors == []


# --- 7. La porte de mesure (#22937) ---------------------------------------


def test_la_porte_est_inactive_si_every_n_est_inferieur_a_deux():
    measure, raison = decision.gate_measurement(every_n=1, run_number=7,
                                                 event_name="workflow_run")
    assert measure is True
    assert "porte inactive" in raison


def test_la_jambe_schedule_n_est_jamais_gatee():
    """La cadence de REFERENCE de l'advisory mesure toujours."""
    measure, raison = decision.gate_measurement(every_n=4, run_number=3,
                                                 event_name="schedule")
    assert measure is True
    assert "cadence de reference, jamais gatee" in raison


def test_un_evenement_inconnu_est_nomme_comme_tel():
    measure, raison = decision.gate_measurement(every_n=4, run_number=3,
                                                 event_name="")
    assert measure is True
    assert "jambe inconnue" in raison


def test_un_numero_de_run_inconnu_laisse_passer_la_mesure():
    """Une lecture qui ne sait pas ou elle est ne doit pas s'arreter."""
    measure, raison = decision.gate_measurement(every_n=4, run_number=None,
                                                 event_name="workflow_run")
    assert measure is True
    assert "numero de run inconnu" in raison


def test_un_run_sur_n_paie_la_mesure_complete():
    measure, raison = decision.gate_measurement(every_n=4, run_number=8,
                                                 event_name="workflow_run")
    assert measure is True
    assert "1 sur 4" in raison


def test_un_run_hors_franchise_ne_paie_que_la_cadence():
    measure, raison = decision.gate_measurement(every_n=4, run_number=3,
                                                 event_name="workflow_run")
    assert measure is False
    assert "mesure CADENCE SEULE" in raison


# --- 8. La PURETE du module, sur son ARBRE SYNTAXTIQUE --------------------

# Un module PUR ne lit rien, n'ecrit rien, ne dort pas, ne sort pas, et ne
# depend pas de l'organe. La garde porte sur l'ARBRE, pas sur le texte : un
# appel indirect (`getattr(open, ...)`) n'y echappe pas, et un alias de
# constante (`OPEN = open`) non plus.

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "io", "tempfile", "shutil", "pathlib", "time", "ftplib",
    "smtplib", "sqlite3", "pickle", "csv", "glob", "argparse",
}

APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "input", "sleep", "system", "run",
    "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
    "write_text", "read_bytes", "write_bytes", "mkdir", "unlink",
    "rmtree", "remove", "rename", "now", "utcnow", "today", "time",
    "load", "loads", "sleep", "getcwd",
}


def _violations(source: str) -> list[str]:
    """Les entorses a la PURETE trouvees dans un source donne."""
    arbre = ast.parse(source)
    trouvees: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    trouvees.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                trouvees.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            if nom in APPELS_INTERDITS or base in APPELS_INTERDITS:
                trouvees.append(f"appel {nom}()")
    return trouvees


def _source_du_module() -> str:
    return (CI_DIR / "runner_starvation_decision.py").read_text(encoding="utf-8")


def test_le_module_ne_fait_aucune_e_s():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE."""
    violations = _violations(_source_du_module())
    assert violations == [], violations


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module pur ne rend pas de code de sortie : l'organe le fait.

    Pas de bloc `__main__` (donc pas de CLI), pas d'appel a `sys.exit`.
    """
    arbre = ast.parse(_source_du_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.If):
            test = ast.unparse(noeud.test)
            assert "__name__" not in test, (
                f"le module pur a un bloc __main__ : {test}")
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in ("exit", "sys.exit"), (
                f"le module pur rend un code de sortie : {nom}()")


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens UNIQUE : le module ne relit pas l'organe."""
    for noeud in ast.walk(ast.parse(_source_du_module())):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_runner_starvation" not in alias.name, alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_runner_starvation" not in (noeud.module or ""), noeud.module


def test_temoin_negatif_la_garde_de_purete_mord_sur_un_module_sale():
    """TEMOIN NEGATIF : une garde qui ne mordrait rien ne prouverait rien.

    Le module sale ci-dessous fait exactement ce que le module pur ne doit
    pas faire : il lit un fichier, il dort, il imprime, il sort un code. La
    meme garde doit le dire -- sur chacun des quatre griefs.
    """
    sale = (
        "import os\n"
        "from pathlib import Path\n"
        "from datetime import datetime\n"
        "\n"
        "def lire(chemin):\n"
        "    with open(chemin) as fh:\n"
        "        return fh.read()\n"
        "\n"
        "def maintenant():\n"
        "    return datetime.now()\n"
        "\n"
        "def annoncer(texte):\n"
        "    print(texte)\n"
        "    return 1\n"
    )
    violations = _violations(sale)
    assert violations, "la garde de purete ne mord plus : elle est creuse"
    assert any("import os" in v for v in violations), violations
    assert any("pathlib" in v for v in violations), violations
    assert any("open()" in v for v in violations), violations
    assert any("now()" in v for v in violations), violations
    assert any("print()" in v for v in violations), violations


def test_temoin_negatif_un_module_propre_ne_declenche_aucune_violation():
    """La contrepartie : la garde ne mord pas sur du code innocent."""
    propre = (
        "import re\n"
        "from dataclasses import dataclass\n"
        "\n"
        "@dataclass\n"
        "class Verdict:\n"
        "    status: str = \"OK\"\n"
        "\n"
        "def nommer(nom):\n"
        "    return re.sub(r\"-\\d+$\", \"\", nom)\n"
    )
    assert _violations(propre) == [], _violations(propre)


def test_le_module_n_importe_que_des_modules_sans_effet_de_bord():
    """La liste blanche des imports : le module pur ne prend que ce dont
    il a besoin pour DECIDER, et rien qui touche au monde.

    C'est la forme la plus forte du controle de purete : un module qui
    n'importe que `re`, `collections`, `dataclasses` et `typing` ne peut,
    par construction, ni lire un fichier, ni appeler un sous-processus,
    ni dormir, ni sortir un code.
    """
    racines = set()
    for noeud in ast.walk(ast.parse(_source_du_module())):
        if isinstance(noeud, ast.Import):
            racines.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            racines.add((noeud.module or "").split(".")[0])
    assert racines == {"__future__", "re", "collections", "dataclasses",
                     "typing"}, racines


# --- 9. Le CONTRAT d'alias : l'organe expose les noms historiques ---------


def test_l_organe_expose_la_decision_par_son_nom_historique():
    """Les consommateurs existants (`rs.evaluate`, `mod.evaluate_host_loss`)
    doivent trouver la decision sans changer : ce sont des ALIAS."""
    assert rs.evaluate is decision.evaluate
    assert rs.evaluate_host_loss is decision.evaluate_host_loss
    assert rs.gate_measurement is decision.gate_measurement


def test_l_organe_expose_le_verdict_et_les_constantes_relues():
    assert rs.Verdict is decision.Verdict
    assert rs.DEFAULT_LABEL == decision.DEFAULT_LABEL
    assert rs.LIVE_DEPTH_SATURATION_THRESHOLD == \
        decision.LIVE_DEPTH_SATURATION_THRESHOLD
    # le verdict du MIROIR et ses deux constantes restent dans l'organe
    # (contrat d'autonomie #26453) : ils ne sont plus relus du module.
    assert rs.MIRROR_WARN_MARKER == "[WARN][mirror]"
    assert rs.DEFAULT_MIRROR_COUNTER_FRESH_S == 600.0
    assert not hasattr(decision, "mirror_verdict")
    assert not hasattr(decision, "MIRROR_WARN_MARKER")


def test_l_organe_expose_les_aides_qui_l_testait_deja():
    """`_host_of` et `_busy_slots`etaient appeles par des tests
    existants : ils restent accessibles, avec le meme comportement."""
    assert rs._host_of is decision._host_of
    assert rs._busy_slots is decision._busy_slots
    assert rs._host_of("hote-7") == "hote"
    assert rs._busy_slots(rs.RunnerInventory(busy=["a"])) == ["a"]
    assert rs._busy_slots(rs.RunnerInventory()) == []


def test_le_verdict_construit_par_le_module_est_utilisable_par_l_organe():
    """L'organe construit des verdicts avec la classe du module pur : la
    couture ne laisse passer aucun type different."""
    v = rs.evaluate(rs.RunnerInventory(online=["h-1", "h-2"]), rs.Starvation(),
                    warn_floor=2)
    assert isinstance(v, decision.Verdict)
    assert v.status == "OK"
