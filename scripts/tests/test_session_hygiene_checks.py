"""Tests du module pur `scripts/coordination/session_hygiene_checks.py` (#26364, T7).

La COUCHE DE CONTROLE de l'organe d'hygiene de session y loge : l'organe
MESURE (git, disque, horloge), le module DECIDE (la forme du constat). Ces
tests pinnent la DECISION seule, sans disque ni reseau.

Trois familles :
* les cas nominaux, les bords et les entrees vides de chaque predicat
  (branche, worktrees, organe planifie, verrou de lane) ;
* le VERDICT d'un journal d'organe, dont la vivacite des organes planifies
  depend ;
* la PURETE du module, verifiee sur son ARBRE SYNTAXTIQUE -- avec son temoin
  NEGATIF, sans quoi le test ne distinguerait pas « une seule occurrence »
  d'un detecteur aveugle.

Les tests de l'ORGANE (qui mesurent, eux) restent dans
`scripts/tests/test_session_hygiene*.py` : ils n'ont pas change.
"""

from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_MODULE = _HERE.parent / "coordination" / "session_hygiene_checks.py"
_spec = importlib.util.spec_from_file_location("session_hygiene_checks", _MODULE)
shc = importlib.util.module_from_spec(_spec)
sys.modules["session_hygiene_checks"] = shc
_spec.loader.exec_module(shc)

RED, AMBER, GREEN = shc.RED, shc.AMBER, shc.GREEN


def _mesure_branche(**kwargs) -> shc.BranchMesure:
    """Une mesure de branche par defaut : une feature qui ne livre rien."""
    defauts = dict(branch="feature/x", behind=0, rc_touch=0, touches=[],
                   err_touch="", rc_stat=0, err_stat="", delivers="",
                   has_upstream=False, unpushed="")
    defauts.update(kwargs)
    return shc.BranchMesure(**defauts)


def _mesure_organe(**kwargs) -> shc.ScheduledOrganMesure:
    """Une mesure d'organe planifie par defaut : installe, log frais, rc=0."""
    defauts = dict(name="merge_ready", interval=20, now=1_800_000_000.0,
                   installe=True, siege="/siege", siege_absent=False,
                   sources=[("log de lancement", "/log/merge_ready.log",
                             1_800_000_000.0 - 300.0)],
                   log="/log/merge_ready.log", lignes=["=== run end rc=0 ==="])
    defauts.update(kwargs)
    return shc.ScheduledOrganMesure(**defauts)


def _mesure_lane(**kwargs) -> shc.LaneLockMesure:
    """Une mesure de verrou de lane par defaut : aucune entree concurrente."""
    defauts = dict(lane="po-2027:CoursIA", mon_pid=100, mon_nom="",
                   ma_session="sess-1", entree=None, autre_vivant=False,
                   autre_creation=None, nom_vivant="", muette=False,
                   silence_s=None, reprendre=False, verrous_illisible=False,
                   mon_creation=None)
    defauts.update(kwargs)
    return shc.LaneLockMesure(**defauts)


# ---------------------------------------------------------------------------
# La BRANCHE
# ---------------------------------------------------------------------------

def test_sur_main_a_jour_est_vert():
    checks = shc.branch_findings(_mesure_branche(branch="main", behind=0))
    assert len(checks) == 1
    assert checks[0].level == GREEN
    assert checks[0].detail == "sur main, a jour"
    assert checks[0].data == {"branch": "main"}


def test_sur_main_en_retard_est_amber():
    checks = shc.branch_findings(_mesure_branche(branch="main", behind=7))
    assert checks[0].level == AMBER
    assert checks[0].detail == "sur main mais 7 commits en retard"
    assert checks[0].fix == "git pull --ff-only"
    assert checks[0].data["behind"] == 7


def test_une_feature_qui_ne_livre_rien_est_rouge():
    """La branche est parke sans raison : son contenu est deja sur main."""
    checks = shc.branch_findings(_mesure_branche())
    assert checks[0].level == RED
    assert "parke sans raison" in checks[0].detail
    assert checks[0].data["unpushed"] is False
    assert checks[0].data["mesure_impossible"] is False


def test_une_feature_avec_un_commit_non_pousse_est_amber():
    checks = shc.branch_findings(_mesure_branche(
        has_upstream=True, unpushed="abc123 une livraison"))
    assert checks[0].level == AMBER
    assert "1 non pousse(s)" in checks[0].detail
    assert checks[0].data["unpushed"] is True


def test_une_feature_jamais_poussee_est_amber():
    """Sans upstream, la branche n'est jamais poussee : AMBER, pas RED."""
    checks = shc.branch_findings(_mesure_branche(unpushed="jamais poussee"))
    assert checks[0].level == AMBER
    assert "branche jamais poussee" in checks[0].detail
    assert "non pousse(s)" not in checks[0].detail


def test_le_nombre_de_commits_non_pousses_est_compte():
    checks = shc.branch_findings(_mesure_branche(
        has_upstream=True, unpushed="a\nb\nc"))
    assert "3 non pousse(s)" in checks[0].detail


def test_un_diff_en_erreur_suspend_le_verdict():
    """Une mesure impossible n'est PAS une preuve d'absence : AMBER."""
    checks = shc.branch_findings(_mesure_branche(
        rc_touch=128, err_touch="fatal: bad revision 'origin/main'"))
    assert checks[0].level == AMBER
    assert "mesure impossible" in checks[0].detail
    assert "rc=128" in checks[0].detail
    assert checks[0].data["mesure_impossible"] is True


def test_un_stat_en_erreur_suspend_le_verdict():
    checks = shc.branch_findings(_mesure_branche(
        touches=["a.py"], rc_stat=1, err_stat="boom"))
    assert checks[0].level == AMBER
    assert "git diff --stat origin/main" in checks[0].detail
    assert checks[0].data["mesure_impossible"] is True


def test_une_erreur_sans_message_affiche_le_crochet():
    checks = shc.branch_findings(_mesure_branche(rc_touch=1, err_touch=""))
    assert "(sans message)" in checks[0].detail


def test_un_derriere_illisible_vaut_moins_un():
    checks = shc.branch_findings(_mesure_branche(behind=-1, delivers="x"))
    assert "-1 commits de retard" in checks[0].detail


def test_une_branche_detachee_est_comme_une_feature():
    checks = shc.branch_findings(_mesure_branche(branch="(detache)"))
    assert checks[0].level == RED
    assert "sur '(detache)'" in checks[0].detail


def test_est_sur_main_ne_tient_que_sur_main():
    assert shc.est_sur_main("main") is True
    assert shc.est_sur_main("master") is False
    assert shc.est_sur_main("feature/x") is False


# ---------------------------------------------------------------------------
# Les WORKTREES
# ---------------------------------------------------------------------------

def test_le_porcelain_des_worktrees_est_lu():
    raw = ("worktree /arbre/principal\nHEAD abc\nbranch refs/heads/main\n\n"
           "worktree /arbre/secondaire\nHEAD def\nbranch refs/heads/feature\n")
    entries = shc.worktree_entries(raw)
    assert entries == [("/arbre/principal", "refs/heads/main"),
                       ("/arbre/secondaire", "refs/heads/feature")]


def test_un_porcelain_vide_ne_donne_aucune_entree():
    assert shc.worktree_entries("") == []


def test_une_branche_sans_ref_ne_donne_qu_un_chemin():
    entries = shc.worktree_entries("worktree /arbre\nHEAD abc\n")
    assert entries == [("/arbre", "")]


def test_aucun_worktree_secondaire_est_vert():
    entries = [("/arbre/principal", "refs/heads/feature")]
    checks = shc.main_hostage_findings(entries, "/arbre/principal")
    assert checks[0].level == GREEN
    assert checks[0].name == "main-otage"
    assert checks[1].name == "worktrees"
    assert checks[1].data["count"] == 1


def test_main_detenu_par_un_worktree_secondaire_est_rouge():
    entries = [("/arbre/principal", "refs/heads/feature"),
               ("/arbre/secondaire", "refs/heads/main")]
    checks = shc.main_hostage_findings(entries, "/arbre/principal")
    assert checks[0].level == RED
    assert checks[0].data["holder"] == "/arbre/secondaire"
    assert checks[0].data["principal"] == "/arbre/principal"


def test_master_detenu_est_rouge_aussi():
    entries = [("/arbre/principal", "refs/heads/feature"),
               ("/arbre/secondaire", "refs/heads/master")]
    checks = shc.main_hostage_findings(entries, None)
    assert checks[0].level == RED
    assert checks[0].data["principal"] is None


def test_le_worktree_principal_n_est_pas_un_otage():
    """Le detenteur legitime de main (l'arbre principal) n'est PAS un ravisseur."""
    entries = [("/arbre/principal", "refs/heads/main")]
    checks = shc.main_hostage_findings(entries, "/arbre/principal")
    assert checks[0].level == GREEN


def test_un_worktree_sans_ref_ne_detient_pas_main():
    entries = [("/arbre/principal", ""), ("/arbre/secondaire", "")]
    checks = shc.main_hostage_findings(entries, None)
    assert checks[0].level == GREEN


def test_une_inflation_de_worktrees_est_amber():
    entries = [(f"/arbre/{i}", "refs/heads/feature") for i in range(41)]
    checks = shc.main_hostage_findings(entries, None)
    assert checks[1].level == AMBER
    assert checks[1].data["count"] == 41


def test_une_grossiere_inflation_de_worktrees_est_rouge():
    entries = [(f"/arbre/{i}", "refs/heads/feature") for i in range(81)]
    checks = shc.main_hostage_findings(entries, None)
    assert checks[1].level == RED
    assert checks[1].data["count"] == 81


def test_le_seuil_de_worktrees_est_franchi_a_l_unite():
    """41 worktrees alertent, 40 ne sont rien."""
    alertes = shc.main_hostage_findings(
        [(f"/a{i}", "refs/heads/f") for i in range(41)], None)
    calmes = shc.main_hostage_findings(
        [(f"/a{i}", "refs/heads/f") for i in range(40)], None)
    assert alertes[1].level == AMBER
    assert calmes[1].level == GREEN


# ---------------------------------------------------------------------------
# Un ORGANE PLANIFIE
# ---------------------------------------------------------------------------

def test_un_organe_non_installe_est_vert():
    checks = shc.scheduled_organ_findings(
        _mesure_organe(installe=False, sources=[]))
    assert checks[0].level == GREEN
    assert "non installe" in checks[0].detail


def test_un_siege_absent_est_rouge():
    checks = shc.scheduled_organ_findings(
        _mesure_organe(siege="/siege/purge", siege_absent=True))
    assert checks[0].level == RED
    assert "absent" in checks[0].detail
    assert "git worktree add --detach" in checks[0].fix
    assert checks[0].data["repo"] == "/siege/purge"


def test_un_organe_installe_sans_journal_est_amber():
    checks = shc.scheduled_organ_findings(_mesure_organe(sources=[]))
    assert checks[0].level == AMBER
    assert "jamais tourne" in checks[0].detail


def test_un_log_muet_est_rouge():
    checks = shc.scheduled_organ_findings(_mesure_organe(
        sources=[("log de lancement", "/l.log", 1_800_000_000.0 - 140 * 60)]))
    assert checks[0].level == RED
    assert checks[0].data["age_min"] == 140
    assert "journal muet depuis 140 min" in checks[0].detail


def test_un_log_frais_est_vert():
    checks = shc.scheduled_organ_findings(_mesure_organe(
        sources=[("log de lancement", "/l.log", 1_800_000_000.0 - 12 * 60)]))
    assert checks[0].level == GREEN
    assert checks[0].data["age_min"] == 12


def test_le_journal_de_travail_prime_sur_un_log_fige():
    """Le log se fige pendant un tir ; le journal de travail, lui, avance."""
    checks = shc.scheduled_organ_findings(_mesure_organe(sources=[
        ("log de lancement", "/l.log", 1_800_000_000.0 - 269 * 60),
        ("journal de travail (journal.jsonl)", "/j.jsonl", 1_800_000_000.0),
    ]))
    assert checks[0].level == GREEN
    assert checks[0].data["age_min"] == 0
    assert checks[0].data["source"] == "journal de travail (journal.jsonl)"


def test_une_passe_figee_est_rouge():
    checks = shc.scheduled_organ_findings(_mesure_organe(
        lignes=["=== passe en cours (elapsed 25000 s) ==="]))
    assert checks[0].level == RED
    assert "passe figee" in checks[0].detail


def test_une_passe_longue_est_amber():
    checks = shc.scheduled_organ_findings(_mesure_organe(
        lignes=["=== passe en cours (elapsed 7200 s) ==="]))
    assert checks[0].level == AMBER
    assert "passe longue" in checks[0].detail


def test_un_rc_non_nul_est_rouge():
    checks = shc.scheduled_organ_findings(
        _mesure_organe(lignes=["=== run end rc=2 ==="]))
    assert checks[0].level == RED
    assert "le dernier tir a echoue" in checks[0].detail


def test_un_echec_repete_est_amber():
    checks = shc.scheduled_organ_findings(_mesure_organe(
        lignes=["ECHEC inattendu", "ECHEC inattendu"]))
    assert checks[0].level == AMBER
    assert "meme echec repete 2 fois" in checks[0].detail


def test_une_ligne_d_excerpt_longue_est_bornee():
    checks = shc.scheduled_organ_findings(_mesure_organe(
        lignes=["=== run end rc=2 === " + "x" * 400]))
    assert "..." in checks[0].detail
    assert len(checks[0].detail) < 300


def test_une_source_sans_age_est_un_age_negatif_borne_a_zero():
    checks = shc.scheduled_organ_findings(_mesure_organe(sources=[
        ("log de lancement", "/l.log", 1_800_000_000.0 + 600)]))
    assert checks[0].data["age_min"] == 0


# ---------------------------------------------------------------------------
# Le VERDICT d'un journal d'organe
# ---------------------------------------------------------------------------

def test_un_journal_vide_est_vert():
    assert shc.journal_verdict([]) == (GREEN, "", 0)


def test_un_rc_nominal_est_vert():
    level, line, same = shc.journal_verdict(["=== run end rc=0 ==="])
    assert level == GREEN
    assert same == 1


def test_un_demarrage_impossible_est_rouge():
    level, _line, _same = shc.journal_verdict(["impossible de demarrer -- X"])
    assert level == RED


def test_un_battement_de_coeur_frais_est_vert():
    level, _line, _same = shc.journal_verdict(
        ["=== passe en cours (elapsed 60 s) ==="])
    assert level == GREEN


def test_un_battement_de_coeur_fige_est_rouge():
    level, _line, _same = shc.journal_verdict(
        ["=== passe en cours (elapsed 25000 s) ==="])
    assert level == RED


def test_les_tirs_identiques_sont_comptes():
    _level, _line, same = shc.journal_verdict(["x", "x", "x"])
    assert same == 3


def test_le_dernier_dit_prime_sur_les_anterieurs():
    level, line, _same = shc.journal_verdict(
        ["impossible de demarrer", "=== run end rc=0 ==="])
    assert level == GREEN
    assert line == "=== run end rc=0 ==="


def test_pass_elapsed_s_ne_measure_que_le_battement():
    assert shc.pass_elapsed_s("=== passe en cours (elapsed 42 s) ===") == 42
    assert shc.pass_elapsed_s("=== run end rc=0 ===") is None
    assert shc.pass_elapsed_s("") is None


def test_age_min_ne_jamais_negatif():
    assert shc.age_min(1000.0, 1000.0) == 0
    assert shc.age_min(1000.0, 2000.0) == 0
    assert shc.age_min(1000.0, 940.0) == 1


def test_premiere_ligne_bornee():
    assert shc.premiere_ligne("") == "(sans message)"
    assert shc.premiere_ligne("a\nb") == "a"
    assert len(shc.premiere_ligne("x" * 400)) == 160


def test_launcher_repo_lit_le_siege():
    assert shc.launcher_repo("--run --repo C:\\siege\\wt") == "C:\\siege\\wt"


def test_launcher_repo_sans_siege_ne_rend_rien():
    assert shc.launcher_repo("--run") is None
    assert shc.launcher_repo("") is None


# ---------------------------------------------------------------------------
# Le VERROU DE LANE
# ---------------------------------------------------------------------------

def test_pas_de_verrou_pose_le_verrou():
    checks, action = shc.lane_lock_findings(_mesure_lane())
    assert action == shc.ECRIRE_ENTREE
    assert checks[0].level == GREEN
    assert "verrou de lane pose" in checks[0].detail


def test_un_verrou_illisible_est_remplace():
    checks, action = shc.lane_lock_findings(_mesure_lane(verrous_illisible=True))
    assert action == shc.ECRIRE_ENTREE
    assert "verrou illisible, remplace" in checks[0].detail


def test_un_doublon_vivant_est_amber_et_une_prise():
    """#33188 : le doublon vivant est une INFORMATION, pas un blocage.

    Le constat est AMBER et l'action dit a l'organe de prendre le verrou
    (sauvegarde ecrite avant) ; la session n'est jamais gelee.
    """
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "debut": "2026-11-14T20:00:00Z", "session": "sess-2"},
        autre_vivant=True, autre_creation=100.0))
    assert action == shc.REPRENDRE_DOUBLE
    assert checks[0].level == AMBER
    assert checks[0].name == "session-double"
    assert checks[0].data["autre_pid"] == 200
    assert "CronDelete" not in checks[0].fix


def test_un_doublon_vivant_d_autre_session_est_nomme():
    checks, _action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "session": "sess-2"},
        autre_vivant=True, autre_creation=100.0))
    assert "la session enregistree 'sess-2' differe de la mienne 'sess-1'" in checks[0].detail


def test_un_pid_mort_est_repris():
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200}, autre_vivant=False))
    assert action == shc.ECRIRE_ENTREE
    assert checks[0].level == GREEN
    assert "le processus precedent (200) est mort" in checks[0].detail


def test_un_numero_reutilise_est_repris():
    """Le PID vit mais son heure de creation ne suit pas : le porteur est mort."""
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "debut_proc": 100.0},
        autre_vivant=True, autre_creation=900.0))
    assert action == shc.ECRIRE_ENTREE
    assert "son numero a ete reutilise" in checks[0].detail


def test_un_nom_d_image_different_prouve_le_porteur_mort():
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "proc": "claude.exe", "debut_proc": 100.0},
        autre_vivant=True, autre_creation=None, nom_vivant="node.exe"))
    assert action == shc.ECRIRE_ENTREE
    assert "pas par claude.exe" in checks[0].detail


def test_meme_pid_et_meme_processus_ne_reecrit_pas():
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 100, "debut_proc": 100.0}, mon_creation=100.0))
    assert action == shc.RIEN
    assert checks[0].level == GREEN
    assert "deja pose" in checks[0].detail


def test_le_nom_du_porteur_apparait_dans_le_verdict():
    checks, _action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "proc": "claude.exe", "session": "sess-2"},
        autre_vivant=True, autre_creation=100.0))
    assert "(claude.exe)" in checks[0].detail


def test_une_session_muette_est_amber():
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "session": "sess-2"},
        autre_vivant=True, autre_creation=100.0,
        muette=True, silence_s=3 * 3600))
    assert action == shc.RIEN
    assert checks[0].level == AMBER
    assert checks[0].name == "session-residuelle"
    assert "3.0 h" in checks[0].detail


def test_la_reprise_d_une_session_muette_est_une_action():
    checks, action = shc.lane_lock_findings(_mesure_lane(
        entree={"pid": 200, "session": "sess-2"},
        autre_vivant=True, autre_creation=100.0,
        muette=True, silence_s=3 * 3600, reprendre=True))
    assert action == shc.REPRENDRE_RESIDUELLE
    assert checks[0].level == AMBER
    assert "verrou repris sur option explicite" in checks[0].detail
    assert checks[0].data["reprise"] is True


def test_sans_ancetre_de_session_c_est_non_mesurable():
    checks = shc.lane_lock_non_mesurable("po-2027:CoursIA")
    assert checks[0].level == AMBER
    assert checks[0].data["mesurable"] is False
    assert "non mesurable" in checks[0].detail


def test_une_sauvegarde_impossible_ne_bloque_pas_la_lane():
    """#33188 : l'echec de la sauvegarde n'est pas un refus d'ecrire."""
    checks = shc.lane_lock_sauvegarde_impossible("po-2027:CoursIA", 200, "sess-2", 3.0)
    assert checks[0].level == AMBER
    assert checks[0].data["verrou_intact"] is True
    assert checks[0].data["sauvegarde"] == "echec"
    assert checks[0].data["bloque"] is False
    assert "n'est pas un refus" in checks[0].detail


def test_pid_reutilise_ne_dit_pas_reutilise_sans_heure():
    assert shc.pid_reutilise(True, 100.0, 100.0) is False
    assert shc.pid_reutilise(True, 900.0, 100.0) is True
    assert shc.pid_reutilise(True, None, 100.0) is False
    assert shc.pid_reutilise(False, 900.0, 100.0) is False


def test_noms_differents_ignore_les_noms_vides():
    assert shc.noms_differents("a.exe", "b.exe") is True
    assert shc.noms_differents("", "b.exe") is False
    assert shc.noms_differents("a.exe", "") is False
    assert shc.noms_differents("A.EXE", "a.exe") is False


def test_le_porteur_vivant_ignore_un_numero_reutilise():
    mesure = _mesure_lane(entree={"pid": 200, "debut_proc": 100.0},
                           autre_vivant=True, autre_creation=900.0)
    assert shc.porteur_vivant(mesure) is False


def test_le_porteur_vivant_ne_depend_que_des_faits_mesures():
    mesure = _mesure_lane(entree={"pid": 200, "debut_proc": 100.0},
                           autre_vivant=True, autre_creation=100.0)
    assert shc.porteur_vivant(mesure) is True


# ---------------------------------------------------------------------------
# La PURETE du module (verifiee sur son ARBRE SYNTAXTIQUE)
# ---------------------------------------------------------------------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "replace", "iterdir", "rglob", "glob", "stat",
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen", "request",
}


def _violations(source: str) -> list[str]:
    """Les fautes de purete d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            # un acces porte par un module interdit est un acces interdit :
            # `subprocess.run([])` parle a git, `open(...)` parle au disque
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE SYNTAXTIQUE."""
    fautes = _violations(_MODULE.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une.

    Sans ce temoin, le test precedent ne distingue pas « une seule
    occurrence » d'un « detecteur aveugle ».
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
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas etre une dependance du module : ce serait une
    boucle (l'organe importe le module, le module importe l'organe)."""
    arbre = ast.parse(_MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "session_hygiene" not in alias.name, (
                    f"le module importe {alias.name}")
        if isinstance(noeud, ast.ImportFrom):
            assert "session_hygiene" not in (noeud.module or ""), (
                f"le module importe {noeud.module}")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorite : il rend des constats,
    l'organe rend les codes de sortie."""
    for nom in dir(shc):
        if nom.startswith("_"):
            continue
        objet = getattr(shc, nom)
        if callable(objet) and not isinstance(objet, type):
            assert not getattr(objet, "__module__", "").startswith("sys"), nom


def test_le_module_est_deterministe():
    """Memes entrees, memes sorties : le module ne tire rien de son
    environnement."""
    mesure = _mesure_lane(entree={"pid": 200, "session": "sess-2"},
                           autre_vivant=True, autre_creation=100.0)
    premier = shc.lane_lock_findings(mesure)
    second = shc.lane_lock_findings(mesure)
    assert premier == second


def test_l_organe_expose_encore_les_noms_extraits():
    """Le contrat de la tranche : l'organe garde les noms dans son espace
    de noms, et le module ne les DECIDE pas a sa place."""
    _here = Path(__file__).resolve().parent
    script = _here.parent / "coordination" / "session_hygiene.py"
    spec = importlib.util.spec_from_file_location("session_hygiene_contrat", script)
    organe = importlib.util.module_from_spec(spec)
    sys.modules["session_hygiene_contrat"] = organe
    spec.loader.exec_module(organe)
    for nom in ("check_lane_lock", "check_scheduled_organs", "check_branch",
                "check_main_hostage", "Check", "RED", "AMBER", "GREEN",
                "_journal_verdict", "_pass_elapsed_s", "_age_min",
                "_premiere_ligne", "SILENT_INTERVALS", "_PASS_STUCK_S"):
        assert hasattr(organe, nom), f"l'organe n'expose plus {nom}"
    assert organe.Check is shc.Check


def test_l_organe_expose_un_age_min_qui_mesure_le_mtime(tmp_path):
    """`_age_min` reste dans l'organe : il mesure le mtime, le module decide."""
    _here = Path(__file__).resolve().parent
    script = _here.parent / "coordination" / "session_hygiene.py"
    spec = importlib.util.spec_from_file_location("session_hygiene_age", script)
    organe = importlib.util.module_from_spec(spec)
    sys.modules["session_hygiene_age"] = organe
    spec.loader.exec_module(organe)
    fichier = tmp_path / "journal.log"
    fichier.write_text("x", encoding="utf-8")
    mtime = fichier.stat().st_mtime
    assert organe._age_min(mtime + 600.0, fichier) == 10
    assert organe._age_min(mtime, fichier) == 0
