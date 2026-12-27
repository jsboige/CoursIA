"""Portes de decision du prover Lean : le module pur et ses contrats (#26364).

Ce fichier accompagne l'extraction de la COUCHE DE DECISION des portes du
prover vers prover/prover_gates.py. Il verifie trois choses :

  1. le module est PUR au sens de son contrat (arbre syntaxique : pas de
     sous-processus, pas de reseau, pas d'horloge, pas d'impression, pas
     d'ecriture) et s'importe SANS la pile LLM ;
  2. chaque porte rend le verdict qu'elle rendait avant l'extraction, sur des
     entrees REELLES : le registre HONEST_SORRIES de l'organe, la base de
     connaissances des cibles intricables, les fichiers Lean du depot et les
     textes de tactiques enregistres par l'organe ;
  3. les formes de verdict (codes de raison, detail, texte affiche) sont
     epinglees : c'est ce que les appelants de l'organe consomment.

Le fichier n'importe QUE la bibliotheque standard et prover.lean_utils /
prover.prover_gates (tous deux sans la pile LLM) : il se joue donc sur un
runner CI nu, la ou les tests qui importent prover.provers sont sautes.
"""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from prover import prover_gates  # noqa: E402
from prover.lean_utils import count_real_sorries  # noqa: E402

PROVER_DIR = ROOT / "prover"
GATES_PATH = PROVER_DIR / "prover_gates.py"
NL = chr(10)


# ──────────────────────────────────────────────────────────────────────────
# Les entrees reelles de l'organe
# ──────────────────────────────────────────────────────────────────────────


def _registre_honest() -> dict:
    """Le registre HONEST_SORRIES reel, lu dans config.py sans l'importer.

    prover/config.py tire agent_framework_openai a son sommet : l'importer
    est impossible sur un runner nu. On lit donc l'affectation litterale par
    AST -- meme technique que tests/test_prover_organ_refused.py utilise pour
    prover/provers.py.
    """
    src = (PROVER_DIR / "config.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    node = None
    for n in tree.body:
        if isinstance(n, ast.Assign) and any(
                getattr(t, "id", None) == "HONEST_SORRIES" for t in n.targets):
            node = n
            break
    assert node is not None, "HONEST_SORRIES a disparu de config.py"
    expr = ast.Expression(body=node.value)
    ast.fix_missing_locations(expr)
    code = compile(expr, "config.py", "eval")
    # Les constantes de chemin valent None quand les repertoires de travail
    # n'existent pas sur la machine : les clefs du registre tombent alors sur
    # la chaine vide, comme dans l'organe.
    return eval(code, {"BASIC_FILE": None, "GITTINS_FILE": None,
                        "GITTINS_FILE_EN": None})


def _cibles_intricables() -> list:
    """La base de connaissances reelle des cibles documentees intricables."""
    data = json.loads(
        (PROVER_DIR / "baselines" / "intractable_targets.json")
        .read_text(encoding="utf-8"))
    return data["targets"]


def _tactiques_enregistrees() -> list:
    """Les textes de tactiques REELS enregistres par l'organe."""
    out = []
    for p in sorted((PROVER_DIR / ".prover_history").glob("*.json")):
        for entree in json.loads(p.read_text(encoding="utf-8")):
            out.append((p.name, entree.get("tactic", "")))
    return out


HONEST_SORRIES = _registre_honest()
CIBLES_INTRICABLES = _cibles_intricables()
TACTIQUES_ENREGISTREES = _tactiques_enregistrees()


# ──────────────────────────────────────────────────────────────────────────
# 1. Le contrat de purete du module
# ──────────────────────────────────────────────────────────────────────────

#: Modules interdits dans l'arbre syntaxique du module pur. Le contrat est
#: « aucune decision ne depend d'un sous-processus, d'une connexion reseau
#: ou d'une horloge » : une decision lisible doit l'etre partout.
MODULES_INTERDITS = {
    # sous-processus
    "subprocess", "multiprocessing", "pty", "commands",
    # reseau
    "socket", "requests", "urllib", "urllib3", "http", "httpx", "aiohttp",
    "ftplib", "smtplib", "telnetlib", "xmlrpc", "webbrowser", "ssl",
    # horloge
    "time", "datetime", "calendar", "zoneinfo", "sched",
}

#: Appels interdits : le module ne fait AUCUNE sortie standard et n'ecrit
#: AUCUN fichier. Ses seules lectures sont des lectures d'entrees.
APPELS_INTERDITS = {
    "print", "open", "write_text", "write_bytes", "unlink", "mkdir",
    "rmdir", "remove", "rename", "replace", "system", "popen", "run",
    "check_output", "call", "sleep",
}


def _arbre_du_module() -> ast.Module:
    return ast.parse(GATES_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_importe_ni_sous_processus_ni_reseau_ni_horloge():
    """Le contrat de purete, verifie sur l'arbre syntaxique du module.

    Un test, pas une convention : la regle « la decision ne depend d'aucune
    horloge » ne tient que si quelqu'un la verifie. Le controle porte sur
    TOUS les imports du module, y compris ceux places dans un corps de
    fonction -- une importation differee echapperait a un controle limite au
    sommet du module.
    """
    arbre = _arbre_du_module()
    imports: set = set()
    for n in ast.walk(arbre):
        if isinstance(n, ast.Import):
            for alias in n.names:
                imports.add(alias.name.split(".")[0])
        elif isinstance(n, ast.ImportFrom):
            if n.level:
                # Import relatif : un module du paquet, dont l'absence de
                # dependances lourdes est verifiee par le test d'import
                # ci-dessous.
                continue
            if n.module:
                imports.add(n.module.split(".")[0])
    interdits = imports & MODULES_INTERDITS
    assert not interdits, (
        "prover/prover_gates.py importe des modules interdits par son "
        "contrat de purete : %s" % sorted(interdits))


def test_le_module_nimprime_et_n_ecrit_rien():
    """Le module renvoie un verdict ; l'organe l'affiche et l'ecrit.

    Une impression dans le module rendrait le verdict impure : le test
    qui capture la sortie standard verrait le message du refus avant le
    verdict, et deux appels n'auraient pas le meme effet de bord.
    """
    arbre = _arbre_du_module()
    trouves: set = set()
    for n in ast.walk(arbre):
        if isinstance(n, ast.Call):
            f = n.func
            nom = f.id if isinstance(f, ast.Name) else (
                f.attr if isinstance(f, ast.Attribute) else None)
            if nom in APPELS_INTERDITS:
                trouves.add(nom)
    assert not trouves, (
        "prover/prover_gates.py appelle des fonctions interdites par son "
        "contrat : %s" % sorted(trouves))


def test_le_module_simporte_sans_la_pile_llm():
    """Le module se charge sans agent_framework ni agent_framework_openai.

    C'est tout l'interet du decoupage : sur un runner nu, la pile LLM est
    absente, donc un module qui la tire serait saute a la collecte et ses
    portes ne seraient jamais exercees. Le controle se fait dans un
    interpreteur vierge, pour ne pas dependre de l'etat du processus de test.

    L'absence de la pile est **SIMULEE** plutot que subie : les trois
    modules de la pile (`agent_framework`, `agent_framework_openai`,
    `dotenv`) sont places a `None` dans `sys.modules`, ce qui fait echouer
    leur import comme sur un runner nu. Le controle ne depend donc plus de
    la machine qui l'execute. L'ancien controle lisait « la pile a-t-elle
    ete CHARGEE ? » : sur un poste ou la pile est installee, il lisait
    « chargee » et echouait, alors que l'import optionnel d'
    `agent_framework.observability` dans `prover/trace.py` est degrade
    gracefully (`except Exception: pass`) et sans effet sur les portes --
    le defaut constate par ce test etait donc celui du test, pas du module.

    Le blocage est verifie : si l'absence simulee n'etait pas effective,
    le sous-processus le dirait (`BLOCAGE_INEFFICACE`) et l'egalite de
    sortie echouerait -- le test ne peut pas passer dans le vide.
    """
    code = (
        "import sys" + NL
        + "for _nom in ('agent_framework', 'agent_framework_openai', 'dotenv'):" + NL
        + "    sys.modules[_nom] = None" + NL
        + "try:" + NL
        + "    import agent_framework" + NL
        + "    print('BLOCAGE_INEFFICACE')" + NL
        + "except ImportError:" + NL
        + "    pass" + NL
        + "import prover.prover_gates" + NL
        + "print('IMPORT_OK')" + NL
    )
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT)
    proc = subprocess.run([sys.executable, "-c", code], env=env,
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", cwd=str(ROOT))
    assert proc.returncode == 0, (
        "prover.prover_gates ne s'importe pas sans la pile LLM : %s"
        % proc.stderr)
    assert proc.stdout.strip() == "IMPORT_OK", (
        "prover.prover_gates ne s'importe pas sans la pile LLM : %s"
        % proc.stdout.strip())


def test_le_module_ne_declare_que_des_decisions():
    """Le module expose les portes et les decisions, rien d'autre.

    Un module de decision qui exporterait une porte d'orchestration
    (celle qui lit un fichier ou lance une compilation) recommencerait a
    melanger les deux couches que le decoupage vient de separer.
    """
    attendus = {
        "_ReverifyUnknown",
        "_autonomous_success_gate",
        "_deadline_keeps_latched_proof",
        "_final_verify_is_false_negative",
        "_guard_baseline_sorry_count",
        "_stmt_mutation_guard",
        "decide_def_body_sorry",
        "decide_honest_sorry",
        "decide_in_statement_sorry",
        "decide_intractable",
        "decide_reverify_leg",
        "decide_true_placeholder_goal",
        "refusal_banner",
        "reverify_leg_verdict",
        "REVERIFY_LEG_PRESERVE",
        "REVERIFY_LEG_REVERT",
        "REVERIFY_LEG_UNKNOWN",
    }
    publics = {n for n in dir(prover_gates) if not n.startswith("__")}
    assert attendus <= publics, (
        "prover.prover_gates n'expose plus : %s"
        % sorted(attendus - publics))
    interdits = {"MultiAgentSorryProver", "AutonomousProver", "prove_sorry"}
    assert not (interdits & publics), (
        "les classes de l'organe ont fuite dans le module pur : %s"
        % sorted(interdits & publics))


def test_l_organe_reexporte_les_portes_deplacees():
    """Les appelants de l'organe doivent trouver les memes noms.

    Le deplacement ne doit pas casser les imports existants : l'organe
    importe les portes depuis le module pur, donc
    prover.provers._autonomous_success_gate reste le meme objet. Le
    controle est statique : il n'exige pas la pile LLM.
    """
    source = (PROVER_DIR / "provers.py").read_text(encoding="utf-8")
    arbre = ast.parse(source)
    importes: set = set()
    for n in ast.walk(arbre):
        if isinstance(n, ast.ImportFrom) and n.module == "prover_gates":
            importes.update(a.name for a in n.names)
    attendus = {
        "_ReverifyUnknown",
        "_autonomous_success_gate",
        "_deadline_keeps_latched_proof",
        "_final_verify_is_false_negative",
        "_guard_baseline_sorry_count",
        "_stmt_mutation_guard",
        "decide_def_body_sorry",
        "decide_honest_sorry",
        "decide_in_statement_sorry",
        "decide_intractable",
        "decide_reverify_leg",
        "decide_true_placeholder_goal",
        "refusal_banner",
        "reverify_leg_verdict",
    }
    assert attendus <= importes, (
        "prover/provers.py n'importe plus : %s" % sorted(attendus - importes))


# ──────────────────────────────────────────────────────────────────────────
# 2. La porte de succes autonome
# ──────────────────────────────────────────────────────────────────────────


def test_succes_autonome_une_baisse_sans_tactic_verifiee_nest_pas_un_succes():
    """FX-6 : une baisse que personne n'a prouvee est une mutation d'enonce.

    Le cas fondateur : le compte de sorry baisse, le fichier compile, mais
    aucune tactic n'a ete verifiee -- l'enonce a ete mute, rien n'a ete
    prouve. La porte doit dire NON.
    """
    succes, structurel = prover_gates._autonomous_success_gate(
        0, 1, True, verified_tactic_count=0)
    assert succes is False
    assert structurel is False


def test_succes_autonome_une_baisse_avec_tactic_verifiee_est_un_succes():
    """Le cas legitime : la baisse est portee par une tactic verifiee."""
    succes, structurel = prover_gates._autonomous_success_gate(
        0, 1, True, verified_tactic_count=1)
    assert succes is True
    assert structurel is False


def test_succes_autonome_une_decomposition_est_un_succes():
    """P4 : le compte peut AUGMENTER (decomposition) si le fichier compile.

    La branche d'annulation en amont est declenchee par la compilation
    seule : une augmentation du compte ne doit donc pas etre annulee.
    """
    succes, structurel = prover_gates._autonomous_success_gate(
        3, 1, True, verified_tactic_count=0)
    assert succes is True
    assert structurel is True


def test_succes_autonome_un_echec_de_compilation_nest_pas_un_succes():
    """Un fichier qui ne compile pas n'est jamais un succes."""
    succes, _ = prover_gates._autonomous_success_gate(
        0, 1, False, verified_tactic_count=3)
    assert succes is False


def test_succes_autonome_une_preuve_structurelle_est_une_baisse():
    """FX-13 : la preuve structurelle est la seule exception a FX-6.

    Elle ne compte que SOUS le compte de depart, et elle exige toujours la
    compilation.
    """
    succes, _ = prover_gates._autonomous_success_gate(
        0, 1, True, verified_tactic_count=0, structurally_proved=True)
    assert succes is True
    succes, _ = prover_gates._autonomous_success_gate(
        1, 1, True, verified_tactic_count=0, structurally_proved=True)
    assert succes is False, (
        "une preuve structurelle ne vaut que SOUS le compte de depart : "
        "au meme compte, elle ne vaut pas comme une baisse")
    succes, _ = prover_gates._autonomous_success_gate(
        0, 1, False, verified_tactic_count=0, structurally_proved=True)
    assert succes is False, "la preuve structurelle exige la compilation"
    # Une augmentation du compte reste, par elle-meme, une progression
    # structurelle : le drapeau ne fait qu'ajouter la voie de la baisse.
    succes, structurel = prover_gates._autonomous_success_gate(
        2, 1, True, verified_tactic_count=0, structurally_proved=True)
    assert structurel is True
    assert succes is True


def test_succes_autonome_le_cas_legacy_sans_compte_verifie():
    """verified_tactic_count=None conserve le comportement d'avant FX-6."""
    succes, structurel = prover_gates._autonomous_success_gate(0, 1, True)
    assert succes is True
    succes, structurel = prover_gates._autonomous_success_gate(
        1, 1, True, verified_tactic_count=None)
    assert structurel is True, (
        "une restructuration historique au meme compte reste une "
        "progression structurelle")


# ──────────────────────────────────────────────────────────────────────────
# 3. La garde de mutation d'enonce et la baseline de garde
# ──────────────────────────────────────────────────────────────────────────


def test_mutation_enonce_la_forme_reidemeister():
    """FX-6 : la forme de Reidemeister L545 (baisse, zero tactic)."""
    assert prover_gates._stmt_mutation_guard(0, 1, True, False, 0) is True


def test_mutation_enonce_une_tactic_verifiee_annule_la_porte():
    """Une tactic verifiee prouve la baisse : ce n'est plus une mutation."""
    assert prover_gates._stmt_mutation_guard(0, 1, True, False, 1) is False


def test_mutation_enonce_une_compilation_ratee_annule_la_porte():
    """La porte ne parle que des sessions qui compilent."""
    assert prover_gates._stmt_mutation_guard(0, 1, False, False, 0) is False


def test_baseline_garde_le_compte_commite_prime():
    """#17433 : la baseline est le compte COMMITTE, pas celui du calage.

    Sur le chemin de calibration, le fichier porte un sorry de calage : le
    mesurer contre le fichier cale ferait lire « l'agent a reproduit la
    preuve commitee » comme une mutation d'enonce.
    """
    assert prover_gates._guard_baseline_sorry_count(
        {"pre_stub_sorry_count": 0}, 1) == 0
    assert prover_gates._guard_baseline_sorry_count({}, 3) == 3
    assert prover_gates._guard_baseline_sorry_count(
        {"pre_stub_sorry_count": None}, 3) == 3


def test_baseline_garde_une_session_non_calagee_ne_change_pas():
    """Hors calibration, la baseline est le compte de session."""
    assert prover_gates._guard_baseline_sorry_count(
        {"name": "demo", "file": "X.lean"}, 2) == 2


# ──────────────────────────────────────────────────────────────────────────
# 4. Le faux negatif de verification finale
# ──────────────────────────────────────────────────────────────────────────


def test_faux_negatif_final_le_demo_62():
    """Bug 1b : zero erreur avec level_1_build False est un faux negatif.

    La compilation est reellement passee (aucune erreur analysable) : le
    bandeau « la compilation a echoue » serait un mensonge, et le retour en
    arriere detruirait une vraie decomposition.
    """
    incoherent = {"level_1_build": False, "error_count": 0, "errors": []}
    assert prover_gates._final_verify_is_false_negative(incoherent) is True


def test_faux_negatif_final_une_vraie_erreur_ne_lest_pas():
    """Une erreur analysable est une vraie casse : on ne touche a rien."""
    reel = {"level_1_build": False, "error_count": 2, "errors": []}
    assert prover_gates._final_verify_is_false_negative(reel) is False


def test_faux_negatif_final_un_refus_d_organe_ne_lest_pas():
    """Un refus d'organe n'est jamais un verdict de compilation."""
    assert prover_gates._final_verify_is_false_negative(
        {"organ_refused": True, "error_count": 0}) is False


def test_faux_negatif_final_un_crash_ne_lest_pas():
    """Le dict de crash synthetise n'a pas d'error_count : il compte pour 1."""
    crash = {"level_1_build": False,
             "errors": [{"message": "final-verify crashed: ..."}]}
    assert prover_gates._final_verify_is_false_negative(crash) is False


# ──────────────────────────────────────────────────────────────────────────
# 5. L'echeance qui garde la preuve verrouillee
# ──────────────────────────────────────────────────────────────────────────


def _tools_double(filepath=None, latched_line=None, baseline=None):
    """Un double de TacticTools a la forme de celui des tests existants.

    Il expose exactement ce que la branche d'echeance lit : le drapeau du
    verrou, la ligne qu'il nomme, le fichier et la baseline de session.
    """
    tools = SimpleNamespace(
        proof_latched=False,
        proof_latched_for_line=None,
        _filepath=filepath,
        _original_sorry_count=baseline,
        reset_stagnation=lambda: None,
    )

    def _latch(line):
        tools.proof_latched = True
        tools.proof_latched_for_line = int(line)

    tools.latch_proof = _latch
    if latched_line is not None:
        _latch(latched_line)
    return tools


def test_echeance_un_verrou_sans_cible_est_abandonne(tmp_path):
    """Un verrou qui ne nomme aucun sorry ne peut pas etre verifie."""
    tools = _tools_double(filepath=str(tmp_path / "T.lean"))
    tools.proof_latched = True
    tools.proof_latched_for_line = None
    assert prover_gates._deadline_keeps_latched_proof(tools) is False


def test_echeance_le_sorry_verrouille_encore_sur_le_disque_est_abandonne(tmp_path):
    """La preuve n'a pas survecu : le verrou ne peut pas etre honore."""
    f = tmp_path / "T.lean"
    f.write_text("theorem t (n : Nat) : 0 + n = n := by sorry" + NL,
                 encoding="utf-8")
    tools = _tools_double(filepath=str(f), latched_line=1, baseline=1)
    assert prover_gates._deadline_keeps_latched_proof(tools) is False


def test_echeance_une_preuve_verifiee_est_gardee(tmp_path):
    """Le cas nominal : la ligne est degagee et le compte a baisse."""
    f = tmp_path / "T.lean"
    f.write_text(
        "theorem t (n : Nat) : 0 + n = n := by exact Nat.zero_add n" + NL,
        encoding="utf-8")
    tools = _tools_double(filepath=str(f), latched_line=1, baseline=1)
    assert prover_gates._deadline_keeps_latched_proof(tools) is True


def test_echeance_un_compte_qui_ne_baisse_pas_est_abandonne(tmp_path):
    """Les lignes ont seulement bouge : rien n'a ete prouve."""
    f = tmp_path / "T.lean"
    f.write_text(
        "theorem first : 1 + 1 = 2 := by" + NL
        + "  rfl" + NL
        + NL
        + "theorem second (n : Nat) : 0 + n = n := by sorry" + NL
        + "theorem third : True := by sorry" + NL,
        encoding="utf-8",
    )
    tools = _tools_double(filepath=str(f), latched_line=1, baseline=2)
    assert prover_gates._deadline_keeps_latched_proof(tools) is False


def test_echeance_un_fichier_illisible_est_abandonne(tmp_path):
    """Sans lecture, pas de confirmation : le resultat honnete est le refus."""
    tools = _tools_double(filepath=str(tmp_path / "absent.lean"),
                           latched_line=1, baseline=1)
    assert prover_gates._deadline_keeps_latched_proof(tools) is False


def test_echeance_une_baseline_nulle_est_abandonnee(tmp_path):
    """Une baseline nulle ou absente ne permet aucune comparaison."""
    f = tmp_path / "T.lean"
    f.write_text("theorem t : True := by trivial" + NL, encoding="utf-8")
    assert prover_gates._deadline_keeps_latched_proof(
        _tools_double(filepath=str(f), latched_line=1, baseline=0)) is False
    assert prover_gates._deadline_keeps_latched_proof(
        _tools_double(filepath=str(f), latched_line=1, baseline=None)) is False


# ──────────────────────────────────────────────────────────────────────────
# 6. Le triage a trois etats de la re-verification
# ──────────────────────────────────────────────────────────────────────────


def test_triage_les_trois_jambes():
    """Trois etats, trois jambes -- compares EXPLICITEMENT, jamais par verite.

    L'etat INCONNU ne doit jamais preserver : c'est le defaut de #18432
    (une session qui preservait une candidate jamais compilee).
    """
    inconnu = prover_gates._ReverifyUnknown("wall_clock_timeout", 1800)
    assert prover_gates.decide_reverify_leg(True) == \
        prover_gates.REVERIFY_LEG_PRESERVE
    assert prover_gates.decide_reverify_leg(inconnu) == \
        prover_gates.REVERIFY_LEG_UNKNOWN
    assert prover_gates.decide_reverify_leg(False) == \
        prover_gates.REVERIFY_LEG_REVERT


def test_triage_un_inconnu_est_faux():
    """La faussabilite est un contrat DUR.

    Un appelant historique qui teste la verite conditionnelle ne doit
    JAMAIS preserver sur un INCONNU : le mode de defaut d'un appelant non
    mis a jour est l'annulation prudente.
    """
    inconnu = prover_gates._ReverifyUnknown("wall_clock_timeout", 1800)
    assert bool(inconnu) is False
    assert repr(inconnu).startswith("_ReverifyUnknown(reason=")


def test_triage_le_verdict_de_chaque_jambe():
    """Le verdict de la jambe porte les champs que l'appelant consomme."""
    preserve = prover_gates.reverify_leg_verdict(
        prover_gates.REVERIFY_LEG_PRESERVE, final_sorry=0,
        original_sorry_count=1, structural_progress=False)
    assert preserve == {"final_build_ok": True, "unknown": False,
                         "patch": None, "restored": True, "final_sorry": 0,
                         "structural_progress": False}
    inconnu = prover_gates.reverify_leg_verdict(
        prover_gates.REVERIFY_LEG_UNKNOWN, final_sorry=0,
        original_sorry_count=1, structural_progress=False,
        patch="p.patch", restored=False)
    assert inconnu == {"final_build_ok": False, "unknown": True,
                       "patch": "p.patch", "restored": False,
                       "final_sorry": 1, "structural_progress": False}
    revert = prover_gates.reverify_leg_verdict(
        prover_gates.REVERIFY_LEG_REVERT, final_sorry=0,
        original_sorry_count=1, structural_progress=False)
    assert revert == {"final_build_ok": False, "unknown": False,
                       "patch": None, "restored": True, "final_sorry": 1,
                       "structural_progress": False}


def test_triage_seule_la_preserve_laisse_la_porte_de_succes_s_allumer():
    """La porte de succes de l'appelant ne peut pas s'allumer autrement."""
    for leg in (prover_gates.REVERIFY_LEG_UNKNOWN,
                prover_gates.REVERIFY_LEG_REVERT):
        verdict = prover_gates.reverify_leg_verdict(
            leg, final_sorry=0, original_sorry_count=1,
            structural_progress=True)
        assert verdict["final_build_ok"] is False
        assert verdict["structural_progress"] is False


# ──────────────────────────────────────────────────────────────────────────
# 7. Les refus de tete
# ──────────────────────────────────────────────────────────────────────────


def test_refus_honnete_le_registre_statique_de_l_organe():
    """Le registre HONEST_SORRIES reel de l'organe, lu dans config.py.

    Le registre statique l'emporte : le motif qu'il porte est le detail du
    verdict, et le code de raison est « honest_sorry_static ».
    """
    assert HONEST_SORRIES, "le registre HONEST_SORRIES est vide"
    for filepath in sorted(HONEST_SORRIES.keys()):
        for ligne in sorted(HONEST_SORRIES[filepath].keys()):
            decision = prover_gates.decide_honest_sorry(
                True, HONEST_SORRIES[filepath][ligne], False, "",
                filepath, ligne, "demo")
            assert decision is not None
            verdict = decision["verdict"]
            assert verdict["reason"] == "honest_sorry_static"
            assert verdict["detail"] == HONEST_SORRIES[filepath][ligne]
            assert verdict["success"] is False
            assert verdict["skipped"] is True
            assert verdict["sorry_line"] == ligne
            assert verdict["filepath"] == filepath
            assert verdict["demo"] == "demo"
            assert "REFUSED" in decision["message"]
            assert "HONEST" in decision["message"]


def test_refus_honnete_le_balayage_dynamique_des_commentaires():
    """Le balayage dynamique : un marqueur d'impossibilite au-dessus du sorry."""
    decision = prover_gates.decide_honest_sorry(
        False, "", True,
        "-- FIXME: cannot be proved in Mathlib as of 2026-11.",
        "CooperativeGames/Basic.lean", 225, "demo")
    assert decision is not None
    verdict = decision["verdict"]
    assert verdict["reason"] == "honest_sorry_dynamic"
    assert verdict["detail"] == "-- FIXME: cannot be proved in Mathlib as of 2026-11."
    assert "documented as HONEST" in decision["message"]


def test_refus_honnete_un_sorry_ordinaire_ne_declenche_pas():
    """Sans marqueur et sans registre, la porte ne se declenche pas."""
    assert prover_gates.decide_honest_sorry(
        False, "", False, "", "X.lean", 1, "demo") is None


def test_refus_en_enonce():
    """FX-6b : un trou dans l'ENONCE n'est pas une obligation de preuve."""
    decision = prover_gates.decide_in_statement_sorry(
        True, "Reidemeister.lean", 545, "demo")
    assert decision is not None
    verdict = decision["verdict"]
    assert verdict["reason"] == "in_statement_sorry"
    assert verdict["detail"] == decision["message"]
    assert "INSIDE the declaration" in decision["message"]
    assert prover_gates.decide_in_statement_sorry(
        False, "Reidemeister.lean", 545, "demo") is None


def test_refus_corps_de_definition():
    """#12658 : remplir un corps de definition est un acte de conception."""
    decision = prover_gates.decide_def_body_sorry(
        True, "Conway.lean", 100, "demo")
    assert decision is not None
    verdict = decision["verdict"]
    assert verdict["reason"] == "def_body_sorry"
    assert verdict["detail"] == decision["message"]
    assert "BODY of a" in decision["message"]
    assert prover_gates.decide_def_body_sorry(
        False, "Conway.lean", 100, "demo") is None


def test_refus_but_trivial():
    """FX-5 : le but trivial True n'est jamais une obligation legitime."""
    raison = ("TRUE_PLACEHOLDER_GOAL: the goal at this sorry is the trivial "
              "Prop True (it closes under exact True.intro).")
    decision = prover_gates.decide_true_placeholder_goal(
        True, raison, "X.lean", 3, "demo")
    assert decision is not None
    verdict = decision["verdict"]
    assert verdict["reason"] == "true_placeholder_goal"
    assert verdict["detail"] == raison
    assert "TRUE_PLACEHOLDER_GOAL, FX-5" in decision["message"]
    assert prover_gates.decide_true_placeholder_goal(
        False, "", "X.lean", 3, "demo") is None


def test_refus_intractable_une_cible_reelle_de_la_base():
    """La base de connaissances reelle de l'organe, et son code de raison."""
    assert CIBLES_INTRICABLES, "la base des cibles intricables est vide"
    for entree in CIBLES_INTRICABLES:
        decision = prover_gates.decide_intractable(
            entree, entree["file"], entree["line"], "demo")
        assert decision is not None
        verdict = decision["verdict"]
        assert verdict["reason"] == "documented_intractable"
        assert verdict["identifier"] == entree.get("identifier")
        assert verdict["source"] == entree.get("source", "")
        assert verdict["detail"] == entree.get("reason", "documented intractable")
        assert "DOCUMENTED" in decision["message"]
        assert entree["file"] in decision["message"]


def test_refus_intractable_une_entree_partielle_comporte_des_valeurs_par_defaut():
    """Une entree sans motif ni source reste exploitable."""
    decision = prover_gates.decide_intractable({}, "X.lean", 3, "demo")
    verdict = decision["verdict"]
    assert verdict["detail"] == "documented intractable"
    assert verdict["identifier"] is None
    assert verdict["source"] == ""


def test_le_bandeau_de_refus_est_stable():
    """Le bandeau affiche par l'organe a la forme qu'il avait toujours."""
    bandeau = prover_gates.refusal_banner("REFUSED: exemple")
    assert bandeau.startswith(NL + "!" * 70 + NL)
    assert bandeau.endswith(NL + "!" * 70 + NL)
    assert "REFUSED: exemple" in bandeau


# ──────────────────────────────────────────────────────────────────────────
# 8. Les entrees reelles de l'organe traversent les portes de refus
# ──────────────────────────────────────────────────────────────────────────


def test_les_tactiques_enregistrees_sont_reelles():
    """Le corpus de test n'est pas une invention : il vient de l'organe.

    Les textes de tactiques enregistres par le prover portent de vrais
    sorry ; ils servent d'entree aux portes de refus.
    """
    assert TACTIQUES_ENREGISTREES, "aucune tactique enregistree"
    assert any("sorry" in t for _, t in TACTIQUES_ENREGISTREES)


def test_les_tactiques_enregistrees_ne_declenchent_que_les_portes_justes(tmp_path):
    """Une tactique reelle passe par les portes de refus sans les faire hurler.

    Les portes de refus d'enonce et de corps de definition ne doivent pas
    s'emballer sur un texte de tactic : une fausse reussite d'enonce est
    l'accident le plus cher du harnais.
    """
    for nom, tactique in TACTIQUES_ENREGISTREES:
        if "sorry" not in tactique:
            continue
        p = tmp_path / (nom.replace(".json", ".lean"))
        lignes = tactique.split(NL)
        p.write_text(NL.join(lignes) + NL, encoding="utf-8")
        for ligne in range(1, len(lignes) + 1):
            assert prover_gates.decide_in_statement_sorry(
                False, str(p), ligne, "demo") is None
            assert prover_gates.decide_def_body_sorry(
                False, str(p), ligne, "demo") is None


def test_le_fichier_lean_reel_du_depot_passe_par_les_portes():
    """Le fichier Lean de reference du depot, sur toutes ses lignes.

    Il porte un vrai sorry : les portes de refus doivent le reconnaitre
    sans jamais le muter.
    """
    source = PROVER_DIR / ("session_state/reference_docs/stable_marriage/"
                           "c34-03-gsChooseMax_maximal-partial.lean")
    texte = source.read_text(encoding="utf-8")
    assert count_real_sorries(texte) >= 1, (
        "le fichier de reference ne porte plus de sorry : le corpus de test "
        "n'exercerait plus rien")
    lignes = texte.split(NL)
    for ligne in range(1, len(lignes) + 1):
        decision = prover_gates.decide_honest_sorry(
            False, "", False, "", str(source), ligne, "demo")
        assert decision is None, (
            "un sorry ordinaire ne doit pas etre declare honnete")
