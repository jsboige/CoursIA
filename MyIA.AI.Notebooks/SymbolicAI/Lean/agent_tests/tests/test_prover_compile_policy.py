"""Tests unitaires des decisions pures de la compilation du prover.

Ce module teste prover/compile_policy.py, le module pur dans lequel vit la
decision de TacticTools.compile (issue #26364, tranche T7 : l'organe de
compilation etait un bloc de 255 lignes melangeant decision et execution).

Le module est charge par chemin de fichier, comme forensic_guards.py
(test_prover_forensic_guards.py) et size_guard.py
(test_prover_size_guard.py) : il est stdlib-only et sans import relatif,
donc ces tests tournent sur un runner nu -- sans agent_framework, sans Lean 4,
sans reseau.

Les entrees sont reelles : le contenu Lean vient du fixture
prover/session_state/reference_docs/stable_marriage/
c34-03-gsChooseMax_maximal-partial.lean (la meme source que le harnais
utilise pour ses scenarios de reference), qui porte exactement un `sorry`
reel, a la ligne 176.

Run from agent_tests/::

    python -m pytest tests/test_prover_compile_policy.py -q
"""

from __future__ import annotations

import ast
import importlib.util
import json
import re
import sys
from pathlib import Path

import pytest

# ---------------------------------------------------------------------------
# Chargement stdlib-only de prover/compile_policy.py
# ---------------------------------------------------------------------------
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent  # agent_tests/
POLICY_PATH = ROOT / "prover" / "compile_policy.py"

spec = importlib.util.spec_from_file_location(
    "prover.compile_policy", POLICY_PATH)
assert spec and spec.loader, "could not load spec for compile_policy.py"
policy = importlib.util.module_from_spec(spec)
sys.modules["prover.compile_policy"] = policy
spec.loader.exec_module(policy)


# ---------------------------------------------------------------------------
# Entrees reelles : les fixtures Lean du harnais
# ---------------------------------------------------------------------------
FIXTURES = (ROOT / "prover" / "session_state" / "reference_docs"
            / "stable_marriage")
PARTIAL = FIXTURES / "c34-03-gsChooseMax_maximal-partial.lean"
DEFINITIONS = FIXTURES / "gs-definitions.lean"

_SORRY_TOKEN_RE = re.compile(r"\bsorry\b")


def _read(path: Path) -> str:
    assert path.is_file(), f"fixture Lean absent : {path}"
    return path.read_text(encoding="utf-8")


def _compte_sorry(texte: str) -> int:
    """Nombre de jetons `sorry` reels (borne par mot)."""
    return len(_SORRY_TOKEN_RE.findall(texte))


@pytest.fixture(scope="module")
def partial() -> str:
    """Fichier Lean reel portant le sorry que le prover attaque."""
    return _read(PARTIAL)


@pytest.fixture(scope="module")
def definitions() -> str:
    """Fichier Lean reel de definitions (aucun sorry)."""
    return _read(DEFINITIONS)


@pytest.fixture(scope="module")
def sorry_reels(partial: str) -> int:
    """Nombre de `sorry` reels dans le fixture : un seul, a la ligne 176."""
    return _compte_sorry(partial)


# ---------------------------------------------------------------------------
# Purete du module : aucun import interdit, sur l'arbre syntaxique
# ---------------------------------------------------------------------------
_INTERDIT_IMPORTS = {
    "subprocess", "multiprocessing", "socket", "ssl", "urllib", "http",
    "asyncio", "requests", "httpx", "aiohttp", "ftplib", "smtplib",
    "telnetlib", "xmlrpc", "time", "datetime", "calendar", "zoneinfo",
    "random", "secrets", "pickle", "shelve", "ctypes", "os", "shutil",
    "tempfile", "pathlib", "io", "sys",
}

_INTERDIT_APPELS = {
    "open", "eval", "exec", "compile", "input", "breakpoint",
    "__import__", "globals", "locals", "vars",
}

_INTERDIT_ATTRIBUTS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open",
    "system", "popen", "run", "Popen", "check_output", "urlopen",
    "get", "post", "request", "sleep", "now", "utcnow", "time",
    "monotonic", "perf_counter",
}

# Le module pur n'a besoin que de la bibliotheque standard, et de rien d'autre.
_IMPORTS_ATTENDUS = {"json", "dataclasses", "typing", "__future__"}


def _imported_roots(tree: ast.AST) -> set:
    roots: set = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            # Un import relatif (level > 0) reste interne au paquet : il
            # n'est pas interdit ici, mais il casse le chargement par
            # chemin de fichier -- le test de chargement le verifie.
            if node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
    return roots


def test_le_module_ne_charge_aucun_import_interdit():
    """Aucun import d'un module qui touche au monde exterieur."""
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    interdits = _imported_roots(tree) & _INTERDIT_IMPORTS
    assert not interdits, f"imports interdits dans le module pur : {sorted(interdits)}"


def test_le_module_n_importe_que_de_la_bibliotheque_standard():
    """Le module pur n'importe que ce qu'il lui faut, et rien de plus.

    En particulier il n'importe ni le paquet `prover`, ni `lean_utils`, ni
    `tools` : il ne doit dependre de rien pour rendre son verdict.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    roots = _imported_roots(tree)
    assert roots <= _IMPORTS_ATTENDUS, (
        f"le module pur n'importe que {_IMPORTS_ATTENDUS}, il importe aussi "
        f"{sorted(roots - _IMPORTS_ATTENDUS)}")


def test_le_module_ne_appelle_aucune_fonction_interdite():
    """Aucun appel direct a open/eval/exec/...

    Le module doit rester une fonction de texte : il ne lit pas de fichier,
    n'ouvre pas de processus et ne consulte pas l'horloge.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    appels = {
        node.func.id for node in ast.walk(tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
    }
    interdits = appels & _INTERDIT_APPELS
    assert not interdits, f"appels interdits dans le module pur : {sorted(interdits)}"


def test_le_module_n_accede_a_aucune_ressource_externe():
    """Aucun attribut d'acces au monde exterieur (Path.read_text...)."""
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    attributs = {
        node.attr for node in ast.walk(tree)
        if isinstance(node, ast.Attribute)
    }
    interdits = attributs & _INTERDIT_ATTRIBUTS
    assert not interdits, f"acces interdits dans le module pur : {sorted(interdits)}"


def test_le_module_se_charge_par_chemin_de_fichier():
    """Le module est autonome : pas d'import relatif.

    C'est ce qui permet aux tests de le charger sans le paquet prover, donc
    sans la pile LLM.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    relatifs = [node for node in ast.walk(tree)
                if isinstance(node, ast.ImportFrom) and node.level > 0]
    assert not relatifs, "le module pur ne doit pas dependre du paquet"


def test_le_module_ne_journalise_aucune_trace():
    """Le module de decision ne tient aucun journal.

    L'organe garde le journal (la trace) : la decision se contente de dire
    ce qu'il faut faire, l'organe de le faire et de le raconter.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    nommees = {
        node.id for node in ast.walk(tree)
        if isinstance(node, ast.Name)
    }
    assert "print" not in nommees, "le module pur ne journalise pas"
    assert "log" not in nommees, "le module pur ne journalise pas"


def test_les_classes_du_module_sont_des_structures_de_valeur():
    """Chaque classe du module est une structure de valeur *frozen*.

    Le module est un espace de decision : pas de methode, pas de classe
    porteuse d'etat.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    classes = [node for node in ast.walk(tree) if isinstance(node, ast.ClassDef)]
    assert classes, "le module pur doit porter au moins sa structure de valeur"
    for node in classes:
        assert node.name == "CompileVerdict", (
            f"le module pur ne porte que la structure de valeur "
            f"CompileVerdict : {node.name}")
        assert any("frozen=True" in ast.unparse(d) for d in node.decorator_list), (
            "la structure de valeur du module pur doit etre frozen")
        assert not [n for n in node.body
                    if isinstance(n, ast.FunctionDef)
                    and not n.name.startswith("__")], (
            "la structure de valeur du module pur ne porte aucune methode")


def test_le_module_ne_consulte_pas_l_horloge():
    """Aucune lecture du temps dans le module pur.

    La duree de compilation est une mesure du temps : elle reste dans
    l'organe, qui la passe au module de decision.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    appels = {
        node.func.attr for node in ast.walk(tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
    }
    horloge = {"time", "monotonic", "perf_counter", "now", "utcnow",
               "sleep"} & appels
    assert not horloge, f"le module pur consulte l'horloge : {sorted(horloge)}"


# ---------------------------------------------------------------------------
# Absence de fichier cible
# ---------------------------------------------------------------------------
def test_refus_sans_fichier_annonce_l_absence_de_fichier():
    """Sans chemin de cible, l'organe refuse explicitement."""
    assert json.loads(policy.no_file_configured()) == {
        "error": "No file configured"}


def test_refus_sans_fichier_est_du_json_une_seule_fois():
    """Le refus est un JSON d'une seule cle, sans accent a echapper."""
    rendu = policy.no_file_configured()
    assert rendu == '{"error": "No file configured"}'


# ---------------------------------------------------------------------------
# Cache de contenu : la force de la compilation
# ---------------------------------------------------------------------------
def test_contenu_identique_est_servi_du_cache():
    """Meme condensat, pas de timeout : le contenu n'a pas change."""
    assert policy.content_unchanged("abc", "abc", False) is True


def test_contenu_different_est_un_contenu_nouveau():
    """Un condensat different impose une compilation forcee."""
    assert policy.content_unchanged("abc", "abd", False) is False


def test_un_timeout_n_est_jamais_re_servi():
    """Un timeout depend de la charge, pas du contenu : il est rejoue."""
    assert policy.content_unchanged("abc", "abc", True) is False


def test_sans_condensat_le_contenu_est_considere_nouveau():
    """Un fichier illisible (OSError) n'a pas de condensat : rien a servir."""
    assert policy.content_unchanged(None, None, False) is False
    assert policy.content_unchanged(None, "abc", False) is False


def test_force_explicite_l_emporte_sur_le_cache():
    """`force=True` impose la compilation meme sur un contenu identique."""
    assert policy.should_force_compile(True, True) is True
    assert policy.should_force_compile(False, True) is False
    assert policy.should_force_compile(False, False) is True
    assert policy.should_force_compile(True, False) is True


# ---------------------------------------------------------------------------
# Comptes de sorry
# ---------------------------------------------------------------------------
def test_le_total_de_sorry_est_le_maximum_des_deux_mesures():
    """Le total retenu est conservatif : le maximum des deux mesures."""
    assert policy.sorry_count_of(3, 1) == 3
    assert policy.sorry_count_of(1, 3) == 3
    assert policy.sorry_count_of(0, 0) == 0


def test_le_total_de_sorry_tient_compte_du_fixture_reel():
    """Le fixture reel porte un seul `sorry` : le total vaut un."""
    assert policy.sorry_count_of(1, 0) == 1


def test_le_sorry_implicite_compte_ce_que_le_texte_a_manque():
    """Sur un build reussi, l'implicite est l'ecart entre build et texte."""
    assert policy.implicit_sorry_count(1, 3, True) == 2
    assert policy.implicit_sorry_count(3, 1, True) == 0


def test_le_sorry_implicite_est_nul_sur_un_build_echoue():
    """Sur un build echoue, Lake n'atteint pas la passe d'avertissements."""
    assert policy.implicit_sorry_count(3, 0, False) == 0
    assert policy.implicit_sorry_count(3, 1, False) == 0


def test_le_delta_de_sorry_est_la_baisse_du_compte():
    """Le delta mesure la baisse du compte depuis l'origine de la session."""
    assert policy.sorry_delta(5, 3) == 2
    assert policy.sorry_delta(3, 5) == -2
    assert policy.sorry_delta(4, 4) == 0


def test_le_niveau_2_refuse_la_regression():
    """Le niveau 2 vaut vrai si le compte n'a pas regresse."""
    assert policy.level_2_sorry(1) is True
    assert policy.level_2_sorry(0) is True
    assert policy.level_2_sorry(-1) is False


# ---------------------------------------------------------------------------
# Verdict global
# ---------------------------------------------------------------------------
def test_le_verdict_ignore_le_niveau_3_non_mesure():
    """Sans niveau 3 mesure, le verdict ne porte que sur les niveaux 1 et 2."""
    assert policy.overall_verdict(True, True, None) is True
    assert policy.overall_verdict(False, True, None) is False
    assert policy.overall_verdict(True, False, None) is False


def test_le_verdict_tient_compte_du_niveau_3():
    """Un niveau 3 faux fait echouer le verdict global."""
    assert policy.overall_verdict(True, True, True) is True
    assert policy.overall_verdict(True, True, False) is False


def test_le_verdict_conserve_la_semantique_de_l_organe():
    """L'expression est celle de l'organe : `and` renvoie la derniere valeur.

    Un `success` non booleen de l'organe (0, None) reste rendu tel quel,
    comme avant le scindage : le payload est identique au caractere pres.
    """
    assert policy.overall_verdict(0, True, None) == 0
    assert policy.overall_verdict(None, True, None) is None


# ---------------------------------------------------------------------------
# Garde-fous de stagnation
# ---------------------------------------------------------------------------
def test_la_stagnation_declenche_au_seuil():
    """La streak delta0 declenche exactement au seuil (3 par defaut)."""
    assert policy.is_stagnation(2, 3) is False
    assert policy.is_stagnation(3, 3) is True
    assert policy.is_stagnation(4, 3) is True


def test_l_oscillation_declenche_au_cap():
    """La streak de regressions declenche exactement au cap (2 par defaut)."""
    assert policy.is_regression(1, 2) is False
    assert policy.is_regression(2, 2) is True
    assert policy.is_regression(3, 2) is True


def test_le_build_fail_declenche_au_seuil():
    """La streak d'echecs de build declenche exactement au seuil (12)."""
    assert policy.is_buildfail_stagnation(11, 12) is False
    assert policy.is_buildfail_stagnation(12, 12) is True


def test_la_restauration_exige_une_vue_qui_compile():
    """Sans instantane connu, la restauration n'a rien a restaurer."""
    assert policy.should_restore_best(True, False, 4, 1) is False
    assert policy.should_restore_best(False, True, 4, 1) is False


def test_la_restauration_exige_un_etat_plus_mauvais():
    """On ne restaure pas un etat meilleur que l'instantane connu."""
    assert policy.should_restore_best(True, True, 4, 1) is True
    assert policy.should_restore_best(True, True, 1, 1) is False
    assert policy.should_restore_best(True, True, 0, 1) is False


# ---------------------------------------------------------------------------
# Messages des garde-fous
# ---------------------------------------------------------------------------
def test_la_directive_de_stagnation_annonce_la_streak_et_le_compte():
    """La directive de stagnation dit ce qu'il faut changer."""
    directive = policy.stagnation_directive(3, 2)
    assert directive.startswith("STAGNATION: 3 consecutive successful ")
    assert "(still 2)" in directive
    assert "CHANGE STRATEGY NOW" in directive


def test_la_directive_de_stagnation_mentionne_le_sorry_visé():
    """La directive nomme le point de depart (compile_probe_goal)."""
    assert "compile_probe_goal" in policy.stagnation_directive(3, 2)


def test_la_directive_d_oscillation_annonce_le_restaure():
    """La directive d'oscillation dit ce qui a ete restaure."""
    directive = policy.regression_directive(4, 2, 1)
    assert directive.startswith("REGRESSION: sorry oscillated to 4 (session min 2).")
    assert "Auto-restored best snapshot (1 sorry)" in directive
    assert "try a different decomposition or tactic" in directive


def test_la_directive_de_build_fail_annonce_la_serie():
    """La directive de build-fail dit combien d'echecs d'affilee."""
    directive = policy.buildfail_directive(12, 12)
    assert directive.startswith(
        "BUILD-FAIL STAGNATION: 12 consecutive compile() failures ")
    assert "hardcap=12" in directive
    assert "STOP editing the file" in directive


def test_la_trace_de_restauration_nomme_le_compte_restaure():
    """La trace de restauration dit d'ou l'on vient et ou l'on va."""
    assert policy.regression_restore_content(4, 1, 2) == (
        "P3 REGRESSION auto-restore: 4 -> 1 sorry (cap=2)")


def test_la_trace_des_axiomes_interdits_nomme_le_jeu():
    """La trace des axiomes interdits cite le jeu refuse."""
    assert policy.forbidden_axioms_content(["Classical.choice"]) == (
        "FORBIDDEN axioms: ['Classical.choice']")


# ---------------------------------------------------------------------------
# Nom de module Lean
# ---------------------------------------------------------------------------
def test_le_nom_de_module_remplace_le_chemin_par_des_points():
    """`Sub/Fichier.lean` devient `Sub.Fichier`."""
    assert policy.module_name_of("Sub/Fichier.lean") == "Sub.Fichier"


def test_le_nom_de_module_gere_les_separateurs_windows():
    """Les deux separateurs de chemin sont normalises en point."""
    assert policy.module_name_of("Sub\\Fichier.lean") == "Sub.Fichier"


def test_le_nom_de_module_ne_suppose_pas_de_suffixe_lean():
    """Un chemin sans suffixe `.lean` passe tel quel."""
    assert policy.module_name_of("Sub/Fichier") == "Sub.Fichier"


# ---------------------------------------------------------------------------
# Etiquettes et trace de compilation
# ---------------------------------------------------------------------------
def test_les_etiquettes_sont_absentes_quand_aucun_garde_fou_ne_declenche():
    """Une compilation saine ne porte aucune etiquette."""
    assert policy.compile_tags(False, False, 0, False, 0) == ""


def test_les_etiquettes_annoncent_chaque_garde_fou_declenche():
    """Chaque garde-fou declenche porte son etiquette."""
    assert policy.compile_tags(True, False, 0, False, 0) == "STAGNATION"
    assert policy.compile_tags(False, True, 3, False, 0) == "REGRESSION(3)"
    assert policy.compile_tags(False, False, 0, True, 12) == (
        "BUILD-FAIL-STAGNATION(12)")


def test_une_streak_de_build_fail_sous_le_seuil_est_annotee():
    """Une serie non nulle reste tracee, avant le seuil."""
    assert policy.compile_tags(False, False, 0, False, 3) == "failstreak=3"


def test_les_etiquettes_se_cumulent_dans_l_ordre():
    """Plusieurs garde-fous declenches : les etiquettes s'alignent."""
    assert policy.compile_tags(True, True, 2, False, 5) == (
        "STAGNATION REGRESSION(2) failstreak=5")


def test_la_trace_de_compilation_porte_les_trois_niveaux():
    """La trace dit L1, L2 (avec le delta) et L3."""
    contenu = policy.compile_trace_content(_verdict(), "")
    assert contenu.startswith("compile: L1=True L2=True(\u03941) L3=None ")
    assert "| 2 sorry (text=2,implicit=0) |" in contenu
    assert "\u03940streak=0" in contenu


def test_la_trace_de_compilation_annonce_le_cache_ou_le_frais():
    """La trace dit si le verdict vient du cache ou d'une compilation reelle."""
    assert policy.compile_trace_content(_verdict(cached=True), "").endswith(
        "| CACHED")
    assert policy.compile_trace_content(_verdict(), "").endswith("| fresh")


def test_la_trace_de_compilation_porte_les_etiquettes():
    """Les etiquettes des garde-fous suivent le resume de la streak."""
    contenu = policy.compile_trace_content(_verdict(), "STAGNATION")
    assert "\u03940streak=0 STAGNATION | fresh" in contenu


# ---------------------------------------------------------------------------
# Payload rendu
# ---------------------------------------------------------------------------
def _verdict(**kwargs) -> policy.CompileVerdict:
    """Verdict de reference, surchargeable champ par champ."""
    base = dict(
        level_1=True,
        level_2=True,
        level_3=None,
        sorry_count=2,
        text_sorry_count=2,
        implicit_sorry_count=0,
        sorry_delta=1,
        original_sorry_count=3,
        consecutive_delta0=0,
        stagnation=False,
        regression=False,
        consecutive_regressions=0,
        consecutive_compile_fail=0,
        buildfail_stagnation=False,
        directive=None,
        errors=[],
        duration_s=0.5,
        cached=False,
        raw_output="Build completed successfully.\n",
        wall_clock_timeout=False,
        timeout_s=None,
        organ_refused=False,
        organ_refused_reason=None,
    )
    base.update(kwargs)
    return policy.CompileVerdict(**base)


def test_le_payload_porte_les_memes_cles_dans_le_meme_ordre():
    """La forme du payload est stable : memes cles, meme ordre."""
    charge = json.loads(policy.compile_payload(_verdict()))
    assert list(charge.keys()) == [
        "success", "level_1_build", "level_2_sorry", "level_3_axioms",
        "sorry_count", "text_sorry_count", "implicit_sorry_count",
        "sorry_delta", "original_sorry_count", "consecutive_delta0",
        "stagnation", "regression", "consecutive_regressions",
        "consecutive_compile_fail", "buildfail_stagnation", "directive",
        "error_count", "errors", "compile_time_s", "cached",
        "raw_output_preview", "wall_clock_timeout", "timeout_s",
        "organ_refused", "organ_refused_reason",
    ]


def test_le_payload_calcule_le_verdict_global():
    """Le verdict global est calcule par le module de decision."""
    charge = json.loads(policy.compile_payload(_verdict(level_2=False)))
    assert charge["success"] is False
    assert charge["level_2_sorry"] is False
    charge = json.loads(policy.compile_payload(_verdict(level_3=False)))
    assert charge["success"] is False


def test_le_payload_tronque_les_diagnostics_a_dix():
    """Au-dela de dix diagnostics, le payload n'en garde que dix."""
    erreurs = [{"line": i, "message": f"erreur {i}"} for i in range(12)]
    charge = json.loads(policy.compile_payload(_verdict(errors=erreurs)))
    assert charge["error_count"] == 12
    assert len(charge["errors"]) == 10
    assert charge["errors"][0]["message"] == "erreur 0"


def test_le_payload_annonce_le_timeout_horloge_murale():
    """Le marqueur de timeout est dans le payload : un verdict peut manquer."""
    charge = json.loads(policy.compile_payload(
        _verdict(level_1=False, level_2=False, wall_clock_timeout=True,
                 timeout_s=900)))
    assert charge["wall_clock_timeout"] is True
    assert charge["timeout_s"] == 900
    assert charge["error_count"] == 0


def test_le_payload_porte_le_refus_de_l_organe():
    """Le refus de l'organe et sa raison sont dans le payload."""
    charge = json.loads(policy.compile_payload(
        _verdict(organ_refused=True,
                 organ_refused_reason="budget d'iterations epuise")))
    assert charge["organ_refused"] is True
    assert charge["organ_refused_reason"] == "budget d'iterations epuise"


def test_le_payload_arrondit_la_duree_a_la_dixieme():
    """La duree de compilation est arrondie a la dixieme de seconde."""
    charge = json.loads(policy.compile_payload(_verdict(duration_s=1.26)))
    assert charge["compile_time_s"] == 1.3


def test_le_payload_tronque_l_apercu_de_la_sortie_de_build():
    """L'apercu de la sortie de build est tronque a 500 caracteres."""
    charge = json.loads(policy.compile_payload(_verdict(raw_output="x" * 900)))
    assert len(charge["raw_output_preview"]) == 500


def test_le_payload_ne_echappe_pas_les_accents():
    """Le payload est rendu sans echappement unicode, comme dans l'organe."""
    rendu = policy.compile_payload(_verdict(directive="DIRECTIVE: epreuve\u00e9\u00e8"))
    assert "DIRECTIVE: epreuve\u00e9\u00e8" in rendu
    assert "\\u00e9" not in rendu
