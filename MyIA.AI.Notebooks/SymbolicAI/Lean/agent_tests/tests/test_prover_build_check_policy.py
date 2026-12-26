"""Tests unitaires des decisions pures du build check du prover.

Ce module teste prover/build_check_policy.py, le module pur dans lequel vit la
decision de ``TacticTools._build_check_or_revert`` (issue #26364, tranche T7 :
l'organe de verification de build etait un bloc de 213 lignes melangeant
decision et execution).

Le module est charge par chemin de fichier, comme forensic_guards.py
(test_prover_forensic_guards.py) et size_guard.py
(test_prover_size_guard.py) : il est stdlib-only et sans import relatif,
donc ces tests tournent sur un runner nu -- sans agent_framework, sans Lean 4,
sans reseau.

Les entrees sont reelles : le contenu Lean vient du fixture
prover/session_state/reference_docs/stable_marriage/
c34-03-gsChooseMax_maximal-partial.lean (la meme source que le harnais
utilise pour ses scenarios de reference), qui porte exactement un ``sorry``
reel, a la ligne 176.

Run from agent_tests/::

    python -m pytest tests/test_prover_build_check_policy.py -q
"""

from __future__ import annotations

import ast
import importlib.util
import re
import sys
from pathlib import Path

import pytest

# ---------------------------------------------------------------------------
# Chargement stdlib-only de prover/build_check_policy.py
# ---------------------------------------------------------------------------
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent  # agent_tests/
POLICY_PATH = ROOT / "prover" / "build_check_policy.py"

if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

spec = importlib.util.spec_from_file_location(
    "prover.build_check_policy", POLICY_PATH)
assert spec and spec.loader, "could not load spec for build_check_policy.py"
policy = importlib.util.module_from_spec(spec)
sys.modules["prover.build_check_policy"] = policy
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
    """Nombre de jetons ``sorry`` reels (borne par mot)."""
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
    """Nombre de ``sorry`` reels dans le fixture : un seul, a la ligne 176."""
    return _compte_sorry(partial)


def _diag(line: int, message: str) -> dict:
    """Un diagnostic de build, dans la forme de ``_parse_lean_errors``."""
    return {"line": line, "message": message, "context": ""}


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

# Aucun attribut d'acces au monde exterieur. ``get`` n'y est pas : c'est
# une lecture de dictionnaire, pas une lecture de ressource -- la decision
# s'en sert partout.
_INTERDIT_ATTRIBUTS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open",
    "system", "popen", "run", "Popen", "check_output", "urlopen",
    "request", "sleep", "now", "utcnow", "time",
    "monotonic", "perf_counter", "strftime", "strptime", "gettempdir",
    "mkdir", "makedirs", "exists", "is_file", "is_dir", "unlink",
    "write", "writelines", "dump", "dumps",
}

# Le module pur n'a besoin que de la bibliotheque standard, et de rien d'autre.
_IMPORTS_ATTENDUS = {"dataclasses", "typing", "__future__"}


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

    En particulier il n'importe ni le paquet ``prover``, ni
    ``lean_utils``, ni ``tools`` : il ne doit dependre de rien pour
    rendre son verdict.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    roots = _imported_roots(tree)
    assert roots <= _IMPORTS_ATTENDUS, (
        f"le module pur n'importe que {_IMPORTS_ATTENDUS}, il importe aussi "
        f"{sorted(roots - _IMPORTS_ATTENDUS)}")


def test_le_module_ne_importe_pas_le_verificateur():
    """Le module de decision ne connait pas l'organe de verification.

    Le verificateur est un EFFET : il lit le monde (Lake, fichiers, horloge).
    Le module pur ne doit donc ni l'importer, ni nommer son point d'entree.
    """
    source = POLICY_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source)
    assert "verifier" not in _imported_roots(tree)
    assert "get_verifier" not in source
    assert "verify_project_file" not in source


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
        assert node.name == "BuildCheckPlan", (
            f"le module pur ne porte que la structure de valeur "
            f"BuildCheckPlan : {node.name}")
        assert any("frozen=True" in ast.unparse(d) for d in node.decorator_list), (
            "la structure de valeur du module pur doit etre frozen")
        assert not [n for n in node.body
                    if isinstance(n, ast.FunctionDef)
                    and not n.name.startswith("__")], (
            "la structure de valeur du module pur ne porte aucune methode")


def test_le_module_ne_consulte_pas_l_horloge():
    """Aucune lecture du temps dans le module pur.

    L'horodatage des instantanes hors arbre est une mesure du temps : elle
    reste dans l'organe, qui passe les valeurs mesurees au module.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    appels = {
        node.func.attr for node in ast.walk(tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
    }
    horloge = {"time", "monotonic", "perf_counter", "now", "utcnow",
               "sleep", "strftime"} & appels
    assert not horloge, f"le module pur consulte l'horloge : {sorted(horloge)}"


def test_le_module_expose_sa_surface_publique():
    """La surface publique est declaree et complete.

    Chaque fonction exportee est reellement definie : le module ne promet
    pas de decision qu'il ne sait pas rendre.
    """
    for nom in policy.__all__:
        assert hasattr(policy, nom), f"{nom} est exporte mais absent du module"
    assert "BuildCheckPlan" in policy.__all__


# ---------------------------------------------------------------------------
# La sortie de build retenue
# ---------------------------------------------------------------------------
def test_la_sortie_de_build_vient_de_raw_output():
    """``raw_output`` porte la sortie complete du build."""
    assert policy.raw_output_of(
        {"raw_output": "sortie", "errors": "autre"}) == "sortie"


def test_la_sortie_de_build_retombe_sur_errors():
    """Quand ``raw_output`` est vide, l'organe retombe sur ``errors``."""
    assert policy.raw_output_of({"raw_output": "", "errors": "erreurs"}) == "erreurs"


def test_la_sortie_de_build_absente_est_vide():
    """Ni ``raw_output`` ni ``errors`` : la sortie retenue est vide."""
    assert policy.raw_output_of({}) == ""


def test_la_sortie_de_build_est_rendue_telle_quelle():
    """La valeur du verificateur n'est pas convertie : elle peut etre liste."""
    brut = ["erreur 1", "erreur 2"]
    assert policy.raw_output_of({"raw_output": brut}) is brut


# ---------------------------------------------------------------------------
# Les diagnostics fatals
# ---------------------------------------------------------------------------
def test_un_diagnostic_sorry_est_ecarte():
    """Un fichier qui porte un ``sorry`` ne compile jamais : ce n'est pas fatal."""
    diagnostics = [_diag(176, "declaration uses `sorry`")]
    assert policy.non_sorry_errors(diagnostics) == []


def test_un_diagnostic_uses_sorry_est_ecarte():
    """La forme courte du message ``uses `sorry``` est ecartee aussi."""
    diagnostics = [_diag(176, "declaration lem_x uses `sorry`")]
    assert policy.non_sorry_errors(diagnostics) == []


def test_un_diagnostic_unsolved_goals_est_ecarte():
    """Des goals non resolus ne disent pas que l'edition est cassee."""
    diagnostics = [_diag(12, "unsolved goals")]
    assert policy.non_sorry_errors(diagnostics) == []


def test_les_messages_de_batiment_echoue_sont_ecartes():
    """Les messages qui disent que le build s'est arrete ne sont pas fatals."""
    patterns = (
        "Some required targets logged failures",
        "Lean exited with code 1",
        "error: build failed",
        "compiled configuration is invalid",
    )
    for message in patterns:
        assert policy.non_sorry_errors([_diag(1, message)]) == [], message


def test_un_diagnostic_fatal_est_conserve():
    """Un identifiant inconnu est fatal : il dit que l'edition est cassee."""
    diagnostics = [_diag(176, "unknown identifier 'foo'")]
    assert policy.non_sorry_errors(diagnostics) == [
        {"line": 176, "message": "unknown identifier 'foo'"}]


def test_le_diagnostic_fatal_ne_garde_que_la_ligne_et_le_message():
    """Le diagnostic rendu est minimal : ligne et message."""
    diagnostics = [_diag(176, "unknown identifier 'foo'")]
    (diagnostic,) = policy.non_sorry_errors(diagnostics)
    assert set(diagnostic) == {"line", "message"}


def test_les_diagnostics_fataux_sont_comptees_ensemble():
    """Le veto parle du nombre de diagnostics fatals, pas du nombre brut."""
    diagnostics = [
        _diag(176, "declaration uses `sorry`"),
        _diag(12, "unknown identifier 'foo'"),
        _diag(20, "unknown identifier 'bar'"),
    ]
    assert len(policy.non_sorry_errors(diagnostics)) == 2


def test_une_liste_de_diagnostics_vide_ne_donne_rien():
    """Pas de diagnostic, pas de diagnostic fatal."""
    assert policy.non_sorry_errors([]) == []


# ---------------------------------------------------------------------------
# Le veto LOST_PROGRESS
# ---------------------------------------------------------------------------
def test_le_veto_declenche_Quand_le_sorry_a_baisse():
    """Moins de ``sorry`` et une erreur fatale : la progression est reelle."""
    assert policy.is_lost_progress_veto(
        1, 2, [_diag(5, "unknown identifier")]) is True


def test_le_veto_ne_declenche_pas_a_compte_egal():
    """Le compte n'a pas baisse : aucune progression a preserver."""
    assert policy.is_lost_progress_veto(
        2, 2, [_diag(5, "unknown identifier")]) is False


def test_le_veto_ne_declenche_pas_quand_le_sorry_augmente():
    """Plus de ``sorry`` qu'avant : le veto n'a rien a preserver."""
    assert policy.is_lost_progress_veto(
        3, 2, [_diag(5, "unknown identifier")]) is False


def test_le_veto_ne_declenche_pas_sans_erreur_fatale():
    """Sans erreur fatale, le fichier n'est pas casse : rien a vetter."""
    assert policy.is_lost_progress_veto(1, 2, []) is False


def test_le_veto_tient_compte_du_fixture_reel(sorry_reels):
    """Le fixture reel porte un ``sorry`` : l'edition cassee le ferait baisser."""
    assert policy.is_lost_progress_veto(
        sorry_reels - 1, sorry_reels,
        [_diag(176, "unknown identifier")]) is True


# ---------------------------------------------------------------------------
# Le plan de restauration
# ---------------------------------------------------------------------------
def test_le_plan_restaure_le_dernier_contenu_verifie():
    """Avec un contenu verifie connu, c'est lui qui est restaure."""
    plan = policy.restore_plan("entree", "verifie")
    assert plan.restore_content == "verifie"
    assert plan.restored_from == "last_build_ok"


def test_le_plan_restaure_l_etat_d_entree_sans_contenu_verifie():
    """Sans contenu verifie connu, l'etat d'entree est restaure."""
    plan = policy.restore_plan("entree", None)
    assert plan.restore_content == "entree"
    assert plan.restored_from == "entry_state"


def test_le_plan_snapshotne_l_etat_d_entree_quand_il_diffe():
    """L'etat d'entree non verifie doit rester retrievable."""
    plan = policy.restore_plan("entree", "verifie")
    assert plan.snapshot_entry_state is True


def test_le_plan_ne_snapshotne_pas_un_etat_d_entree_identique():
    """Rien n'est perdu quand l'etat d'entree est le contenu restaure."""
    plan = policy.restore_plan("identique", "identique")
    assert plan.snapshot_entry_state is False


def test_le_plan_ne_snapshotne_jamais_l_etat_d_entree_sans_contenu_verifie():
    """Sans contenu verifie, l'etat d'entree est ce qui est restaure."""
    plan = policy.restore_plan("entree", None)
    assert plan.snapshot_entry_state is False


# ---------------------------------------------------------------------------
# Le verdict du crash du verificateur
# ---------------------------------------------------------------------------
def test_le_verdict_du_crash_annonce_le_crash():
    """Le message nomme l'operation et l'erreur du verificateur."""
    verdict = policy.verifier_crash_payload("file_replace_lines", "boom")
    assert verdict["error"] == (
        "Verifier crashed during file_replace_lines build-check: boom. Reverted.")


def test_le_verdict_du_crash_reverse_le_fichier():
    """Le verdict du crash porte les memes cles que les autres verdicts."""
    verdict = policy.verifier_crash_payload("op", "boom")
    assert verdict["reverted"] is True
    assert verdict["errors"] == []


def test_le_verdict_du_crash_a_la_forme_attendue():
    """La forme du verdict du crash est stable."""
    verdict = policy.verifier_crash_payload("op", "boom")
    assert list(verdict) == ["error", "reverted", "errors"]


# ---------------------------------------------------------------------------
# Le verdict du veto
# ---------------------------------------------------------------------------
def test_le_verdict_du_veto_porte_les_cles_attendues():
    """Le veto rend ``restored_from``, ``sorry_progress`` et ``preserved_path``."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "unknown identifier")], "last_build_ok",
        "/tmp/p.lean", None)
    assert verdict["restored_from"] == "last_build_ok"
    assert verdict["sorry_progress"] is True
    assert verdict["preserved_path"] == "/tmp/p.lean"
    assert verdict["reverted"] is True


def test_le_verdict_du_veto_a_la_forme_attendue():
    """Les cles du veto sont rendues dans le meme ordre, sans cle parasite."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "unknown identifier")], "last_build_ok",
        "/tmp/p.lean", None)
    assert list(verdict) == [
        "error", "reverted", "restored_from", "sorry_progress",
        "preserved_path", "errors"]


def test_le_verdict_du_veto_ajoute_l_etat_d_entree_quand_il_y_en_a_un():
    """L'etat d'entree non verifie est annonce quand il a ete conserve."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "unknown identifier")], "last_build_ok",
        "/tmp/p.lean", "/tmp/e.lean")
    assert verdict["entry_state_path"] == "/tmp/e.lean"
    assert list(verdict)[-1] == "entry_state_path"


def test_le_verdict_du_veto_omet_l_etat_d_entree_quand_il_n_y_en_a_pas():
    """Pas d'instantane d'etat d'entree : pas de cle dans le verdict."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "unknown identifier")], "entry_state",
        "/tmp/p.lean", None)
    assert "entry_state_path" not in verdict


def test_le_verdict_du_veto_dit_le_compte_de_sorry_avant_apres():
    """Le message dit ce que l'edition a gagne."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "unknown identifier")], "entry_state",
        "/tmp/p.lean", None)
    assert "sorry count decreased 2->1" in verdict["error"]


def test_le_verdict_du_veto_dit_le_nombre_de_diagnostics_fatals():
    """Le message dit ce que l'edition a casse."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "a"), _diag(6, "b")], "entry_state",
        "/tmp/p.lean", None)
    assert "BUILD has 2 non-sorry errors" in verdict["error"]


def test_le_verdict_du_veto_dit_ou_est_le_travail():
    """Le message dit ou retrouver la progression."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "a")], "entry_state", "/tmp/p.lean", None)
    assert "/tmp/p.lean" in verdict["error"]
    assert "keep the build green" in verdict["error"]


def test_le_verdict_du_veto_tronque_les_diagnostics_a_huit():
    """Au-dela de huit diagnostics fatals, le verdict n'en garde que huit."""
    diagnostics = [_diag(i, f"erreur {i}") for i in range(12)]
    verdict = policy.veto_payload(
        2, 1, diagnostics, "entry_state", "/tmp/p.lean", None)
    assert len(verdict["errors"]) == 8
    assert verdict["errors"][0]["message"] == "erreur 0"


def test_le_verdict_du_veto_mentionne_l_etat_d_entree_quand_il_y_en_a_un():
    """Le message nomme l'instantane de l'etat d'entree conserve."""
    verdict = policy.veto_payload(
        2, 1, [_diag(5, "a")], "last_build_ok", "/tmp/p.lean", "/tmp/e.lean")
    assert "/tmp/e.lean" in verdict["error"]


# ---------------------------------------------------------------------------
# Le verdict de l'echec de build
# ---------------------------------------------------------------------------
def test_le_verdict_de_l_echec_de_build_annonce_le_nombre_d_erreurs():
    """Le message compte les diagnostics de l'echec."""
    verdict = policy.build_failed_payload(
        "file_replace_sorry", [_diag(5, "a")], "sortie")
    assert verdict["error"] == (
        "BUILD FAILED after file_replace_sorry: 1 compile errors. "
        "File reverted to previous state. Fix the tactic and try again.")


def test_le_verdict_de_l_echec_de_build_reverse_le_fichier():
    """Le verdict d'echec porte les memes cles que les autres verdicts."""
    verdict = policy.build_failed_payload("op", [_diag(5, "a")], "sortie")
    assert verdict["reverted"] is True


def test_le_verdict_de_l_echec_de_build_a_la_forme_attendue():
    """La forme du verdict d'echec est stable."""
    verdict = policy.build_failed_payload("op", [_diag(5, "a")], "sortie")
    assert list(verdict) == [
        "error", "reverted", "errors", "raw_output_preview"]


def test_le_verdict_de_l_echec_de_build_tronque_les_diagnostics_a_huit():
    """Au-dela de huit diagnostics, le verdict n'en garde que huit."""
    diagnostics = [_diag(i, f"erreur {i}") for i in range(12)]
    verdict = policy.build_failed_payload("op", diagnostics, "sortie")
    assert len(verdict["errors"]) == 8


def test_le_verdict_de_l_echec_de_build_tronque_l_apercu_a_400():
    """L'apercu de la sortie de build est tronque a 400 caracteres."""
    verdict = policy.build_failed_payload("op", [], "x" * 900)
    assert len(verdict["raw_output_preview"]) == 400


# ---------------------------------------------------------------------------
# La signature d'erreur
# ---------------------------------------------------------------------------
def test_la_signature_est_absente_sans_erreur():
    """Pas d'erreur, pas de signature."""
    assert policy.error_signature([]) is None


def test_la_signature_prend_la_ligne_et_le_debut_du_message():
    """La signature identifie un diagnostic par sa ligne et son message."""
    signature = policy.error_signature([_diag(176, "unknown identifier 'foo'")])
    assert signature == ((176, "unknown identifier 'foo'"),)


def test_la_signature_plafonne_le_message_a_soixante_caracteres():
    """Le bruit cosmetique ne doit pas masquer une repetition."""
    signature = policy.error_signature([_diag(1, "m" * 200)])
    assert len(signature[0][1]) == 60


def test_la_signature_plafonne_les_quatre_erreurs():
    """Au-dela de quatre diagnostics, la signature s'arrete la."""
    diagnostics = [_diag(i, f"erreur {i}") for i in range(8)]
    assert len(policy.error_signature(diagnostics)) == 4


def test_la_signature_ignore_le_bruit_cosmetique():
    """Deux messages qui different apres soixante caracteres sont identiques."""
    court = [_diag(1, "m" * 60 + " AAA")]
    long_ = [_diag(1, "m" * 60 + " BBB")]
    assert policy.error_signature(court) == policy.error_signature(long_)


# ---------------------------------------------------------------------------
# La serie de signatures identiques
# ---------------------------------------------------------------------------
def test_la_serie_conserve_la_longueur_quand_la_signature_ne_change_pas():
    """La meme erreur qui revient allonge la serie."""
    signature = policy.error_signature([_diag(1, "a")])
    nouvelle, longueur = policy.next_signature_streak(signature, 2, signature)
    assert nouvelle == signature
    assert longueur == 3


def test_la_serie_repart_a_un_quand_la_signature_change():
    """Une erreur differente est une nouvelle serie."""
    premiere = policy.error_signature([_diag(1, "a")])
    seconde = policy.error_signature([_diag(2, "b")])
    nouvelle, longueur = policy.next_signature_streak(premiere, 4, seconde)
    assert nouvelle == seconde
    assert longueur == 1


# ---------------------------------------------------------------------------
# Le verdict de boucle
# ---------------------------------------------------------------------------
def test_le_verdict_de_boucle_est_absent_sous_le_seuil():
    """Tant que la serie est courte, aucune boucle n'est analysee."""
    assert policy.loop_detected_payload(2, 3, [_diag(5, "a")]) is None


def test_le_verdict_de_boucle_est_absent_sans_erreur():
    """Sans diagnostic, la boucle n'est pas etablie."""
    assert policy.loop_detected_payload(9, 3, []) is None


def test_le_verdict_de_boucle_declenche_au_seuil():
    """La serie doit atteindre le seuil pour que la boucle soit declaree."""
    verdict = policy.loop_detected_payload(3, 3, [_diag(5, "a")])
    assert verdict is not None
    assert verdict["loop_detected"] is True
    assert verdict["reverted"] is True


def test_le_verdict_de_boucle_nomme_la_signature():
    """Le message dit quelle erreur se repete, et combien de fois."""
    verdict = policy.loop_detected_payload(
        4, 3, [_diag(5, "unknown identifier 'foo'")])
    assert "LOOP_DETECTED: 4 consecutive" in verdict["error"]
    assert "line 5: unknown identifier 'foo'" in verdict["error"]
    assert "CHANGE STRATEGY" in verdict["error"]


def test_le_verdict_de_boucle_tronque_les_diagnostics_a_huit():
    """Au-dela de huit diagnostics, le verdict n'en garde que huit."""
    diagnostics = [_diag(i, f"erreur {i}") for i in range(12)]
    verdict = policy.loop_detected_payload(3, 3, diagnostics)
    assert len(verdict["errors"]) == 8


def test_le_verdict_de_boucle_a_la_forme_attendue():
    """La forme du verdict de boucle est stable."""
    verdict = policy.loop_detected_payload(3, 3, [_diag(5, "a")])
    assert list(verdict) == ["error", "reverted", "errors", "loop_detected"]


# ---------------------------------------------------------------------------
# Les traces
# ---------------------------------------------------------------------------
def test_la_trace_du_veto_decrit_la_baisse_du_compte():
    """La trace dit ce que l'edition a gagne."""
    contenu = policy.veto_trace_content(
        2, 1, 1, "/tmp/p.lean", "last_build_ok", None)
    assert "LOST_PROGRESS VETO: sorry 2->1 but 1 non-sorry errors" in contenu


def test_la_trace_du_veto_dit_ou_est_le_travail():
    """La trace dit ou est la progression et d'ou vient la restauration."""
    contenu = policy.veto_trace_content(
        2, 1, 1, "/tmp/p.lean", "last_build_ok", None)
    assert "Progress preserved at /tmp/p.lean" in contenu
    assert "file restored to last_build_ok" in contenu


def test_la_trace_du_veto_mentionne_l_etat_d_entree_quand_il_y_en_a_un():
    """La trace dit ou est l'etat d'entree conserve."""
    contenu = policy.veto_trace_content(
        2, 1, 1, "/tmp/p.lean", "last_build_ok", "/tmp/e.lean")
    assert "Unverified entry state preserved at /tmp/e.lean" in contenu


def test_la_trace_du_veto_omet_l_etat_d_entree_quand_il_n_y_en_a_pas():
    """Pas d'instantane d'etat d'entree : rien a dire dessus."""
    contenu = policy.veto_trace_content(
        2, 1, 1, "/tmp/p.lean", "entry_state", None)
    assert "Unverified entry state" not in contenu


def test_la_trace_de_l_echec_de_build_annonce_le_nombre_d_erreurs():
    """La trace de l'echec compte les diagnostics."""
    assert policy.build_fail_trace_content("file_replace_sorry", 3) == (
        "BUILD-FAIL after file_replace_sorry: 3 errors. Reverted.")


def test_la_trace_de_boucle_annonce_la_serie():
    """La trace de boucle dit combien de fois la signature est revenue."""
    assert policy.loop_trace_content(4, "file_replace_lines") == (
        "LOOP_DETECTED: same compile error signature 4x after file_replace_lines.")


# ---------------------------------------------------------------------------
# Le module pur tient compte des fixtures reels
# ---------------------------------------------------------------------------
def test_le_plan_sur_le_fixture_reel(partial):
    """Le contenu du fixture reel sert d'etat d'entree du plan."""
    plan = policy.restore_plan(partial, None)
    assert plan.restore_content == partial
    assert plan.restored_from == "entry_state"


def test_le_veto_sur_le_fixture_reel(partial, sorry_reels):
    """Le fixture reel : une edition cassee qui baisse le compte declenche le veto."""
    fatal = [_diag(176, "unknown identifier 'foo'")]
    assert policy.is_lost_progress_veto(sorry_reels - 1, sorry_reels, fatal) is True


def test_le_fichier_de_definitions_ne_declenche_pas_le_veto(definitions):
    """Le fichier de definitions ne porte aucun sorry : rien a preserver."""
    assert _compte_sorry(definitions) == 0
    assert policy.is_lost_progress_veto(0, 0, [_diag(1, "a")]) is False


# ---------------------------------------------------------------------------
# Le cablage : l'organe appelle bien le module de decision
# ---------------------------------------------------------------------------
def test_l_organe_delegue_la_signature_d_erreur():
    """``TacticTools._error_signature`` est le module de decision, rien de plus."""
    from prover.tools import TacticTools

    erreurs = [_diag(176, "unknown identifier 'foo'")]
    assert TacticTools._error_signature(erreurs) == policy.error_signature(erreurs)


def test_l_organe_delegue_le_verdict_de_boucle():
    """``TacticTools._error_signature_loop_error`` est le module de decision."""
    from prover.tools import TacticTools

    erreurs = [_diag(176, "unknown identifier 'foo'")]
    organe = TacticTools.__new__(TacticTools)
    organe._same_error_signature_streak = 3
    organe._error_signature_threshold = 3
    attendu = policy.loop_detected_payload(3, 3, erreurs)
    assert organe._error_signature_loop_error(erreurs) == attendu
