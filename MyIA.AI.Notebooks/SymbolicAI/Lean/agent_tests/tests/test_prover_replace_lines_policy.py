"""Tests unitaires des décisions pures de l'édition par plage de lignes.

Ce module teste prover/replace_lines_policy.py, le module pur dans lequel vit
la décision de TacticTools.file_replace_lines (issue #26364, tranche T7 :
l'organe d'édition par plage était un bloc de 262 lignes mêlant décision et
exécution).

Le module est chargé par chemin de fichier, comme forensic_guards.py
(test_prover_forensic_guards.py) et size_guard.py
(test_prover_size_guard.py) : il est stdlib-only et sans import relatif,
donc ces tests tournent sur un runner nu — sans agent_framework, sans Lean 4,
sans réseau.

Les entrées sont réelles : le contenu Lean vient des fixtures
prover/session_state/reference_docs/stable_marriage/ (la même source que le
harnais utilise pour ses scénarios de référence), et les bornes d'édition sont
celles que le prover émet réellement sur le fichier
c34-03-gsChooseMax_maximal-partial.lean.

Run from agent_tests/::

    python -m pytest tests/test_prover_replace_lines_policy.py -q
"""

from __future__ import annotations

import ast
import importlib.util
import json
import sys
from pathlib import Path

import pytest

# ---------------------------------------------------------------------------
# Chargement stdlib-only de prover/replace_lines_policy.py
# ---------------------------------------------------------------------------
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent  # agent_tests/
POLICY_PATH = ROOT / "prover" / "replace_lines_policy.py"

spec = importlib.util.spec_from_file_location(
    "prover.replace_lines_policy", POLICY_PATH)
assert spec and spec.loader, "could not load spec for replace_lines_policy.py"
policy = importlib.util.module_from_spec(spec)
sys.modules["prover.replace_lines_policy"] = policy
spec.loader.exec_module(policy)


# ---------------------------------------------------------------------------
# Entrées réelles : les fixtures Lean du harnais
# ---------------------------------------------------------------------------
FIXTURES = (ROOT / "prover" / "session_state" / "reference_docs"
            / "stable_marriage")
PARTIAL = FIXTURES / "c34-03-gsChooseMax_maximal-partial.lean"
DEFINITIONS = FIXTURES / "gs-definitions.lean"


def _read(path: Path) -> str:
    assert path.is_file(), f"fixture Lean absent : {path}"
    return path.read_text(encoding="utf-8")


@pytest.fixture(scope="module")
def partial() -> str:
    """Fichier Lean réel portant le sorry que le prover attaque."""
    return _read(PARTIAL)


@pytest.fixture(scope="module")
def definitions() -> str:
    """Fichier Lean réel de définitions (sans sorry)."""
    return _read(DEFINITIONS)


@pytest.fixture(scope="module")
def sorry_line(partial: str) -> int:
    """Ligne du sorry réel dans le fixture (1-based)."""
    for index, line in enumerate(partial.split("\n"), start=1):
        if line.strip() == "sorry":
            return index
    raise AssertionError("le fixture partial ne porte aucun sorry")


# ---------------------------------------------------------------------------
# Pureté du module : aucun import interdit, sur l'arbre syntaxique
# ---------------------------------------------------------------------------
_INTERDIT_IMPORTS = {
    "subprocess", "multiprocessing", "socket", "ssl", "urllib", "http",
    "asyncio", "requests", "httpx", "aiohttp", "ftplib", "smtplib",
    "telnetlib", "xmlrpc", "time", "datetime", "calendar", "zoneinfo",
    "random", "secrets", "pickle", "shelve", "ctypes", "os", "shutil",
    "tempfile", "pathlib",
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


def _imported_roots(tree: ast.AST) -> set:
    roots: set = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            # Un import relatif (level > 0) reste interne au paquet : il
            # n'est pas interdit, mais il casse le chargement par chemin de
            # fichier — le test de chargement en bas le vérifie.
            if node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
    return roots


def test_le_module_ne_charge_aucun_import_interdit():
    """Aucun import d'un module qui touche au monde extérieur."""
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    interdits = _imported_roots(tree) & _INTERDIT_IMPORTS
    assert not interdits, f"imports interdits dans le module pur : {sorted(interdits)}"


def test_le_module_ne_appelle_aucune_fonction_interdite():
    """Aucun appel direct à open/eval/exec/...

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
    """Aucun attribut d'accès au monde extérieur (Path.read_text...)."""
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    attributs = {
        node.attr for node in ast.walk(tree)
        if isinstance(node, ast.Attribute)
    }
    interdits = attributs & _INTERDIT_ATTRIBUTS
    assert not interdits, f"accès interdits dans le module pur : {sorted(interdits)}"


def test_le_module_se_charge_par_chemin_de_fichier():
    """Le module est autonome : pas d'import relatif.

    C'est ce qui permet aux tests de le charger sans le paquet prover, donc
    sans la pile LLM.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    relatifs = [node for node in ast.walk(tree)
                if isinstance(node, ast.ImportFrom) and node.level > 0]
    assert not relatifs, "le module pur ne doit pas dependre du paquet"


# ---------------------------------------------------------------------------
# Bornes de contexte
# ---------------------------------------------------------------------------
def test_borne_de_contexte_refuse_une_plage_eloignee():
    """Une plage hors de la fenêtre du sorry visé est refusée."""
    refus = policy.context_boundary_refusal(
        start=426, end=427, target=176, context_boundary=40)
    assert refus is not None
    charge = json.loads(refus)
    assert "too far from target sorry at line 176" in charge["error"]


def test_borne_de_contexte_accepte_une_plage_proche():
    """Une plage dans la fenêtre est acceptée (aucun refus)."""
    assert policy.context_boundary_refusal(
        start=170, end=180, target=176, context_boundary=40) is None


def test_borne_de_contexte_elargit_la_fenetre_pour_les_editions_par_plage():
    """La fenêtre des éditions par plage est élargie (facteur 6).

    Une plage à 250 lignes du sorry visé est refusée avec la demi-bordure
    brute, mais acceptée avec la demi-bordure élargie des éditions par
    plage.
    """
    cible = 176
    eloigne = (cible + 250, cible + 251)
    assert policy.context_boundary_refusal(*eloigne, target=cible,
                                           context_boundary=40) is not None
    assert policy.context_boundary_refusal(*eloigne, target=cible,
                                           context_boundary=40 * 6) is None


def test_borne_de_contexte_mentionne_la_borne_elargie():
    """Le message annonce la borne réellement appliquée."""
    refus = policy.context_boundary_refusal(
        start=426, end=427, target=176, context_boundary=40)
    charge = json.loads(refus)
    assert "±240" in charge["error"]


# ---------------------------------------------------------------------------
# Bornes structurelles
# ---------------------------------------------------------------------------
def test_borne_structurelle_refuse_une_plage_large_avec_un_lemma(
        definitions: str):
    """Une plage de plus de trois lignes sur un theorem est refusée."""
    refus = policy.structural_boundary_refusal(definitions, 255, 260)
    assert refus is not None
    charge = json.loads(refus)
    assert "contains structural keywords" in charge["error"]
    assert "theorem/end/section/def" in charge["error"]


def test_borne_structurelle_accepte_une_plage_courte():
    """Une plage courte (trois lignes ou moins) n'est pas refusée."""
    contenu = "theorem t : True := by\n  sorry\n"
    assert policy.structural_boundary_refusal(contenu, 1, 3) is None


def test_borne_structurelle_accepte_une_plage_large_sans_structure(
        definitions: str):
    """Une plage large sans mot-clé structurel passe."""
    assert policy.structural_boundary_refusal(definitions, 32, 37) is None


def test_borne_structurelle_nomme_les_lignes_bloquees(definitions: str):
    """Le refus liste les lignes structurelles avec leur numéro."""
    charge = json.loads(policy.structural_boundary_refusal(definitions, 255, 260))
    assert "L255:" in charge["error"]


# ---------------------------------------------------------------------------
# Calcul de la plage
# ---------------------------------------------------------------------------
def test_plage_calcule_les_lignes_et_le_texte(partial: str, sorry_line: int):
    """La plage visée donne les lignes et leur texte brut."""
    lignes, texte = policy.old_range(partial, sorry_line, sorry_line)
    assert lignes == ["    sorry"]
    assert texte == "    sorry"


def test_plage_bornee_par_la_fin_du_fichier(partial: str, sorry_line: int):
    """Une borne end au-delà du fichier est ramenée à la fin."""
    lignes, texte = policy.old_range(partial, sorry_line, 10_000)
    assert lignes == partial.split("\n")[sorry_line - 1:]
    assert texte == "\n".join(lignes)


def test_plage_vide_donne_une_liste_vide(partial: str, sorry_line: int):
    """Une plage vide (borne supérieure < borne inférieure) est vide."""
    lignes, texte = policy.old_range(partial, sorry_line, sorry_line - 6)
    assert lignes == []
    assert texte == ""


# ---------------------------------------------------------------------------
# Plan de remplacement
# ---------------------------------------------------------------------------
def test_plan_remplace_la_plage(partial: str, sorry_line: int):
    """Le plan remplace exactement la plage visée."""
    lignes, _ = policy.old_range(partial, sorry_line, sorry_line)
    plan = policy.replacement_plan(
        partial, sorry_line, sorry_line, "    exact hsym", lignes)
    attendues = partial.split("\n")
    attendues[sorry_line - 1] = "    exact hsym"
    assert plan.new_file_content == "\n".join(attendues)


def test_plan_reinsere_les_commentaires_proteges():
    """Un commentaire protégé survit au remplacement de la preuve."""
    contenu = "theorem t : True := by\n  -- TODO: relire la strategie\n  sorry\n"
    lignes, _ = policy.old_range(contenu, 2, 3)
    plan = policy.replacement_plan(contenu, 2, 3, "  exact trivial", lignes)
    assert plan.preserved == ("  -- TODO: relire la strategie",)
    assert "-- TODO: relire la strategie" in plan.new_file_content


def test_plan_ne_reinsere_pas_un_commentaire_deja_present():
    """Un commentaire protégé déjà repris n'est pas dupliqué."""
    contenu = "theorem t : True := by\n  -- TODO: relire la strategie\n  sorry\n"
    lignes, _ = policy.old_range(contenu, 2, 3)
    plan = policy.replacement_plan(
        contenu, 2, 3,
        "  -- TODO: relire la strategie\n  exact trivial", lignes)
    assert plan.preserved == ()
    assert plan.new_file_content.count("-- TODO: relire la strategie") == 1


def test_plan_ne_reinsere_pas_un_commentaire_ordinaire():
    """Un commentaire sans marqueur protégé n'est pas réinséré."""
    contenu = "theorem t : True := by\n  -- une note ordinaire\n  sorry\n"
    lignes, _ = policy.old_range(contenu, 2, 3)
    plan = policy.replacement_plan(contenu, 2, 3, "  exact trivial", lignes)
    assert plan.preserved == ()
    assert "-- une note ordinaire" not in plan.new_file_content


# ---------------------------------------------------------------------------
# Gardes : axiom, relocation, sorry
# ---------------------------------------------------------------------------
def test_garde_axiom_refuse_un_nouveau_axiom():
    """Introduire un axiom est refusé."""
    refus = policy.axiom_guard_refusal(
        new_axiom_count=1, original_axiom_count=0, start=176, end=176)
    charge = json.loads(refus)
    assert "BLOCKED by axiom guard" in charge["error"]
    assert charge["axiom_count"] == 1
    assert charge["original_axiom_count"] == 0
    assert charge["replaced_lines"] == "176-176"


def test_garde_axiom_accepte_un_compteur_inchange():
    """Sans nouvel axiom, le garde laisse passer."""
    assert policy.axiom_guard_refusal(
        new_axiom_count=0, original_axiom_count=0, start=176, end=176) is None


def test_garde_relocation_refuse_un_sorry_deplace():
    """Appeler une définition sorry fraîche est refusé."""
    refus = policy.relocation_guard_refusal(
        is_relocation=True, sorry_defs={"helper"}, called={"helper"},
        sorry_count=1, start=176, end=176)
    charge = json.loads(refus)
    assert "BLOCKED by sorry-relocation guard" in charge["error"]
    assert charge["fresh_sorry_defs"] == ["helper"]
    assert charge["called_sorry_defs"] == ["helper"]
    assert charge["global_sorry"] == 1


def test_garde_relocation_accepte_une_preuve_inline():
    """Pas de relocation : le garde laisse passer."""
    assert policy.relocation_guard_refusal(
        is_relocation=False, sorry_defs=set(), called=set(),
        sorry_count=0, start=176, end=176) is None


def test_plafond_sorry_calcule_le_budget_de_decomposition():
    """Le plafond est le compteur d'origine plus le budget."""
    assert policy.sorry_ceiling(1, 5) == 6


def test_garde_sorry_refuse_au_dela_du_plafond():
    """Dépasser le budget de décomposition est refusé."""
    refus = policy.sorry_guard_refusal(
        sorry_count=7, ceiling=6, original_sorry_count=1,
        decomposition_budget=5, start=176, end=176)
    charge = json.loads(refus)
    assert "BLOCKED by sorry guard" in charge["error"]
    assert charge["sorry_count"] == 7
    assert charge["ceiling"] == 6


def test_garde_sorry_accepte_une_decomposition_dans_le_budget():
    """Décomposer un sorry en sous-sorry reste dans le budget."""
    assert policy.sorry_guard_refusal(
        sorry_count=3, ceiling=6, original_sorry_count=1,
        decomposition_budget=5, start=176, end=176) is None


# ---------------------------------------------------------------------------
# Formes des messages et du résultat
# ---------------------------------------------------------------------------
def test_refus_sans_chemin_annonce_l_absence_de_fichier():
    """Sans chemin de cible, l'organe refuse explicitement."""
    assert json.loads(policy.no_file_configured()) == {
        "error": "No file configured"}


def test_refus_de_taille_et_de_stub_portent_les_bonnes_cles():
    """Les deux enveloppes de refus ont la forme attendue."""
    taille = json.loads(policy.size_guard_refusal("trop grand"))
    assert taille == {"error": "trop grand"}
    stub = json.loads(policy.stub_guard_refusal("admit", 176, 177))
    assert stub == {"error": "admit", "replaced_lines": "176-177"}


def test_echec_de_compilation_porte_la_plage_remplacee():
    """Le diagnostic d'échec de compilation porte la plage remplacée."""
    charge = json.loads(policy.build_failure_result(
        {"error": "BUILD FAILED", "reverted": True}, 176, 177))
    assert charge["replaced_lines"] == "176-177"
    assert charge["reverted"] is True


def test_resultat_reussi_decrit_le_remplacement(sorry_line: int):
    """Le résultat réussi décrit la plage, le texte et les compteurs."""
    charge = json.loads(policy.success_result(
        start=sorry_line, end=sorry_line, old_text="    sorry",
        sorry_count=0, best_sorry_count=0, build_check=True))
    assert charge["replaced_lines"] == f"{sorry_line}-{sorry_line}"
    assert charge["old_text_preview"] == "    sorry"
    assert charge["new_sorry_count"] == 0
    assert charge["build_check"] == "passed"
    assert charge["snapshot_updated"] is True


def test_resultat_sans_compilation_signale_le_skipped():
    """Sans compilation, le résultat le dit."""
    charge = json.loads(policy.success_result(
        start=176, end=176, old_text="x", sorry_count=0,
        best_sorry_count=0, build_check=False))
    assert charge["build_check"] == "skipped"
    assert charge["snapshot_updated"] is False


def test_echec_inattendu_porte_le_message():
    """L'échec inattendu est enveloppe tel quel."""
    assert json.loads(policy.unexpected_failure("boom")) == {"error": "boom"}


def test_les_messages_refus_ne_sont_pas_echappes():
    """Les refus sont sérialisés sans échappement Unicode.

    Le message de borne de contexte contient un signe plus-minus : il doit
    rester lisible dans la trace du prover.
    """
    refus = policy.context_boundary_refusal(
        start=426, end=427, target=176, context_boundary=40)
    assert "±" in refus
    assert "\\u00b1" not in refus
