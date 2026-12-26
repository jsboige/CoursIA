"""Tests unitaires des décisions pures de l'édition d'un sorry.

Ce module teste prover/replace_sorry_policy.py, le module pur dans lequel vit
la décision de TacticTools.file_replace_sorry (issue #26364, tranche T7 :
l'organe d'édition d'un sorry était un bloc de 261 lignes mêlant décision et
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
c34-03-gsChooseMax_maximal-partial.lean (le sorry y est à la ligne 176,
indenté de 4).

Run from agent_tests/::

    python -m pytest tests/test_prover_replace_sorry_policy.py -q
"""

from __future__ import annotations

import ast
import importlib.util
import json
import sys
from pathlib import Path

import pytest

# ---------------------------------------------------------------------------
# Chargement stdlib-only de prover/replace_sorry_policy.py
# ---------------------------------------------------------------------------
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent  # agent_tests/
POLICY_PATH = ROOT / "prover" / "replace_sorry_policy.py"

spec = importlib.util.spec_from_file_location(
    "prover.replace_sorry_policy", POLICY_PATH)
assert spec and spec.loader, "could not load spec for replace_sorry_policy.py"
policy = importlib.util.module_from_spec(spec)
sys.modules["prover.replace_sorry_policy"] = policy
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


@pytest.fixture(scope="module")
def sorry_indent(partial: str, sorry_line: int) -> int:
    """Indentation réelle du sorry dans le fixture."""
    ligne = partial.split("\n")[sorry_line - 1]
    return len(ligne) - len(ligne.lstrip())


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


def test_le_module_ne_journalise_aucune_trace():
    """Le module de décision ne tient aucun journal.

    L'organe garde le journal (la trace) : la décision se contente de dire
    ce qu'il faut faire, l'organe de le faire et de le raconter.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    nommees = {
        node.id for node in ast.walk(tree)
        if isinstance(node, ast.Name)
    }
    assert "print" not in nommees, "le module pur ne journalise pas"
    assert "log" not in nommees, "le module pur ne journalise pas"


def test_les_fonctions_du_module_sont_pures():
    """Chaque fonction publique est du code d'une valeur.

    Le module est un espace de décision : pas de méthode, pas de classe
    porteuse d'état.
    """
    tree = ast.parse(POLICY_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef):
            # La seule classe toleree est la structure de valeur
            # InlineDeclarationPlan : une dataclass FROZEN (immuable,
            # sans etat mutable), porteuse d'aucune methode d'instance.
            assert node.name == "InlineDeclarationPlan", (
                f"le module pur ne porte que la structure de valeur "
                f"InlineDeclarationPlan : {node.name}")
            assert any("frozen=True" in ast.unparse(d)
                       for d in node.decorator_list), (
                "la structure de valeur du module pur doit etre frozen")
            assert not [n for n in node.body
                        if isinstance(n, ast.FunctionDef)
                        and not n.name.startswith("__")], (
                "la structure de valeur du module pur ne porte aucune methode")


# ---------------------------------------------------------------------------
# Absence de fichier cible
# ---------------------------------------------------------------------------
def test_refus_sans_fichier_annonce_l_absence_de_fichier():
    """Sans chemin de cible, l'organe refuse explicitement."""
    assert json.loads(policy.no_file_configured()) == {
        "error": "No file configured"}


# ---------------------------------------------------------------------------
# Borne de contexte
# ---------------------------------------------------------------------------
def test_borne_de_contexte_refuse_une_ligne_eloignee():
    """Une ligne trop loin du sorry visé est refusée."""
    refus = policy.context_boundary_refusal(
        sorry_line=300, target=176, context_boundary=40)
    assert refus is not None
    charge = json.loads(refus)
    assert "too far from target sorry at line 176" in charge["error"]


def test_borne_de_contexte_accepte_une_ligne_proche():
    """Une ligne dans la fenêtre est acceptée (aucun refus)."""
    assert policy.context_boundary_refusal(
        sorry_line=180, target=176, context_boundary=40) is None


def test_borne_de_contexte_accepte_la_borne_exacte():
    """La borne elle-même est acceptée : le refus est strict."""
    assert policy.context_boundary_refusal(
        sorry_line=216, target=176, context_boundary=40) is None
    assert policy.context_boundary_refusal(
        sorry_line=217, target=176, context_boundary=40) is not None


def test_borne_de_contexte_mentionne_la_borne_reelle():
    """Le message annonce la borne réellement appliquée."""
    refus = policy.context_boundary_refusal(
        sorry_line=300, target=176, context_boundary=40)
    charge = json.loads(refus)
    assert "±40" in charge["error"]


def test_borne_de_contexte_ignore_le_signe_de_l_ecart():
    """La distance est prise en valeur absolue des deux côtés."""
    assert policy.context_boundary_refusal(
        sorry_line=135, target=176, context_boundary=40) is not None
    assert policy.context_boundary_refusal(
        sorry_line=135, target=176, context_boundary=41) is None


# ---------------------------------------------------------------------------
# Bornes du fichier
# ---------------------------------------------------------------------------
def test_ligne_hors_bornes_refusee_au_dessus():
    """Une ligne au-delà du fichier est refusée."""
    refus = policy.line_out_of_range_refusal(sorry_line=9999, line_count=181)
    assert refus is not None
    assert json.loads(refus) == {"error": "Line 9999 out of range"}


def test_ligne_hors_bornes_refusee_en_dessous():
    """Une ligne négative ou nulle est refusée."""
    refus = policy.line_out_of_range_refusal(sorry_line=0, line_count=181)
    assert refus is not None
    assert json.loads(refus) == {"error": "Line 0 out of range"}


def test_ligne_dans_les_bornes_acceptee():
    """La dernière ligne du fichier est acceptée."""
    assert policy.line_out_of_range_refusal(
        sorry_line=181, line_count=181) is None


# ---------------------------------------------------------------------------
# Visée du sorry
# ---------------------------------------------------------------------------
def test_visee_retrouve_le_sorry_reel(partial: str, sorry_line: int):
    """La ligne visée est celle qui porte le sorry du fixture."""
    lignes = partial.split("\n")
    assert policy.nearest_sorry_line(lignes, sorry_line) == sorry_line


def test_visee_retrouve_un_sorry_depuis_n_importe_que(partial: str,
                                                       sorry_line: int):
    """Une ligne visée à côté est ramenée sur le sorry réel."""
    lignes = partial.split("\n")
    assert policy.nearest_sorry_line(lignes, 100) == sorry_line
    assert policy.nearest_sorry_line(lignes, 250) == sorry_line


def test_visee_sans_sorry_renvoie_none(definitions: str):
    """Un fichier sans sorry n'a pas de cible."""
    assert policy.nearest_sorry_line(definitions.split("\n"), 10) is None


def test_visee_choisit_la_occurrence_la_plus_proche():
    """Entre deux sorries, c'est le plus proche qui l'emporte."""
    lignes = ["theorem a : True := by", "  sorry", "", "", "",
              "theorem b : True := by", "  sorry"]
    assert policy.nearest_sorry_line(lignes, 6) == 7
    assert policy.nearest_sorry_line(lignes, 1) == 2


def test_visee_tranche_le_texte_a_l_absence_de_sorry():
    """Le refus d'absence de sorry tronque le texte à 80 caractères."""
    refus = policy.no_sorry_nearby_refusal(
        sorry_line=44, sorry_text="x" * 200)
    charge = json.loads(refus)
    assert charge["error"].startswith(
        "Line 44 doesn't contain 'sorry' and no sorry found nearby: ")
    assert charge["error"].endswith("x" * 80)
    assert len(charge["error"]) < 200


def test_visee_annonce_la_ligne_demandee():
    """Le refus nomme la ligne demandée, pas une autre."""
    charge = json.loads(policy.no_sorry_nearby_refusal(
        sorry_line=44, sorry_text="theorem t : True := by"))
    assert "Line 44" in charge["error"]


# ---------------------------------------------------------------------------
# Indentation
# ---------------------------------------------------------------------------
def test_indentation_compte_les_blancs_de_gauche():
    """L'indentation est le nombre de blancs à gauche."""
    assert policy.indentation_of("    sorry") == 4
    assert policy.indentation_of("        sorry") == 8
    assert policy.indentation_of("sorry") == 0


def test_indentation_ignore_les_blancs_a_droite():
    """Les blancs de fin ne comptent pas."""
    assert policy.indentation_of("    sorry   ") == 4


def test_indentation_reelle_du_fixture(partial: str, sorry_line: int,
                                       sorry_indent: int):
    """L'indentation du sorry réel du fixture."""
    ligne = partial.split("\n")[sorry_line - 1]
    assert policy.indentation_of(ligne) == sorry_indent == 4


# ---------------------------------------------------------------------------
# Recalage du remplacement
# ---------------------------------------------------------------------------
def test_recalage_sur_l_indentation_du_sorry():
    """Le remplacement est recalé sur l'indentation du sorry visé."""
    lignes = policy.rebase_replacement("exact h", indent=4)
    assert lignes == ["    exact h"]


def test_recalage_conserve_l_indentation_relative():
    """L'écart d'indentation entre les lignes du remplacement est gardé."""
    lignes = policy.rebase_replacement("  exact h\n    exact g", indent=2)
    assert lignes == ["  exact h", "    exact g"]


def test_recalage_saute_les_lignes_vides():
    """Une ligne vide au milieu du remplacement disparaît."""
    lignes = policy.rebase_replacement("exact h\n\n  exact g", indent=0)
    assert lignes == ["exact h", "  exact g"]


def test_recalage_d_un_remplacement_vide_donne_rien():
    """Un remplacement vide ne donne aucune ligne."""
    assert policy.rebase_replacement("", indent=4) == []
    assert policy.rebase_replacement("   \n  ", indent=4) == []


def test_recalage_ne_decale_pas_un_remplacement_a_un_seul_niveau():
    """Toutes les lignes au même niveau gardent leur décalage relatif nul."""
    lignes = policy.rebase_replacement("exact h\nexact g", indent=2)
    assert lignes == ["  exact h", "  exact g"]


def test_recalage_tient_compte_du_plus_petit_indent():
    """La plus petite indentation sert de base au recalage."""
    lignes = policy.rebase_replacement("    exact h\n  exact g", indent=2)
    assert lignes == ["    exact h", "  exact g"]


# ---------------------------------------------------------------------------
# Sorry « inline » (déclaration et sorry sur la même ligne)
# ---------------------------------------------------------------------------
def test_inline_rewrite_l_en_tete_et_la_preuve():
    """Une déclaration « inline » garde son en-tête et reçoit la preuve."""
    plan = policy.inline_declaration_plan(
        "theorem nimSum_single : True := by sorry",
        ["  have h : True := trivial", "  exact h"], indent=0)
    assert plan.refusal is None
    assert plan.replacement_lines == (
        "theorem nimSum_single : True := by",
        "  have h : True := trivial",
        "  exact h")


def test_inline_retire_le_prefixe_by_seul():
    """Un « by » seul n'est pas une preuve : il est retiré."""
    plan = policy.inline_declaration_plan(
        "theorem t : True := by sorry", ["by", "  decide"], indent=0)
    assert plan.refusal is None
    assert plan.replacement_lines == ("theorem t : True := by", "  decide")


def test_inline_retire_le_prefixe_by_avec_un_espace():
    """Un « by » suivi d'un espace est retiré de la première ligne."""
    plan = policy.inline_declaration_plan(
        "theorem t : True := by sorry", ["by simp [nimSum]"], indent=0)
    assert plan.refusal is None
    assert plan.replacement_lines == ("theorem t : True := by", "  simp [nimSum]")


def test_inline_refuse_un_remplacement_qui_est_une_declaration():
    """Réécrire la déclaration au lieu de la prouver est refusé."""
    plan = policy.inline_declaration_plan(
        "theorem nimSum_single : True := by sorry",
        ["theorem autre : True := by", "  simp"], indent=0)
    assert plan.refusal is not None
    charge = json.loads(plan.refusal)
    assert charge["error"] == (
        "BLOCKED: replace the inline sorry with proof tactics, "
        "not a declaration")
    assert charge["replaced"] == "theorem nimSum_single : True := by sorry"


def test_inline_refuse_un_remplacement_vide():
    """Un « by » seul sans preuve ne laisse rien : le refus est dit."""
    plan = policy.inline_declaration_plan(
        "theorem t : True := by sorry", ["by"], indent=0)
    assert plan.refusal is not None
    assert json.loads(plan.refusal) == {
        "error": "BLOCKED: inline sorry requires proof tactics"}


def test_inline_refuse_un_remplacement_qui_declaire_un_axiom():
    """Un « axiom » en remplacement d'un sorry inline est refusé."""
    plan = policy.inline_declaration_plan(
        "theorem t : True := by sorry", ["axiom triche : True"], indent=0)
    assert plan.refusal is not None
    assert "not a declaration" in json.loads(plan.refusal)["error"]


def test_inline_laisse_passer_une_ligne_ordinaire():
    """Une ligne qui n'est pas une déclaration n'est pas réécrite."""
    plan = policy.inline_declaration_plan(
        "    sorry", ["    exact h"], indent=4)
    assert plan.refusal is None
    assert plan.replacement_lines == ("    exact h",)


def test_inline_laisse_passer_une_declaration_a_la_ligne_suivante():
    """Un sorry sur sa propre ligne, sous une déclaration, n'est pas inline."""
    plan = policy.inline_declaration_plan(
        "theorem t : True := by", ["    sorry"], indent=4)
    assert plan.refusal is None
    assert plan.replacement_lines == ("    sorry",)


def test_inline_reconnaît_un_commentaire_apres_le_sorry():
    """Un commentaire après le sorry inline ne casse pas la reconnaissance."""
    plan = policy.inline_declaration_plan(
        "theorem t : True := by sorry -- reste a prouver",
        ["  decide"], indent=0)
    assert plan.refusal is None
    assert plan.replacement_lines[0] == "theorem t : True := by"


def test_inline_decale_la_preuve_sous_l_en_tete():
    """La preuve est écrite deux espaces plus loin que le sorry."""
    plan = policy.inline_declaration_plan(
        "  theorem t : True := by sorry", ["  exact h"], indent=2)
    assert plan.refusal is None
    assert plan.replacement_lines == ("  theorem t : True := by", "    exact h")


# ---------------------------------------------------------------------------
# Contenu du fichier après remplacement
# ---------------------------------------------------------------------------
def test_contenu_remplace_la_ligne_visee(partial: str, sorry_line: int):
    """La ligne visée est remplacée par les lignes du remplacement."""
    contenu = policy.spliced_content(
        partial, sorry_line, ["    exact hsym"])
    lignes = contenu.split("\n")
    assert lignes[sorry_line - 1] == "    exact hsym"
    assert len(lignes) == len(partial.split("\n"))


def test_contenu_peut_donner_plusieurs_lignes(partial: str, sorry_line: int):
    """Une ligne visée peut être remplacée par plusieurs lignes."""
    contenu = policy.spliced_content(
        partial, sorry_line, ["    have h : True := trivial", "    exact h"])
    lignes = contenu.split("\n")
    assert lignes[sorry_line - 1] == "    have h : True := trivial"
    assert lignes[sorry_line] == "    exact h"


def test_contenu_laisse_le_reste_du_fichier_intact(partial: str,
                                                  sorry_line: int):
    """Seule la ligne visée change."""
    avant = partial.split("\n")
    apres = policy.spliced_content(
        partial, sorry_line, ["    exact hsym"]).split("\n")
    for index in range(len(avant)):
        if index != sorry_line - 1:
            assert apres[index] == avant[index]


# ---------------------------------------------------------------------------
# Garde du corps d'une définition
# ---------------------------------------------------------------------------
def test_garde_corps_de_definition_refuse():
    """Remplir le corps d'une définition est une décision de conception."""
    refus = policy.def_body_guard_refusal(
        sorry_line=42, sorry_text="def maDef : Nat := sorry")
    charge = json.loads(refus)
    assert "BLOCKED by def-body guard" in charge["error"]
    assert "line 42" in charge["error"]
    assert charge["replaced"] == "def maDef : Nat := sorry"


def test_garde_corps_de_definition_annonce_le_genre():
    """Le refus nomme les genres de définition visés."""
    charge = json.loads(policy.def_body_guard_refusal(
        sorry_line=42, sorry_text="def maDef : Nat := sorry"))
    for genre in ("def", "abbrev", "instance", "structure", "inductive",
                  "class"):
        assert genre in charge["error"]


def test_garde_corps_de_definition_ne_signale_que_la_ligne():
    """Le refus porte le sorry remplacé, pas le fichier entier."""
    charge = json.loads(policy.def_body_guard_refusal(
        sorry_line=42, sorry_text="  sorry"))
    assert charge["replaced"] == "sorry"


# ---------------------------------------------------------------------------
# Enveloppes de refus des gardes de l'organe
# ---------------------------------------------------------------------------
def test_refus_de_taille_reprend_le_message():
    """Le refus du garde de taille porte le message du garde."""
    charge = json.loads(policy.size_guard_refusal("trop grand"))
    assert charge == {"error": "trop grand"}


def test_refus_de_stub_porte_la_ligne_remplacee():
    """Le refus du garde de placeholder porte la ligne remplacée."""
    charge = json.loads(policy.stub_guard_refusal("admit", "    sorry"))
    assert charge == {"error": "admit", "replaced": "    sorry"}


def test_garde_axiom_refuse_un_nouveau_axiom():
    """Introduire un axiom est refusé."""
    refus = policy.axiom_guard_refusal(
        new_axiom_count=1, original_axiom_count=0, replaced="    sorry")
    charge = json.loads(refus)
    assert "BLOCKED by axiom guard" in charge["error"]
    assert charge["axiom_count"] == 1
    assert charge["original_axiom_count"] == 0
    assert charge["replaced"] == "    sorry"


def test_garde_axiom_accepte_un_compteur_inchange():
    """Sans nouvel axiom, le garde laisse passer."""
    assert policy.axiom_guard_refusal(
        new_axiom_count=0, original_axiom_count=0, replaced="    sorry") is None


def test_garde_axiom_accepte_un_compteur_qui_baisse():
    """Moins d'axiom que l'original ne se déclenche pas."""
    assert policy.axiom_guard_refusal(
        new_axiom_count=0, original_axiom_count=2, replaced="    sorry") is None


def test_garde_relocation_refuse_un_sorry_deplace():
    """Appeler une définition sorry fraîche est refusé."""
    refus = policy.relocation_guard_refusal(
        is_relocation=True, sorry_defs={"helper"}, called={"helper"},
        sorry_count=1, replaced="    sorry")
    charge = json.loads(refus)
    assert "BLOCKED by sorry-relocation guard" in charge["error"]
    assert charge["fresh_sorry_defs"] == ["helper"]
    assert charge["called_sorry_defs"] == ["helper"]
    assert charge["global_sorry"] == 1


def test_garde_relocation_accepte_une_preuve_inline():
    """Pas de relocation : le garde laisse passer."""
    assert policy.relocation_guard_refusal(
        is_relocation=False, sorry_defs=set(), called=set(),
        sorry_count=0, replaced="    sorry") is None


def test_garde_relocation_dit_ce_qu_il_a_trouve():
    """Le refus nomme la définition fraîche et le compteur global."""
    charge = json.loads(policy.relocation_guard_refusal(
        is_relocation=True, sorry_defs={"helper", "autre"},
        called={"helper"}, sorry_count=3, replaced="    sorry"))
    assert "helper" in charge["error"]
    assert charge["global_sorry"] == 3


def test_garde_sorry_refuse_au_dela_du_plafond():
    """Dépasser le budget de décomposition est refusé."""
    refus = policy.sorry_guard_refusal(
        sorry_count=7, ceiling=6, original_sorry_count=1,
        decomposition_budget=5, replaced="    sorry")
    charge = json.loads(refus)
    assert "BLOCKED by sorry guard" in charge["error"]
    assert charge["sorry_count"] == 7
    assert charge["ceiling"] == 6


def test_garde_sorry_accepte_une_decomposition_dans_le_budget():
    """Décomposer un sorry en sous-sorry reste dans le budget."""
    assert policy.sorry_guard_refusal(
        sorry_count=3, ceiling=6, original_sorry_count=1,
        decomposition_budget=5, replaced="    sorry") is None


def test_garde_sorry_annonce_le_budget():
    """Le message annonce le budget de décomposition réellement appliqué."""
    charge = json.loads(policy.sorry_guard_refusal(
        sorry_count=7, ceiling=6, original_sorry_count=1,
        decomposition_budget=5, replaced="    sorry"))
    assert "5-sorry decomposition budget" in charge["error"]
    assert "1 originals" in charge["error"]


# ---------------------------------------------------------------------------
# Formes du résultat
# ---------------------------------------------------------------------------
def test_echec_de_compilation_porte_la_ligne_remplacee():
    """Le diagnostic d'échec de compilation porte la ligne remplacée."""
    charge = json.loads(policy.build_failure_result(
        {"error": "BUILD FAILED", "reverted": True}, "    sorry"))
    assert charge["replaced"] == "    sorry"
    assert charge["reverted"] is True


def test_echec_de_compilation_ne_mute_pas_le_diagnostic():
    """Le diagnostic d'échec garde ses autres clés."""
    charge = json.loads(policy.build_failure_result(
        {"error": "BUILD FAILED", "reverted": True, "errors": ["x"]},
        "    sorry"))
    assert charge["errors"] == ["x"]
    assert list(charge) == ["error", "reverted", "errors", "replaced"]


def test_resultat_reussi_decrit_le_remplacement():
    """Le résultat réussi décrit la ligne, le nombre de lignes et les compteurs."""
    charge = json.loads(policy.success_result(
        replaced="    sorry", new_lines=2, sorry_count=0,
        best_sorry_count=0, build_check=True))
    assert charge["replaced"] == "    sorry"
    assert charge["new_lines"] == 2
    assert charge["new_sorry_count"] == 0
    assert charge["best_sorry_count"] == 0
    assert charge["build_check"] == "passed"
    assert charge["snapshot_updated"] is True


def test_resultat_sans_compilation_signale_le_skipped():
    """Sans compilation, le résultat le dit."""
    charge = json.loads(policy.success_result(
        replaced="    sorry", new_lines=1, sorry_count=1,
        best_sorry_count=999, build_check=False))
    assert charge["build_check"] == "skipped"
    assert charge["snapshot_updated"] is False


def test_resultat_reussi_porte_l_ordre_des_cles_attendu():
    """L'ordre des clés du résultat est stable (lecture en diff)."""
    charge = json.loads(policy.success_result(
        replaced="    sorry", new_lines=1, sorry_count=0,
        best_sorry_count=0, build_check=True))
    assert list(charge) == [
        "replaced", "new_lines", "new_sorry_count", "best_sorry_count",
        "build_check", "snapshot_updated"]


def test_echec_inattendu_porte_le_message():
    """L'échec inattendu est enveloppe tel quel."""
    assert json.loads(policy.unexpected_failure("boom")) == {"error": "boom"}


def test_echec_inattendu_porte_un_message_unicode():
    """Un message non-ASCII reste lisible dans la trace du prover."""
    charge = json.loads(policy.unexpected_failure("échec : ≥"))
    assert charge["error"] == "échec : ≥"


# ---------------------------------------------------------------------------
# L'organe délègue bien au module de décision
# ---------------------------------------------------------------------------
def test_l_organe_importe_le_module_de_decision():
    """tools.py importe le module de décision."""
    source = (ROOT / "prover" / "tools.py").read_text(encoding="utf-8")
    assert "from . import replace_sorry_policy" in source


def test_l_organe_delegue_la_decision_d_edition():
    """La méthode d'édition appelle le module de décision."""
    source = (ROOT / "prover" / "tools.py").read_text(encoding="utf-8")
    assert "replace_sorry_policy.context_boundary_refusal" in source
    assert "replace_sorry_policy.inline_declaration_plan" in source
    assert "replace_sorry_policy.success_result" in source


def test_l_organe_conserve_les_effets():
    """L'organe garde le disque, la compilation et le journal."""
    source = (ROOT / "prover" / "tools.py").read_text(encoding="utf-8")
    assert "Path(self._filepath).write_text(" in source
    assert "self._build_check_or_revert(" in source
    assert "self._trace.log(" in source
