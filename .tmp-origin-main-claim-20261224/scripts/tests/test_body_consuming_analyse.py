#!/usr/bin/env python3
"""Tests du module NEUF et PUR `scripts/ci/body_consuming_analyse.py` (#26364, T7).

Ce que ce module est : la COUCHE D'ANALYSE des gardes qui consomment le body
d'une PR. L'organe `scripts/ci/body_consuming_guards.py` garde la MESURE
(parcours des scripts, lecture des workflows, découverte, CLI) ; le module ne
DÉCIDE que sur du texte ou des structures déjà lues.

Trois contrats sont vérifiés ici.

1. **La PURETÉ, sur l'arbre syntaxique** : ni fichier, ni réseau, ni horloge,
   ni journal, et JAMAIS d'import de l'organe ; un témoin négatif (des copies
   SABOTÉES) vérifie que le contrôle mord.
2. **La DÉCISION** : prédicats de canal, de câblage, de motif déclaré,
   comparaison d'inventaire, table dérivée et rendu, sur des structures en
   mémoire.
3. **Le COUPLAGE** : l'organe RÉEXPORTE les symboles déplacés (une seule
   définition, deux consommateurs) et un test échoue s'il redéfinit une
   fonction déplacée.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CI = HERE.parent / "ci"
MODULE_PATH = CI / "body_consuming_analyse.py"
ORGAN_PATH = CI / "body_consuming_guards.py"

#: Le module est chargé depuis son dossier (`scripts/ci/` n'est pas un paquet
#: importable) : l'organe et les tests partagent le MÊME objet, donc les mêmes
#: classes -- une copie aurait deux `Consumer` distincts.
if str(CI) not in sys.path:
    sys.path.insert(0, str(CI))

import body_consuming_analyse as module  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "body_consuming_guards_t7_142", ORGAN_PATH)
organe = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = organe
_spec.loader.exec_module(organe)

SOURCE = MODULE_PATH.read_text(encoding="utf-8")
ARBRE = ast.parse(SOURCE)


# --- 1. La PURETÉ, prouvée sur l'arbre syntaxique du module ---

BIBLIOTHEQUES_PURES = {
    "__future__", "ast", "json", "re", "dataclasses", "typing"}
APPELS_INTERDITS = {
    "open", "print", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "globals", "locals", "vars", "help", "exit", "quit"}
RACINES_INTERDITES = {
    "os", "sys", "subprocess", "socket", "time", "random", "logging",
    "urllib", "requests", "httpx", "pathlib", "shutil", "tempfile", "io",
    "asyncio", "threading", "multiprocessing", "pickle", "sqlite3",
    "platform", "getpass", "webbrowser", "ssl", "secrets", "uuid",
    "importlib", "warnings"}
HORLOGE = {
    "now", "today", "utcnow", "fromtimestamp", "time", "monotonic",
    "perf_counter", "gmtime", "localtime", "strftime"}
MODULES_CI = {"body_consuming_guards"}
MUTANTES = {
    "append", "extend", "insert", "pop", "remove", "clear", "sort", "reverse",
    "update", "setdefault"}


def _imports(arbre: ast.AST) -> list[tuple[str, int]]:
    trouves = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                trouves.append((alias.name.split(".")[0], 0))
        elif isinstance(noeud, ast.ImportFrom):
            trouves.append(
                ((noeud.module or "").split(".")[0], noeud.level or 0))
    return trouves


def _noms_appeles(arbre: ast.AST) -> set[str]:
    return {
        noeud.func.id
        for noeud in ast.walk(arbre)
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name)}


def _racines_utilisees(arbre: ast.AST) -> set[str]:
    """Toutes les racines d'attribut, importées ou non : un `os.getcwd()`
    écrit sans import reste un accès au monde que le contrôle doit voir."""
    return {
        noeud.value.id
        for noeud in ast.walk(arbre)
        if isinstance(noeud, ast.Attribute)
        and isinstance(noeud.value, ast.Name)}


def _attributs_appeles(arbre: ast.AST) -> set[str]:
    return {
        noeud.func.attr
        for noeud in ast.walk(arbre)
        if isinstance(noeud, ast.Call)
        and isinstance(noeud.func, ast.Attribute)}


def _mutations_de_globaux(arbre: ast.AST) -> list[str]:
    conteneurs = set()
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            valeurs = [noeud.value]
            cibles = noeud.targets
        elif isinstance(noeud, ast.AnnAssign) and noeud.value is not None:
            valeurs = [noeud.value]
            cibles = [noeud.target]
        else:
            continue
        if any(isinstance(v, (ast.List, ast.Dict, ast.Set)) for v in valeurs):
            conteneurs.update(
                c.id for c in cibles if isinstance(c, ast.Name))
    mutations = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.AugAssign) and isinstance(
                noeud.target, ast.Name):
            if noeud.target.id in conteneurs:
                mutations.append(f"{noeud.target.id} (augmentation)")
        elif isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if (isinstance(cible, ast.Subscript)
                        and isinstance(cible.value, ast.Name)
                        and cible.value.id in conteneurs):
                    mutations.append(f"{cible.value.id} (élément)")
        elif isinstance(noeud, ast.Call) and isinstance(
                noeud.func, ast.Attribute):
            if (isinstance(noeud.func.value, ast.Name)
                    and noeud.func.value.id in conteneurs
                    and noeud.func.attr in MUTANTES):
                mutations.append(f"{noeud.func.value.id} ({noeud.func.attr})")
    return sorted(set(mutations))


def _problemes_de_purete(source: str) -> list[str]:
    arbre = ast.parse(source)
    problemes = []
    for racine, niveau in _imports(arbre):
        if racine in MODULES_CI:
            problemes.append(f"import de l'organe : {racine}")
        elif niveau != 0 or racine not in BIBLIOTHEQUES_PURES:
            problemes.append(f"import hors bibliothèques pures : {racine}")
    for nom in sorted(_noms_appeles(arbre)):
        if nom in APPELS_INTERDITS:
            problemes.append(f"appel interdit : {nom}")
    for racine in sorted(_racines_utilisees(arbre)):
        if racine in RACINES_INTERDITES:
            problemes.append(f"racine interdite : {racine}")
    for attr in sorted(_attributs_appeles(arbre)):
        if attr in HORLOGE:
            problemes.append(f"lecture d'horloge : {attr}")
    for mutation in _mutations_de_globaux(arbre):
        problemes.append(f"mutation d'état global : {mutation}")
    return problemes


def test_le_module_est_pur_sur_son_arbre_syntaxique():
    assert _problemes_de_purete(SOURCE) == []


def test_le_controle_de_purete_mord_sur_des_copies_sabotees():
    """Témoin négatif : chaque sabotage doit produire au moins un problème."""
    sabotages = [
        SOURCE + "\nimport os\n",
        SOURCE + "\ndef _fuite():\n    print('fuite')\n",
        SOURCE + "\ndef _fuite():\n    return os.getcwd()\n",
        SOURCE + "\ndef _fuite():\n    from body_consuming_guards import Deviation\n",
        SOURCE + "\nCLI_OPTIONS['--pr-body-x'] = CLI_LITERAL\n",
        SOURCE + "\ndef _fuite():\n    import time\n    return time.time()\n",
    ]
    for sabote in sabotages:
        assert _problemes_de_purete(sabote), sabote[-120:]


def test_le_module_n_importe_ni_l_organe_ni_le_monde():
    racines = {racine for racine, _ in _imports(ARBRE)}
    assert racines.isdisjoint(RACINES_INTERDITES)
    assert racines.isdisjoint({"body_consuming_guards", "sys", "pathlib"})


# --- 2. La DÉCISION ---

def test_is_env_name_reconnait_les_conventions_du_depot():
    assert module._is_env_name("PR_BODY")
    assert module._is_env_name("PR_BODY_FILE")
    assert module._is_env_name("COLLAPSE_PR_BODY")
    assert module._is_env_name("LIB_VERSIONS_PR_BODY_FILE")
    assert module._is_env_name("SYNTH_PR_BODY")
    assert not module._is_env_name("BODY")
    assert not module._is_env_name("lower_PR_BODY")
    assert not module._is_env_name("PR_BODY-X")
    assert not module._is_env_name(None)


def test_channel_for_env_name_distingue_le_fichier_du_texte():
    assert module._channel_for_env_name("PR_BODY") == "env:PR_BODY"
    assert module._channel_for_env_name("PR_BODY_FILE") == "env-file:PR_BODY_FILE"
    assert module._channel_for_env_name("X_PR_BODY_FILE") == "env-file:X_PR_BODY_FILE"


def test_const_str_et_string_template_lisent_les_noeuds_ast():
    expr = ast.parse("x = 1", mode="exec").body[0]
    assert module._const_str(expr.value) is None
    assert module._const_str(ast.Constant(value=3)) is None
    assert module._const_str(ast.Constant(value="ok")) == "ok"
    assert module._string_template(ast.Constant(value="ok")) == "ok"
    gabarit = ast.parse("f'repos/{repo}/pulls/{pr}'", mode="eval").body
    assert module._string_template(gabarit) == "repos/{}/pulls/{}"
    melange = ast.parse("'a' + f'{x}'", mode="eval").body
    assert module._string_template(melange) is None
    format_spec = ast.parse("f'{x:>3}'", mode="eval").body
    assert module._string_template(format_spec) == "{}"


def test_strip_comment_lines_retire_les_lignes_de_commentaire():
    texte = "a: 1\n  # BODY: x\nb: 2\n# fin\n"
    assert module._strip_comment_lines(texte) == "a: 1\nb: 2"


def test_channel_present_distingue_les_canaux_et_les_commentaires():
    assert module._channel_present("run: tool --pr-body-file b.md", "cli:--pr-body-file")
    assert not module._channel_present("run: tool --pr-body-file b.md", "cli:--pr-body")
    assert module._channel_present("run: tool --pr-body 'x'", "cli:--pr-body")
    assert module._channel_present("env:\n  SYNTH_PR_BODY: x", "env:SYNTH_PR_BODY")
    assert not module._channel_present("env:\n  OTHER_PR_BODY: x", "env:PR_BODY")
    assert not module._channel_present("env:\n  X_PR_BODY_FILE: y", "env:PR_BODY")
    assert module._channel_present("env:\n  PR_BODY_FILE: y", "env-file:PR_BODY_FILE")
    assert not module._channel_present("text", "env:<nom-dynamique>")
    assert module._channel_present("n'importe quoi", "api-gh")
    assert not module._channel_present("n'importe quoi", "inconnu")


def test_script_invoked_exige_le_nom_ou_le_fast_lane():
    texte = "python scripts/tools/garde.py --x\n"
    assert module._script_invoked(texte, "scripts/tools/garde.py", False)
    assert not module._script_invoked("python autre.py", "scripts/tools/garde.py", False)
    assert module._script_invoked(
        "python scripts/ci/fast_lane.py", "scripts/tools/garde.py", True)
    assert not module._script_invoked(
        "python scripts/ci/fast_lane.py", "scripts/tools/garde.py", False)


def test_declared_reason_ignore_les_motifs_vides():
    assert module._declared_reason({"uncabled_reason": "ok"}) == "ok"
    assert module._declared_reason({"uncabled_reason": "   "}) is None
    assert module._declared_reason({"uncabled_reason": ""}) is None
    assert module._declared_reason({"uncabled_reason": 3}) is None
    assert module._declared_reason({}) is None


def test_deviation_rend_sa_forme_lisible():
    assert str(module.Deviation("VANISHED", "scripts/x.py")) == "VANISHED scripts/x.py"
    assert str(module.Deviation("VANISHED", "scripts/x.py", "détail")) == (
        "VANISHED scripts/x.py -- détail")
    assert module.Deviation("A", "b").detail == ""


def test_consumer_dedoublonne_les_lignes_et_retient_dynamic_name():
    consommateur = module.Consumer("scripts/x.py")
    consommateur.add("env:X_PR_BODY", 10)
    consommateur.add("cli:--pr-body", 4)
    consommateur.add("env:X_PR_BODY", 10, dynamic_name=True)
    assert consommateur.sorted_channels() == ["cli:--pr-body", "env:X_PR_BODY"]
    assert consommateur.channels["env:X_PR_BODY"] == {
        "lines": [10], "dynamic_name": True}
    assert consommateur.channels["cli:--pr-body"] == {
        "lines": [4], "dynamic_name": False}


def _inventaire():
    guard = module.Consumer("scripts/garde.py")
    guard.add("cli:--pr-body-file", 5)
    guard.add("env:SYNTH_PR_BODY", 8)
    fetcher = module.Consumer("scripts/fetcher.py")
    fetcher.add("api-gh", 12)
    return {"scripts/garde.py": guard, "scripts/fetcher.py": fetcher}


def _reference():
    return {
        "scripts/garde.py": {
            "channels": {
                "cli:--pr-body-file": {
                    "cabled_in": [],
                    "uncabled_reason": "appel local",
                },
                "env:SYNTH_PR_BODY": {"cabled_in": ["gate.yml"]},
            },
        },
        "scripts/fetcher.py": {
            "channels": {
                "api-gh": {
                    "cabled_in": [],
                    "uncabled_reason": "va chercher le body",
                },
            },
        },
    }


def _textes(wf):
    return {
        "gate.yml": "steps:\n  - run: python scripts/garde.py\n"
                    "    env:\n      SYNTH_PR_BODY: ${{ github.event.pull_request.body }}\n",
    }.get(wf)


def test_compare_inventories_est_vert_sur_une_reference_conforme():
    fatal, notes = module.compare_inventories(
        _inventaire(), _reference(), _textes, lambda path, ch: [])
    assert fatal == []
    assert notes == []


def test_compare_inventories_rougit_sur_les_consommateurs_et_canaux():
    inventaire = _inventaire()
    reference = _reference()

    sans_fetcher = {"scripts/garde.py": reference["scripts/garde.py"]}
    fatal, _ = module.compare_inventories(
        inventaire, sans_fetcher, _textes, lambda path, ch: [])
    assert [d.code for d in fatal] == ["UNDECLARED"]

    reference_sans_canal = {
        "scripts/garde.py": {
            "channels": {"env:SYNTH_PR_BODY": {"cabled_in": ["gate.yml"]}}},
        "scripts/fetcher.py": reference["scripts/fetcher.py"],
    }
    fatal, _ = module.compare_inventories(
        inventaire, reference_sans_canal, _textes, lambda path, ch: [])
    assert [d.code for d in fatal] == ["UNDECLARED_CHANNEL"]

    reference_avec_disparu = dict(reference)
    reference_avec_disparu["scripts/parti.py"] = {"channels": {}}
    fatal, _ = module.compare_inventories(
        inventaire, reference_avec_disparu, _textes, lambda path, ch: [])
    assert [d.code for d in fatal] == ["VANISHED"]

    reference_canal_tombe = {
        "scripts/garde.py": {
            "channels": {
                "cli:--pr-body-file": {
                    "cabled_in": [], "uncabled_reason": "local"},
                "env:SYNTH_PR_BODY": {"cabled_in": ["gate.yml"]},
                "env:AUTRE_PR_BODY": {
                    "cabled_in": [], "uncabled_reason": "jamais lu"},
            }},
        "scripts/fetcher.py": reference["scripts/fetcher.py"],
    }
    fatal, _ = module.compare_inventories(
        inventaire, reference_canal_tombe, _textes, lambda path, ch: [])
    assert [d.code for d in fatal] == ["CHANNEL_DROPPED"]


def test_compare_inventories_rougit_sur_cablage_absent_ou_non_motive():
    reference = _reference()
    reference["scripts/garde.py"]["channels"]["cli:--pr-body-file"] = {
        "cabled_in": []}
    fatal, _ = module.compare_inventories(
        _inventaire(), reference, _textes, lambda path, ch: [])
    assert [d.code for d in fatal] == ["UNCABLED"]

    fatal, _ = module.compare_inventories(
        _inventaire(), _reference(), lambda wf: None, lambda path, ch: [])
    assert [d.code for d in fatal] == ["WORKFLOW_MISSING"]

    fatal, _ = module.compare_inventories(
        _inventaire(), _reference(), lambda wf: "steps: []\n",
        lambda path, ch: [])
    assert [d.code for d in fatal] == ["CABLING_MISSING"]

    fatal, notes = module.compare_inventories(
        _inventaire(), _reference(), _textes,
        lambda path, ch: ["gate.yml", "second.yml"])
    assert fatal == []
    assert [n.code for n in notes] == ["CABLING_ADDED"]
    assert "second.yml" in notes[0].detail


def test_reference_table_derive_les_canaux_tries_et_le_cablage():
    appels = []

    def cabling(path, channel):
        appels.append((path, channel))
        if channel == "api-gh":
            return []
        return ["gate.yml"]

    derived = module.reference_table(_inventaire(), cabling)
    assert derived["scripts/garde.py"]["channels"] == {
        "cli:--pr-body-file": {"cabled_in": ["gate.yml"]},
        "env:SYNTH_PR_BODY": {"cabled_in": ["gate.yml"]},
    }
    assert derived["scripts/fetcher.py"]["channels"]["api-gh"]["cabled_in"] == []
    assert appels == [
        ("scripts/garde.py", "cli:--pr-body-file"),
        ("scripts/garde.py", "env:SYNTH_PR_BODY"),
        ("scripts/fetcher.py", "api-gh"),
    ]


def test_render_table_rows_rend_l_inventaire_ou_le_message_vide():
    assert module.render_table_rows({}) == "Aucun consommateur de body de PR detecte."
    derived = module.reference_table(_inventaire(), lambda p, c: [])
    table = module.render_table_rows(derived)
    lignes = table.split("\n")
    assert lignes[0].startswith("script")
    assert any("scripts/garde.py" in ligne and "(aucun)" in ligne for ligne in lignes)
    assert any("api-gh" in ligne for ligne in lignes)


def test_reference_literal_est_un_litteral_python_egal_a_la_table():
    derived = module.reference_table(_inventaire(), lambda p, c: [])
    litteral = module.reference_literal(derived)
    prefixe = "REFERENCE: dict[str, dict[str, dict]] = "
    assert litteral.startswith(prefixe)
    assert ast.literal_eval(litteral[len(prefixe):]) == derived


# --- 3. Le COUPLAGE : l'organe réexporte, ne redéfinit pas ---

FONCTIONS_DEPLACEES = (
    "Deviation",
    "Consumer",
    "_is_env_name",
    "_channel_for_env_name",
    "_const_str",
    "_string_template",
    "_strip_comment_lines",
    "_channel_present",
    "_script_invoked",
    "_declared_reason",
)
NOMS_REEXPORTES = FONCTIONS_DEPLACEES + (
    "CLI_FILE", "CLI_LITERAL", "ENV_PREFIX", "ENV_FILE_PREFIX", "API_GH",
    "CLI_OPTIONS", "ENV_CHANNEL_PREFIXES", "ENV_NAME_RE",
    "_API_GH_PR_ENDPOINT_RE", "compare_inventories", "reference_table",
    "render_table_rows", "reference_literal",
)


def _definitions_propres(source: str) -> set[str]:
    arbre = ast.parse(source)
    noms = set()
    for noeud in arbre.body:
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef,
                              ast.ClassDef)):
            noms.add(noeud.name)
        elif isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name):
                    noms.add(cible.id)
        elif isinstance(noeud, ast.AnnAssign):
            if isinstance(noeud.target, ast.Name):
                noms.add(noeud.target.id)
    return noms


def test_l_organe_reexpose_les_memes_objets_que_le_module():
    for nom in NOMS_REEXPORTES:
        assert hasattr(organe, nom), nom
        assert getattr(organe, nom) is getattr(module, nom), nom


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    propres = _definitions_propres(ORGAN_PATH.read_text(encoding="utf-8"))
    redefinies = sorted(set(FONCTIONS_DEPLACEES) & propres)
    assert redefinies == []


def test_le_controle_de_redefinition_mord_sur_un_organe_sabote():
    propres = _definitions_propres(
        ORGAN_PATH.read_text(encoding="utf-8")
        + "\ndef _channel_present(text, channel):\n    return False\n")
    assert sorted(set(FONCTIONS_DEPLACEES) & propres) == ["_channel_present"]


def test_l_organe_garde_ses_propres_mesures():
    """Les fonctions qui lisent le disque restent dans l'organe."""
    propres = _definitions_propres(ORGAN_PATH.read_text(encoding="utf-8"))
    for nom in ("discover_consumers", "find_cabling", "_iter_script_files",
                "_workflow_text", "_scan_tree", "compare", "derive_reference",
                "render_table", "emit_reference", "main"):
        assert nom in propres, nom
