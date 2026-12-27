"""Tests du module NEUF `scripts/ci/nit_lift_eligible.py` (#26364, T7).

Ce que ce module est : la DECISION de recevaillite d'une levee de reserve,
sortie de l'organe `scripts/check_unaddressed_nits.py`. L'organe garde ce qui
parle au monde ; le module ne decide que.

Trois contrats sont verifies ici.

1. **La PURETE, sur l'arbre syntaxique.** Le module ne doit lire aucun
   fichier, aucun reseau, aucune horloge, aucun journal, et n'importre
   jamais l'organe (le cycle serait oriente vers l'organe). La preuve est
   faite sur l'AST du fichier du module : ce n'est pas une lecture de
   conventions, c'est une lecture de code.

2. **La decision.** Le module rend le meme booleen, et rend le meme MOTIF
   de refus, que l'organe rendait avant l'extraction. La table ci-dessous
   est la MEME table que celle que le harnais d'equivalence rejoue sur
   l'organe d'avant (`/workspace/eq_t7_44/`) : les deux organes rendent
   les memes verdicts sur les memes entrees.

3. **Le couplage.** L'organe construit le contexte a chaque analyse : les
   collaborateurs sont relus dans ses globales AU MOMENT de la construction,
   donc un monkeypatch de test (`mod._override_scopes_reserve`) passe
   jusqu'a la decision.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "ci" / "nit_lift_eligible.py"
ORGAN_PATH = HERE.parent / "check_unaddressed_nits.py"

#: Le module est charge par chemin (comme les modules de `scripts/ci/`).
spec = importlib.util.spec_from_file_location(
    "nit_lift_eligible_test", MODULE_PATH)
nit_lift_eligible = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = nit_lift_eligible
spec.loader.exec_module(nit_lift_eligible)

spec_organe = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_t7", ORGAN_PATH)
organe = importlib.util.module_from_spec(spec_organe)
sys.modules[spec_organe.name] = organe
spec_organe.loader.exec_module(organe)

ARBRE = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))

#: Les seules bibliotheques que le module a le droit d'importer : la
#: bibliotheque standard, et pure (ni fichier, ni reseau, ni horloge).
BIBLIOTHEQUES_PURES = {"__future__", "re", "dataclasses", "collections",
                       "collections.abc", "typing"}

#: Les appels qui touchent au monde.
APPELS_INTERDITS = {"open", "print", "input", "exec", "eval", "compile",
                     "__import__", "breakpoint", "globals", "locals", "vars",
                     "help", "exit", "quit"}

#: Les racines d'attribut qui donnent acces au monde.
RACINES_INTERDITES = {"os", "sys", "subprocess", "socket", "time",
                       "datetime", "random", "logging", "urllib", "requests",
                       "httpx", "pathlib", "shutil", "tempfile", "io",
                       "asyncio", "threading", "multiprocessing", "pickle",
                       "sqlite3", "platform", "getpass", "webbrowser", "ssl",
                       "secrets", "uuid", "importlib"}


def _imports(arbre: ast.AST) -> list[tuple[str, int]]:
    """Les imports du module : (nom racine, niveau relatif)."""
    trouve = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                trouve.append((alias.name.split(".")[0], 0))
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            trouve.append((racine, noeud.level or 0))
    return trouve


def _noms_appeles(arbre: ast.AST) -> set[str]:
    return {noeud.func.id for noeud in ast.walk(arbre)
            if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name)}


def _racines_attributs(arbre: ast.AST) -> set[str]:
    racines = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Attribute) and isinstance(noeud.value, ast.Name):
            racines.add(noeud.value.id)
    return racines


def _affectations_de_module(arbre: ast.AST) -> list[str]:
    """Les noms assigns au niveau du module (l'etat global du module)."""
    noms = []
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name):
                    noms.append(cible.id)
        elif isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            noms.append(noeud.target.id)
    return noms


# ---------------------------------------------------------------------------
# 1. La purete, prouvee sur l'arbre syntaxique du module
# ---------------------------------------------------------------------------


def test_le_module_n_importe_que_des_bibliotheques_pures():
    """Aucun import hors de la bibliotheque standard pure : ni `os`, ni
    `subprocess`, ni `requests`, ni `time`, ni `json`, ni `pathlib`.

    C'est la preuve la plus large : un module qui n'importe rien d'autre ne
    peut ni lire un fichier, ni ouvrir un socket, ni consulter une horloge.
    """
    intrus = [(nom, niveau) for nom, niveau in _imports(ARBRE)
              if nom not in BIBLIOTHEQUES_PURES or niveau != 0]
    assert not intrus, (
        f"le module importe hors bibliotheque standard pure : {intrus}")


def test_le_module_n_importe_jamais_l_organe():
    """Le module NE doit JAMAIS importer l'organe : le cycle serait oriente
    vers l'organe, et le module ne serait plus testable seul."""
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_unaddressed_nits" not in alias.name, (
                    f"le module importe l'organe : {alias.name}")
        if isinstance(noeud, ast.ImportFrom):
            assert "check_unaddressed_nits" not in (noeud.module or ""), (
                f"le module importe l'organe : {noeud.module}")
    # Aucun import relatif non plus (le module vit dans scripts/ci/, un
    # import relatif le couplerait a ses voisins de package).
    assert all(niveau == 0 for _, niveau in _imports(ARBRE)), (
        "le module utilise un import relatif")


def test_le_module_ne_touche_a_aucune_ressource_externe():
    """Ni appel d'E/S, ni racine d'attribut qui touche au monde."""
    appels = _noms_appeles(ARBRE)
    assert not (appels & APPELS_INTERDITS), (
        f"le module appelle une entree-sortie : {sorted(appels & APPELS_INTERDITS)}")
    racines = _racines_attributs(ARBRE)
    assert not (racines & RACINES_INTERDITES), (
        f"le module touche une racine interdite : {sorted(racines & RACINES_INTERDITES)}")


def test_le_module_ne_demontre_pas_etat_global_mutable():
    """Le module n'a qu'UN etat global : le motif compile du close-the-loop.

    Un etat global mutable (cache, compteur, tampon) rendrait la decision
    dependante de l'ordre des appels -- et le module ne serait plus PUR.
    """
    affectations = _affectations_de_module(ARBRE)
    assert affectations == ["_CLOSE_THE_LOOP_RE"], (
        f"le module a un etat global inattendu : {affectations}")
    assert not [n for n in ast.walk(ARBRE)
                if isinstance(n, ast.Global)], (
        "le module declare un nom global")


def test_le_module_ne_demontre_pas_de_defaut_mutable():
    """Aucun defaut mutable dans une signature (la classic Python du cache
    partage entre deux appels)."""
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef)):
            defauts = list(noeud.args.defaults) + [
                d for d in noeud.args.kw_defaults if d is not None]
            for defaut in defauts:
                vide = (isinstance(defaut, (ast.List, ast.Dict, ast.Set))
                        or (isinstance(defaut, ast.Call)
                            and isinstance(defaut.func, ast.Name)
                            and defaut.func.id in ("list", "dict", "set")))
                assert not vide, (
                    f"{noeud.name} a un defaut mutable")


def test_le_module_ne_lit_ni_horloge_ni_hasard():
    """Ni horloge, ni hasard : une decision de levee ne peut pas dependre
    du moment ou du tirage."""
    texte = MODULE_PATH.read_text(encoding="utf-8")
    for interdit in ("time.time", "datetime.now", "datetime.today",
                      "random.", "time.monotonic", "perf_counter"):
        assert interdit not in texte, f"le module utilise {interdit}"


def test_le_module_est_sans_effet_de_bord():
    """Deux appels identiques rendent le meme resultat, et le contexte n'est
    pas modifie (le module ne lit que ce qu'on lui donne)."""
    ctx = organe._contexte_lift("jsboige", "")
    avant = dict(ctx.__dict__)
    premier = nit_lift_eligible.lift_eligible(
        ctx, "jsboige", "jsboige", "Je leve ma reserve.", "Attention: point")
    second = nit_lift_eligible.lift_eligible(
        ctx, "jsboige", "jsboige", "Je leve ma reserve.", "Attention: point")
    assert premier is second is True
    assert dict(ctx.__dict__) == avant, "le module a modifie son contexte"


# ---------------------------------------------------------------------------
# 2. La decision
# ---------------------------------------------------------------------------

#: (nom, auteur de la levee, auteur de la reserve, corps de la levee, corps
#: de la reserve, levee ?, famille du motif de refus, issue citee).
TABLE = [
    ("auto-levee", "jsboige", "jsboige", "Je leve ma reserve.",
     "Attention: il faut splitter", True, None, None),
    ("auto-levee-sans-phrase", "jsboige", "jsboige", "Merci pour la revue.",
     "Attention: il faut splitter", False, "AUCUNE-LEVEE", "EXPLICIT_LIFT_MARKERS"),
    ("tiers-non-habilite", "alice", "jsboige", "Je leve la reserve.",
     "Attention: il faut splitter", False, "AUTEUR", "#11145"),
    ("auteur-de-la-pr", "jsboige", "alice", "Je leve la reserve.",
     "Reserve de revue externe", False, "AUTEUR", "#11145"),
    ("persona-sur-persona", "clusterManager-Myia", "clusterManager-Myia",
     "[Hermes] Je leve.", "[Hermes] CONCERNS", True, None, None),
    ("persona-sur-voix-nue", "clusterManager-Myia", "clusterManager-Myia",
     "[Hermes] Je leve.", "Attention: il faut splitter", False, "PERSONA", "#14850"),
    ("lane-sur-voix-nue", "jsboige", "jsboige",
     "[myia-po-2024:CoursIA] Je leve.", "Attention: il faut splitter",
     False, "LANE", "#14850"),
    ("role-different", "jsboige", "jsboige", "[ACTION] Je leve.",
     "Attention: il faut splitter", False, "ROLE", "#14850"),
    ("role-adjoint-sur-adjoint", "jsboige", "jsboige", "[ADJOINT] Je leve.",
     "[ADJOINT] CONCERNS", True, None, None),
    ("override-sans-nom-de-reserve", "myia-ai-01", "clusterManager-Myia",
     "[OVERRIDE] lane myia-po-2024:CoursIA\nLevee de la reserve.",
     "[Hermes] CONCERNS", False, "OVERRIDE", "#14216"),
    ("adjoint-hors-perimetre", "coursia-lane-po-2025[bot]", "jsboige",
     "[OVERRIDE] lane myia-po-2025:CoursIA-2\nLevee.",
     "Attention: il faut splitter", False, "OVERRIDE", "Q185"),
    ("close-the-loop", "jsboige", "jsboige", "Mon concern est traite et ferme.",
     "[Hermes] CONCERNS", True, None, None),
]


@pytest.mark.parametrize(
    "nom,lift_author,nit_author,lift_body,nit_body,attendu,famille,issue",
    TABLE, ids=[c[0] for c in TABLE])
def test_la_decision_du_module(nom, lift_author, nit_author, lift_body,
                              nit_body, attendu, famille, issue):
    """Le module rend le booleen et le motif de refus attendus -- les
    memes que rendait l'organe avant l'extraction (table reprise du harnais
    d'equivalence, qui rejoue les deux organes sur les memes entrees)."""
    ctx = organe._contexte_lift("jsboige", "")
    why: list = []
    verdict = nit_lift_eligible.lift_eligible(
        ctx, lift_author, nit_author, lift_body, nit_body, why)
    assert verdict is attendu, f"{nom} : verdict inattendu"
    if famille is None:
        assert why == [], f"{nom} : motif de refus inattendu : {why}"
    else:
        assert len(why) == 1, f"{nom} : un seul motif de refus attendu : {why}"
        tag, detail = why[0]
        assert tag == famille, f"{nom} : famille {tag} au lieu de {famille}"
        assert issue in detail, f"{nom} : le motif ne cite pas {issue} : {detail}"


def test_le_canal_de_diagnostic_ne_change_pas_le_verdict():
    """Le canal `_why` (le DIAGNOSTIC de #28924) est ADDITIF : le meme
    verdict, avec ou sans la liste."""
    ctx = organe._contexte_lift("jsboige", "")
    with_why: list = []
    sans = nit_lift_eligible.lift_eligible(
        ctx, "clusterManager-Myia", "clusterManager-Myia",
        "[Hermes] Je leve.", "Attention: il faut splitter", with_why)
    vide: list = []
    sans_liste = nit_lift_eligible.lift_eligible(
        ctx, "clusterManager-Myia", "clusterManager-Myia",
        "[Hermes] Je leve.", "Attention: il faut splitter")
    assert sans is sans_liste is False
    assert with_why and vide == []


def test_la_premiere_condition_echouee_compte():
    """L'ordre d'evaluation des conditions ne change pas : quand plusieurs
    conditions echouent, c'est la PREMIERE qui nomme le refus.

    Un lift signe d'un role ET d'une persona, pose sur une reserve en voix
    nue : la voie persona est examinee avant la voie role, donc le motif
    nomme est PERSONA (et non ROLE).
    """
    ctx = organe._contexte_lift("jsboige", "")
    why: list = []
    nit_lift_eligible.lift_eligible(
        ctx, "clusterManager-Myia", "clusterManager-Myia",
        "[Hermes] Je leve.", "Attention: il faut splitter", why)
    assert [w[0] for w in why] == ["PERSONA"]


# ---------------------------------------------------------------------------
# 3. Le couplage avec l'organe
# ---------------------------------------------------------------------------


def test_l_organe_delegue_au_module_neuf(monkeypatch):
    """L'organe appelle BIEN la decision du module (le module n'est pas un
    code mort) : la fonction du module est interceptee, et l'appel est
    visible."""
    appels: list = []
    original = nit_lift_eligible.lift_eligible

    def spy(ctx, lift_author, nit_author, lift_body="", nit_body="", _why=None):
        appels.append((lift_author, nit_author))
        return original(ctx, lift_author, nit_author, lift_body, nit_body, _why)

    monkeypatch.setattr(organe.nit_lift_eligible, "lift_eligible", spy)
    donnees = {
        "number": 1, "title": "t", "author": {"login": "jsboige"},
        "body": "", "mergedAt": "2026-09-05T20:00:00Z",
        "comments": [
            {"author": {"login": "jsboige"},
             "createdAt": "2026-09-05T09:00:00Z",
             "body": "Attention: il faut splitter\r\n- le detail"},
            {"author": {"login": "jsboige"},
             "createdAt": "2026-09-05T11:00:00Z",
             "body": "Je leve ma reserve."},
        ],
        "reviews": [],
        "commits": [{"committedDate": "2026-09-05T19:00:00Z"}],
    }
    resultat = organe.analyse(donnees, [], datetime(2026, 9, 5, 20, 0,
                                                     tzinfo=timezone.utc))
    assert appels, "l'organe n'a pas appele la decision du module"
    assert resultat["blocked"] is False


def test_le_contexte_est_relu_a_chaque_analyse(monkeypatch):
    """Le contexte est CONSTRUIT a chaque analyse : les collaborateurs sont
    relus dans les globales de l'organe au moment de la construction. Un
    monkeypatch du collaborateur passe donc jusqu'a la decision."""
    vues: list = []

    def faux_scope(lift_body, nit_author, nit_body=None):
        vues.append(lift_body)
        return True

    monkeypatch.setattr(organe, "_override_scopes_reserve", faux_scope)
    donnees = {
        "number": 1, "title": "t", "author": {"login": "jsboige"},
        "body": "", "mergedAt": "2026-09-05T20:00:00Z",
        "comments": [
            {"author": {"login": "alice"},
             "createdAt": "2026-09-05T09:00:00Z",
             "body": "Reserve de revue externe\r\n- le detail"},
            {"author": {"login": "myia-ai-01"},
             "createdAt": "2026-09-05T11:00:00Z",
             "body": "[OVERRIDE] lane myia-po-2024:CoursIA\nLevee de la reserve."},
        ],
        "reviews": [],
        "commits": [{"committedDate": "2026-09-05T19:00:00Z"}],
    }
    resultat = organe.analyse(donnees, [], datetime(2026, 9, 5, 20, 0,
                                                     tzinfo=timezone.utc))
    assert vues, "le collaborateur monkeypatche n'a pas ete appele"
    assert resultat["blocked"] is False


def test_le_module_ne_depend_d_aucun_module_de_scripts_ci():
    """Le module NE depend d'aucun autre module de `scripts/ci/` : sa seule
    dependance est la bibliotheque standard. Il est donc testable seul, sans
    charger l'organe."""
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name not in ("nit_markers", "nit_why_alive",
                                          "nit_rapport", "nit_reserve_rubric",
                                          "gh_identity", "gh_app_failover",
                                          "b0_funnel"), (
                    f"le module depend de {alias.name}")
