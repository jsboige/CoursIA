"""Témoins de la décision sur les commits absents de la PR (#26364)."""

import ast
import importlib.util
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "garde_pour_test_rewind", ROOT / "check_unaddressed_nits.py")
garde = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = garde
SPEC.loader.exec_module(garde)
rewind = garde.nit_rewind

AT = datetime(2025, 1, 2, tzinfo=timezone.utc)
LIFT = (AT, "auteur", "Les 2 nits sont adressés dans les commits def5678, abc1234 et 123abcd.")
COMMITS = [{"oid": "ffffffff"}]


def filtrer(data, lifts=None):
    return rewind.filtrer_levees(
        data, [LIFT] if lifts is None else lifts, garde._contexte_rembobinage())


def test_sans_oid_conserve_la_liste_par_identite():
    lifts = [LIFT]
    kept, refus, avertissements, artefacts = filtrer({}, lifts)
    assert kept is lifts
    assert (refus, avertissements, artefacts) == ([], [], [])


def test_premier_refus_apres_un_artefact():
    data = {
        "number": 42, "commits": COMMITS,
        "_absent_sha_messages": {"123abcd": "#42", "abc1234": "#42", "def5678": "#42"},
        "_absent_sha_trees": {"123abcd": "same", "abc1234": "old", "def5678": "old"},
        "_head_tree": "same",
    }
    kept, refus, warnings, artifacts = filtrer(data)
    assert kept == []
    assert refus == [{"author": "auteur", "at": AT.isoformat(), "sha": "abc1234",
                      "tree_differs": True, "blob_state": "uncomparable", "symbols": None}]
    assert warnings == artifacts == []


def test_premier_artefact_supplante_dernier_avertissement():
    data = {
        "title": "Correction #42", "commits": COMMITS,
        "_absent_sha_messages": {"123abcd": "#42", "abc1234": "#42"},
        "_absent_sha_trees": {"123abcd": "same", "abc1234": "same"},
        "_head_tree": "same",
    }
    kept, refus, warnings, artifacts = filtrer(data)
    assert kept == [LIFT] and refus == warnings == []
    assert artifacts == [{"author": "auteur", "at": AT.isoformat(),
                          "sha": "123abcd", "reason": "same_tree"}]


def test_dernier_avertissement_et_references_exactes():
    kept, refus, warnings, artifacts = filtrer({
        "number": 42, "commits": COMMITS, "_absent_sha_messages": {"abc1234": "#420"},
    })
    assert kept == [LIFT] and refus == artifacts == []
    assert warnings == [{"author": "auteur", "at": AT.isoformat(), "sha": "def5678"}]


def test_un_refus_ne_rejette_pas_les_autres_levees():
    avant = (AT, "a", "Réserve levée sur le commit fffffff.")
    apres = (AT, "b", "Réserve levée dans la cellule abc1234.")
    data = {"body": "See #42", "commits": COMMITS, "_absent_sha_messages": {"abc1234": "#42"}}
    kept, refus, warnings, artifacts = filtrer(data, [avant, LIFT, apres])
    assert kept == [avant, apres]
    assert [r["sha"] for r in refus] == ["abc1234"]
    assert warnings == artifacts == []


def test_contexte_relit_les_regles_de_la_garde(monkeypatch):
    assert filtrer({"commits": COMMITS})[2]
    monkeypatch.setattr(garde, "_live_lift_positions", lambda texte: [])
    assert filtrer({"commits": COMMITS}) == ([LIFT], [], [], [])


def test_module_pur_et_analyse_courte():
    arbre = ast.parse(Path(rewind.__file__).read_text(encoding="utf-8"))
    modules = {alias.name for n in ast.walk(arbre) if isinstance(n, ast.Import)
               for alias in n.names}
    modules.update(n.module for n in ast.walk(arbre) if isinstance(n, ast.ImportFrom))
    assert modules <= {"__future__", "re", "datetime", "collections.abc", "dataclasses"}
    for n in ast.walk(arbre):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            assert n.func.id not in {"open", "print", "exec", "eval", "__import__"}
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute):
            assert n.func.attr not in {"now", "utcnow", "today"}

    principal = ast.parse(Path(garde.__file__).read_text(encoding="utf-8"))
    analyse = next(n for n in principal.body if isinstance(n, ast.FunctionDef) and n.name == "analyse")
    assert analyse.end_lineno - analyse.lineno + 1 < 200
