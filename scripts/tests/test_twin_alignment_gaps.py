#!/usr/bin/env python3
"""T7 (#26364) -- la DÉCISION des écarts d'alignement, en module pur.

L'organe d'alignement de structure des carnets jumeaux
(`scripts/notebook_tools/check_twin_alignment.py`) lisait les carnets, puis
DÉCIDEAIT dans le même fichier : quels écarts séparent deux membres d'une
famille, et si chacun d'eux est DÉCLARÉ par le registre. La tranche T7 sort
cette DÉCISION dans un module NEUF et PUR
(`scripts/notebook_tools/jumeaux/twin_alignment_gaps.py`), et ne laisse à l'organe
que la LECTURE (les carnets, les registres) et les EFFETS (le rapport).

Ce fichier prouve deux choses :

  1. la PURETÉ du module, sur son ARBRE SYNTAXTIQUE : aucun import hors
     `re`/`typing`, aucun appel d'I/O, aucun import de l'organe, aucun état
     global mutable -- et un TÉMOIN NÉGATIF : le détecteur de pureté doit
     voir une faute quand il y en a une ;
  2. la DÉCISION elle-même : le statut de chaque écart (déclaré ou non) et
     la forme exacte du relevé, cas par cas.

Run: python -m pytest scripts/tests/test_twin_alignment_gaps.py -q
"""

from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
REPO = SCRIPTS.parent
TOOLS = SCRIPTS / "notebook_tools"
MODULE_PUR = TOOLS / "jumeaux" / "twin_alignment_gaps.py"
ORGANE = TOOLS / "check_twin_alignment.py"

# Le module pur est chargé EN PREMIER et enregistré dans `sys.modules` :
# l'organe fait `from jumeaux import twin_alignment_gaps as _gaps`, il doit
# trouver CETTE instance (une seule pour les deux) -- enregistrement sous le
# nom QUALIFIE, sinon un second module est charge et le monkeypatch du test
# ne touche pas celui que l'organe appelle (#32982 fournee 1).
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

_SPEC_PUR = importlib.util.spec_from_file_location("jumeaux.twin_alignment_gaps", MODULE_PUR)
gaps = importlib.util.module_from_spec(_SPEC_PUR)
sys.modules["jumeaux.twin_alignment_gaps"] = gaps
_SPEC_PUR.loader.exec_module(gaps)

_SPEC_ORGANE = importlib.util.spec_from_file_location("check_twin_alignment", ORGANE)
organ = importlib.util.module_from_spec(_SPEC_ORGANE)
sys.modules["check_twin_alignment"] = organ
_SPEC_ORGANE.loader.exec_module(organ)

REGISTRE = "scripts/notebook_tools/twin_pairs.d"


# --- les doubles de mesure -------------------------------------------------

def _signature(sections=(), exercices=(), interpretations=0, cellules=0,
               chemin="carnets/x.ipynb") -> dict:
    """La signature structurelle d'un membre de famille."""
    return {
        "chemin": chemin,
        "sections": list(sections),
        "exercices": [
            {"cle": cle, "numero": numero, "libelle": cle}
            for cle, numero in exercices
        ],
        "interpretations": interpretations,
        "cellules": cellules,
    }


def _family(known_differences=(), nom="Paire Test") -> dict:
    """La famille telle que l'organe la construit depuis le registre."""
    return {
        "famille": "paire.yaml",
        "nom": nom,
        "registre": REGISTRE,
        "membres": {"python": "carnets/py.ipynb", "csharp": "carnets/cs.ipynb"},
        "entry": {"known_differences": list(known_differences)},
    }


# --- la PURETÉ, vérifiée sur l'arbre syntaxique ----------------------------

IMPORTS_AUTORISES = {"__future__", "re", "typing"}
MODULES_INTERDITS = {
    "os", "subprocess", "sys", "time", "datetime", "socket", "requests",
    "urllib", "http", "logging", "pathlib", "shutil", "tempfile", "json",
    "sqlite3", "pickle", "ctypes", "multiprocessing", "yaml",
}
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit", "run",
}


def _violations(source: str) -> list[str]:
    """Tout ce qui romprait la pureté du module, lu sur l'AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("import %s" % (noeud.module or "."))
        elif isinstance(noeud, ast.Call):
            called = noeud.func
            if isinstance(called, ast.Name) and called.id in APPELS_INTERDITS:
                fautes.append("appel %s()" % called.id)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(noeud, (ast.Import, ast.ImportFrom, ast.Assign,
                                    ast.AnnAssign, ast.FunctionDef,
                                    ast.AsyncFunctionDef, ast.ClassDef)):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_pur_n_importe_que_re_et_typing():
    """La frontière tient par les IMPORTS : le module ne peut pas lire le
    disque sans importer un module de système de fichiers."""
    fautes = _violations(MODULE_PUR.read_text(encoding="utf-8"))
    assert not fautes, "le module pur n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_pur_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dépendance du module pur : ce serait une
    boucle (l'organe importe le module, le module importe l'organe).

    La règle porte sur les IMPORTS, lus sur l'AST : une mention de l'organe
    dans la prose du module est légitime (elle dit qui l'appelle), une
    importation ne l'est pas.
    """
    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_twin_alignment" not in alias.name, (
                    "le module pur importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "check_twin_alignment" not in (noeud.module or ""), (
                "le module pur importe %s" % noeud.module)


def test_le_module_pur_ne_garde_aucun_etat():
    """Un module pur ne garde pas d'état entre deux appels : la même entrée
    rend la même sortie, et le module ne modifie pas ses propres globaux."""
    famille = _family()
    signatures = {
        "python": _signature(sections=["introduction", "backtracking"]),
        "csharp": _signature(sections=["introduction"]),
    }
    premier = gaps.family_gaps(famille, signatures)
    second = gaps.family_gaps(famille, signatures)
    assert premier == second

    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Global):
            pytest.fail("le module pur declare un etat global (ligne %d)"
                        % noeud.lineno)
        if isinstance(noeud, ast.AugAssign):
            pytest.fail("le module pur modifie une globale (ligne %d)"
                        % noeud.lineno)


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.
    Sans ce témoin, le test précédent ne distingue pas « une seule occurrence »
    de « détecteur aveugle »."""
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
    assert "appel print()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


# --- la DÉCISION : le statut de chaque écart -------------------------------

def test_un_ecart_de_structure_non_declare_est_non_declare():
    """La section absente d'un côté, non couverte par le registre."""
    ecarts = gaps.family_gaps(_family(), {
        "python": _signature(sections=["introduction", "backtracking"]),
        "csharp": _signature(sections=["introduction"]),
    })
    assert ecarts == [{
        "famille": "Paire Test",
        "registre": REGISTRE,
        "type": "section_absente",
        "cote_present": "python",
        "cote_absent": "csharp",
        "detail": "python porte 'backtracking', csharp ne le porte pas",
        "statut": "non_declare",
    }]


def test_une_clause_d_asymetrie_de_famille_declare_toute_la_paire():
    """La clause de famille déclare TOUTE divergence de structure."""
    ecarts = gaps.family_gaps(
        _family(["Asymetrie de couverture : Python (2 cellules) couvre le "
                 "backtracking, C# (1 cellule) ne le couvre pas."]),
        {
            "python": _signature(sections=["introduction", "backtracking"],
                                 cellules=2),
            "csharp": _signature(sections=["introduction"], cellules=1),
        })
    assert len(ecarts) == 1
    assert ecarts[0]["type"] == "section_absente"
    assert ecarts[0]["statut"] == "declare"


def test_une_declaration_nominative_declare_un_ecart_precis():
    """Une déclaration qui cite le titre couvre CE écart-là."""
    ecarts = gaps.family_gaps(
        _family(["Le carnet Python porte en plus une section Backtracking."]),
        {
            "python": _signature(sections=["introduction", "backtracking"]),
            "csharp": _signature(sections=["introduction"]),
        })
    assert len(ecarts) == 1
    assert ecarts[0]["statut"] == "declare"


def test_une_declaration_qui_cite_un_compte_perime_est_un_finding():
    """« Python (54 cellules) » qui ne correspond plus : finding à part."""
    ecarts = gaps.family_gaps(
        _family(["Asymetrie de couverture : Python (54 cellules) couvre plus "
                 "de contenu."]),
        {
            "python": _signature(sections=["introduction"], cellules=3),
            "csharp": _signature(sections=["introduction"], cellules=3),
        })
    perimees = [e for e in ecarts if e["type"] == "declaration_perimee"]
    assert len(perimees) == 1
    assert perimees[0]["statut"] == "non_declare"
    assert "54" in perimees[0]["detail"] and "3" in perimees[0]["detail"]


def test_la_renumerotation_d_un_exercice_est_un_ecart():
    """Le même exercice, un autre numéro : l'écart est mesuré à part."""
    ecarts = gaps.family_gaps(_family(), {
        "python": _signature(exercices=[("negamax", 1)]),
        "csharp": _signature(exercices=[("negamax", 4)]),
    })
    renumerotes = [e for e in ecarts if e["type"] == "exercice_renumerote"]
    assert len(renumerotes) == 1
    assert renumerotes[0]["statut"] == "non_declare"
    assert "1" in renumerotes[0]["detail"] and "4" in renumerotes[0]["detail"]


def test_un_exercice_absent_est_un_ecart():
    """Un sujet présent d'un seul côté : écart non déclaré."""
    ecarts = gaps.family_gaps(_family(), {
        "python": _signature(exercices=[("negamax", 1), ("alpha beta", 2)]),
        "csharp": _signature(exercices=[("negamax", 1)]),
    })
    absents = [e for e in ecarts if e["type"] == "exercice_absent"]
    assert len(absents) == 1
    assert "alpha beta" in absents[0]["detail"]


def test_un_ecart_de_nombre_d_interpretations_est_signale():
    """Les interprétations se comparent par leur NOMBRE."""
    ecarts = gaps.family_gaps(_family(), {
        "python": _signature(interpretations=1),
        "csharp": _signature(interpretations=0),
    })
    ecarts_interp = [e for e in ecarts if e["type"] == "interpretation_ecart"]
    assert len(ecarts_interp) == 1
    assert ecarts_interp[0]["statut"] == "non_declare"


def test_l_ordre_divergent_est_signale():
    """Les mêmes sections communes, dans un autre ordre : c'est un écart."""
    ecarts = gaps.family_gaps(_family(), {
        "python": _signature(
            sections=["representation du plateau", "plateau de representation"]),
        "csharp": _signature(
            sections=["plateau de representation", "representation du plateau"]),
    })
    divergents = [e for e in ecarts if e["type"] == "ordre_divergent"]
    assert len(divergents) == 1
    assert divergents[0]["statut"] == "non_declare"


def test_un_membre_absent_du_disque_ne_produit_pas_d_ecart():
    """Une signature absente n'est pas une signature : le module ne juge que
    ce qu'on lui donne."""
    ecarts = gaps.family_gaps(_family(), {
        "python": _signature(sections=["introduction"]),
    })
    assert ecarts == []


def test_le_vocabulaire_impose_par_l_organe_change_la_decision():
    """La décision lit le vocabulaire qu'on lui passe : un motif neutralisé
    change le statut des écarts (contre-temoin par mutation)."""
    famille = _family(["Asymetrie de couverture : les deux cotes ne couvrent "
                       "pas la meme chose."])
    signatures = {
        "python": _signature(sections=["introduction", "backtracking"]),
        "csharp": _signature(sections=["introduction"]),
    }
    assert [e for e in gaps.family_gaps(famille, signatures)
            if e["statut"] == "non_declare"] == []

    neutre = gaps.Vocabulaire(
        gaps.DURATION_PAREN_RE, gaps.DURATION_SUFFIX_RE,
        __import__("re").compile(r"^zzz-inexistant"),
    )
    ecarts = gaps.family_gaps(famille, signatures, vocabulaire=neutre)
    assert [e for e in ecarts if e["statut"] == "non_declare"] != []


# --- la DÉCISION : la forme du relevé --------------------------------------

def test_le_releve_ignore_une_famille_sans_ecart():
    """Une famille sans aucun écart n'est pas décrite ; elle reste comptée."""
    rapport = gaps.build_report([
        {"family": _family(nom="Avec ecart"),
         "gaps": gaps.family_gaps(_family(), {
             "python": _signature(sections=["introduction", "backtracking"]),
             "csharp": _signature(sections=["introduction"]),
         }),
         "signatures": {
             "python": _signature(sections=["introduction", "backtracking"]),
             "csharp": _signature(sections=["introduction"]),
         }},
        {"family": _family(nom="Sans ecart"),
         "gaps": [],
         "signatures": {
             "python": _signature(sections=["introduction"]),
             "csharp": _signature(sections=["introduction"]),
         }},
    ])
    assert rapport["total_familles"] == 2
    assert rapport["familles_avec_ecart"] == 1
    assert rapport["familles_non_alignees"] == 1
    assert rapport["ecarts_total"] == 1
    assert rapport["ecarts_non_declares"] == 1
    assert rapport["par_type"] == {"section_absente": 1}
    assert [f["famille"] for f in rapport["familles"]] == ["Avec ecart"]
    assert rapport["familles"][0]["verdict"] == "divergence_non_declaree"


def test_le_revelte_porte_les_mesures_par_paire():
    """Le relevé décrit les paires : sections et exercices appariés."""
    rapport = gaps.build_report([
        {"family": _family(),
         "gaps": gaps.family_gaps(_family(), {
             "python": _signature(sections=["introduction", "backtracking"],
                                  exercices=[("negamax", 1)]),
             "csharp": _signature(sections=["introduction"],
                                  exercices=[("negamax", 1)]),
         }),
         "signatures": {
             "python": _signature(sections=["introduction", "backtracking"],
                                  exercices=[("negamax", 1)]),
             "csharp": _signature(sections=["introduction"],
                                  exercices=[("negamax", 1)]),
         }},
    ])
    paires = rapport["familles"][0]["paires"]
    assert len(paires) == 1
    assert paires[0]["cotes"] == ["csharp", "python"]
    assert paires[0]["sections"] == {
        "csharp": 1, "python": 2, "appariees": 1, "non_apparies": 1}
    # La clé du bloc `exercices` est « apparies » (celle du bloc `sections`
    # est « appariees ») : c'est le payload observable de l'organe d'AVANT,
    # il est conservé tel quel.
    assert paires[0]["exercices"] == {
        "csharp": 1, "python": 1, "apparies": 1, "non_apparies": 0}
    assert paires[0]["interpretations"] == {"csharp": 0, "python": 0}


# --- la frontière, vue du côté de l'organe ---------------------------------

def test_l_organe_delegue_la_decision_au_module_pur(monkeypatch):
    """L'organe ne décide plus : il mesure, puis demande au module.

    Le témoin est une mutation : on remplace la décision du module par une
    signature repérable, et l'organe doit la rendre telle quelle.
    """
    appele: list[dict] = []

    def faux(famille, signatures, **kwargs):
        appele.append({"famille": famille["nom"], "signatures": signatures})
        return [{"famille": famille["nom"], "type": "temoign", "statut": "non_declare"}]

    monkeypatch.setattr(gaps, "family_gaps", faux)
    monkeypatch.setattr(organ, "_signatures", lambda repo, famille: {
        "python": _signature(sections=["introduction"]),
    })
    ecarts = organ.alignment_gaps(Path("/nonexistent"), _family())
    assert ecarts == [{"famille": "Paire Test", "type": "temoign",
                        "statut": "non_declare"}]
    assert appele and appele[0]["famille"] == "Paire Test"


def test_l_organe_et_le_module_agissent_de_la_meme_facon():
    """Les deux chemins -- l'organe et le module -- rendent la même décision.

    L'organe est mesuré sur un corpus synthétique écrit sur disque ; le
    module est appelé sur les MÊMES signatures. Les deux verdicts doivent
    être identiques, écart par écart.
    """
    import json
    import tempfile

    with tempfile.TemporaryDirectory() as dossier:
        repo = Path(dossier)
        carnets = repo / "carnets"
        carnets.mkdir(parents=True)
        (carnets / "py.ipynb").write_text(json.dumps({
            "cells": [
                {"cell_type": "markdown", "source": ["## 1. Introduction\n"]},
                {"cell_type": "markdown", "source": ["## 2. Backtracking\n"]},
            ],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
        }), encoding="utf-8")
        (carnets / "cs.ipynb").write_text(json.dumps({
            "cells": [
                {"cell_type": "markdown", "source": ["## 1. Introduction\n"]},
            ],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
        }), encoding="utf-8")
        registre = repo / "scripts" / "notebook_tools" / "twin_pairs.d"
        registre.mkdir(parents=True)
        (registre / "paire.yaml").write_text(
            "name: Paire Test\npython: carnets/py.ipynb\n"
            "csharp: carnets/cs.ipynb\nknown_differences: []\n",
            encoding="utf-8")

        famille = organ.families(repo)[0]
        signatures = {
            key: organ.compare_side(repo, famille, key)
            for key in famille["membres"]
        }
        signatures = {k: v for k, v in signatures.items() if v}
        attendu = gaps.family_gaps(famille, signatures)
        obtenu = organ.alignment_gaps(repo, famille)
        assert obtenu == attendu
        assert [e["type"] for e in obtenu] == ["section_absente"]
