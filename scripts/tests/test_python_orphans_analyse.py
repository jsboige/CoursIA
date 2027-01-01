"""Tests de `python_orphans_analyse.py` -- la couche de DECISION (#26364, T7).

`scripts/notebook_tools/check_python_orphans.py` (#29031) mesure une classe :
un module `.py` d'une serie qu'aucun carnet ne rend visible. Cette tranche
sort la DECISION dans `scripts/notebook_tools/python_orphans_analyse.py`, un
module PUR : il recoit des sources deja lues et rend un verdict d'orphelin,
sans parler au reseau, au disque, a l'horloge, a git ni au journal.

Ce que ces tests prouvent :
  * le module ne parle a PERSONNE (la lecture se fait sur l'ARBRE
    SYNTAXTIQUE, pas sur le texte : la docstring du module parle de
    `time.sleep` pour dire ce qu'il ne fait PAS) ;
  * la decision est JUSTE : un module expose n'est pas orphelin, un module
    que rien n'atteint l'est, un module atteint par un test seul est du
    CODE DE FOND, un module atteint par l'outillage est du SUPPORT ;
  * la decision ne depend que de ses entrees : le meme jeu de sources rend
    le meme verdict, quel que soit l'ordre des fichiers ;
  * l'organe ne DECIDE plus : il lit, il rend le verdict, il le rapporte ;
  * le contrat de lecture est ferme : le module demande les sources qu'il
    analyse, et ignore celles qu'il n'analyse pas.

Run: python -m pytest scripts/tests/test_python_orphans_analyse.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import check_python_orphans as cpo  # noqa: E402
import python_orphans_analyse as poa  # noqa: E402


# --- les entrees du module pur --------------------------------------------
#
# Le module ne lit rien : on lui donne la liste des fichiers du depot, le
# texte des `.py` qu'il analyse, et les carnets deja lus. Tout est en
# memoire : aucun disque, aucun reseau, aucune horloge.

SERIE = "MyIA.AI.Notebooks/Serie"


def _fichiers(*noms: str) -> list[str]:
    """La liste des fichiers du depot, comme `git ls-files` la rend."""
    return list(noms)


def _carnet(chemin: str, *sources: str) -> poa.Carnet:
    """Un carnet lu : ses cellules de code, toutes en Python."""
    return poa.Carnet(chemin, [(src, True) for src in sources])


def _sources(*paires: tuple[str, str]) -> dict[str, str]:
    """Le texte des `.py` analyses."""
    return dict(paires)


# --- 1. le module ne parle a personne --------------------------------------

#: Les modules dont l'import prouverait que le module de decision parle a
#: quelqu'un : le reseau, le disque, l'horloge, le systeme.
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "datetime", "socket", "urllib",
    "requests", "shutil", "tempfile", "glob", "importlib", "ctypes",
}

#: Les appels qui toucheraient le monde exterieur. La lecture se fait sur
#: l'arbre syntaxique : une constante (un nom de chargeur, un motif) n'est
#: pas un appel.
APPELS_INTERDITS = {
    "print", "open", "read_text", "write_text", "sleep", "now", "utcnow",
    "run", "check_output", "check_call", "Popen", "system", "getcwd",
    "listdir", "exists", "is_file", "is_dir", "mkdir", "glob",
    "rglob", "read_bytes", "write_bytes", "unlink", "rmtree",
}

#: Les seuls modules que le module de decision a le droit d'importer.
IMPORTS_ATTENDUS = {
    "__future__", "ast", "re", "collections", "collections.abc",
    "dataclasses", "pathlib", "typing",
}


def _arbre_module() -> ast.Module:
    """L'arbre syntaxique du module de decision."""
    source = (REPO_ROOT / "scripts" / "notebook_tools"
              / "python_orphans_analyse.py").read_text(encoding="utf-8")
    return ast.parse(source)


def test_le_module_de_decision_ne_parle_a_ni_reseau_ni_disque_ni_horloge():
    """Un module de decision pur n'importe rien qui touche le monde exterieur.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE : la docstring du module
    parle de `git ls-files` et de `sys.path` pour dire ce que le module ne
    fait PAS, et un tri par texte les confondrait avec un appel reel.
    """
    arbre = _arbre_module()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                assert racine not in MODULES_INTERDITS, (
                    f"le module de decision n'importe pas {alias.name}")
                assert racine in IMPORTS_ATTENDUS, (
                    f"le module de decision n'importe que {sorted(IMPORTS_ATTENDUS)}"
                    f", pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if (noeud.module or "") in ("python_orphans_imports",
                                         "dependances.python_orphans_imports"):
                continue  # le module voisin, qui LIT les carnets (#32982 fournee 1)
            assert racine not in MODULES_INTERDITS, (
                f"le module de decision n'importe pas {noeud.module}")
            assert racine in IMPORTS_ATTENDUS, (
                f"le module de decision n'importe que {sorted(IMPORTS_ATTENDUS)}"
                f", pas {noeud.module}")


def test_le_module_de_decision_n_appelle_rien_qui_touche_le_monde_exterieur():
    """Aucun appel de lecture, d'ecriture, de lancement ni de journalisation."""
    arbre = _arbre_module()
    for noeud in ast.walk(arbre):
        if not isinstance(noeud, ast.Call):
            continue
        nom = ast.unparse(noeud.func)
        dernier = nom.rsplit(".", 1)[-1]
        assert nom not in APPELS_INTERDITS, (
            f"le module de decision n'appelle pas {nom}()")
        assert dernier not in APPELS_INTERDITS, (
            f"le module de decision n'appelle pas {nom}()")


def test_le_module_de_decision_n_utilise_pas_le_disque_par_la_classe_path():
    """`PurePosixPath` est du TEXTE : il ne touche pas le disque.

    `pathlib.Path` en revanche lit et ecrit : il n'a pas sa place dans un
    module de decision. Le test lit l'ARBRE, pas le texte.
    """
    arbre = _arbre_module()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.ImportFrom) and noeud.module == "pathlib":
            for alias in noeud.names:
                assert alias.name == "PurePosixPath", (
                    "le module de decision n'utilise que PurePosixPath, pas "
                    f"{alias.name}")
        if isinstance(noeud, ast.Attribute) and noeud.attr == "Path":
            pytest.fail("le module de decision n'utilise pas pathlib.Path")


# --- 2. l'organe ne decide plus -------------------------------------------


def test_l_organe_ne_definit_plus_que_la_lecture_et_le_rapport():
    """L'organe garde la lecture, le rapport et les effets -- rien d'autre.

    Une fonction de DECISION qui reviendrait dans l'organe (la resolution
    d'un import, le classement d'un orphelin) signalerait que la scission
    n'a pas tenu. Ce test lit l'ARBRE de l'organe et en compte les
    definitions.

    Regle 7 (#29128) : `_declarations` est une LECTURE, la seule ajoutee
    depuis la scission -- elle lit les manifestes `ORPHELINS-DECLARES.yaml`
    des series. Le classement d'un module declare (instrument declare,
    declaration perimee, orphelin) reste dans le module pur.
    """
    source = (REPO_ROOT / "scripts" / "notebook_tools"
              / "check_python_orphans.py").read_text(encoding="utf-8")
    arbre = ast.parse(source)
    definitions = sorted(n.name for n in arbre.body
                          if isinstance(n, ast.FunctionDef))
    assert definitions == ["_declarations", "_fichiers_suivis", "_lire_source",
                           "_texte", "analyser", "main"]


def test_les_lectures_de_l_organe_n_appellent_pas_le_module_de_decision():
    """Regle 7 (#29128) : la lecture des declarations ne decide pas.

    `_declarations` rend ce qu'elle a lu -- les declarations bien formees
    et celles qui ne le sont pas -- sans demander leur classement au module
    pur : seul `analyser` lui parle, une seule fois, avec tout ce qu'il a lu.
    """
    source = (REPO_ROOT / "scripts" / "notebook_tools"
              / "check_python_orphans.py").read_text(encoding="utf-8")
    arbre = ast.parse(source)
    lectures = [n for n in arbre.body
                if isinstance(n, ast.FunctionDef) and n.name.startswith("_")]
    appels = [ast.unparse(noeud.func)
              for fonction in lectures for noeud in ast.walk(fonction)
              if isinstance(noeud, ast.Call)]
    assert not [nom for nom in appels if nom.startswith("analyse.")], appels


def test_l_organe_delegue_la_decision_au_module_pur():
    """L'organe appelle le module pur, et n'en reproduit pas la decision."""
    source = (REPO_ROOT / "scripts" / "notebook_tools"
              / "check_python_orphans.py").read_text(encoding="utf-8")
    arbre = ast.parse(source)
    analyser = next(n for n in arbre.body
                    if isinstance(n, ast.FunctionDef) and n.name == "analyser")
    appels = [ast.unparse(noeud.func) for noeud in ast.walk(analyser)
              if isinstance(noeud, ast.Call)]
    assert "analyse.analyser" in appels, (
        "l'organe doit rendre le verdict du module de decision")
    assert not [nom for nom in appels if nom.startswith("analyse._")], (
        "l'organe n'appelle plus les regles de resolution une par une")


# --- 3. la decision est juste ----------------------------------------------


def test_un_module_importe_par_un_carnet_est_expose():
    """Regle 0 : ce que le carnet expose n'est pas un orphelin."""
    index = poa.Index(_fichiers(f"{SERIE}/Carnet.ipynb", f"{SERIE}/visible.py"))
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/visible.py", "def demo(): return 1")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "from visible import demo")],
    )
    assert rapport["exposes"] == [f"{SERIE}/visible.py"]
    assert rapport["orphelins_total"] == 0


def test_un_module_que_personne_n_atteint_est_orphelin():
    """Le cas nominal : un module que rien n'atteint est signale."""
    index = poa.Index(_fichiers(f"{SERIE}/Carnet.ipynb", f"{SERIE}/cache.py"))
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/cache.py", "def f(): return 1")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "print(1)")],
    )
    assert rapport["orphelins_non_couverts"] == [f"{SERIE}/cache.py"]
    assert rapport["orphelins_fond"] == []
    assert rapport["orphelins_total"] == 1


def test_un_module_atteint_par_un_test_seul_est_du_code_de_fond():
    """Verifie, mais vu par personne -- une autre classe que le non couvert."""
    index = poa.Index(_fichiers(
        f"{SERIE}/Carnet.ipynb", f"{SERIE}/morceau.py",
        f"{SERIE}/tests/test_morceau.py",
    ))
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/morceau.py", "def f(): return 1"),
                 (f"{SERIE}/tests/test_morceau.py", "from morceau import f")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "print(1)")],
    )
    assert rapport["orphelins_fond"] == [f"{SERIE}/morceau.py"]
    assert rapport["orphelins_non_couverts"] == []


def test_un_module_atteint_par_l_outillage_est_du_support():
    """L'outillage du depot n'est pas de la matiere de serie."""
    index = poa.Index(_fichiers(
        f"{SERIE}/Carnet.ipynb", f"{SERIE}/outil.py", "scripts/outillage/o.py",
    ))
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/outil.py", "def f(): return 1"),
                 ("scripts/outillage/o.py", "from outil import f")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "print(1)")],
    )
    assert rapport["modules_support_exclus"] == 1
    assert rapport["orphelins_total"] == 0


def test_un_generateur_sous_data_est_du_support():
    """`**/data/**` porte des generateurs : ils ne s'alertent pas (#29128)."""
    index = poa.Index(_fichiers(
        f"{SERIE}/Carnet.ipynb", f"{SERIE}/data/generate_inputs.py",
    ))
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/data/generate_inputs.py", "def main(): pass")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "print(1)")],
    )
    assert rapport["orphelins_total"] == 0
    assert rapport["modules_support_exclus"] >= 1


def test_le_repli_par_nom_trouve_un_module_hors_chemin():
    """Regle 2 : les carnets calculent des racines a `sys.path` (indecidables).

    Le repli resout l'import par son NOM dans tout l'arbre des notebooks :
    il est CONSERVATEUR, et le module est trouve ou qu'il soit.
    """
    index = poa.Index(_fichiers(
        f"{SERIE}/Carnet.ipynb",
        "MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py",
    ))
    rapport = poa.analyser(
        index,
        _sources(("MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py",
                  "def aide(): return 1")),
        [_carnet(f"{SERIE}/Carnet.ipynb",
                 "from helpers.genai_helpers import aide")],
    )
    assert rapport["exposes"] == [
        "MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py"]


def test_un_nom_ambigu_ne_resout_pas_vers_toute_l_arborescence():
    """Mesure de PRECISION : l'ancre exacte prime sur le repli par nom.

    Sans la chaine des ancres, la resolution bascule sur le repli, qui est
    CONSERVATEUR : les deux `helper` seraient declares visibles, et
    `SerieB/helper.py` disparaitrait de la liste des orphelins.
    """
    index = poa.Index(_fichiers(
        "MyIA.AI.Notebooks/SerieA/docs/Carnet.ipynb",
        "MyIA.AI.Notebooks/SerieA/helper.py",
        "MyIA.AI.Notebooks/SerieB/helper.py",
    ))
    rapport = poa.analyser(
        index,
        _sources(("MyIA.AI.Notebooks/SerieA/helper.py", "def f(): return 1"),
                 ("MyIA.AI.Notebooks/SerieB/helper.py", "def f(): return 1")),
        [_carnet("MyIA.AI.Notebooks/SerieA/docs/Carnet.ipynb",
                 "from helper import f")],
    )
    assert rapport["exposes"] == ["MyIA.AI.Notebooks/SerieA/helper.py"]
    assert rapport["orphelins_non_couverts"] == [
        "MyIA.AI.Notebooks/SerieB/helper.py"]


def test_un_carnet_illisible_est_signale_comme_tel():
    """Un carnet illisible est RENDE, pas lu comme un carnet vide."""
    index = poa.Index(_fichiers(f"{SERIE}/Carnet.ipynb", f"{SERIE}/Autre.ipynb"))
    rapport = poa.analyser(
        index,
        {},
        [poa.Carnet(f"{SERIE}/Carnet.ipynb", None),
         _carnet(f"{SERIE}/Autre.ipynb", "print(1)")],
    )
    assert rapport["carnets_illisibles"] == [f"{SERIE}/Carnet.ipynb"]
    assert rapport["carnets_lus"] == 1


def test_le_filtre_de_serie_ne_melange_pas_les_series():
    """`--series` restreint l'univers ET les carnets."""
    index = poa.Index(_fichiers(
        f"{SERIE}/Carnet.ipynb", f"{SERIE}/a.py",
        "MyIA.AI.Notebooks/Autre/b.py",
    ), "Serie")
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/a.py", "def f(): return 1")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "import a")],
    )
    assert rapport["serie"] == "Serie"
    assert rapport["modules_univers"] == 1
    assert rapport["orphelins_total"] == 0


# --- 4. la decision ne depend que de ses entrees ----------------------------


def test_le_verdict_ne_depend_pas_de_l_ordre_des_fichiers():
    """Les MEME sources, dans un ordre different, rendent le MEME verdict."""
    fichiers = _fichiers(
        f"{SERIE}/Carnet.ipynb", f"{SERIE}/visible.py", f"{SERIE}/cache.py",
    )
    sources = _sources((f"{SERIE}/visible.py", "def demo(): return 1"),
                       (f"{SERIE}/cache.py", "def f(): return 1"))
    carnets = [_carnet(f"{SERIE}/Carnet.ipynb", "from visible import demo")]
    rapport = poa.analyser(poa.Index(fichiers), sources, carnets)
    rapport_melange = poa.analyser(
        poa.Index(list(reversed(fichiers))), sources, carnets)
    assert rapport == rapport_melange


def test_le_module_ignore_les_sources_quil_analyse_pas():
    """Le contrat de lecture est ferme : une source superflue ne change rien."""
    index = poa.Index(_fichiers(f"{SERIE}/Carnet.ipynb", f"{SERIE}/visible.py"))
    rapport = poa.analyser(
        index,
        _sources((f"{SERIE}/visible.py", "def demo(): return 1")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "from visible import demo")],
    )
    rapport_enplus = poa.analyser(
        index,
        _sources((f"{SERIE}/visible.py", "def demo(): return 1"),
                 ("scripts/outillage/inconnu.py", "import visible")),
        [_carnet(f"{SERIE}/Carnet.ipynb", "from visible import demo")],
    )
    assert rapport == rapport_enplus


def test_le_module_demande_les_sources_des_fichiers_quil_analyse():
    """`sources_requises()` dit a l'organe ce qu'il doit lire."""
    index = poa.Index(_fichiers(
        f"{SERIE}/Carnet.ipynb", f"{SERIE}/visible.py", f"{SERIE}/cache.py",
        f"{SERIE}/tests/test_visible.py", "scripts/outillage/o.py",
        "MyIA.AI.Notebooks/Autre/b.py",
    ))
    # Sans filtre de serie, l'univers couvre TOUTES les series : le
    # module de l'autre serie est analyse, donc son texte est demande.
    assert index.sources_requises() == sorted([
        f"{SERIE}/visible.py", f"{SERIE}/cache.py",
        "MyIA.AI.Notebooks/Autre/b.py",
        f"{SERIE}/tests/test_visible.py", "scripts/outillage/o.py",
    ])


def test_un_module_dont_la_source_manque_n_est_pas_expose():
    """Une source absente est une source VIDE : le module n'invente rien."""
    index = poa.Index(_fichiers(f"{SERIE}/Carnet.ipynb", f"{SERIE}/visible.py"))
    rapport = poa.analyser(
        index,
        {},
        [_carnet(f"{SERIE}/Carnet.ipynb", "from visible import demo")],
    )
    assert rapport["exposes"] == [f"{SERIE}/visible.py"]
    assert rapport["orphelins_total"] == 0


# --- 5. l'organe et le module pur rendent le meme verdict -------------------


def _arbre(tmp_path: Path) -> Path:
    """Un depot synthetique, avec ses fichiers ecrits."""
    racine = tmp_path / "depot"
    (racine / SERIE).mkdir(parents=True, exist_ok=True)
    return racine


def _ecrire(racine: Path, chemin: str, contenu: str) -> None:
    p = racine / chemin
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(contenu, encoding="utf-8")


def _carnet_ia(racine: Path, chemin: str, sources: list[str]) -> None:
    cellules = [
        {"cell_type": "code", "execution_count": 1, "metadata": {},
         "outputs": [], "source": src}
        for src in sources
    ]
    _ecrire(racine, chemin, json.dumps({
        "cells": cellules, "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }))


def test_l_organe_et_le_module_pur_rendent_le_meme_verdict(tmp_path):
    """L'organe lit, le module decide : le rapport de l'organe EST celui du

    module pur. Ce test joue sur un ARBRE SYNTHETIQUE (`tmp_path`), donc
    sans reseau et sans dependre de l'etat du depot.

    Regle 7 (#29128) : le rapport de l'organe porte, en plus du verdict du
    module pur, deux cles qui sont a lui -- `racine` (ce qu'il a lu) et
    `declarations_refusees` (les declarations mal formees, que le module pur
    ne recoit pas). Les declarations honorees sont passees au module pur,
    qui seul les classe.
    """
    racine = _arbre(tmp_path)
    _carnet_ia(racine, f"{SERIE}/Carnet.ipynb", ["import visible"])
    _ecrire(racine, f"{SERIE}/visible.py", "def demo(): return 1")
    _ecrire(racine, f"{SERIE}/cache.py", "def f(): return 1")
    _ecrire(racine, f"{SERIE}/ORPHELINS-DECLARES.yaml",
            "declarations:\n"
            f"  - module: {SERIE}/cache.py\n"
            "    raison: instrument de protocole, resultats publies hors carnet\n"
            f"  - module: {SERIE}/visible.py\n")

    fichiers = cpo._fichiers_suivis(racine)
    index = poa.Index(fichiers, None)
    sources = {chemin: cpo._lire_source(racine, chemin)
               for chemin in index.sources_requises()}
    carnets = [poa.Carnet(chemin, cpo._sources_du_carnet(racine / chemin))
               for chemin in index.carnets]
    honorees, refusees = cpo._declarations(racine, fichiers)
    attendu = poa.analyser(index, sources, carnets, honorees)

    assert list(honorees) == [f"{SERIE}/cache.py"]
    assert len(refusees) == 1, refusees
    assert cpo.analyser(racine) == {"racine": str(racine), **attendu,
                                    "declarations_refusees": refusees}


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
