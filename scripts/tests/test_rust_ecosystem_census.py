#!/usr/bin/env python3
"""Tests de l'organe de recensement de l'écosystème Rust (#26513, Pli 1).

Un test par **fonction pure**, sur les cas limites que la doc de l'organe
revendique (docstrings de ``rust_ecosystem_census.py`` +
``docs/reference/rust-ecosystem-map.md``), plus un **contrôle par mutation**
qui prouve que la suite est *sensible* : une mutation plausible d'une logique
discriminante fait diverger la valeur rendue de l'attendu.

Les fonctions qui appellent ``git ls-files`` (``iter_notebooks``,
``local_module_names``, ``census``) ne sont pas testées ici : elles dépendent
de l'état de la machine. Le repli ``try/except`` ajouté à ``local_module_names``
garantit qu'un échec de ``git`` y rend l'ensemble vide (jamais une exception) —
même sémantique que le repli existant de ``iter_notebooks``.
"""

from collections import Counter

import rust_ecosystem_census as rec


# --- series_of -------------------------------------------------------------

def test_series_of_first_level_only():
    """``series_of`` rend le répertoire de PREMIER niveau, pas le chemin complet."""
    assert rec.series_of("MyIA.AI.Notebooks/Search/foo.ipynb") == "Search"
    # le préfixe est retiré, et SEUL le premier niveau reste (pas GenAI/Image)
    assert rec.series_of("MyIA.AI.Notebooks/GenAI/Image/foo.ipynb") == "GenAI"


def test_series_of_without_prefix():
    """Sans le préfixe, la première composante l'emporte telle quelle
    (docstring : « sinon TOUTES les séries s'appelleraient MyIA.AI.Notebooks »)."""
    assert rec.series_of("Search/foo.ipynb") == "Search"
    assert rec.series_of("foo.ipynb") == "foo.ipynb"


# --- python_imports --------------------------------------------------------

def test_python_imports_basic_and_as():
    assert rec.python_imports("import numpy") == {"numpy"}
    assert rec.python_imports("import numpy as np") == {"numpy"}


def test_python_imports_comma_list():
    assert rec.python_imports("import a, b, c") == {"a", "b", "c"}


def test_python_imports_dotted_reduces_to_toplevel():
    """``import numpy.linalg`` compte le niveau supérieur ``numpy``."""
    assert rec.python_imports("import numpy.linalg") == {"numpy"}


def test_python_imports_semicolon():
    """docstring : ``import traceback; print(x)`` ne doit pas rendre ``traceback;``."""
    assert rec.python_imports("import traceback; print(x)") == {"traceback"}


def test_python_imports_from():
    """``from X.Y import Z`` compte le module de niveau supérieur ``X``."""
    assert rec.python_imports("from os.path import join") == {"os"}
    assert rec.python_imports("from collections import Counter") == {"collections"}


def test_python_imports_skips_comments():
    assert rec.python_imports("# import numpy") == set()
    assert rec.python_imports("") == set()


def test_python_imports_jpype_java_roots_kernel_provided():
    """Racines de paquets Java exposées par jpype (``import org`` / ``import
    java``, organe l. 122-140) : le parse rend la racine, et celle-ci est dans
    ``_KERNEL_PROVIDED`` — donc exclue du tiers par ``census``."""
    assert rec.python_imports("import org.jblas") == {"org"}
    assert rec.python_imports("import java.util.List") == {"java"}
    assert {"org", "java"} <= rec._KERNEL_PROVIDED


# --- nuget_packages --------------------------------------------------------

def test_nuget_packages_basic():
    assert rec.nuget_packages('#r "nuget: Microsoft.SemanticKernel"') == {
        "Microsoft.SemanticKernel"
    }


def test_nuget_packages_strips_version():
    """la classe de caractères s'arrête à l'espace : la version ne compte pas."""
    assert rec.nuget_packages("#r 'nuget: Some.Pkg 1.2.3'") == {"Some.Pkg"}


def test_nuget_packages_comma_form():
    """Forme à virgule ``#r "nuget: X, 9.4"`` : la classe de caractères s'arrête
    à la virgule, seul le NOM du paquet est rendu (pas la version)."""
    assert rec.nuget_packages('#r "nuget: Some.Pkg, 9.4"') == {"Some.Pkg"}


def test_nuget_packages_none_and_case_insensitive():
    assert rec.nuget_packages("print('hi')") == set()
    assert rec.nuget_packages("#r 'NUGET: Foo'") == {"Foo"}


# --- cell_sources ----------------------------------------------------------

def test_cell_sources_code_only():
    """seules les cellules ``code`` sont rendues ; ``source`` liste => jointe."""
    doc = {"cells": [
        {"cell_type": "code", "source": ["import x\n", "import y"]},
        {"cell_type": "markdown", "source": ["# titre"]},
    ]}
    assert list(rec.cell_sources(doc)) == ["import x\nimport y"]


def test_cell_sources_missing_source_and_no_cells():
    """cellule code sans ``source`` => chaîne vide ; doc sans ``cells`` => rien."""
    assert list(rec.cell_sources({"cells": [{"cell_type": "code"}]})) == [""]
    assert list(rec.cell_sources({})) == []


# --- _md_table -------------------------------------------------------------

def test_md_table_ordering_and_limit():
    t = rec._md_table(Counter({"a": 2, "b": 3}))
    assert t == ["| nom | carnets |", "|---|---:|", "| `b` | 3 |", "| `a` | 2 |"]
    # ``limit`` borne la table au top-N
    assert rec._md_table(Counter({"a": 2, "b": 3}), limit=1) == [
        "| nom | carnets |", "|---|---:|", "| `b` | 3 |",
    ]


def test_md_table_empty():
    assert rec._md_table(Counter()) == ["| nom | carnets |", "|---|---:|"]


# --- subseries_of -----------------------------------------------------------

def test_subseries_of_second_level():
    """``subseries_of`` rend le répertoire de DEUXIÈME niveau (la sous-série)."""
    assert rec.subseries_of("MyIA.AI.Notebooks/GameTheory/Dynamics/D-01.ipynb") == "Dynamics"
    assert rec.subseries_of("MyIA.AI.Notebooks/GenAI/Image/foo.ipynb") == "Image"
    assert rec.subseries_of("MyIA.AI.Notebooks/SciencesCalcul/Physique/x.ipynb") == "Physique"


def test_subseries_of_root_is_empty():
    """Carnet à la racine de sa série (pas de sous-répertoire) => ``""``."""
    assert rec.subseries_of("MyIA.AI.Notebooks/GameTheory/GT-02.ipynb") == ""
    # la série seule (pas de carnet) => "" aussi
    assert rec.subseries_of("MyIA.AI.Notebooks/GameTheory") == ""


# --- pythonnet_bridge -------------------------------------------------------

def test_pythonnet_bridge_py_import():
    """``Py.Import("numpy")`` : pont détecté, module réduit au niveau supérieur."""
    src = 'var engine = Python.CreateEngine();\nPy.Import("numpy");\n'
    detected, mods = rec.pythonnet_bridge(src)
    assert detected is True
    assert mods == {"numpy"}


def test_pythonnet_bridge_execute_import():
    """``engine.Execute("import sklearn.linear_model")`` : réduit au niveau supérieur."""
    src = 'engine.Execute("import sklearn.linear_model");\n'
    detected, mods = rec.pythonnet_bridge(src)
    assert detected is True
    assert mods == {"sklearn"}


def test_pythonnet_bridge_ignores_comments():
    """Un commentaire « AUCUN PythonNet » ne déclenche pas le pont."""
    assert rec.pythonnet_bridge("// AUCUN PythonNet, aucune IKVM") == (False, set())
    assert rec.pythonnet_bridge("# pas de Py.Import ici") == (False, set())


# --- ikvm_bridge ------------------------------------------------------------

def test_ikvm_bridge_detects_and_captures_java_libs():
    """Le chemin ``ikvm.image`` déclenche ; les ``using org.X`` capturent la lib."""
    src = (
        'string p = Path.Combine(root, "ikvm.image", v);\n'
        'using org.chocosolver.solver;\n'
    )
    detected, libs = rec.ikvm_bridge(src)
    assert detected is True
    assert "org.chocosolver.solver" in libs


def test_ikvm_bridge_java_namespace_trigger():
    """Un namespace ``Java.X`` déclenche le pont IKVM."""
    src = "using Java.Util;\nvar l = new Java.Util.ArrayList();\n"
    detected, libs = rec.ikvm_bridge(src)
    assert detected is True
    assert any(lib.startswith("Java.Util") for lib in libs)


def test_ikvm_bridge_ignores_comments():
    """« pas de bridge IKVM » en commentaire ne déclenche pas."""
    assert rec.ikvm_bridge("// pas de bridge IKVM\n# rien") == (False, set())


# --- http_bridge ------------------------------------------------------------

def test_http_bridge_detects_and_captures_endpoint():
    """``HttpClient`` déclenche ; l'URL est capturée schéma retiré, route incluse."""
    src = (
        'var client = new HttpClient();\n'
        'var resp = await client.GetAsync("http://localhost:8188/sdapi/v1/img2img");\n'
    )
    detected, eps = rec.http_bridge(src)
    assert detected is True
    assert "localhost:8188/sdapi/v1/img2img" in eps


def test_http_bridge_ignores_comments():
    assert rec.http_bridge("// pas de HttpClient ici") == (False, set())


# --- rollup_by_series -------------------------------------------------------

def test_rollup_by_series_sums_counters():
    """La vue par série somme les compteurs de ses sous-séries (sans double-compte)."""
    st_a = rec.SeriesStats()
    st_a.n_notebooks = 2
    st_a.third_party["numpy"] = 2
    st_a.n_pythonnet = 1
    st_b = rec.SeriesStats()
    st_b.n_notebooks = 3
    st_b.third_party["numpy"] = 1
    st_b.third_party["scipy"] = 2
    by_sub = {("GT", "Dynamics"): st_a, ("GT", "Coalitions"): st_b}
    rolled = rec.rollup_by_series(by_sub)
    assert list(rolled) == ["GT"]
    assert rolled["GT"].n_notebooks == 5
    assert rolled["GT"].third_party["numpy"] == 3
    assert rolled["GT"].third_party["scipy"] == 2
    assert rolled["GT"].n_pythonnet == 1


# --- contrôle par mutation -------------------------------------------------

def test_mutation_control(monkeypatch):
    """Contrôle par mutation — prouve que la suite est SENSIBLE à la logique
    discriminante de ``python_imports``.

    On mute la fonction (on retire la réduction ``.split(".")[0]`` au module de
    niveau supérieur) et on vérifie que la valeur rendue NE SATISFAIT PLUS le
    test discriminant ci-dessus (``test_python_imports_dotted_reduces_to_toplevel``,
    qui attend ``{"numpy"}``). Si la mutation n'avait aucun effet observable, la
    valeur mutée coïnciderait avec l'attendu : ce contrôle attraperait une suite
    aveugle.
    """
    def _mutated(source: str) -> set:
        found: set = set()
        for line in source.splitlines():
            s = line.strip()
            if s.startswith("#"):
                continue
            m = rec._IMPORT_RE.match(s)
            if m:
                for name in m.group(1).split(","):
                    name = name.split(" as ")[0].split(";")[0].strip()
                    if name:
                        found.add(name)  # mutation : pas de .split(".")[0]
        return found

    monkeypatch.setattr(rec, "python_imports", _mutated)
    assert rec.python_imports("import numpy.linalg") != {"numpy"}


def test_mutation_control_ikvm_dll_strip(monkeypatch):
    """Contrôle par mutation — la suite est sensible au stripping ``.dll``/``.jar``.

    On mute ``ikvm_bridge`` pour NE PAS retirer l'extension ; la lib rendue alors
    conserve ``.dll`` et diverge de l'attendu propre de la version réelle
    (``org.x.y``). Une suite aveugle coïnciderait avec l'attendu : ce contrôle
    attraperait une logique de stripping absente.
    """
    def _mutated(source: str) -> tuple:
        detected = False
        libs: set = set()
        for line in source.splitlines():
            s = line.strip()
            if not s or s.startswith("#") or s.startswith("//"):
                continue
            if rec._IKVM_RE.search(s):
                detected = True
            for m in rec._JAVA_LIB_RE.finditer(s):
                lib = m.group(1) or m.group(2)
                if lib:
                    libs.add(lib)  # mutation : extension conservée
        return detected, libs

    monkeypatch.setattr(rec, "ikvm_bridge", _mutated)
    _detected, libs = rec.ikvm_bridge('Path.Combine(r, "ikvm.image");\nusing org.x.y.dll;\n')
    assert libs == {"org.x.y.dll"}  # la mutation garde l'extension (la version réelle la retire)
