"""Tests du patch chirurgical des tableaux ``source`` (`notebook_source_patch.py`).

Le contrat est triple :

- seul un litteral MODIFIE du tableau ``source`` d'une cellule markdown est
  reecrit ; tout le reste du fichier reste byte-identique (mise en forme,
  echappements, ordre des cles) ;
- les cellules de CODE ne sont jamais donnees a la transformation : leurs
  sorties, ``execution_count``, identifiants et metadonnees ne bougent pas ;
- le module est PUR : ni reseau, ni disque, ni horloge, ni journal.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import notebook_source_patch as patch  # noqa: E402


#: Un carnet a la mise en forme volontairement irreguliere : une cle par ligne
#: pour la premiere cellule, tout sur une ligne pour la seconde, un echappement
#: ``\\uXXXX`` et un fichier sans saut de ligne final.
NOTEBOOK = (
    '{\n'
    ' "cells": [\n'
    '  {\n'
    '   "cell_type": "markdown",\n'
    '   "id": "aaaa0001",\n'
    '   "metadata": {},\n'
    '   "source": [\n'
    '    "# 4.1 — titre\\n",\n'
    '    "\\u00e9tude 4.5\\n"\n'
    '   ]\n'
    '  },\n'
    '  {"cell_type": "code", "id": "aaaa0002", "metadata": {}, "source": ["x = \'4.1\'\\n"], '
    '"outputs": [{"output_type": "stream", "name": "stdout", "text": ["4.1\\n"]}], "execution_count": 3}\n'
    ' ],\n'
    ' "metadata": {"coursia": {"id": "nb-0123456789"}},\n'
    ' "nbformat": 4,\n'
    ' "nbformat_minor": 5\n'
    '}'
)


def _reindex(source: str, number: int) -> tuple[str, int]:
    """Remplace l'index 4.1 par CV-01 et rend le numero de cellule."""
    return source.replace("4.1", "CV-01"), number


def test_only_the_changed_literal_is_rewritten():
    out, results = patch.rewrite_sources(NOTEBOOK, _reindex)
    assert results == [0]
    # le litteral modifie est reecrit, le voisin non modifie survit octet pour octet :
    assert '"# CV-01 — titre\\n"' in out
    assert '"\\u00e9tude 4.5\\n"' in out
    # la cellule de code, sa sortie et son compteur ne bougent pas :
    assert '"x = \'4.1\'\\n"' in out
    assert '"text": ["4.1\\n"]' in out
    assert '"execution_count": 3' in out
    # la mise en forme du fichier ne bouge pas : aucune ligne ajoutee ni retiree :
    assert out.count("\n") == NOTEBOOK.count("\n")
    assert not out.endswith("\n")
    # un seul litteral differencie les deux textes :
    assert out.replace('"# CV-01 — titre\\n"', '"# 4.1 — titre\\n"') == NOTEBOOK


def test_unchanged_source_produces_no_patch():
    out, results = patch.rewrite_sources(NOTEBOOK, lambda source, number: (source, number))
    assert out == NOTEBOOK
    assert results == []


def test_escape_style_of_the_file_is_kept():
    """Un litteral reecrit garde l'echappement de son voisinage du fichier."""
    text = '{"cells": [{"cell_type": "markdown", "source": ["\\u00e9tude 4.1\\n"]}]}'
    out, _results = patch.rewrite_sources(text, _reindex)
    assert '"\\u00e9tude CV-01\\n"' in out
    assert "é" not in out


def test_code_cells_are_never_given_to_the_transform():
    seen: list[int] = []

    def transform(source: str, number: int) -> tuple[str, int]:
        seen.append(number)
        return _reindex(source, number)

    patch.rewrite_sources(NOTEBOOK, transform)
    assert seen == [0]


def test_non_list_source_is_skipped():
    text = '{"cells": [{"cell_type": "markdown", "source": "une chaine 4.1"}]}'
    out, results = patch.rewrite_sources(text, _reindex)
    assert out == text
    assert results == []


def test_line_endings_of_the_original_split_are_kept():
    text = (
        '{"cells": [{"cell_type": "markdown", "source": ['
        '"premiere ligne 4.1\\n", "\\n", "derniere ligne 4.1"]}]}'
    )
    out, _results = patch.rewrite_sources(text, _reindex)
    assert '"premiere ligne CV-01\\n", "\\n", "derniere ligne CV-01"' in out


def test_source_spans_report_every_cell():
    spans = patch.notebook_source_spans(NOTEBOOK)
    assert [number for number, _type, _source in spans] == [0, 1]
    assert [cell_type for _number, cell_type, _source in spans] == ["markdown", "code"]
    for _number, _type, source in spans:
        assert source is not None
        assert NOTEBOOK[source[0]] == "["


def test_split_like_keeps_the_original_line_endings():
    assert patch.split_like("a\nb\nc", ["x\n", "y\n", "z"]) == ["a\n", "b\n", "c"]
    assert patch.split_like("a\nb", ["x", "y"]) == ["a", "b"]
    assert patch.split_like("a", ["x", "y", "z"]) == ["a", "", ""]


def test_patch_array_refuses_a_length_mismatch():
    array = '["a\\n", "b\\n"]'
    try:
        patch.patch_array(array, ["a\n"], ["A\n"])
    except ValueError as error:
        assert "2 litteraux pour 1 lignes" in str(error)
    else:
        raise AssertionError("un desaccord de longueur doit etre refuse")


def test_module_is_pure():
    """Ni reseau, ni disque, ni horloge, ni journal : prouve sur l'arbre syntaxique."""
    tree = ast.parse(Path(patch.__file__).read_text(encoding="utf-8"))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            roots.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            roots.add((node.module or "").split(".")[0])
    assert roots <= {"__future__", "json", "typing"}, roots
