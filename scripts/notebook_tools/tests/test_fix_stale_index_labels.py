"""Tests de l'organe de reecriture des index affiches (`fix_stale_index_labels.py`).

Le contrat verifie ici est quadruple :

- la **source de verite** est le REGISTRE des renommages : la table
  ``ancien index -> index canonique`` n'est jamais ecrite a la main dans
  l'organe, et un ancien index **ambigu** (deux index canoniques differents)
  est retire du dictionnaire plutot que devine ;
- les **surfaces** structurees (titre, libelle de lien, cellule de table,
  etiquette en gras, ancre) sont reecrites, la **prose** est optionnelle ;
- les **zones protegees** (code en ligne, bloc de code, cible de lien,
  commentaire HTML) ne bougent jamais ;
- l'ecriture d'un carnet est **chirurgicale** : les cellules de code, leurs
  sorties et le reste du JSON restent byte-identiques.
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import reparation.fix_stale_index_labels as fix  # noqa: E402
import stale_index_surfaces as surfaces  # noqa: E402


def _context(mapping=None, surfaces=None, keep=()):
    mapping = mapping or {"4.1": "CV-01", "4.5b": "CV-05b"}
    return fix.Context(
        mapping=mapping,
        pattern=fix.build_pattern(mapping),
        surfaces=frozenset(surfaces or fix.SURFACES_DEFAULT),
        keep=tuple(keep),
        renamed_targets=frozenset({"CV-01-Conv-Python.ipynb"}),
    )


def _pairs(*rows):
    return [fix.Pair(old, new, "test.tsv") for old, new in rows]


# --- registre et famille ---------------------------------------------------


def test_family_mapping_reads_the_ledger():
    pairs = _pairs(
        ("MyIA.AI.Notebooks/ML/Vision/04/4.1-A.ipynb", "MyIA.AI.Notebooks/ML/Vision/CV-01-A.ipynb"),
        ("MyIA.AI.Notebooks/ML/Vision/04/4.5b-B.ipynb", "MyIA.AI.Notebooks/ML/Vision/CV-05b-B.ipynb"),
        ("MyIA.AI.Notebooks/ML/Other/04/4.1-C.ipynb", "MyIA.AI.Notebooks/ML/Other/CV-01-C.ipynb"),
    )
    mapping, ambiguous = fix.family_mapping(pairs, ["MyIA.AI.Notebooks/ML/Vision"])
    assert mapping == {"4.1": "CV-01", "4.5b": "CV-05b"}
    assert ambiguous == []


def test_family_prefix_is_a_folder_boundary():
    """``A/Vision`` ne contient pas ``A/VisionX``."""
    pairs = _pairs(
        ("MyIA.AI.Notebooks/ML/VisionX/4.1-A.ipynb", "MyIA.AI.Notebooks/ML/VisionX/CV-01-A.ipynb"),
        ("MyIA.AI.Notebooks/ML/Vision/4.5b-B.ipynb", "MyIA.AI.Notebooks/ML/Vision/CV-05b-B.ipynb"),
    )
    mapping, ambiguous = fix.family_mapping(pairs, ["MyIA.AI.Notebooks/ML/Vision"])
    assert mapping == {"4.5b": "CV-05b"}
    assert ambiguous == []


def test_ambiguous_old_index_is_dropped():
    pairs = _pairs(
        ("MyIA.AI.Notebooks/ML/Vision/4.1-A.ipynb", "MyIA.AI.Notebooks/ML/Vision/CV-01-A.ipynb"),
        ("MyIA.AI.Notebooks/ML/Vision/4.1-B.ipynb", "MyIA.AI.Notebooks/ML/Vision/CV-02-B.ipynb"),
    )
    mapping, ambiguous = fix.family_mapping(pairs, ["MyIA.AI.Notebooks/ML/Vision"])
    assert mapping == {}
    assert ambiguous == ["4.1"]


def test_ledger_pairs_ignores_a_foreign_header():
    directory = Path(__file__).resolve().parents[1] / "_fixtures_ledger"
    directory.mkdir(exist_ok=True)
    try:
        (directory / "a.tsv").write_text(
            "ancien\tnouveau\tdate\n"
            "MyIA.AI.Notebooks/ML/Vision/4.1-A.ipynb\tMyIA.AI.Notebooks/ML/Vision/CV-01-A.ipynb\t2026-12-29\n",
            encoding="utf-8",
        )
        (directory / "b.tsv").write_text("avant\tapres\nx\ty\n", encoding="utf-8")
        pairs = fix.ledger_pairs(directory)
        assert len(pairs) == 1
        assert pairs[0].new.endswith("CV-01-A.ipynb")
    finally:
        for item in directory.glob("*"):
            item.unlink()
        directory.rmdir()


# --- motif et surfaces -----------------------------------------------------


def test_pattern_boundaries():
    context = _context()
    for text in ["4.1", "le 4.1 et 4.5b", "4.1)"]:
        assert context.pattern.search(text)
    for text in ["4.1.1", "4.5c", "x4.1", "4.1-A.ipynb", "14.1"]:
        assert not context.pattern.search(text), text


def test_structured_surfaces_are_rewritten():
    context = _context()
    new_text, changes, _ = fix.rewrite_text(
        "# 4.1 — titre\n"
        "| 4.1 | [x](CV-01-Conv-Python.ipynb) |\n"
        "**4.1** — [4.1 — carnet](CV-01-Conv-Python.ipynb)\n",
        context,
    )
    assert new_text.startswith("# CV-01 — titre")
    assert "| CV-01 |" in new_text
    assert "**CV-01** — [CV-01 — carnet]" in new_text
    assert {change.surface for change in changes} == {"heading", "cell", "link", "bold"}


def test_prose_is_optional():
    text = "le carnet 4.1 a ete mesure\n"
    strict, changes, _ = fix.rewrite_text(text, _context())
    assert not changes
    assert strict == text
    loose, changes, _ = fix.rewrite_text(text, _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"}))
    assert loose == "le carnet CV-01 a ete mesure\n"


def test_protected_zones_are_untouched():
    context = _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"})
    text = (
        "le code `4.1` reste\n"
        "```\n4.1\n```\n"
        "<!-- 4.1 -->\n"
        "[4.1](4.1-Ancien.ipynb)\n"
    )
    new_text, changes, _ = fix.rewrite_text(text, context)
    assert new_text == text
    assert not changes


def testhtml_comment_spans_recognise_the_tolerated_closing():
    """La fermeture ``--!>`` (etat « comment end bang » de HTML) ferme aussi."""
    assert surfaces.html_comment_spans("a <!-- x --!> b") == [(2, 13)]
    assert surfaces.html_comment_spans("a <!-- x --> b") == [(2, 12)]
    assert surfaces.html_comment_spans("<!-- 4.1 --> x <!-- 4.5b -->") == [(0, 12), (15, 28)]
    assert surfaces.html_comment_spans("sans commentaire") == []


def test_html_comment_is_protected_whatever_its_closing():
    """Le contenu d'un commentaire HTML n'est jamais reecrit, hors ou apres lui oui."""
    context = _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"})
    for closing in ("-->", "--!>"):
        text = "<!-- le carnet 4.1 %s puis le carnet 4.1\n" % closing
        new_text, changes, _ = fix.rewrite_text(text, context)
        assert new_text == "<!-- le carnet 4.1 %s puis le carnet CV-01\n" % closing
        assert len(changes) == 1


def test_unclosed_html_comment_protects_the_rest_of_the_line():
    """Un commentaire ouvert protege jusqu'a la fin de la ligne."""
    context = _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"})
    text = "# 4.1\n<!-- commentaire ouvert : le carnet 4.1\nle carnet 4.1\n"
    new_text, _changes, _slugs = fix.rewrite_text(text, context)
    assert new_text == "# CV-01\n<!-- commentaire ouvert : le carnet 4.1\nle carnet CV-01\n"


def test_keep_fragment_protects_its_occurrence():
    context = _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"}, keep=("la version 4.1 du modele",))
    text = "la version 4.1 du modele et le carnet 4.1\n"
    new_text, _changes, _slugs = fix.rewrite_text(text, context)
    assert new_text == "la version 4.1 du modele et le carnet CV-01\n"


def test_anchor_is_rewritten_with_its_heading():
    context = _context()
    text = "### Autour de 4.1\n\nvoir [Autour de 4.1](#autour-de-41)\n"
    new_text, changes, slugs = fix.rewrite_text(text, context)
    slug_map = fix.build_slug_map(slugs)
    assert slug_map == {"autour-de-41": "autour-de-cv-01"}
    final, anchor_changes, _slugs = fix.rewrite_text(
        text, context, slug_map=slug_map
    )
    assert "#autour-de-cv-01" in final
    assert "#autour-de-41" not in final
    assert any(change.surface == "anchor" for change in anchor_changes)
    # le libelle du lien porte l'index reecrit
    assert "[Autour de CV-01](#autour-de-cv-01)" in final


def test_anchor_never_touches_a_fenced_block():
    """Le contenu d'un bloc de code est une donnee, pas un lien."""
    context = _context()
    text = "### Autour de 4.1\n\n```\n#autour-de-41\n```\n"
    _new_text, _changes, slugs = fix.rewrite_text(text, context)
    slug_map = fix.build_slug_map(slugs)
    final, _changes, _slugs = fix.rewrite_text(text, context, slug_map=slug_map)
    assert "```\n#autour-de-41\n```" in final


def test_anchor_never_touches_inline_code_or_a_url():
    """Le code en ligne et le fragment d'une URL sont des donnees."""
    context = _context()
    text = (
        "### Autour de 4.1\n\n"
        "`#autour-de-41`\n\n"
        "https://exemple.org/x#autour-de-41\n"
    )
    _new_text, _changes, slugs = fix.rewrite_text(text, context)
    slug_map = fix.build_slug_map(slugs)
    final, _changes, _slugs = fix.rewrite_text(text, context, slug_map=slug_map)
    assert "`#autour-de-41`" in final
    assert "https://exemple.org/x#autour-de-41" in final


def test_fence_closing_respects_the_character_and_the_length():
    """Une fence ``` ne se ferme pas sur ~~~ ni sur une fence plus courte."""
    context = _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"})
    text = "```\n4.1\n~~~\n4.1\n```\n"
    new_text, changes, _slugs = fix.rewrite_text(text, context)
    assert new_text == text
    assert not changes
    # une fence plus courte que l'ouverture ne la ferme pas
    text = "````\n4.1\n```\n4.1\n````\n"
    new_text, _changes, _slugs = fix.rewrite_text(text, context)
    assert new_text == text


# --- carnets ----------------------------------------------------------------


def _notebook() -> dict:
    return {
        "cells": [
            {
                "cell_type": "markdown",
                "id": "aaaa0001",
                "metadata": {},
                "source": ["# 4.1 — titre\n", "\n", "le carnet 4.1 est ici\n"],
            },
            {
                "cell_type": "code",
                "id": "aaaa0002",
                "metadata": {},
                "source": ["x = '4.1'\n"],
                "outputs": [{"output_type": "stream", "name": "stdout", "text": ["4.1\n"]}],
                "execution_count": 3,
            },
        ],
        "metadata": {"coursia": {"id": "nb-0123456789"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _notebook_context():
    """Le contexte du carnet : surfaces structurees + prose (mode `--prose`)."""
    return _context(surfaces=set(fix.SURFACES_DEFAULT) | {"prose"})


def test_notebook_rewrite_is_surgical():
    text = json.dumps(_notebook(), ensure_ascii=False, indent=1) + "\n"
    new_text, changes, _ = fix.rewrite_notebook(text, _notebook_context())
    old = json.loads(text)
    new = json.loads(new_text)
    assert new["cells"][0]["source"] == ["# CV-01 — titre\n", "\n", "le carnet CV-01 est ici\n"]
    assert new["cells"][1] == old["cells"][1]
    assert new["metadata"] == old["metadata"]
    assert changes
    # le reste du JSON (hors tableau source de la cellule markdown) est intact :
    # l'ancien index ne survit que dans la chaine de code et la sortie
    assert new_text != text
    code_literal = "x = '4.1'"
    output_literal = '"4.1\\n"'
    assert code_literal in new_text
    assert output_literal in new_text
    assert "4.1" not in new_text.replace(code_literal, "").replace(output_literal, "")


def test_notebook_code_cell_is_never_touched():
    text = json.dumps(_notebook(), ensure_ascii=False, indent=1) + "\n"
    new_text, _changes, _slugs = fix.rewrite_notebook(text, _notebook_context())
    assert "x = '4.1'" in new_text


def test_notebook_code_cell_is_never_touched_by_the_anchor_pass():
    """La passe des ancres ne touche pas une cellule de CODE (re-execution due)."""
    notebook = _notebook()
    notebook["cells"][0]["source"] = [
        "### Autour de 4.1\n",
        "\n",
        "voir [Autour de 4.1](#autour-de-41)\n",
    ]
    notebook["cells"][1]["source"] = ["x = '#autour-de-41'\n"]
    text = json.dumps(notebook, ensure_ascii=False, indent=1) + "\n"
    _new_text, _changes, slugs = fix.rewrite_notebook(text, _notebook_context())
    slug_map = fix.build_slug_map(slugs)
    assert slug_map == {"autour-de-41": "autour-de-cv-01"}
    final, _changes, _slugs = fix.rewrite_notebook(
        text, _notebook_context(), slug_map=slug_map
    )
    old = json.loads(text)
    new = json.loads(final)
    assert new["cells"][1] == old["cells"][1]
    assert "x = '#autour-de-41'" in final
    assert "#autour-de-cv-01" in final


def test_notebook_without_markdown_change_is_identical():
    notebook = _notebook()
    notebook["cells"][0]["source"] = ["# titre\n"]
    text = json.dumps(notebook, ensure_ascii=False, indent=1) + "\n"
    new_text, changes, _ = fix.rewrite_notebook(text, _notebook_context())
    assert new_text == text
    assert not changes


def test_cell_ids_and_outputs_survive_a_real_file(tmp_path: Path):
    notebook = _notebook()
    path = tmp_path / "CV-01-Test.ipynb"
    path.write_text(json.dumps(notebook, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    new_text, _changes, _slugs = fix.rewrite_notebook(path.read_text(encoding="utf-8"), _notebook_context())
    path.write_text(new_text, encoding="utf-8", newline="")
    reread = json.loads(path.read_text(encoding="utf-8"))
    assert reread["cells"][0]["id"] == "aaaa0001"
    assert reread["cells"][1]["outputs"][0]["text"] == ["4.1\n"]
    assert reread["cells"][1]["execution_count"] == 3


def test_surfaces_module_is_pure():
    """Ni reseau, ni disque, ni horloge, ni journal : prouve sur l'arbre syntaxique."""
    tree = ast.parse(Path(surfaces.__file__).read_text(encoding="utf-8"))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            roots.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            roots.add((node.module or "").split(".")[0])
    assert roots <= {"__future__", "re", "dataclasses", "pathlib", "typing"}, roots
