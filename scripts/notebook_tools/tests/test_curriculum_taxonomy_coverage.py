"""Relevé de couverture des taxonomies contre le catalogue du dépôt (#24995, relecture).

La relecture du corpus est rejouable : `curriculum_taxonomy.py --coverage`
recompte, pour chaque taxonomie, ce qui est déclaré, ce qui est cité et ce que
la portée de la série laisse hors couverture. Le test vérifie les trois écarts
que le relevé doit distinguer, et les invariants qui doivent rester vrais sur
le dépôt : aucun carnet déclaré sans concept, aucune citation vers un carnet
qu'aucune taxonomie du dossier ne déclare.
"""

import contextlib
import io
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from curriculum_taxonomy import main
from curriculum_taxonomy_survey import coverage, notebook_base

ROOT = "MyIA.AI.Notebooks/"


def _concept(concept_id: str, notebook: str, cell_id: str = "cellule") -> dict:
    return {
        "id": concept_id,
        "path": "serie/notion",
        "decimal_path": "1",
        "depth": 0,
        "label_fr": "Notion",
        "label_en": "Notion",
        "definition_fr": "Définition.",
        "definition_en": "Definition.",
        "citations": [{"notebook": notebook, "cell_id": cell_id}],
    }


def _catalogue(*entries: tuple[str, str, str]) -> list[dict]:
    return [
        {"path": path, "serie": serie, "sous_serie_path": sous_serie}
        for path, serie, sous_serie in entries
    ]


def test_notebook_base_drops_the_language_suffix():
    assert notebook_base(ROOT + "Search/Part1/Search-01-StateSpace-CSharp.ipynb") == "Search-01-StateSpace-Python"
    assert notebook_base(ROOT + "Search/Part1/Search-01-StateSpace-Python.ipynb") == "Search-01-StateSpace-Python"
    assert notebook_base(ROOT + "Search/Part1/Search-02b-NetworkX-Python.ipynb") == "Search-02b-NetworkX-Python"


def test_coverage_separates_twins_from_primaries_and_reports_the_three_gaps():
    corpus = {
        "serie-a": {
            "series": "A",
            "notebooks": [ROOT + "A/A-01-Python.ipynb", ROOT + "A/A-02-Python.ipynb"],
            "concepts": [_concept("c1", ROOT + "A/A-01-Python.ipynb")],
        },
        "serie-b": {
            "series": "B",
            "notebooks": [ROOT + "B/B-01-Python.ipynb"],
            "concepts": [_concept("c2", ROOT + "A/A-01-Python.ipynb")],
        },
    }
    catalogue = _catalogue(
        (ROOT + "A/A-01-Python.ipynb", "A", "A"),
        (ROOT + "A/A-01-CSharp.ipynb", "A", "A"),
        (ROOT + "A/A-02-Python.ipynb", "A", "A"),
        (ROOT + "A/A-03-Autre.ipynb", "A", "A"),
        (ROOT + "B/B-01-Python.ipynb", "B", "B"),
    )
    report = coverage(corpus, catalogue)
    entries = {entry["taxonomy"]: entry for entry in report["taxonomies"]}

    a = entries["serie-a"]
    # A-02 est déclaré sans concept : c'est un écart de rattachement.
    assert a["declared_without_citation"] == [ROOT + "A/A-02-Python.ipynb"]
    # A-01-CSharp est le jumeau d'un carnet couvert, A-03 un carnet primaire.
    assert a["scope_twins"] == [ROOT + "A/A-01-CSharp.ipynb"]
    assert a["scope_primaries"] == [ROOT + "A/A-03-Autre.ipynb"]
    assert a["scope"] == 4
    assert a["declared"] == 2

    b = entries["serie-b"]
    # B cite un carnet d'une autre taxonomie : autorisé s'il y est déclaré.
    assert b["cited_outside"] == [ROOT + "A/A-01-Python.ipynb"]
    assert b["cited_undeclared_anywhere"] == []


def test_coverage_reports_a_citation_to_a_notebook_declared_nowhere():
    corpus = {
        "serie-a": {
            "series": "A",
            "notebooks": [ROOT + "A/A-01-Python.ipynb"],
            "concepts": [_concept("c1", ROOT + "A/A-01-Python.ipynb"),
                         _concept("c2", ROOT + "Z/Z-99-Python.ipynb")],
        },
    }
    catalogue = _catalogue((ROOT + "A/A-01-Python.ipynb", "A", "A"))
    report = coverage(corpus, catalogue)
    entry = report["taxonomies"][0]
    assert entry["cited_undeclared_anywhere"] == [ROOT + "Z/Z-99-Python.ipynb"]


def test_the_repository_keeps_its_coverage_invariants():
    """Sur le dépôt : aucun carnet déclaré sans concept, aucune citation hors dossier."""
    report = json.loads(_cli_coverage_json())
    assert report["coverage"]["taxonomies"]
    for entry in report["coverage"]["taxonomies"]:
        assert entry["declared_without_citation"] == [], entry["taxonomy"]
        assert entry["cited_undeclared_anywhere"] == [], entry["taxonomy"]


def _cli_coverage_json() -> str:
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        assert main(["--coverage", "--json"]) == 0
    return buffer.getvalue()
