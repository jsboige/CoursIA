"""Durée comparable dans l'export RDF du cursus (#32111, section 1).

`cursus:estimatedDuration` reste le libellé français (`rdf:langString`) ; la
même durée est portée en minutes entières par
`cursus:estimatedDurationMinutes` (`xsd:integer`) pour qu'un `ORDER BY` ou un
filtre compare des nombres. Les formes SHACL lient les deux propriétés
(`sh:xone`, #33370) : un carnet porte le libellé et les minutes, ou ni l'un ni
l'autre ; le TTL committé comme le graphe généré les portent ensemble.
"""

import json
import sys
from pathlib import Path

import pytest
from rdflib import DCTERMS, RDF, RDFS, Graph, Literal
from rdflib.namespace import SH, XSD

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from generate_curriculum_rdf import (
    DEFAULT_SHAPES,
    VOCAB,
    build_graph,
    build_taxonomy_graph,
    duration_minutes,
    validate_graph,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
CATALOGUE = REPO_ROOT / "COURSE_CATALOG.generated.json"
TAXONOMY_DIR = REPO_ROOT / "docs" / "curriculum" / "taxonomy"
COMMITTED_EXPORT = REPO_ROOT / "CURRICULUM.generated.ttl"

ORDER_BY_MINUTES = f"""
    PREFIX cursus: <{VOCAB}>
    SELECT ?minutes WHERE {{ ?notebook cursus:estimatedDurationMinutes ?minutes }}
    ORDER BY ?minutes
"""
ORDER_BY_LABEL = f"""
    PREFIX cursus: <{VOCAB}>
    SELECT ?label WHERE {{ ?notebook cursus:estimatedDuration ?label }}
    ORDER BY ?label
"""


def _real_catalogue() -> list[dict]:
    return json.loads(CATALOGUE.read_text(encoding="utf-8"))


def _notebooks_by_path(graph: Graph) -> dict[str, object]:
    return {
        str(graph.value(notebook, DCTERMS.identifier)): notebook
        for notebook in graph.subjects(RDF.type, VOCAB.Notebook)
    }


def _one_notebook(duration: str = "45min") -> tuple[Graph, object]:
    graph = build_graph([
        {"path": "A/B.ipynb", "title": "B", "serie": "A", "duree_estimee": duration},
    ])
    return graph, next(graph.subjects(RDF.type, VOCAB.Notebook))


# --- Conversion du libellé en minutes ------------------------------------------


@pytest.mark.parametrize("label, expected", [
    ("5min", 5), ("15min", 15), ("30min", 30), ("45min", 45),
    ("1h", 60), ("1h30", 90),
    ("45 min", 45), (" 30 min ", 30),
    ("2h+", 120),  # borne inferieure : le catalogue ne dit pas mieux
])
def test_label_converts_to_minutes(label, expected):
    assert duration_minutes(label) == expected


def test_absent_duration_is_unknown_not_zero():
    assert duration_minutes("") is None
    assert duration_minutes("   ") is None


@pytest.mark.parametrize("label", ["environ 1h", "1h30min", "-15min", "0min", "0h", "long"])
def test_label_outside_the_catalogue_grammar_is_refused(label):
    with pytest.raises(ValueError, match="duree_estimee"):
        duration_minutes(label)


def test_build_graph_names_the_notebook_of_an_unconvertible_duration():
    with pytest.raises(ValueError, match=r"A/B\.ipynb.*duree_estimee.*environ 1h"):
        build_graph([
            {"path": "A/B.ipynb", "title": "B", "serie": "A", "duree_estimee": "environ 1h"},
        ])


# --- Émission dans le graphe ---------------------------------------------------


def test_label_and_minutes_are_emitted_together_or_not_at_all():
    graph = build_graph([
        {"path": "A/long.ipynb", "title": "Long", "serie": "A", "duree_estimee": "1h30"},
        {"path": "A/sans.ipynb", "title": "Sans", "serie": "A"},
        {"path": "A/vide.ipynb", "title": "Vide", "serie": "A", "duree_estimee": "  "},
    ])
    by_path = _notebooks_by_path(graph)
    long = by_path["A/long.ipynb"]
    assert (long, VOCAB.estimatedDuration, Literal("1h30", lang="fr")) in graph
    emitted = list(graph.objects(long, VOCAB.estimatedDurationMinutes))
    assert len(emitted) == 1
    assert emitted[0].datatype == XSD.integer and emitted[0].toPython() == 90
    for path in ("A/sans.ipynb", "A/vide.ipynb"):
        assert not list(graph.objects(by_path[path], VOCAB.estimatedDuration))
        assert not list(graph.objects(by_path[path], VOCAB.estimatedDurationMinutes))


def test_duration_of_a_wrong_type_is_still_refused():
    with pytest.raises(ValueError, match="duree_estimee"):
        build_graph([{"path": "A/B.ipynb", "title": "B", "serie": "A", "duree_estimee": 45}])


# --- Témoins sur le catalogue réel ---------------------------------------------


def test_every_labelled_notebook_of_the_real_catalogue_carries_its_minutes():
    catalogue = _real_catalogue()
    labelled = [entry for entry in catalogue
                if isinstance(entry.get("duree_estimee"), str) and entry["duree_estimee"].strip()]
    assert labelled, "le catalogue réel ne porte plus de durée"

    graph = build_graph(catalogue)
    labels = list(graph.objects(None, VOCAB.estimatedDuration))
    minutes = list(graph.objects(None, VOCAB.estimatedDurationMinutes))
    assert len(labels) == len(labelled)
    assert len(minutes) == len(labelled)

    by_path = _notebooks_by_path(graph)
    for entry in catalogue:
        expected = duration_minutes(entry["duree_estimee"]) if isinstance(
            entry.get("duree_estimee"), str) else None
        emitted = list(graph.objects(by_path[entry["path"]], VOCAB.estimatedDurationMinutes))
        if expected is None:
            assert emitted == [], entry["path"]
        else:
            assert [value.toPython() for value in emitted] == [expected], entry["path"]
            assert all(value.datatype == XSD.integer for value in emitted), entry["path"]


def test_real_catalogue_durations_stay_inside_the_closed_enum():
    """L'énumération de `catalog_analyze.estimate_duration` : rien d'autre au catalogue."""
    values = {entry["duree_estimee"] for entry in _real_catalogue()
              if isinstance(entry.get("duree_estimee"), str) and entry["duree_estimee"]}
    assert values <= {"5min", "15min", "30min", "45min", "1h", "1h30", "2h+"}
    assert {"15min", "1h", "1h30"} <= values, "les formats du constat de #32111 doivent rester couverts"


def test_order_by_minutes_is_numeric_where_the_label_orders_alphabetically():
    """Le constat de #32111 : « 15min » trie avant « 1h » sur le libellé."""
    graph = build_graph([
        {"path": "S/a.ipynb", "title": "A", "serie": "S", "duree_estimee": "15min"},
        {"path": "S/b.ipynb", "title": "B", "serie": "S", "duree_estimee": "1h"},
        {"path": "S/c.ipynb", "title": "C", "serie": "S", "duree_estimee": "45min"},
        {"path": "S/d.ipynb", "title": "D", "serie": "S", "duree_estimee": "1h30"},
    ])
    by_label = [str(row.label) for row in graph.query(ORDER_BY_LABEL)]
    assert by_label == ["15min", "1h", "1h30", "45min"]
    by_minutes = [int(row.minutes) for row in graph.query(ORDER_BY_MINUTES)]
    assert by_minutes == [15, 45, 60, 90]


def test_a_numeric_filter_counts_the_notebooks_longer_than_a_budget():
    """« Plus de 45 minutes » : aucun filtre sur le libellé ne sait l'écrire."""
    catalogue = _real_catalogue()
    graph = build_graph(catalogue)
    query = f"""
        PREFIX cursus: <{VOCAB}>
        SELECT (COUNT(DISTINCT ?notebook) AS ?count) WHERE {{
            ?notebook cursus:estimatedDurationMinutes ?minutes .
            FILTER (?minutes > 45)
        }}
    """
    counted = int(next(iter(graph.query(query)))[0])
    expected = sum(1 for entry in catalogue
                   if isinstance(entry.get("duree_estimee"), str)
                   and (duration_minutes(entry["duree_estimee"]) or 0) > 45)
    assert counted == expected > 0


# --- Les deux organes disent la même durée -------------------------------------


def test_parcours_organ_and_export_agree_on_every_catalogue_duration():
    """`compile_parcours` porte la même conversion, en ligne dans sa fonction.

    Écart attendu et affirmé : pour `2h+`, l'organe des parcours déclare la
    durée inconnue (None) ; l'export émet la borne inférieure 120.
    """
    import generate_parcours

    catalogue = _real_catalogue()
    chosen = {}
    for entry in catalogue:
        value = entry.get("duree_estimee")
        if (isinstance(value, str) and value and value not in chosen
                and entry.get("status") != "BROKEN"):
            chosen[value] = entry
    paths = [entry["path"] for entry in chosen.values()]
    manifest = {"branches": [{"id": "all", "notebooks": paths}]}
    compiled = generate_parcours.compile_parcours(catalogue, manifest, ["all"])
    emitted = {notebook["path"]: notebook["duration_minutes"]
               for group in compiled["groups"] for notebook in group["notebooks"]}

    for value, entry in chosen.items():
        if value == "2h+":
            assert emitted[entry["path"]] is None
        else:
            assert emitted[entry["path"]] == duration_minutes(value), value


# --- Formes SHACL --------------------------------------------------------------


def test_shapes_require_minutes_exactly_when_the_label_is_emitted():
    """#33370 : les deux propriétés vont ensemble (libellé <=> minutes)."""
    graph = build_graph([
        {"path": "A/avec.ipynb", "title": "Avec", "serie": "A", "duree_estimee": "45 min"},
        {"path": "A/sans.ipynb", "title": "Sans", "serie": "A"},
    ])
    conforms, report = validate_graph(graph)
    assert conforms, report

    shapes = Graph().parse(DEFAULT_SHAPES, format="turtle")
    assert shapes.value(VOCAB.NotebookShape, SH.xone) is not None
    constraint = next(shapes.subjects(SH.path, VOCAB.estimatedDurationMinutes))
    assert shapes.value(constraint, SH.maxCount).toPython() == 1
    assert str(shapes.value(constraint, SH.datatype)) == str(XSD.integer)
    assert shapes.value(constraint, SH.minInclusive).toPython() == 1

    # Un libellé sans minutes est non conforme.
    graph, notebook = _one_notebook()
    graph.remove((notebook, VOCAB.estimatedDurationMinutes, None))
    conforms, report = validate_graph(graph)
    assert not conforms
    assert "estimatedDuration" in report

    # Des minutes sans libellé sont non conformes.
    graph, notebook = _one_notebook()
    graph.remove((notebook, VOCAB.estimatedDuration, None))
    conforms, report = validate_graph(graph)
    assert not conforms
    assert "estimatedDuration" in report


def test_label_stays_the_french_reading_of_the_duration():
    shapes = Graph().parse(DEFAULT_SHAPES, format="turtle")
    assert (VOCAB.NotebookShape, RDF.type, SH.NodeShape) in shapes
    durations = [shapes.value(constraint, SH.datatype)
                 for constraint in shapes.objects(VOCAB.NotebookShape, SH.property)
                 if shapes.value(constraint, SH.path) == VOCAB.estimatedDuration]
    assert [str(datatype) for datatype in durations] == [str(RDF.langString)]


def test_shacl_refuses_a_minutes_value_that_is_not_an_integer():
    graph, notebook = _one_notebook()
    graph.remove((notebook, VOCAB.estimatedDurationMinutes, None))
    graph.add((notebook, VOCAB.estimatedDurationMinutes, Literal("45")))
    conforms, report = validate_graph(graph)
    assert not conforms
    assert "estimatedDurationMinutes" in report


def test_shacl_refuses_two_minutes_on_one_notebook():
    graph, notebook = _one_notebook()
    graph.add((notebook, VOCAB.estimatedDurationMinutes, Literal(50, datatype=XSD.integer)))
    conforms, report = validate_graph(graph)
    assert not conforms
    assert "estimatedDurationMinutes" in report


def test_shacl_refuses_a_zero_duration():
    graph, notebook = _one_notebook()
    graph.remove((notebook, VOCAB.estimatedDurationMinutes, None))
    graph.add((notebook, VOCAB.estimatedDurationMinutes, Literal(0, datatype=XSD.integer)))
    conforms, report = validate_graph(graph)
    assert not conforms
    assert "estimatedDurationMinutes" in report


def test_committed_export_still_conforms_to_the_shapes():
    """La passerelle revalide le TTL committé au chargement : depuis la
    régénération du bot (#32823), chaque libellé porte ses minutes — les formes
    exigent donc les deux ensemble sans casser l'export servi."""
    graph = Graph().parse(COMMITTED_EXPORT, format="turtle")
    conforms, report = validate_graph(graph)
    assert conforms, report


def test_merged_real_graph_conforms_with_the_minutes():
    graph = build_graph(_real_catalogue())
    graph += build_taxonomy_graph(TAXONOMY_DIR)
    conforms, report = validate_graph(graph)
    assert conforms, report


# --- Libellés de taxonomie -----------------------------------------------------


def test_taxonomy_node_labels_carry_a_language():
    graph = build_taxonomy_graph(TAXONOMY_DIR)
    taxonomies = list(graph.subjects(RDF.type, VOCAB.Taxonomy))
    assert taxonomies, "le dossier réel ne porte plus de taxonomie"
    for taxonomy in taxonomies:
        labels = list(graph.objects(taxonomy, RDFS.label))
        assert len(labels) == 1, taxonomy
        assert labels[0].language == "fr", taxonomy
        # Le libellé reste le nom du fichier : `query_curriculum._taxonomy_of`
        # l'affiche tel quel.
        assert str(taxonomy).endswith("/taxonomy/" + str(labels[0]))


def test_merged_real_graph_has_no_label_without_a_language():
    graph = build_graph(_real_catalogue())
    graph += build_taxonomy_graph(TAXONOMY_DIR)
    untagged = [str(value) for value in graph.objects(None, RDFS.label)
                if value.language is None]
    assert untagged == []
