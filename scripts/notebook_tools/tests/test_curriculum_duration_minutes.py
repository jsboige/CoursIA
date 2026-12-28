import sys
from pathlib import Path

import pytest
from rdflib import RDF, Literal
from rdflib.namespace import XSD

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from generate_curriculum_rdf import DEFAULT_SHAPES, VOCAB, build_graph, validate_graph
from query_curriculum import show_notebook


@pytest.mark.parametrize(
    ("label", "minutes"),
    [
        ("15min", 15),
        ("45 min", 45),
        ("1h", 60),
        ("1h30", 90),
        ("2h+", 120),
    ],
)
def test_duration_label_is_preserved_and_minutes_are_typed(label, minutes):
    graph = build_graph([{
        "path": "Series/Duration.ipynb",
        "title": "Duration",
        "serie": "Series",
        "duree_estimee": label,
    }])
    notebook = next(graph.subjects(RDF.type, VOCAB.Notebook))

    assert (
        notebook,
        VOCAB.estimatedDuration,
        Literal(label.strip(), lang="fr"),
    ) in graph
    assert (
        notebook,
        VOCAB.estimatedDurationMinutes,
        Literal(minutes, datatype=XSD.integer),
    ) in graph


def test_show_notebook_marks_plus_duration_as_a_lower_bound():
    graph = build_graph([{
        "path": "Series/Duration.ipynb",
        "title": "Duration",
        "serie": "Series",
        "duree_estimee": "2h+",
    }])

    details = show_notebook(graph, "Series/Duration.ipynb")

    assert "Durée estimée : 2h+ (au moins 120 min)" in details


@pytest.mark.parametrize("label", ["1h60", "0min", "1.5h", "unknown"])
def test_unparseable_or_nonpositive_duration_is_rejected(label):
    with pytest.raises(ValueError, match="durée"):
        build_graph([{
            "path": "Series/Duration.ipynb",
            "title": "Duration",
            "serie": "Series",
            "duree_estimee": label,
        }])


def test_shacl_requires_typed_minutes_when_duration_label_exists():
    graph = build_graph([{
        "path": "Series/Duration.ipynb",
        "title": "Duration",
        "serie": "Series",
        "duree_estimee": "2h+",
    }])
    notebook = next(graph.subjects(RDF.type, VOCAB.Notebook))
    graph.remove((notebook, VOCAB.estimatedDurationMinutes, None))

    conforms, report = validate_graph(graph, shapes_path=DEFAULT_SHAPES)

    assert not conforms
    assert "estimatedDurationMinutes" in report
