"""Unit tests of `scripts/curriculum/prereq_map_derive.py`, written by a local model, kept by execution.

A test is here because it passes on the code of commit 0102d12fc562 (the `main` of 01/01) and fails on at
least one modified version of the function it covers. The figure next to each
function is the share of its modified versions that these tests detect.
A failure means the behaviour changed: if that is what you wanted, update or
delete the test. Generator: jsboige/jsboige-mcp-servers, servers/sk-agent/harness/unit_tests.
"""

import importlib.util
import pytest
import sys
from pathlib import Path

SOURCE = (Path(__file__).resolve().parent / "../curriculum/prereq_map_derive.py").resolve()


def _load():
    if str(SOURCE.parent) not in sys.path:
        sys.path.insert(0, str(SOURCE.parent))
    spec = importlib.util.spec_from_file_location("gen_prereq_map_derive", SOURCE)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


mod = _load()


@pytest.fixture(autouse=True)
def _module_as_loaded():
    """What a test replaces in the module does not outlive the test."""
    before = dict(vars(mod))
    yield
    vars(mod).clear()
    vars(mod).update(before)


# arc_positions: 8 of 8 modified versions detected
def test_arc_positions_records_series_and_numeric_decimal_path():
    series = {"key": "série", "tree": [
        {"level": "notebook", "repository_path": "série/1.2", "decimal_path": "1.2"},
    ]}
    assert mod.arc_positions([series]) == {
        "série/1.2": ("série", (1, 2))
    }


@pytest.mark.parametrize(
    ("entry", "expected"),
    [
        (
            {
                "level": "notebook",
                "repository_path": "série\\1.1",
                "decimal_path": "1.1",
            },
            {"série/1.1": ("série", (1, 1))},
        ),
        (
            {
                "level": "notebook",
                "repository_path": "série\\1",
                "decimal_path": "1",
            },
            {"série/1": ("série", (1,))},
        ),
        (
            {
                "level": "notebook",
                "repository_path": "série\\1",
                "decimal_path": "1",
            },
            {"série/1": ("série", (1,))},
        ),
    ],
)
def test_arc_positions_normalizes_backslash_path_for_original_behaviour(
    entry, expected
):
    series = {"key": "série", "tree": [entry]}
    assert mod.arc_positions([series]) == expected


# concept_producers: 6 of 6 modified versions detected
def test_concept_producers_returns_empty_map_for_no_series():
    assert mod.concept_producers([]) == {}


def test_concept_producers_deduplicates_normalized_notebooks():
    series_list = [
        {"taught": {"c1": ["notes/a\\b.txt"]}},
        {"taught": {"c1": ["notes/a/b.txt"]}},
    ]
    assert mod.concept_producers(series_list) == {
        "c1": {"notes/a/b.txt"}
    }


# render_gap_delta: 15 of 15 modified versions detected
def test_render_gap_delta_empty_delta(tmp_path):
    delta = {
        "introduits": [],
        "combles": [],
        "ponts_manquants_introduits": [],
        "ponts_manquants_combles": [],
    }
    result = mod.render_gap_delta(delta)
    assert result == (
        "[curriculum-prereq-gaps] delta base/tête : "
        "0 trou(s) introduit(s), 0 comblé(s), "
        "0 pont(s) manquant(s) introduit(s), "
        "0 pont(s) manquant(s) comblé(s)\n"
    )


def test_render_gap_delta_counts_and_details(tmp_path):
    delta = {
        "introduits": [["A", "B"], ["C", "D", "E"]],
        "combles": [["X", "Y"]],
        "ponts_manquants_introduits": [["P", "Q"]],
        "ponts_manquants_combles": [],
    }
    result = mod.render_gap_delta(delta)
    assert result == (
        "[curriculum-prereq-gaps] delta base/tête : "
        "2 trou(s) introduit(s), 1 comblé(s), "
        "1 pont(s) manquant(s) introduit(s), "
        "0 pont(s) manquant(s) comblé(s)\n"
        "  introduit : A :: B\n"
        "  introduit : C :: D :: E\n"
        "  comble : X :: Y\n"
    )


# render_gap_survey: 21 of 21 modified versions detected
def test_render_gap_survey_counts_series_concepts_and_existing_ponts() -> None:
    survey = {
        "series": ["A", "B"],
        "concepts": 3,
        "ponts_existants": 2,
        "trous_introduction": [],
        "ponts_manquants": [],
        "total": 0,
    }

    assert mod.render_gap_survey(survey) == (
        "[curriculum-prereq-gaps] relevé des trous d'introduction et ponts manquants\n"
        "séries : 2 (A, B)\n"
        "concepts : 3 | ponts existants : 2\n"
        "trous d'introduction : 0\n"
        "ponts manquants : 0\n"
        "  (aucun trou d'introduction, aucun pont manquant)\n"
    )


def test_render_gap_survey_rendering_order_and_final_newline() -> None:
    gap_row = {
        "serie": "A",
        "carnet": "C1",
        "concept": "notion1",
        "prereq": "notion0",
        "prereq_serie": "A",
        "producteurs_anterieurs": 1,
        "producteurs_posterieurs": 0,
        "producteurs_autres_series": 1,
    }
    bridge_row = {"notion": "notion1", "series": ["A"]}

    survey = {
        "series": ["A"],
        "concepts": 1,
        "ponts_existants": 1,
        "trous_introduction": [gap_row],
        "ponts_manquants": [bridge_row],
        "total": 2,
    }

    assert mod.render_gap_survey(survey) == (
        "[curriculum-prereq-gaps] relevé des trous d'introduction et ponts manquants\n"
        "séries : 1 (A)\n"
        "concepts : 1 | ponts existants : 1\n"
        "trous d'introduction : 1\n"
        "ponts manquants : 1\n"
        "  trou d'introduction : A :: C1 :: concept « notion1 » requiert "
        "« notion0 » (série A) sans producteur antérieur (1 antérieur(s), "
        "0 postérieur(s), 1 autre(s) série(s))\n"
        "  pont manquant : notion « notion1 » traitée par A sans alignement "
        "ni renvoi\n"
    )


# series_labels: 8 of 8 modified versions detected
@pytest.fixture
def series_list():
    return [
        {"key": "s1", "concepts": [
            {"label_fr": "  Calcul   ", "id": "c1"},
            {"label_fr": "  Calcul", "id": "c2"},
            {"label_fr": "", "id": "c3"},
            {"label_fr": "Math", "id": None},
        ]},
        {"key": "s2", "concepts": [
            {"label_fr": "calcul", "id": "c4"},
            {"label_fr": "Français", "id": "c5"},
        ]},
    ]


def test_shared_labels_grouped_by_normalized_label(series_list):
    result = mod.series_labels(series_list)
    assert result == {
        "calcul": [("s1", "c1"), ("s1", "c2"), ("s2", "c4")],
        "français": [("s2", "c5")],
    }


def test_multiple_distinct_labels_are_separate_keys(series_list):
    result = mod.series_labels(series_list)
    assert set(result) == {"calcul", "français"}
    assert len(result["français"]) == 1
    assert result["français"] == [("s2", "c5")]


# tree_notebooks: 14 of 14 modified versions detected
def test_tree_notebooks_filters_non_notebook_and_missing_path():
    series = {
        "tree": [
            {"level": "markdown", "decimal_path": "1.1", "repository_path": "a"},
            {"level": "notebook", "decimal_path": "1.2"},
            {"level": "notebook", "decimal_path": "1.3", "repository_path": "b"},
            {"level": "notebook", "decimal_path": "1.4", "repository_path": ""},
        ]
    }
    assert mod.tree_notebooks(series) == [
        {"level": "notebook", "decimal_path": "1.3", "repository_path": "b"}
    ]


def test_tree_notebooks_empty_tree_falls_back_to_notebooks():
    series = {
        "tree": [],
        "notebooks": [
            "src/cours/A.ipynb",
            "src/cours/B.ipynb",
        ],
    }
    assert mod.tree_notebooks(series) == [
        {"repository_path": "src/cours/A.ipynb", "path": "A.ipynb", "label_fr": "A.ipynb"},
        {"repository_path": "src/cours/B.ipynb", "path": "B.ipynb", "label_fr": "B.ipynb"},
    ]


def test_tree_notebooks_sorts_decimal_paths_with_mixed_digit_counts():
    series = {
        "tree": [
            {"level": "notebook", "decimal_path": "1.1", "repository_path": "p/1.1"},
            {"level": "notebook", "decimal_path": "1.11", "repository_path": "p/1.11"},
            {"level": "notebook", "decimal_path": "1.2", "repository_path": "p/1.2"},
            {"level": "notebook", "decimal_path": "1.10", "repository_path": "p/1.10"},
        ]
    }
    assert mod.tree_notebooks(series) == [
        {"level": "notebook", "decimal_path": "1.1", "repository_path": "p/1.1"},
        {"level": "notebook", "decimal_path": "1.2", "repository_path": "p/1.2"},
        {"level": "notebook", "decimal_path": "1.10", "repository_path": "p/1.10"},
        {"level": "notebook", "decimal_path": "1.11", "repository_path": "p/1.11"},
    ]
