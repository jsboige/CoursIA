"""Tests de l'organe notebook_ledger (#34401, tranche T1).

Couvre les deux acceptations de la tranche :
- un carnet auquel on retire sa section de fin perd la famille 2 ;
- un tableau casse ramene un « Etaye » a « Structure » (plafond defaut visible).

Plus les bornes de grade et les defauts detectes localement.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import notebook_ledger as ledger  # noqa: E402


def _stub_corpus() -> ledger.Corpus:
    corpus = ledger.Corpus.__new__(ledger.Corpus)
    corpus.incoming = {}
    corpus.tax_citations = {}
    corpus.declared_recoupement = set()
    corpus.format_median = 10000.0
    corpus.format_p95 = 100000.0
    return corpus


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": source.splitlines(True)}


def _code(source: str, outputs=None) -> dict:
    return {"cell_type": "code", "execution_count": 1, "metadata": {},
            "outputs": outputs or [], "source": source.splitlines(True)}


def _write(tmp_path: Path, cells: list[dict], name: str = "Test-01-Fixture-Python.ipynb") -> Path:
    path = tmp_path / name
    path.write_text(json.dumps({"cells": cells, "metadata": {}, "nbformat": 4,
                                "nbformat_minor": 5}), encoding="utf-8")
    return path


def _head() -> dict:
    return _md("# Test-01 -- Fixture\n\n"
               "[Index](README.md) | [Suivant](../Next/Next-01-Python.ipynb)\n\n"
               "## Objectifs\n\nVous allez apprendre la fixture.\n\n"
               "## Prerequis\n\nConnaissances requises : Python de base, voir "
               "[Python-01](../Python/Python-01-Python.ipynb).\n\n"
               "**Duree estimee : 30 min**\n")


def _end_blocks() -> list[dict]:
    return [_md("## À retenir\n\n- La fixture est retenue.\n"),
            _md("## Vérifiez votre compréhension\n\n1. Qu'est-ce qu'une fixture ?\n"),
            _md("## Pour aller plus loin\n\n- Lire la documentation.\n")]


def test_removing_end_section_loses_family_2(tmp_path):
    complete = _write(tmp_path, [_head(), _code("print('bonjour')"), *_end_blocks()])
    result = ledger.evaluate(complete, _stub_corpus())
    assert result["criteria"]["2 fin"] is True

    stripped = _write(tmp_path, [_head(), _code("print('bonjour')")], "Test-02-Fixture-Python.ipynb")
    result = ledger.evaluate(stripped, _stub_corpus())
    assert result["criteria"]["2 fin"] is False
    assert "2 fin" in result["missing"]


def _criteria(acquired: int) -> dict:
    values = {name: True for name in ledger.CRITERIA_NAMES[:acquired]}
    values.update({name: False for name in ledger.CRITERIA_NAMES[acquired:]})
    return values


def test_grade_thresholds():
    assert ledger.grade_from(_criteria(0), []) == "Depose"
    assert ledger.grade_from(_criteria(6), []) == "Structure"   # 6/17 < 10/17
    assert ledger.grade_from(_criteria(10), []) == "Etaye"
    assert ledger.grade_from(_criteria(15), []) == "Complet"


def test_visible_defect_caps_grade_at_structure():
    """Acceptation T1 : un tableau casse ramene un Etaye a Structure."""
    assert ledger.grade_from(_criteria(12), ["tableau casse"]) == "Structure"
    assert ledger.grade_from(_criteria(16), ["tableau casse"]) == "Structure"


def test_format_outside_band_caps_complete_at_etaye():
    criteria = _criteria(16)
    criteria["13 format"] = False
    assert ledger.grade_from(criteria, []) == "Etaye"


def test_broken_table_is_detected_as_defect(tmp_path):
    path = _write(tmp_path, [_head(),
                             _md("| Colonne | Valeur |\n| --- |\n| a | 1 |\n| b |\n"),
                             _code("print('ok')"), *_end_blocks()])
    nb = json.loads(path.read_text(encoding="utf-8"))
    assert "tableau casse" in ledger._defects(path, nb, path.name)


def test_warning_and_long_output_are_defects(tmp_path):
    output = {"output_type": "stream", "name": "stdout",
              "text": "DeprecationWarning: use the new API\n" + "ligne\n" * 150}
    path = _write(tmp_path, [_head(), _code("print('x')", outputs=[output]), *_end_blocks()])
    nb = json.loads(path.read_text(encoding="utf-8"))
    defects = ledger._defects(path, nb, path.name)
    assert "avertissement en sortie" in defects
    assert "sortie > 100 lignes" in defects


def test_unseeded_random_is_a_defect(tmp_path):
    path = _write(tmp_path, [_head(), _code("import numpy as np\nnp.random.rand(3)\n"),
                             *_end_blocks()])
    nb = json.loads(path.read_text(encoding="utf-8"))
    assert "hasard sans graine" in ledger._defects(path, nb, path.name)


def test_seeded_random_is_not_a_defect(tmp_path):
    path = _write(tmp_path, [_head(),
                             _code("import numpy as np\nnp.random.seed(42)\nnp.random.rand(3)\n"),
                             *_end_blocks()])
    nb = json.loads(path.read_text(encoding="utf-8"))
    assert "hasard sans graine" not in ledger._defects(path, nb, path.name)


def test_declared_duration_parsing():
    assert ledger._declared_duration_minutes("**Duree estimee : 30 min**") == 30
    assert ledger._declared_duration_minutes("temps estime : 2 h") == 120
    assert ledger._declared_duration_minutes("aucune duree ici") is None


def test_grade_from_handles_all_sans_objet():
    criteria = {name: (None if name in ("3 exercices", "4 exemple guide", "5 figures")
                       else True)
                for name in ledger.CRITERIA_NAMES}
    assert ledger.grade_from(criteria, []) == "Complet"


def test_criterion_17_only_counts_ipynb_sources(tmp_path):
    """Le catalogue cite presque tout : il ne doit pas acquitter le critere 17."""
    path = _write(tmp_path, [_head(), _code("print('ok')"), *_end_blocks()])
    corpus = _stub_corpus()
    corpus.incoming = {path.name: {"COURSE_CATALOG.generated.md"}}
    assert ledger.evaluate(path, corpus)["criteria"]["17 repris ailleurs"] is False

    corpus.incoming[path.name].add("MyIA.AI.Notebooks/AutreSerie/X-01-Python.ipynb")
    assert ledger.evaluate(path, corpus)["criteria"]["17 repris ailleurs"] is True


def test_criterion_organ_failure_is_unmeasured_not_false(tmp_path, monkeypatch):
    """Un organe qui leve : critere en None (hors denominateur), panne consignee."""
    import types

    fake = types.ModuleType("check_series_finish")

    def boom(*_args, **_kwargs):
        raise RuntimeError("organe en panne")

    fake.check_notebook_blocks = boom
    monkeypatch.setitem(sys.modules, "check_series_finish", fake)
    path = _write(tmp_path, [_head(), _code("print('ok')"), *_end_blocks()])
    result = ledger.evaluate(path, _stub_corpus())
    assert result["criteria"]["2 fin"] is None
    assert "2 fin" not in result["missing"]
    assert any("check_series_finish" in err for err in result["organ_errors"])


def test_defect_organ_failure_is_unmeasured_not_no_defect(tmp_path, monkeypatch):
    """Un organe de defaut qui leve : pas de plafond, panne consignee."""
    import types

    fake = types.ModuleType("check_h1_ordinal_agreement")

    def boom(*_args, **_kwargs):
        raise RuntimeError("organe en panne")

    fake.classify = boom
    monkeypatch.setitem(sys.modules, "check_h1_ordinal_agreement", fake)
    path = _write(tmp_path, [_head(), _code("print('ok')"), *_end_blocks()])
    nb = json.loads(path.read_text(encoding="utf-8"))
    unmeasured: list[str] = []
    defects = ledger._defects(path, nb, path.name, unmeasured=unmeasured)
    assert "titre != nom" not in defects
    assert any("defaut non mesure (check_h1_ordinal_agreement)" in u
               for u in unmeasured)


def test_serial_and_worker_corpus_builds_agree(tmp_path, monkeypatch):
    """--workers 1 et --workers 8 construisent le meme index de liens."""
    root = tmp_path
    nb_a = {"cells": [_md("# A\n\n[vers B](../SerieB/B-01-Python.ipynb)\n")],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    nb_b = {"cells": [], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    files = {
        "MyIA.AI.Notebooks/SerieA/A-01-Python.ipynb": json.dumps(nb_a),
        "MyIA.AI.Notebooks/SerieB/B-01-Python.ipynb": json.dumps(nb_b),
        "MyIA.AI.Notebooks/SerieA/README.md":
            "[A](A-01-Python.ipynb)\n",
        "docs/curriculum/plan.md":
            "[A](../../MyIA.AI.Notebooks/SerieA/A-01-Python.ipynb)\n",
    }
    for rel, content in files.items():
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    monkeypatch.setattr(ledger.Corpus, "_tracked_files",
                        lambda self: list(files))
    worker_style = ledger.Corpus(root).build()
    serial_style = ledger.Corpus(root).build(files=list(files))
    assert worker_style.incoming == serial_style.incoming
    sources = serial_style.incoming["MyIA.AI.Notebooks/SerieA/A-01-Python.ipynb"]
    assert "MyIA.AI.Notebooks/SerieA/README.md" in sources
    assert "docs/curriculum/plan.md" in sources


def test_series_of_root_and_subseries():
    """_series_of rend des dossiers, jamais le nom du carnet."""
    assert ledger._series_of(
        "MyIA.AI.Notebooks/Sudoku/Sudoku-01-Python.ipynb") == "Sudoku"
    assert ledger._series_of(
        "MyIA.AI.Notebooks/Sudoku/README.md") == "Sudoku"
    assert ledger._series_of(
        "MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-00-Python.ipynb"
    ) == "SciencesCalcul/Physique"
    assert ledger._series_of("MyIA.AI.Notebooks/README.md") == ""
    assert ledger._series_of("docs/curriculum/plan.md") == ""


def test_grade_is_non_mesure_when_an_organ_fails(tmp_path, monkeypatch):
    """Une panne d'organe ne fait pas monter le grade : il est non mesure."""
    import types

    fake = types.ModuleType("check_series_finish")

    def boom(*_args, **_kwargs):
        raise RuntimeError("organe en panne")

    fake.check_notebook_blocks = boom
    monkeypatch.setitem(sys.modules, "check_series_finish", fake)
    path = _write(tmp_path, [_head(), _code("print('ok')"), *_end_blocks()])
    result = ledger.evaluate(path, _stub_corpus())
    assert result["grade"] == "Non mesure"
    assert result["organ_errors"]
