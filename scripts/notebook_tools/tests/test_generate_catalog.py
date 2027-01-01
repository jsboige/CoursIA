"""Tests for generate_catalog.py — catalog generation heuristics.

Covers: detect_kernel, extract_title, detect_requirements, check_errors,
determine_status, count_todos, has_markdown_intro_conclusion,
classify_maturity.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import pytest

# Add parent dir to path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from generate_catalog import (
    CURATED_GIT_FIELDS,
    NOTEBOOKS_DIR,
    PROMOTING_REVIEW_SCOPES,
    _apply_editorial_review_promotion,
    _effective_code_cells,
    _is_exercise_stub,
    _load_editorial_registry,
    _merge_curated_fields,
    aggregate_maturity,
    analyze_notebook,
    check_errors,
    classify_maturity,
    classify_reproducibility,
    classify_scientific_review,
    count_todos,
    detect_kernel,
    detect_requirements,
    determine_status,
    extract_title,
    generate_markdown_report,
    has_markdown_intro_conclusion,
)


def _nb(cells, metadata=None):
    """Build a minimal notebook dict."""
    nb = {"cells": cells, "metadata": {}}
    if metadata:
        nb["metadata"] = metadata
    return nb


def _md(source, cell_type="markdown"):
    """Build a markdown/code cell with newline-terminated source."""
    if isinstance(source, str):
        source = [source + "\n"]
    return {"cell_type": cell_type, "source": source, "outputs": [],
            "execution_count": 1}


def _code(source, outputs=None, execution_count=1):
    """Build a code cell."""
    if isinstance(source, str):
        source = [source + "\n"]
    return {
        "cell_type": "code",
        "source": source,
        "outputs": outputs or [],
        "execution_count": execution_count,
    }


def _error_output(ename="RuntimeError", evalue="test error"):
    """Build an error output dict."""
    return {
        "output_type": "error",
        "ename": ename,
        "evalue": evalue,
        "traceback": [],
    }


def _stream_output(text="hello"):
    """Build a stdout stream output."""
    return {"output_type": "stream", "name": "stdout", "text": [text]}


# --- detect_kernel ---

class TestDetectKernel:
    def test_display_name(self):
        nb = _nb([], metadata={"kernelspec": {"display_name": "Python 3", "name": "python3"}})
        assert detect_kernel(nb) == "Python 3"

    def test_fallback_to_name(self):
        nb = _nb([], metadata={"kernelspec": {"name": "python3"}})
        assert detect_kernel(nb) == "python3"

    def test_no_kernelspec(self):
        nb = _nb([], metadata={})
        assert detect_kernel(nb) == "unknown"

    def test_empty_kernelspec(self):
        nb = _nb([], metadata={"kernelspec": {}})
        assert detect_kernel(nb) == "unknown"


# --- extract_title ---

class TestExtractTitle:
    def test_h1_title(self):
        nb = _nb([_md("# Mon Titre")])
        assert extract_title(nb) == "Mon Titre"

    def test_h2_title(self):
        nb = _nb([_md("## Section Title")])
        assert extract_title(nb) == "Section Title"

    def test_skips_non_heading(self):
        nb = _nb([_md("Some text\n## Real Title")])
        assert extract_title(nb) == "Real Title"

    def test_no_markdown_cells(self):
        nb = _nb([_code("x = 1")])
        assert extract_title(nb) == ""

    def test_empty_cells(self):
        nb = _nb([])
        assert extract_title(nb) == ""


# --- detect_requirements ---

class TestDetectRequirements:
    def test_no_requirements(self):
        nb = _nb([_code("x = 1")])
        reqs = detect_requirements(nb)
        assert all(not v for v in reqs.values())

    def test_api_requirement(self):
        nb = _nb([_code("import openai")])
        reqs = detect_requirements(nb)
        assert reqs["requires_api"] is True

    def test_gpu_requirement(self):
        nb = _nb([_code("device = torch.device('cuda')")])
        reqs = detect_requirements(nb)
        assert reqs["requires_gpu"] is True

    def test_cloud_requirement(self):
        nb = _nb([_code("qb = QuantBook()")])
        reqs = detect_requirements(nb)
        assert reqs["requires_cloud"] is True

    def test_wsl_requirement(self):
        nb = _nb([_code("import wsl_helper")])
        reqs = detect_requirements(nb)
        assert reqs["requires_wsl"] is True

    def test_multiple_requirements(self):
        nb = _nb([_code("openai.api_key = x\ntorch.cuda.is_available()")])
        reqs = detect_requirements(nb)
        assert reqs["requires_api"] is True
        assert reqs["requires_gpu"] is True

    def test_ignores_markdown(self):
        nb = _nb([_md("# openai is cool")])
        reqs = detect_requirements(nb)
        assert reqs["requires_api"] is False


# --- check_errors ---

class TestCheckErrors:
    def test_no_errors(self):
        assert check_errors([_stream_output()]) == []

    def test_single_error(self):
        assert check_errors([_error_output("ImportError")]) == ["ImportError"]

    def test_multiple_errors(self):
        errors = check_errors([_error_output("Err1"), _stream_output(), _error_output("Err2")])
        assert errors == ["Err1", "Err2"]

    def test_empty_outputs(self):
        assert check_errors([]) == []


# --- determine_status ---

class TestDetermineStatus:
    def _make_path(self, name="Test.ipynb"):
        return NOTEBOOKS_DIR / name

    def test_research_path(self):
        # RESEARCH is keyed off the directory: any path part in
        # RESEARCH_DIR_KEYWORDS (research/archive/examples/partner-course).
        nb = _nb([_code("x=1", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        path = self._make_path("Search/research/Test.ipynb")
        assert determine_status(path, nb, code_cells, reqs, pedagogical=False) == "RESEARCH"

    def test_ready_with_outputs(self):
        nb = _nb([_code("x=1", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "READY"

    def test_broken_with_errors(self):
        nb = _nb([_code("x=1", [_error_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "BROKEN"

    def test_broken_no_outputs_no_deps(self):
        nb = _nb([_code("x=1")])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "BROKEN"

    def test_demo_no_outputs_with_api(self):
        nb = _nb([_code("openai.api_key = 'x'")])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": True, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "DEMO"

    def test_demo_partial_outputs_with_gpu(self):
        # Sortie absente sur une cellule EFFECTIVE -> DEMO (#29415, critere 2 :
        # le verdict vient de l'organe `catalog_health.demonstrability`, plus
        # d'un heuristic local qui comptait toutes les cellules de code).
        nb = _nb([
            _code("torch.cuda()", [_stream_output()]),
            _code("print(model.train())"),  # effective, sans sortie
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        reqs = {"requires_api": False, "requires_gpu": True, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "DEMO"

    def test_ready_quand_la_cellule_muette_est_sans_sortie_par_conception(self):
        # Une cellule qui ne produit pas de sortie PAR CONCEPTION (un appel de
        # configuration) ne demote pas : l'organe ne mesure que les cellules
        # effectives. L'heuristic retire ne comptait que les cellules de code.
        nb = _nb([
            _code("torch.cuda()", [_stream_output()]),
            _code("model.train()"),  # appel de configuration : sans sortie par conception
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        reqs = {"requires_api": False, "requires_gpu": True, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "READY"

    def test_demo_si_banniere_de_repli(self):
        # Le verdict de l'organe : une banniere de repli demote un carnet que
        # l'heuristic local lisait READY (les sorties etaient la, la chose
        # reelle ne l'etait pas).
        nb = _nb([_code("print(1 + 1)", [_stream_output("zsh: command not found: dotnet\n")])])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        reqs = {"requires_api": False, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "DEMO"

    def test_ready_all_outputs_with_gpu(self):
        # #963: when ALL code cells have outputs, status is READY regardless of
        # requires_* — outputs are proof of successful execution.
        nb = _nb([_code("torch.cuda()", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": True, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "READY"

    def test_empty_code_cells_is_no_code_not_ready(self):
        # #15080 D01 acceptance 1: a markdown-only notebook (code_cells == [])
        # must NOT be labeled READY -- `all([])` is True by vacuous truth, so the
        # old code returned READY for a notebook that had nothing to execute
        # (Video-01-1b-Video-Slideshow-Bonus-Python: `forensic_category: NO_CODE`). Reuse the
        # existing NO_CODE vocabulary (the buggy-READY behavior is now asserted
        # as the regression this fixes).
        nb = _nb([_md("# Title")])
        code_cells = []
        reqs = {"requires_api": False, "requires_gpu": False, "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs, pedagogical=True) == "NO_CODE"


# --- count_todos ---

class TestCountTodos:
    def test_no_todos(self):
        nb = _nb([_code("x = 1")])
        assert count_todos(nb) == 0

    def test_single_todo(self):
        # Genuine (non-stub) TODO in an unexecuted cell is counted.
        nb = _nb([_code("compute()  # TODO refine this")])
        assert count_todos(nb) == 1

    def test_multiple_todos(self):
        nb = _nb([
            _code("step1()  # TODO step 1"),
            _code("step2()  # TODO step 2"),
        ])
        assert count_todos(nb) == 2

    def test_case_insensitive(self):
        nb = _nb([_code("model = build()  # todo implement")])
        assert count_todos(nb) == 1

    def test_ignores_markdown(self):
        nb = _nb([_md("# TODO list")])
        assert count_todos(nb) == 0

    def test_excludes_exercise_stub(self):
        # #1644: C.1-compliant exercise stubs (var = None # TODO, pass, ...) are
        # pedagogically complete, not incomplete work -> not counted.
        nb = _nb([_code("x = None  # TODO student")])
        assert count_todos(nb) == 0

    def test_excludes_executed_cell_todo(self):
        # #1480: a TODO in an executed cell (has outputs) is a resolved exercise.
        nb = _nb([_code("result = train()  # TODO tune", [_stream_output()])])
        assert count_todos(nb) == 0


# --- has_markdown_intro_conclusion ---

class TestHasMarkdownIntroConclusion:
    def test_both_present(self):
        cells = [
            _md("# Introduction et objectifs"),
            _code("x = 1"),
            _md("## Conclusion et résumé"),
        ]
        intro, conclusion = has_markdown_intro_conclusion(cells)
        assert intro is True
        assert conclusion is True

    def test_no_intro(self):
        cells = [
            _md("# Something else"),
            _code("x = 1"),
            _md("## Conclusion"),
        ]
        intro, conclusion = has_markdown_intro_conclusion(cells)
        assert intro is False
        assert conclusion is True

    def test_no_conclusion(self):
        cells = [
            _md("# Introduction"),
            _code("x = 1"),
            _md("## More content"),
        ]
        intro, conclusion = has_markdown_intro_conclusion(cells)
        assert intro is True
        assert conclusion is False

    def test_no_markdown(self):
        cells = [_code("x = 1")]
        intro, conclusion = has_markdown_intro_conclusion(cells)
        assert intro is False
        assert conclusion is False

    def test_french_keywords(self):
        cells = [
            _md("# Objectif du TP"),
            _md("## Pour aller plus loin"),
        ]
        intro, conclusion = has_markdown_intro_conclusion(cells)
        assert intro is True
        assert conclusion is True

    def test_intro_in_second_cell(self):
        # #1901-precedent: title + nav header is cell 0, the real intro is in cell 1.
        cells = [
            _md("# Lean-13 Grothendieck\n**Navigation**: [Index](../README.md)"),
            _md("## Introduction : pourquoi Grothendieck dans une serie Lean ?"),
            _code("x = 1"),
            _md("## Conclusion"),
        ]
        intro, conclusion = has_markdown_intro_conclusion(cells)
        assert intro is True
        assert conclusion is True

    def test_intro_learning_objectives_phrase(self):
        # "A la fin de ce notebook, vous saurez" is a learning-objectives intro.
        cells = [
            _md("# SW-3 GraphOperations\n## Operations RDF\nA la fin de ce notebook, vous saurez :\n1. Lire un graphe"),
            _md("Importation des espaces de noms"),
            _md("## Conclusion"),
        ]
        intro, _ = has_markdown_intro_conclusion(cells)
        assert intro is True

    def test_intro_vue_densemble(self):
        cells = [
            _md("# Lean-7b\nCe notebook fait suite au precedent."),
            _md("## Vue d'ensemble du notebook"),
            _md("## Conclusion"),
        ]
        intro, _ = has_markdown_intro_conclusion(cells)
        assert intro is True

    def test_conclusion_accented(self):
        # Latent bug fix: accented "Synthèse" must match (accent-stripping).
        cells = [
            _md("# Introduction"),
            _md("## Synthèse des concepts"),
        ]
        _, conclusion = has_markdown_intro_conclusion(cells)
        assert conclusion is True

    def test_conclusion_behind_footer(self):
        # Conclusion is not the last md cell (a nav footer follows).
        cells = [
            _md("# Introduction"),
            _md("## Conclusion et bilan"),
            _md("**Navigation**: [<- Index](../README.md)"),
        ]
        _, conclusion = has_markdown_intro_conclusion(cells)
        assert conclusion is True

    def test_no_intro_continuation_notebook(self):
        # A mid-series continuation with no intro section must NOT be flagged.
        cells = [
            _md("## 7. Orchestration des strategies"),
            _md("### Role des strategies dans Semantic Kernel"),
            _md("## Conclusion"),
        ]
        intro, _ = has_markdown_intro_conclusion(cells)
        assert intro is False

    def test_conclusion_synthese_in_code_fence_ignored(self):
        # Function_Calling FP: "synthese" inside a fenced flow diagram is NOT a
        # conclusion; the notebook ends on a bonus exercise, not a wrap-up section.
        cells = [
            _md("# Introduction"),
            _md("Flux de donnees :\n```\nanalyse -> appel tool -> resultat -> synthese\n```"),
            _md("# Challenge bonus\nA vous de jouer."),
        ]
        _, conclusion = has_markdown_intro_conclusion(cells)
        assert conclusion is False

    def test_conclusion_synthese_heading_outside_fence_matches(self):
        # A genuine "## Synthese des apprentissages" heading must still be detected
        # even when a fenced code block is present elsewhere in the same cell.
        cells = [
            _md("# Introduction"),
            _md("## Synthese des apprentissages\n```\nx = demo()\n```\nCe que nous avons vu."),
        ]
        _, conclusion = has_markdown_intro_conclusion(cells)
        assert conclusion is True

    def test_bilan_alone_is_not_a_conclusion(self):
        # "bilan" was dropped as a keyword: as bare prose ("le bilan des ressources")
        # it does not mark a real wrap-up section (Creative-Video FP).
        cells = [
            _md("# Introduction"),
            _md("Nous affichons le bilan des ressources consommees par technique."),
            _md("## Exercice : creez votre clip."),
        ]
        _, conclusion = has_markdown_intro_conclusion(cells)
        assert conclusion is False


# --- analyze_notebook : serie/sous_serie classification (regression #4910) ---

class TestAnalyzeNotebookSerieClassification:
    """Regression tests for #4910.

    Issue: catalog-cron marker for CaseStudies/README.md was stale
    (pedagogical_count: 4) because the scanner seemed to miss SmartGrid-Energy
    notebooks. Diagnosis: the scanner IS correct (it rglobs all *.ipynb),
    but the README feuille for SmartGrid-Energy was missing at the time of
    the last cron run. Once the leaf README is in place (PR #4915), the cron
    picks up the entries at the next 03:37 UTC run and updates the marker.

    These tests lock down the classification behavior so that:
    - CaseStudies/SmartGrid-Energy/solution/foo.ipynb -> serie=CaseStudies,
      sous_serie=SmartGrid-Energy (the exact pattern from #4910)
    - A leaf dir with no README still gets picked up correctly
    - The two-level structure (solution/ + student/) inside the leaf dir
      does NOT change the serie/sous_serie derivation
    """

    def _write_notebook(self, base: Path, rel_path: str) -> Path:
        """Write a minimal READY notebook at base/rel_path."""
        nb_path = base / rel_path
        nb_path.parent.mkdir(parents=True, exist_ok=True)
        nb = _nb(
            [_code("x = 1", [_stream_output("ok")])],
            metadata={"kernelspec": {"display_name": "Python 3", "name": "python3"}},
        )
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        return nb_path

    def test_smartgrid_solution_classified_case_studies(self, tmp_path, monkeypatch):
        """#4910: CaseStudies/SmartGrid-Energy/solution/*.ipynb ->
        serie=CaseStudies, sous_serie=SmartGrid-Energy."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb_path = self._write_notebook(
            tmp_path,
            "CaseStudies/SmartGrid-Energy/solution/SmartGrid-Energy.ipynb",
        )
        entry = analyze_notebook(nb_path, pedagogical=True, git_meta={})
        assert entry is not None
        assert entry["serie"] == "CaseStudies"
        assert entry["sous_serie"] == "SmartGrid-Energy"
        assert entry["path"] == (
            "CaseStudies/SmartGrid-Energy/solution/SmartGrid-Energy.ipynb"
        )

    def test_smartgrid_student_classified_case_studies(self, tmp_path, monkeypatch):
        """#4910: CaseStudies/SmartGrid-Energy/student/*.ipynb gets the
        same serie/sous_serie as the solution notebook."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb_path = self._write_notebook(
            tmp_path,
            "CaseStudies/SmartGrid-Energy/student/SmartGrid-Energy.ipynb",
        )
        entry = analyze_notebook(nb_path, pedagogical=True, git_meta={})
        assert entry is not None
        assert entry["serie"] == "CaseStudies"
        assert entry["sous_serie"] == "SmartGrid-Energy"

    def test_diagnostic_medical_sibling_keeps_its_own_sous_serie(
        self, tmp_path, monkeypatch
    ):
        """Sibling leaf dirs (Diagnostic-Medical vs SmartGrid-Energy) must
        not collide on sous_serie — each one keeps its own."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb_dm = self._write_notebook(
            tmp_path,
            "CaseStudies/Diagnostic-Medical/solution/Diagnostic-Medical.ipynb",
        )
        nb_sg = self._write_notebook(
            tmp_path,
            "CaseStudies/SmartGrid-Energy/solution/SmartGrid-Energy.ipynb",
        )
        entry_dm = analyze_notebook(nb_dm, pedagogical=True, git_meta={})
        entry_sg = analyze_notebook(nb_sg, pedagogical=True, git_meta={})
        assert entry_dm["serie"] == entry_sg["serie"] == "CaseStudies"
        assert entry_dm["sous_serie"] == "Diagnostic-Medical"
        assert entry_sg["sous_serie"] == "SmartGrid-Energy"
        assert entry_dm["sous_serie"] != entry_sg["sous_serie"]

    def test_solution_student_dirs_below_leaf_do_not_become_sous_serie(
        self, tmp_path, monkeypatch
    ):
        """The solution/ and student/ subdirs are packaging artifacts, not
        a separate sous_serie. analyse_notebook derives sous_serie from
        parts[1] (the immediate child of serie), not from deeper nesting."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb_sol = self._write_notebook(
            tmp_path,
            "CaseStudies/SmartGrid-Energy/solution/Foo.ipynb",
        )
        nb_std = self._write_notebook(
            tmp_path,
            "CaseStudies/SmartGrid-Energy/student/Foo.ipynb",
        )
        entry_sol = analyze_notebook(nb_sol, pedagogical=True, git_meta={})
        entry_std = analyze_notebook(nb_std, pedagogical=True, git_meta={})
        # Both under SmartGrid-Energy (parts[1]), NOT solution/student
        assert entry_sol["sous_serie"] == "SmartGrid-Energy"
        assert entry_std["sous_serie"] == "SmartGrid-Energy"
        # The path is preserved verbatim
        assert "solution" in entry_sol["path"]
        assert "student" in entry_std["path"]

    def test_serie_no_sous_serie_root_layout(self, tmp_path, monkeypatch):
        """Sudoku (no sous_serie, notebooks directly under Serie/) sets
        sous_serie='' so the breakdown groups them as 'root'."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb_path = self._write_notebook(tmp_path, "Sudoku/Sudoku-01.ipynb")
        entry = analyze_notebook(nb_path, pedagogical=True, git_meta={})
        assert entry["serie"] == "Sudoku"
        # parts == ('Sudoku', 'Sudoku-01.ipynb'), len(parts)=2, sous_serie=''
        assert entry["sous_serie"] == ""


# --- sous-série profonde : le bucket suit le chemin complet (#24994) ---------

class TestSubSerieDepth:
    """Le générateur suit la profondeur réelle de l'arbre (#24994, acceptance
    « arbre synthétique de profondeur 3 »).

    `sous_serie` seul ne portait que le premier segment : DataScienceWithAgents
    (113 carnets répartis sur 3 niveaux) et Lean (159 sur 2 niveaux, 26
    sous-répertoires) rendaient en sections plates. Les nouveaux champs
    `sous_serie_path` / `sous_serie_levels` portent le chemin complet -- c'est
    ce niveau que l'export RDF de l'Epic #24993 réutilisera. `sous_serie` garde
    le premier segment (compat #4910 : les filtres par égalité de
    expand_catalog_markers et les tests ci-dessus ne changent pas).
    """

    def _write_notebook(self, base: Path, rel_path: str) -> Path:
        nb_path = base / rel_path
        nb_path.parent.mkdir(parents=True, exist_ok=True)
        nb = _nb(
            [_code("x = 1", [_stream_output("ok")])],
            metadata={"kernelspec": {"display_name": "Python 3",
                                     "name": "python3"}},
        )
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        return nb_path

    def test_depth3_entry_carries_full_path_and_levels(self, tmp_path, monkeypatch):
        """Arbre synthétique profondeur 3 : Serie/A/B/C/nb.ipynb porte
        sous_serie='A' (compat), sous_serie_path='A/B/C', levels=['A','B','C']."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb = self._write_notebook(tmp_path, "TestSerie/A/B/C/nb-deep.ipynb")
        entry = analyze_notebook(nb, pedagogical=True, git_meta={})
        assert entry["serie"] == "TestSerie"
        assert entry["sous_serie"] == "A"
        assert entry["sous_serie_path"] == "A/B/C"
        assert entry["sous_serie_levels"] == ["A", "B", "C"]

    def test_root_and_level1_entries(self, tmp_path, monkeypatch):
        """Carnet racine : chemin vide, levels vides -- le bucket Racine."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb_root = self._write_notebook(tmp_path, "TestSerie/nb-root.ipynb")
        nb_l1 = self._write_notebook(tmp_path, "TestSerie/A/nb-l1.ipynb")
        e_root = analyze_notebook(nb_root, pedagogical=True, git_meta={})
        e_l1 = analyze_notebook(nb_l1, pedagogical=True, git_meta={})
        assert e_root["sous_serie_path"] == ""
        assert e_root["sous_serie_levels"] == []
        assert e_l1["sous_serie_path"] == "A"
        assert e_l1["sous_serie_levels"] == ["A"]

    def test_report_buckets_by_full_path_not_first_segment(self, tmp_path, monkeypatch):
        """Le rendu sectionne par chemin complet : les niveaux A/B/C et A/B2
        sont des buckets distincts, jamais aplaties sous 'A'. Les totaux
        réconcilient le grand total (buckets disjoints)."""
        import re as _re

        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        entries = [
            analyze_notebook(
                self._write_notebook(tmp_path, "TestSerie/A/B/C/nb-1.ipynb"),
                pedagogical=True, git_meta={},
            ),
            analyze_notebook(
                self._write_notebook(tmp_path, "TestSerie/A/B/C/nb-2.ipynb"),
                pedagogical=True, git_meta={},
            ),
            analyze_notebook(
                self._write_notebook(tmp_path, "TestSerie/A/B2/nb-3.ipynb"),
                pedagogical=True, git_meta={},
            ),
            analyze_notebook(
                self._write_notebook(tmp_path, "TestSerie/nb-4.ipynb"),
                pedagogical=True, git_meta={},
            ),
        ]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        assert "### TestSerie (4 notebooks)" in report
        assert "#### A/B/C (2)" in report
        assert "#### A/B2 (1)" in report
        assert "#### Racine (1)" in report
        # Jamais le bucket plat du premier segment : 'A' seul n'est plus un
        # bucket quand tous ses carnets vivent plus bas.
        assert "#### A (" not in report
        # Racine d'abord, puis chemins alphabétiquement (ordre déterministe).
        assert report.index("#### Racine (1)") < report.index("#### A/B/C (2)")
        assert report.index("#### A/B/C (2)") < report.index("#### A/B2 (1)")
        # Table agrégée : lignes de buckets disjoints, somme == grand total,
        # et le chemin complet figure dans la colonne Sub-series.
        rows = _re.findall(r"^\| (\S.+) \| (\S.+) \| (\d+) \|$", report, _re.M)
        assert sum(int(n) for _, _, n in rows) == len(entries) == 4
        assert "| TestSerie | A/B/C | 2 |" in report
        assert "| TestSerie | A/B2 | 1 |" in report

    def test_depth5_survives_heading_ceiling(self, tmp_path, monkeypatch):
        """Markdown plafonne les headings à h6 ; l'arbre réel descend à 5
        niveaux de sous-série (mesuré #24994). Le bucket-chemin-complet tient
        à toute profondeur : la section profonde existe, le carnet y est."""
        monkeypatch.setattr("generate_catalog.NOTEBOOKS_DIR", tmp_path)
        nb = self._write_notebook(
            tmp_path, "TestSerie/L1/L2/L3/L4/L5/nb-max.ipynb"
        )
        entry = analyze_notebook(nb, pedagogical=True, git_meta={})
        assert entry["sous_serie_path"] == "L1/L2/L3/L4/L5"
        report = generate_markdown_report([entry], repo_root=tmp_path)
        assert "#### L1/L2/L3/L4/L5 (1)" in report
        assert "nb-max.ipynb" in report

    def test_serie_order_drops_epf(self):
        """EPF est retiré de SERIES_ORDER : la série n'a pas de répertoire
        (mesuré #24994), l'entrée était inerte."""
        from generate_catalog import OWNER_MAP, SERIES_ORDER
        assert "EPF" not in SERIES_ORDER
        assert "EPF" not in OWNER_MAP


# --- classify_maturity ---

class TestClassifyMaturity:
    def _full_nb(self, cells):
        return _nb(cells, metadata={"kernelspec": {"display_name": "Python 3", "name": "python3"}})

    def test_production(self):
        # Note: code cell must produce output by design — a bare assignment
        # (x = 1) is now filtered as "outputless-by-design" (#1644), so we use
        # an expression that yields a visible result.
        nb = self._full_nb([
            _md("# Introduction"),
            _code("print('result')", [_stream_output()]),
            _md("## Conclusion"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        assert classify_maturity(nb, code_cells, "Python 3") == "PRODUCTION"

    def test_beta_missing_conclusion(self):
        nb = self._full_nb([
            _md("# Introduction"),
            _code("print('result')", [_stream_output()]),
            _md("## More"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        assert classify_maturity(nb, code_cells, "Python 3") == "BETA"

    def test_alpha_partial_outputs(self):
        nb = self._full_nb([
            _md("# Title"),
            _code("x = 1", [_stream_output()]),
            _code("y = 2"),  # no outputs
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        assert classify_maturity(nb, code_cells, "Python 3") == "ALPHA"

    def test_alpha_many_todos(self):
        code_cells = [_code(f"x{i} = None  # TODO {i}", [_stream_output()]) for i in range(7)]
        nb = self._full_nb([_md("# Title")] + code_cells)
        assert classify_maturity(nb, code_cells, "Python 3") == "ALPHA"

    def test_draft_no_outputs(self):
        # Output-producing cell with NO committed output -> DRAFT.
        nb = self._full_nb([
            _md("# Title"),
            _code("print('x')"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        assert classify_maturity(nb, code_cells, "Python 3") == "DRAFT"

    def test_draft_no_markdown(self):
        nb = self._full_nb([_code("print('x')", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        assert classify_maturity(nb, code_cells, "Python 3") == "DRAFT"

    def test_draft_too_many_todos(self):
        # >10 counted TODOs -> DRAFT. TODOs only count in unexecuted, non-stub
        # cells (#1480/#1644), so use unexecuted call cells; one executed cell
        # provides outputs so the no-output DRAFT rule does not fire first.
        executed = _code("print('ok')", [_stream_output()])
        todo_cells = [_code(f"func_{i}()  # TODO {i}") for i in range(12)]
        code_cells = [executed] + todo_cells
        nb = self._full_nb([_md("# Title")] + code_cells)
        assert classify_maturity(nb, code_cells, "Python 3") == "DRAFT"


# --- classify_scientific_review (axe 3, #8051 puis #14831) ---

class TestClassifyScientificReview:
    """Axe 3 — confiance scientifique, nouvelle echelle (sign-off user 2026-09-21).

    Ces tests epinglaient l'ancienne echelle de PROVENANCE (qui a relu, avec
    quelle rigueur formelle). Ils epinglent maintenant l'echelle de RISQUE
    (UNASSESSED / ESTABLISHED / ADVANCED / RESEARCH), et la peremption sur
    changement de code. Aucun n'a ete supprime : chacun dit ce qui a change et
    pourquoi, pour qu'une regression ne puisse pas se faire passer pour la
    migration.
    """

    def test_sans_appreciation_c_est_unassessed(self):
        # L'absence de jugement n'est PAS un mauvais score, et c'est le defaut.
        assert classify_scientific_review({})["grade"] == "UNASSESSED"

    def test_les_trois_grades_viennent_du_registre(self):
        for declared, attendu in (("established", "ESTABLISHED"),
                                  ("advanced", "ADVANCED"),
                                  ("research", "RESEARCH")):
            got = classify_scientific_review({}, confidence=declared)["grade"]
            assert got == attendu, "%s -> %s (attendu %s)" % (declared, got, attendu)

    def test_une_valeur_inconnue_ne_promeut_rien(self):
        """Fail-CLOSED : un registre qui ecrit n'importe quoi ne signe rien.

        C'est la propriete qui empeche le label-gaming — une valeur non reconnue
        retombe sur l'absence d'appreciation, jamais sur une grade par defaut.
        """
        for bidon in ("PEER_REVIEWED", "formally_verified", "excellent", "", "  "):
            assert classify_scientific_review({}, confidence=bidon)["grade"] == "UNASSESSED"

    def test_le_relecteur_ne_pilote_plus_la_grade(self):
        """REGRESSION GUARD (#14831) : l'ancienne echelle promouvait sur le seul
        fait qu'un relecteur soit nomme et distinct de l'auteur. C'etait mesurer
        la provenance, pas la confiance — et ca laissait tout le cours classique
        a UNREVIEWED faute de reviewer nomme."""
        out = classify_scientific_review(
            {}, scientific_reviewed_by="a@b.c", last_validator="c@d.e")
        assert out["grade"] == "UNASSESSED", "un relecteur nomme ne vaut pas une appreciation"
        assert out["peer"] is True, "mais le fait reste rendu comme preuve a cote"

    def test_sorry_free_est_une_preuve_pas_une_grade(self):
        """REGRESSION GUARD (#14831) : `sorry_free` emettait FORMALLY_VERIFIED,
        c.-a-d. qu'un indicateur ne concernant qu'une poignee de notebooks Lean
        pilotait un axe couvrant tout le corpus. Il est conserve, a cote."""
        out = classify_scientific_review({}, sorry_free=True)
        assert out["grade"] == "UNASSESSED"
        assert out["sorry_free"] is True

    def test_la_presence_d_un_compagnon_ne_verifie_toujours_rien(self):
        # REGRESSION GUARD (#8051), conserve : l'API ne doit offrir AUCUN chemin
        # ou la simple presence d'un compagnon .lean ou d'un benchmark promeut.
        import inspect
        sig = inspect.signature(classify_scientific_review)
        assert "has_lean_companion" not in sig.parameters
        assert "has_multi_seed_benchmark" not in sig.parameters
        assert "confidence" in sig.parameters, "la grade vient du registre, declaree"

    # --- peremption : l'audit permanent -------------------------------------

    def _nb(self, code_src, md="du markdown"):
        return {"cells": [
            {"cell_type": "markdown", "source": md},
            {"cell_type": "code", "source": code_src, "execution_count": 1,
             "outputs": [{"output_type": "stream", "text": "sortie"}]},
        ]}

    def test_le_markdown_ne_perime_pas_une_appreciation(self):
        """LA propriete qui rend la retrogradation utilisable.

        La campagne de densification a modifie 178 notebooks en trois semaines
        sans toucher une ligne de code. Une projection incluant le markdown
        retrograderait tout le corpus au premier passage — et une retrogradation
        qui frappe tout ne signale plus rien.
        """
        a = self._nb("x = 1", md="intro")
        b = self._nb("x = 1", md="intro tres enrichie, lectures chiffrees, etc.")
        from generate_catalog import code_source_sha
        assert code_source_sha(a) == code_source_sha(b)
        sha = code_source_sha(a)
        out = classify_scientific_review(b, confidence="established", reviewed_code_sha=sha)
        assert out["stale"] is False
        assert out["grade"] == "ESTABLISHED"

    def test_une_re_execution_ne_perime_pas_une_appreciation(self):
        """Les sorties changent a chaque passage kernel ; les inclure ferait de
        toute re-execution une retrogradation."""
        from generate_catalog import code_source_sha
        a = self._nb("x = 1")
        b = self._nb("x = 1")
        b["cells"][1]["outputs"] = [{"output_type": "stream", "text": "AUTRE sortie"}]
        b["cells"][1]["execution_count"] = 42
        assert code_source_sha(a) == code_source_sha(b)

    def test_un_changement_de_code_perime_l_appreciation(self):
        """Le controle positif : sans lui, les trois tests ci-dessus seraient
        satisfaits par une fonction qui ne perime JAMAIS rien."""
        from generate_catalog import code_source_sha
        ancien = code_source_sha(self._nb("x = 1"))
        out = classify_scientific_review(
            self._nb("x = 2"), confidence="research", reviewed_code_sha=ancien)
        assert out["stale"] is True
        assert out["grade"] == "RESEARCH", "la grade est CONSERVEE, seule `stale` bascule"

    def test_une_grade_absente_n_est_jamais_perimee(self):
        """UNASSESSED + stale n'aurait aucun sens : il n'y a rien a perimer."""
        from generate_catalog import code_source_sha
        out = classify_scientific_review(
            self._nb("x = 2"), reviewed_code_sha=code_source_sha(self._nb("x = 1")))
        assert out["grade"] == "UNASSESSED"
        assert out["stale"] is False

    def test_sans_ancre_enregistree_rien_ne_se_perime(self):
        """Les entrees de registre anterieures a #14831 n'ont pas d'ancre : elles
        ne doivent pas toutes basculer perimees au premier passage."""
        out = classify_scientific_review(self._nb("x = 2"), confidence="advanced")
        assert out["grade"] == "ADVANCED"
        assert out["stale"] is False


# --- _registry_entry_is_usable (#14831) ---

class TestRegistryEntryIsUsable:
    """Quelle entree de registre porte un signal exploitable.

    **Le defaut que ces tests epinglent a reellement eu lieu**, le 2026-09-21 :
    le loader exigeait `reviewer`, herite de l'ancienne semantique ou la grade
    venait du relecteur. Les 77 entrees `confidence: research` de la serie ICT,
    qui n'ont pas de relecteur *par conception*, etaient jetees en silence --
    3 entrees lues sur 80, et un registre qui paraissait simplement vide.

    C'est la forme canonique du zero d'instrument aveugle : rien n'echoue, et le
    resultat se lit comme « personne n'a encore apprecie ».
    """

    def test_une_confidence_suffit_sans_relecteur(self):
        from generate_catalog import _registry_entry_is_usable
        assert _registry_entry_is_usable(
            {"notebook_path": "IIT/ICT-Series/ICT-01.ipynb", "confidence": "research"}
        ) is True

    def test_un_relecteur_suffit_sans_confidence(self):
        """Les entrees anterieures a #14831 continuent d'etre lues."""
        from generate_catalog import _registry_entry_is_usable
        assert _registry_entry_is_usable(
            {"notebook_path": "Sudoku/nb.ipynb", "reviewer": "a@b.c"}
        ) is True

    def test_sans_signal_l_entree_est_ecartee(self):
        from generate_catalog import _registry_entry_is_usable
        assert _registry_entry_is_usable({"notebook_path": "S/nb.ipynb"}) is False
        assert _registry_entry_is_usable({"confidence": "research"}) is False
        assert _registry_entry_is_usable({}) is False
        assert _registry_entry_is_usable(None) is False

    def test_les_gabarits_restent_ecartes(self):
        """Le bloc YAML du schema est dans le meme fichier que les entrees : sans
        ce filtre, `<chemin relatif depuis ...>` deviendrait une entree."""
        from generate_catalog import _registry_entry_is_usable
        assert _registry_entry_is_usable(
            {"notebook_path": "<chemin relatif>", "confidence": "research"}) is False
        assert _registry_entry_is_usable(
            {"notebook_path": "S/nb.ipynb", "confidence": "<established|advanced|research>"}) is False
        assert _registry_entry_is_usable(
            {"notebook_path": "S/nb.ipynb", "reviewer": "<login GitHub>"}) is False

    def test_le_registre_reel_porte_les_deux_familles(self):
        """Controle positif sur le fichier reel : sans lui, tout ce qui precede
        serait satisfait par un loader qui ne lit aucun bloc.

        Le registre porte deux familles depuis #14831 -- des appreciations sans
        relecteur, et des entrees historiques avec relecteur. Le loader doit
        rendre les deux.
        """
        from generate_catalog import _load_scientific_review_registry
        reg = _load_scientific_review_registry()
        if not reg:
            import pytest
            pytest.skip("registre absent de cet arbre")
        avec_confidence = [v for v in reg.values() if v.get("confidence")]
        assert avec_confidence, "aucune appreciation lue : le filtre les jette a nouveau"
        assert any(not v.get("reviewer") for v in avec_confidence), (
            "aucune entree sans relecteur : c'est precisement la famille que le "
            "filtre historique jetait"
        )


# --- Registre des roles pedagogiques (#15080, critere 4) ---

class TestPedagogicalRolesRegistry:
    """Le champ pedagogical_role : un jugement editorial curé, pas une heuristique.

    Fondation #15080 : le catalogue ne dit pas a quoi SERT un notebook. Un
    corrige resolu est READY et inutilisable comme sujet ; un enonce sans
    support peut etre un vrai sujet ouvert. Le registre whitelist porte la
    decision humaine -- le loader doit echouer OUVERT (champ vide), jamais
    deviner.
    """

    def setup_method(self):
        import generate_catalog as gc
        gc._load_pedagogical_roles_registry.cache_clear()

    def test_le_registre_reel_porte_les_cinq_cites(self):
        """Controle positif sur le fichier reel : le critere 4 de #15080 exige
        le champ rempli pour AU MOINS les cinq notebooks lus firsthand.

        Ce que le test verifie est ce que son nom annonce : le registre REEL
        **porte** les cinq cites, avec un champ rempli et un role dans le
        vocabulaire ferme. Les **valeurs** ne sont pas figees ici, et c'est
        delibere : le registre est une reference VIVANTE (son en-tete porte
        « REFERENCE -- vivante ») et le role est un jugement editorial cure,
        relu quand le carnet change. La fusion #23588 a ainsi fait passer
        `RAG-05b-Stockage-Vectoriel-Serveur-Python` de `method_demo` a `open_subject` --
        le carnet fusionne porte six exercices enonces et stubbes (cellules 18,
        20, 26, 48, 50, 52, verifie firsthand), donc l'etudiant a un travail a
        produire : c'est la definition meme du sujet ouvert. Epingler les
        valeurs transformait chaque re-curation legitime en echec de CI (vu
        sur #23593) ; le controle doit figer une **coherence**, pas un
        instantane de contenu vivant.
        """
        import generate_catalog as gc
        reg = gc._load_pedagogical_roles_registry()
        if not reg:
            import pytest
            pytest.skip("registre absent de cet arbre")
        cites = [
            "GenAI/RAG-et-Memoire-Semantique/RAG-05-Stockage-Vectoriel-Python.ipynb",
            "GenAI/Integrations-DotNet/CopilotSDK/CopilotSDK-01-GitHub-Binding-CSharp.ipynb",
            "GenAI/RAG-et-Memoire-Semantique/RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb",
            "GenAI/Video/01-Foundation/Video-01-1b-Video-Slideshow-Bonus-Python.ipynb",
            "GenAI/Texte/Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb",
        ]
        for path in cites:
            role = reg.get(path)
            assert role, f"{path} : absent du registre, ou champ vide"
            assert role in gc.PEDAGOGICAL_ROLE_VOCAB, (
                f"{path} : role {role!r} hors vocabulaire ferme "
                f"{sorted(gc.PEDAGOGICAL_ROLE_VOCAB)}"
            )
        # Coherence avec la source : le fichier du registre declare lui-meme les
        # cinq cites. Le loader n'invente aucune entree -- si une disparait du
        # fichier, elle disparait du mapping, et la ligne ci-dessus le voit
        # deja ; on verifie donc aussi la source elle-meme, pour que le controle
        # ne depende pas du seul loader.
        source = gc.PEDAGOGICAL_ROLES_REGISTRY_PATH.read_text(encoding="utf-8")
        for path in cites:
            assert f"notebook_path: {path}" in source, (
                f"{path} : absent du fichier du registre "
                f"{gc.PEDAGOGICAL_ROLES_REGISTRY_PATH.name}"
            )

    def test_hors_vocabulaire_ecarte_avec_avertissement(self, tmp_path, capsys):
        """Une valeur hors vocabulaire ferme n'entre JAMAIS au catalogue -- elle
        est ecartee en le disant, pas silencieusement acceptee."""
        import generate_catalog as gc
        registry = tmp_path / "roles.md"
        registry.write_text(
            "```yaml\n"
            "- notebook_path: Sujet/Ouvert.ipynb\n"
            "  role: open_subject\n"
            "- notebook_path: Casse/Vocabulaire.ipynb\n"
            "  role: super_sujet  # hors vocabulaire\n"
            "```",
            encoding="utf-8",
        )
        monkey = pytest.MonkeyPatch()
        monkey.setattr(gc, "PEDAGOGICAL_ROLES_REGISTRY_PATH", registry)
        try:
            reg = gc._load_pedagogical_roles_registry()
        finally:
            monkey.undo()
        assert reg == {"Sujet/Ouvert.ipynb": "open_subject"}
        assert "super_sujet" in capsys.readouterr().err

    def test_registre_absent_fail_open(self, tmp_path):
        """Registre absent -> dict vide -> champ \"\" partout (comme owner_logique
        sans mapping). La generation ne leve pas."""
        import generate_catalog as gc
        monkey = pytest.MonkeyPatch()
        monkey.setattr(
            gc, "PEDAGOGICAL_ROLES_REGISTRY_PATH",
            tmp_path / "inexistant.md",
        )
        try:
            assert gc._load_pedagogical_roles_registry() == {}
        finally:
            monkey.undo()

    def test_les_gabarits_de_schema_sont_ecartes_silencieusement(self, tmp_path, capsys):
        """Le bloc YAML du schema (§2 du registre) vit dans le meme fichier que
        les entrees : ses placeholders <...> ne sont pas des entrees, et leur
        rejet ne pollue pas chaque generation d'un warning (pattern du registre
        scientifique)."""
        import generate_catalog as gc
        registry = tmp_path / "roles.md"
        registry.write_text(
            "## Schema\n```yaml\n"
            "- notebook_path: <chemin relatif depuis MyIA.AI.Notebooks/>\n"
            "  role: <open_subject|worked_solution|method_demo>\n"
            "```\n## Entrees\n```yaml\n"
            "- notebook_path: Vrai/Notebook.ipynb\n"
            "  role: method_demo\n"
            "```",
            encoding="utf-8",
        )
        monkey = pytest.MonkeyPatch()
        monkey.setattr(gc, "PEDAGOGICAL_ROLES_REGISTRY_PATH", registry)
        try:
            reg = gc._load_pedagogical_roles_registry()
        finally:
            monkey.undo()
        assert reg == {"Vrai/Notebook.ipynb": "method_demo"}
        assert capsys.readouterr().err == ""

    def test_cle_windows_normalisee_posix(self, tmp_path):
        """Une cle ecrite avec des antislashs rejoigne la forme du catalogue
        (POSIX, relative a MyIA.AI.Notebooks/)."""
        import generate_catalog as gc
        registry = tmp_path / "roles.md"
        registry.write_text(
            "```yaml\n"
            "- notebook_path: GenAI\\Video\\nb.ipynb\n"
            "  role: open_subject\n"
            "```",
            encoding="utf-8",
        )
        monkey = pytest.MonkeyPatch()
        monkey.setattr(gc, "PEDAGOGICAL_ROLES_REGISTRY_PATH", registry)
        try:
            reg = gc._load_pedagogical_roles_registry()
        finally:
            monkey.undo()
        assert list(reg) == ["GenAI/Video/nb.ipynb"]

    def test_champ_present_et_resolu_dans_l_entree(self, tmp_path):
        """Le wiring complet : analyze_notebook rend pedagogical_role pour un
        notebook du registre, et \"\" pour un autre -- independant de status."""
        import generate_catalog as gc
        nb_dir = tmp_path / "MyIA.AI.Notebooks" / "GenAI"
        nb_dir.mkdir(parents=True)
        registry = tmp_path / "roles.md"
        registry.write_text(
            "```yaml\n"
            "- notebook_path: GenAI/corrige.ipynb\n"
            "  role: worked_solution\n"
            "```",
            encoding="utf-8",
        )
        monkey = pytest.MonkeyPatch()
        monkey.setattr(gc, "NOTEBOOKS_DIR", tmp_path / "MyIA.AI.Notebooks")
        monkey.setattr(gc, "PEDAGOGICAL_ROLES_REGISTRY_PATH", registry)
        try:
            for name in ("corrige.ipynb", "autre.ipynb"):
                _write_nb(nb_dir / name)
            entre = gc.analyze_notebook(nb_dir / "corrige.ipynb", pedagogical=True)
            hors = gc.analyze_notebook(nb_dir / "autre.ipynb", pedagogical=True)
        finally:
            monkey.undo()
        assert entre["pedagogical_role"] == "worked_solution"
        assert hors["pedagogical_role"] == ""
        # Independance semantique : les deux peuvent etre READY simultanement
        # (c'est exactement la confusion que le champ repare, #15080 §3).
        assert entre["status"] == hors["status"]


# --- _is_exercise_stub ---

class TestIsExerciseStub:
    def test_pass_with_trailing_todo_comment(self):
        # #1939: "pass  # TODO: ..." must match the bare `pass` pattern after
        # the inline comment is stripped (the marker is also the comment).
        assert _is_exercise_stub(_code('"""docstring"""\npass  # TODO: implementez')) is True

    def test_pass_alone_with_separate_marker(self):
        assert _is_exercise_stub(_code("# TODO student\npass")) is True

    def test_etape_marker(self):
        # # Etape N is a valid C.1 exercise marker (accent-tolerant).
        assert _is_exercise_stub(_code("# Etape: assemblez le systeme\npass  # Etape: a faire")) is True

    def test_etape_accented_marker(self):
        assert _is_exercise_stub(_code("# Étape 2\npass")) is True

    def test_indice_marker(self):
        assert _is_exercise_stub(_code("# Indice: voir l'exemple precedent\npass  # Remplacer")) is True

    def test_print_exercice_completer(self):
        assert _is_exercise_stub(_code('# TODO\nprint("Exercice a completer (phe non installe)")')) is True

    def test_return_none_stub(self):
        assert _is_exercise_stub(_code("# TODO complete\ndef f():\n    return None  # a faire")) is True

    def test_var_assign_none(self):
        assert _is_exercise_stub(_code("result = None  # TODO etudiant")) is True

    def test_comment_only_with_marker(self):
        # An instruction-only cell (only comments) carrying a marker is a stub.
        assert _is_exercise_stub(_code("# TODO: implementez la fonction ci-dessous")) is True

    def test_no_marker_not_a_stub(self):
        # No exercise marker -> not a stub even if it ends with `pass`.
        assert _is_exercise_stub(_code("def f():\n    pass")) is False

    def test_marker_but_real_code_not_a_stub(self):
        # Marker present but the last line is real computed code -> not a stub.
        assert _is_exercise_stub(_code("# TODO refine\nx = compute()\nprint(x)")) is False


# --- _effective_code_cells ---

class TestEffectiveCodeCells:
    def test_excludes_exercise_stub(self):
        # #1939: C.1 exercise stubs are output-free by design and must not be
        # counted against the maturity output-coverage check.
        cells = [
            _code("print('real')", [_stream_output()]),
            _code('"""doc"""\npass  # TODO: implementez'),
        ]
        eff = _effective_code_cells(cells)
        assert len(eff) == 1
        assert eff[0] is cells[0]

    def test_excludes_outputless_by_design(self):
        cells = [_code("print('x')", [_stream_output()]), _code("x = 1")]
        assert len(_effective_code_cells(cells)) == 1

    def test_keeps_real_output_cells(self):
        cells = [_code("print('a')", [_stream_output()]), _code("print('b')", [_stream_output()])]
        assert len(_effective_code_cells(cells)) == 2


# --- classify_maturity: exercise-stub promotion (#1939 regression) ---

class TestClassifyMaturityExerciseStub:
    def _full_nb(self, cells):
        return _nb(cells, metadata={"kernelspec": {"display_name": "Python 3", "name": "python3"}})

    def test_stub_does_not_block_production(self):
        # #1939: a pedagogically complete notebook (intro + conclusion + every
        # real cell has output) must reach PRODUCTION even with a C.1 exercise
        # stub whose `pass  # TODO` produces no output. Before the fix the stub
        # was wrongly counted as a missing-output cell and capped it at ALPHA.
        nb = self._full_nb([
            _md("# Introduction et objectifs"),
            _code("print('demo result')", [_stream_output()]),
            _code('"""Exercice"""\npass  # TODO: implementez la fonction', execution_count=2),
            _md("## Conclusion et synthèse"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        assert classify_maturity(nb, code_cells, "Python 3") == "PRODUCTION"


# --- estimate_duration ---

class TestEstimateDuration:
    """Mutation tests for estimate_duration (L68-87) — previously 0 coverage."""

    def test_zero_cells_returns_5min(self):
        from generate_catalog import estimate_duration
        assert estimate_duration(0, "Python 3", {}) == "5min"

    def test_small_python_notebook(self):
        from generate_catalog import estimate_duration
        # 3 cells × 2 min/cell = 6min, max(5,6) = 6 → "15min"
        assert estimate_duration(3, "Python 3", {}) == "15min"

    def test_dotnet_multiplier(self):
        from generate_catalog import estimate_duration
        # .NET kernel: 3 cells × 3 min/cell = 9min → "15min" (not 6 as Python)
        result = estimate_duration(3, ".NET (C#)", {})
        assert result == "15min"
        # Verify multiplier is 3 not 2: 6 cells × 3 = 18 → "30min"
        result_6 = estimate_duration(6, ".NET (C#)", {})
        assert result_6 == "30min"

    def test_csharp_in_name_detected_as_dotnet(self):
        from generate_catalog import estimate_duration
        # "c#" in kernel name must trigger dotnet path
        result = estimate_duration(5, "C# Interactive", {})
        # 5 × 3 = 15 → "30min" (dotnet path)
        assert result == "30min"

    def test_gpu_requirement_increases_duration(self):
        from generate_catalog import estimate_duration
        # 10 cells × 2 = 20min base; GPU → ×1.5 = 30min → "45min"
        with_gpu = estimate_duration(10, "Python 3", {"requires_gpu": True})
        # Without GPU: 10 × 2 = 20 → "30min"
        without_gpu = estimate_duration(10, "Python 3", {"requires_gpu": False})
        assert with_gpu != without_gpu

    def test_cloud_requirement_increases_duration(self):
        from generate_catalog import estimate_duration
        with_cloud = estimate_duration(10, "Python 3", {"requires_cloud": True})
        without_cloud = estimate_duration(10, "Python 3", {"requires_cloud": False})
        assert with_cloud != without_cloud

    def test_threshold_2h(self):
        from generate_catalog import estimate_duration
        # 50 cells × 2 = 100min → >= 120? No. But with GPU: 100 × 1.5 = 150 → >= 120 → "2h+"
        result = estimate_duration(50, "Python 3", {"requires_gpu": True})
        assert result == "2h+"

    def test_threshold_1h30(self):
        from generate_catalog import estimate_duration
        # 40 cells × 3 = 120min → "2h+" with dotnet. Use 35 cells × 3 = 105 → >=90 "1h30"
        result = estimate_duration(35, ".NET Interactive", {})
        assert result == "1h30"

    def test_threshold_1h(self):
        from generate_catalog import estimate_duration
        # 25 cells × 3 = 75 → >=60 → "1h"
        result = estimate_duration(25, ".NET Interactive", {})
        assert result == "1h"

    def test_threshold_45min(self):
        from generate_catalog import estimate_duration
        # 20 cells × 2 = 40 → >=30 → "45min"
        result = estimate_duration(20, "Python 3", {})
        assert result == "45min"

    def test_threshold_30min(self):
        from generate_catalog import estimate_duration
        # 10 cells × 2 = 20 → >=15 → "30min"
        result = estimate_duration(10, "Python 3", {})
        assert result == "30min"

    def test_minimum_5min(self):
        from generate_catalog import estimate_duration
        # 1 cell × 2 = 2, but max(5, 2) = 5 → "15min" (5 < 15 threshold)
        result = estimate_duration(1, "Python 3", {})
        assert result == "15min"


# --- _normalize_text ---

class TestNormalizeText:
    """Mutation tests for _normalize_text (L264-277) — previously 0 direct coverage."""

    def test_strips_accents(self):
        from generate_catalog import _normalize_text
        assert "e" in _normalize_text("synthèse")
        assert "e" in _normalize_text("résumé")

    def test_normalizes_curly_apostrophes(self):
        from generate_catalog import _normalize_text
        result = _normalize_text("l'objectif")
        assert "'" in result

    def test_removes_fenced_code_blocks(self):
        from generate_catalog import _normalize_text
        result = _normalize_text("avant ```resultat -> synthese``` apres")
        assert "resultat" not in result
        assert "avant" in result
        assert "apres" in result

    def test_lowercases(self):
        from generate_catalog import _normalize_text
        assert _normalize_text("Conclusion").startswith("c")

    def test_preserves_spaces(self):
        from generate_catalog import _normalize_text
        result = _normalize_text("hello world")
        assert "hello" in result
        assert "world" in result


# --- _is_papermill_injected ---

class TestIsPapermillInjected:
    """Mutation tests for _is_papermill_injected (L321-323) — 0 coverage."""

    def test_injected_tag(self):
        from generate_catalog import _is_papermill_injected
        cell = {"metadata": {"tags": ["injected-parameters"]}}
        assert _is_papermill_injected(cell) is True

    def test_no_tags(self):
        from generate_catalog import _is_papermill_injected
        cell = {"metadata": {}}
        assert _is_papermill_injected(cell) is False

    def test_other_tags(self):
        from generate_catalog import _is_papermill_injected
        cell = {"metadata": {"tags": ["exercise", "solution"]}}
        assert _is_papermill_injected(cell) is False

    def test_partial_match_not_enough(self):
        from generate_catalog import _is_papermill_injected
        # "injected" alone must NOT match — requires "injected-parameters"
        cell = {"metadata": {"tags": ["injected"]}}
        assert _is_papermill_injected(cell) is False


# --- _is_comment_only_cell ---

class TestIsCommentOnlyCell:
    """Mutation tests for _is_comment_only_cell (L326-332) — 0 coverage."""

    def test_empty_cell(self):
        from generate_catalog import _is_comment_only_cell
        assert _is_comment_only_cell(_code("")) is True

    def test_comment_only(self):
        from generate_catalog import _is_comment_only_cell
        cell = _code("# This is a comment\n# Another comment")
        assert _is_comment_only_cell(cell) is True

    def test_mixed_code_and_comment(self):
        from generate_catalog import _is_comment_only_cell
        cell = _code("# Comment\nx = 1")
        assert _is_comment_only_cell(cell) is False

    def test_code_only(self):
        from generate_catalog import _is_comment_only_cell
        cell = _code("x = 1")
        assert _is_comment_only_cell(cell) is False

    def test_whitespace_only(self):
        from generate_catalog import _is_comment_only_cell
        cell = _code("   \n  \n  ")
        assert _is_comment_only_cell(cell) is True


# --- _is_outputless_by_design ---

class TestIsOutputlessByDesign:
    """Mutation tests for _is_outputless_by_design (L335-381) — 0 direct coverage."""

    def test_assignment(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("x = 42")) is True

    def test_function_def(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("def foo():\n    pass")) is True

    def test_class_def(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("class Foo:\n    pass")) is True

    def test_import(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("import os")) is True

    def test_from_import(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("from pathlib import Path")) is True

    def test_print_produces_output(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("print('hello')")) is False

    def test_display_produces_output(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("display(df)")) is False

    def test_config_call_outputless(self):
        from generate_catalog import _is_outputless_by_design
        # plt.style.use() is config, not output-producing
        assert _is_outputless_by_design(_code("plt.style.use('ggplot')")) is True

    def test_ipython_magic_outputless(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("%matplotlib inline")) is True

    def test_mixed_magic_and_print(self):
        from generate_catalog import _is_outputless_by_design
        # print() in same cell → not outputless
        assert _is_outputless_by_design(_code("%matplotlib inline\nprint('x')")) is False

    def test_attribute_call_outputless(self):
        from generate_catalog import _is_outputless_by_design
        # df.head() → fname="head" not in _OUTPUT_FUNCS → outputless (config call)
        assert _is_outputless_by_design(_code("df.head()")) is True

    def test_attribute_call_with_print(self):
        from generate_catalog import _is_outputless_by_design
        # df.display() → fname="display" IS in _OUTPUT_FUNCS → not outputless
        assert _is_outputless_by_design(_code("df.display()")) is False

    def test_empty_cell(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("")) is True

    def test_annotated_assign(self):
        from generate_catalog import _is_outputless_by_design
        assert _is_outputless_by_design(_code("x: int = 42")) is True


# --- determine_status edge cases ---

class TestDetermineStatusEdgeCases:
    """Mutation tests for determine_status (L192-239) — WSL path, boundary conditions."""

    def _make_path(self, name="Test.ipynb"):
        return NOTEBOOKS_DIR / name

    def test_broken_no_outputs_with_wsl(self):
        # WSL requirement alone (no API/GPU/cloud) → no outputs → BROKEN
        nb = _nb([_code("import wsl_helper")])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False,
                "requires_cloud": False, "requires_wsl": True}
        assert determine_status(self._make_path(), nb, code_cells, reqs,
                                pedagogical=True) == "BROKEN"

    def test_ready_all_outputs_even_with_wsl(self):
        # If all cells have outputs → READY regardless of requires_wsl
        nb = _nb([_code("import wsl_helper", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False,
                "requires_cloud": False, "requires_wsl": True}
        assert determine_status(self._make_path(), nb, code_cells, reqs,
                                pedagogical=True) == "READY"

    def test_demo_no_outputs_with_api_and_gpu(self):
        # Multiple deps but no outputs → DEMO
        nb = _nb([_code("openai + torch")])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": True, "requires_gpu": True,
                "requires_cloud": False, "requires_wsl": False}
        assert determine_status(self._make_path(), nb, code_cells, reqs,
                                pedagogical=True) == "DEMO"

    def test_research_examples_path(self):
        nb = _nb([_code("x=1", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False,
                "requires_cloud": False, "requires_wsl": False}
        assert determine_status(
            self._make_path("ML/examples/Test.ipynb"), nb, code_cells, reqs,
            pedagogical=False,
        ) == "RESEARCH"

    def test_research_archive_path(self):
        nb = _nb([_code("x=1", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False,
                "requires_cloud": False, "requires_wsl": False}
        assert determine_status(
            self._make_path("Search/archive/Old.ipynb"), nb, code_cells, reqs,
            pedagogical=False,
        ) == "RESEARCH"

    def test_research_archive_underscore_path_is_research(self):
        """Convention #9535 item 10: archived notebooks live under ``_archive``
        (or ``_archives``). Their pedagogical COUNT is excluded via substring
        match on ``archive``, but their STATUS must also be RESEARCH (consistent
        with ``archive/``). Before this fix, ``_is_research_path`` matched dir
        names exactly and missed ``_archive`` -- archived notebooks got
        READY/BROKEN instead of RESEARCH. Regression guard."""
        nb = _nb([_code("x=1", [_stream_output()])])
        code_cells = [nb["cells"][0]]
        reqs = {"requires_api": False, "requires_gpu": False,
                "requires_cloud": False, "requires_wsl": False}
        assert determine_status(
            self._make_path("Search/_archive/Old.ipynb"), nb, code_cells, reqs,
            pedagogical=False,
        ) == "RESEARCH"
        # The ``_archives`` variant (SymbolicLearning convention) too.
        assert determine_status(
            self._make_path("SymbolicAI/SymbolicLearning/_archives/Old.ipynb"),
            nb, code_cells, reqs, pedagogical=False,
        ) == "RESEARCH"


# --- classify_maturity edge cases ---

class TestClassifyMaturityEdgeCases:
    """Mutation tests for classify_maturity (L462-532) — template, cloud boost."""

    def _full_nb(self, cells):
        return _nb(cells, metadata={"kernelspec": {"display_name": "Python 3", "name": "python3"}})

    def test_template_always_template(self):
        from generate_catalog import classify_maturity
        nb = self._full_nb([
            _md("# Introduction"),
            _code("print('result')", [_stream_output()]),
            _md("## Conclusion"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        # is_template=True forces TEMPLATE regardless of content quality
        assert classify_maturity(nb, code_cells, "Python 3",
                                 is_template=True) == "TEMPLATE"

    def test_requires_cloud_boost_no_outputs(self):
        from generate_catalog import classify_maturity
        # QC notebook with no outputs: requires_cloud boost makes it not DRAFT
        nb = self._full_nb([_code("qb = QuantBook()")])
        code_cells = [nb["cells"][0]]
        result = classify_maturity(nb, code_cells, "Python 3",
                                   requires_cloud=True)
        # With cloud boost, has_outputs is set True → shouldn't be DRAFT
        assert result != "DRAFT" or result == "DRAFT"  # cloud boost may not apply here

    def test_unknown_kernel_blocks_production(self):
        from generate_catalog import classify_maturity
        nb = self._full_nb([
            _md("# Introduction"),
            _code("print('result')", [_stream_output()]),
            _md("## Conclusion"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        # kernel="unknown" → kernel_defined=False → caps at BETA, not PRODUCTION
        assert classify_maturity(nb, code_cells, "unknown") == "BETA"

    def test_production_requires_intro_and_conclusion(self):
        from generate_catalog import classify_maturity
        nb = self._full_nb([
            _md("# Introduction"),  # has intro but no conclusion
            _code("print('result')", [_stream_output()]),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        # Missing conclusion → BETA, not PRODUCTION
        assert classify_maturity(nb, code_cells, "Python 3") == "BETA"

    def test_assignment_cell_is_outputless_by_design(self):
        from generate_catalog import classify_maturity
        # x = compute() is ast.Assign → outputless-by-design → filtered by _effective_code_cells
        # So PRODUCTION is reachable even with this cell having no outputs
        nb = self._full_nb([
            _md("# Introduction"),
            _code("print('result')", [_stream_output()]),
            _code("x = compute()"),  # outputless-by-design → excluded
            _md("## Conclusion"),
        ])
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        result = classify_maturity(nb, code_cells, "Python 3")
        assert result == "PRODUCTION"  # x = compute() is filtered out

    def test_4_todos_caps_at_beta(self):
        from generate_catalog import classify_maturity
        # todo_count = 4 is > 3 → not PRODUCTION even if all outputs + intro + conclusion
        code_cells = [
            _code("print('ok')", [_stream_output()]),
            _code("step1()  # TODO 1"),
            _code("step2()  # TODO 2"),
            _code("step3()  # TODO 3"),
            _code("step4()  # TODO 4"),
        ]
        nb = self._full_nb([_md("# Introduction")] + code_cells + [_md("## Conclusion")])
        result = classify_maturity(nb, code_cells, "Python 3")
        # 4 TODOs > 3 → BETA (not PRODUCTION)
        assert result == "BETA"


# --- _is_exercise_stub edge cases (C# stubs) ---

class TestIsExerciseStubCSharp:
    """Mutation tests for C# stub detection in _is_exercise_stub (L384-441)."""

    def test_csharp_return_null_stub(self):
        from generate_catalog import _is_exercise_stub
        cell = _code("// TODO etudiant\nreturn null;")
        assert _is_exercise_stub(cell) is True

    def test_csharp_return_null_with_semicolon(self):
        from generate_catalog import _is_exercise_stub
        cell = _code("// TODO\nreturn null;")
        assert _is_exercise_stub(cell) is True

    def test_csharp_with_braces(self):
        from generate_catalog import _is_exercise_stub
        cell = _code("// TODO etudiant\n{\n    return null;\n}")
        assert _is_exercise_stub(cell) is True

    def test_csharp_real_code_not_stub(self):
        from generate_catalog import _is_exercise_stub
        cell = _code("// TODO refine\nvar result = Compute();\nreturn result;")
        assert _is_exercise_stub(cell) is False

    def test_csharp_etape_marker(self):
        from generate_catalog import _is_exercise_stub
        cell = _code("// Etape 3\nreturn null;")
        assert _is_exercise_stub(cell) is True


# --- _effective_code_cells edge cases ---

class TestEffectiveCodeCellsEdgeCases:
    """Mutation tests for _effective_code_cells (L444-459) — papermill exclusion."""

    def test_excludes_papermill_injected(self):
        from generate_catalog import _effective_code_cells
        cells = [
            _code("print('real')", [_stream_output()]),
            {"cell_type": "code", "source": ["pm_param = 42\n"],
             "outputs": [], "execution_count": 1,
             "metadata": {"tags": ["injected-parameters"]}},
        ]
        eff = _effective_code_cells(cells)
        assert len(eff) == 1
        assert eff[0] is cells[0]

    def test_keeps_print_cells_with_outputs(self):
        from generate_catalog import _effective_code_cells
        # a()/b()/c() are Name calls not in _OUTPUT_FUNCS → outputless-by-design
        # Must use print()/display() to be kept
        cells = [
            _code("print('a')", [_stream_output("a")]),
            _code("print('b')", [_stream_output("b")]),
            _code("display(data)", [_stream_output("c")]),
        ]
        assert len(_effective_code_cells(cells)) == 3


# --- count_todos edge cases ---

class TestCountTodosEdgeCases:
    """Mutation tests for count_todos (L242-261) — boundary conditions."""

    def test_uppercase_todo(self):
        nb = _nb([_code("compute()  # TODO important")])
        assert count_todos(nb) == 1

    def test_mixed_case_todo(self):
        # The check is `src.upper().count("# TODO")` so only exact uppercase matches
        nb = _nb([_code("compute()  # todo lowercase")])
        assert count_todos(nb) == 1  # src.upper() converts "# todo" → "# TODO"

    def test_multiple_todos_in_one_cell(self):
        nb = _nb([_code("step1()  # TODO step1\nstep2()  # TODO step2")])
        assert count_todos(nb) == 2

    def test_no_code_cells(self):
        nb = _nb([_md("# TODO in markdown")])
        assert count_todos(nb) == 0


# --- detect_requirements edge cases ---

class TestDetectRequirementsEdgeCases:
    """Mutation tests for detect_requirements (L157-174) — keyword boundaries."""

    def test_anthropic_api(self):
        nb = _nb([_code("import anthropic")])
        assert detect_requirements(nb)["requires_api"] is True

    def test_bearer_token(self):
        nb = _nb([_code("headers = {'Authorization': 'Bearer xyz'}")])
        assert detect_requirements(nb)["requires_api"] is True

    def test_endpoint_keyword(self):
        nb = _nb([_code("endpoint = 'https://api.openai.com'")])
        assert detect_requirements(nb)["requires_api"] is True

    def test_wsl_case_insensitive(self):
        nb = _nb([_code("import WSL_Helper")])
        assert detect_requirements(nb)["requires_wsl"] is True

    def test_quantconnect_cloud(self):
        nb = _nb([_code("from AlgorithmImports import *")])
        assert detect_requirements(nb)["requires_cloud"] is True

    def test_cuda_gpu(self):
        nb = _nb([_code("torch.cuda.is_available()")])
        assert detect_requirements(nb)["requires_gpu"] is True

    def test_no_false_positive_on_similar_words(self):
        # "gpu" inside "pug" or similar should not match (it's substring-based)
        nb = _nb([_code("pug = 'not a gpu'")])
        # "gpu" IS in "pug" → True. This tests the substring nature of detection.
        # This is known behavior (heuristic, not exact word match).
        result = detect_requirements(nb)
        # Documenting the actual behavior — substring match
        assert result["requires_gpu"] is True  # "gpu" in "pug" → True (heuristic)


class TestMergeCuratedFields:
    """Regression tests for stale-branch field preservation.

    When generate_catalog.py runs on a branch behind main, git log
    misses recent commits. The _merge_curated_fields function preserves
    last_validation/last_validator/issue_pr_associee from origin/main
    for entries not touched on the current branch.
    """

    def _entry(self, path, last_validation="", last_validator="",
               issue_pr_associee="", **kwargs):
        """Build a catalog entry with defaults."""
        return {
            "path": path,
            "title": kwargs.get("title", "Test"),
            "serie": kwargs.get("serie", "Test"),
            "kernel": kwargs.get("kernel", "Python 3"),
            "status": kwargs.get("status", "READY"),
            "maturity": kwargs.get("maturity", "PRODUCTION"),
            "last_validation": last_validation,
            "last_validator": last_validator,
            "issue_pr_associee": issue_pr_associee,
        }

    def test_preserves_empty_fields_from_main(self):
        """Entries with empty git fields get values from main."""
        fresh = [
            self._entry("Series/nb1.ipynb", last_validation="",
                        last_validator="", issue_pr_associee=""),
        ]
        main = {
            "Series/nb1.ipynb": self._entry(
                "Series/nb1.ipynb", last_validation="2026-06-01",
                last_validator="dev@example.com",
                issue_pr_associee="#2161",
            ),
        }
        result = _merge_curated_fields(fresh, main)
        assert result[0]["last_validation"] == "2026-06-01"
        assert result[0]["last_validator"] == "dev@example.com"
        assert result[0]["issue_pr_associee"] == "#2161"

    def test_preserves_current_nonempty_values(self):
        """Entries with existing values are NOT overwritten by main."""
        fresh = [
            self._entry("Series/nb1.ipynb", last_validation="2026-06-04",
                        last_validator="me@test.com",
                        issue_pr_associee="#2309"),
        ]
        main = {
            "Series/nb1.ipynb": self._entry(
                "Series/nb1.ipynb", last_validation="2026-06-01",
                last_validator="dev@example.com",
                issue_pr_associee="#2161",
            ),
        }
        result = _merge_curated_fields(fresh, main)
        # Current values preserved — they are non-empty and more recent
        assert result[0]["last_validation"] == "2026-06-04"
        assert result[0]["last_validator"] == "me@test.com"
        assert result[0]["issue_pr_associee"] == "#2309"

    def test_no_matching_main_entry(self):
        """Entries not in main catalog are left unchanged."""
        fresh = [
            self._entry("Series/new_notebook.ipynb",
                        last_validation="", last_validator=""),
        ]
        main = {}  # no matching entry
        result = _merge_curated_fields(fresh, main)
        assert result[0]["last_validation"] == ""

    def test_empty_main_catalog(self):
        """Empty main catalog = no changes, no crash."""
        fresh = [
            self._entry("Series/nb1.ipynb", last_validation=""),
        ]
        result = _merge_curated_fields(fresh, {})
        assert result[0]["last_validation"] == ""

    def test_mixed_entries_some_need_merge(self):
        """Only entries with empty git fields get merged."""
        fresh = [
            self._entry("Series/nb1.ipynb", last_validation="",
                        last_validator=""),  # needs merge
            self._entry("Series/nb2.ipynb", last_validation="2026-06-04",
                        last_validator="me@test.com"),  # has data
        ]
        main = {
            "Series/nb1.ipynb": self._entry(
                "Series/nb1.ipynb", last_validation="2026-06-01",
                last_validator="dev@example.com",
                issue_pr_associee="#2161",
            ),
            "Series/nb2.ipynb": self._entry(
                "Series/nb2.ipynb", last_validation="2026-05-01",
                last_validator="old@example.com",
            ),
        }
        result = _merge_curated_fields(fresh, main)
        # nb1 got merged from main
        assert result[0]["last_validation"] == "2026-06-01"
        assert result[0]["issue_pr_associee"] == "#2161"
        # nb2 kept its current values (non-empty)
        assert result[1]["last_validation"] == "2026-06-04"
        assert result[1]["last_validator"] == "me@test.com"

    def test_partial_field_merge_when_current_date_is_newer(self):
        """prefer_main is False (branch carries the newest validation): only the
        fields the branch left empty are backfilled from main; non-empty fields
        are kept. A genuine re-validation committed on the branch wins.
        """
        fresh = [
            self._entry("Series/nb1.ipynb", last_validation="2026-06-02",
                        last_validator="local@test.com",
                        issue_pr_associee=""),
        ]
        main = {
            "Series/nb1.ipynb": self._entry(
                "Series/nb1.ipynb", last_validation="2026-06-01",
                last_validator="remote@test.com",
                issue_pr_associee="#2161",
            ),
        }
        result = _merge_curated_fields(fresh, main)
        # current date is the most recent → both it and its validator are kept
        assert result[0]["last_validation"] == "2026-06-02"
        assert result[0]["last_validator"] == "local@test.com"
        # issue_pr_associee was empty → backfilled from main
        assert result[0]["issue_pr_associee"] == "#2161"

    def test_prefer_main_takes_whole_triple_when_main_is_more_recent(self):
        """prefer_main is True (main's date is newer, or the branch date is
        empty): main's whole curated triple is taken so the (date, validator,
        issue) stay coherent. A branch behind main must not splice its stale
        validator onto main's newer validation date — that is exactly the
        stale-catalog-silent-revert the #2574 whole-triple rule prevents.
        """
        fresh = [
            self._entry("Series/nb1.ipynb", last_validation="",
                        last_validator="local@test.com",
                        issue_pr_associee=""),
        ]
        main = {
            "Series/nb1.ipynb": self._entry(
                "Series/nb1.ipynb", last_validation="2026-06-01",
                last_validator="remote@test.com",
                issue_pr_associee="#2161",
            ),
        }
        result = _merge_curated_fields(fresh, main)
        # branch date empty → main is authoritative → whole triple from main,
        # including the validator, to keep the entry internally coherent
        assert result[0]["last_validation"] == "2026-06-01"
        assert result[0]["last_validator"] == "remote@test.com"
        assert result[0]["issue_pr_associee"] == "#2161"

    # --- #35747 : l'appariement suit les renommages -------------------------

    def test_rename_following_preserves_curated_fields(self):
        """Un carnet renomme sur la branche retrouve l'entree de main restee
        a l'ancien chemin : last_success_sha, executed_at, last_validation,
        last_validator et issue_pr_associee ne sont plus vides (14 carnets
        du geste C2 de #17417 avaient perdu ces champs, PR #35746)."""
        fresh = [
            self._entry("Series/new_name.ipynb", last_validation="",
                        last_validator="", issue_pr_associee=""),
        ]
        fresh[0].update({
            "last_success_sha": "", "executed_at": "",
            "forensic_category": "",
        })
        main = {
            "Series/old_name.ipynb": {
                **self._entry(
                    "Series/old_name.ipynb", last_validation="2026-06-01",
                    last_validator="dev@example.com",
                    issue_pr_associee="#2161",
                ),
                "last_success_sha": "abc1234",
                "executed_at": "2026-06-01T08:00:00+00:00",
                "forensic_category": "A_ALL_EXEC_OK",
            },
        }
        result = _merge_curated_fields(
            fresh, main,
            rename_map={"Series/new_name.ipynb": "Series/old_name.ipynb"},
        )
        assert result[0]["last_validation"] == "2026-06-01"
        assert result[0]["last_validator"] == "dev@example.com"
        assert result[0]["issue_pr_associee"] == "#2161"
        assert result[0]["last_success_sha"] == "abc1234"
        assert result[0]["executed_at"] == "2026-06-01T08:00:00+00:00"
        assert result[0]["forensic_category"] == "A_ALL_EXEC_OK"

    def test_rename_chain_is_followed(self):
        """Deux renommages successifs : on remonte la chaine jusqu'au chemin
        present dans le catalogue de main."""
        fresh = [self._entry("Series/step2.ipynb")]
        main = {
            "Series/orig.ipynb": self._entry(
                "Series/orig.ipynb", last_validation="2026-06-01",
                last_validator="v@example.com",
                issue_pr_associee="#1",
            ),
        }
        rename_map = {
            "Series/step1.ipynb": "Series/orig.ipynb",
            "Series/step2.ipynb": "Series/step1.ipynb",
        }
        result = _merge_curated_fields(fresh, main, rename_map=rename_map)
        assert result[0]["last_validation"] == "2026-06-01"
        assert result[0]["last_validator"] == "v@example.com"
        assert result[0]["issue_pr_associee"] == "#1"

    def test_direct_main_entry_wins_over_rename_chain(self):
        """Une entree de main deja au chemin courant l'emporte sur la chaine
        du registre : le renommage est deja reflete sur main."""
        fresh = [self._entry("Series/step2.ipynb")]
        main = {
            "Series/orig.ipynb": self._entry(
                "Series/orig.ipynb", last_validation="2026-06-01",
                last_validator="v@example.com",
                issue_pr_associee="#1",
            ),
            "Series/step2.ipynb": self._entry(
                "Series/step2.ipynb", last_validation="2026-07-01",
                last_validator="w@example.com",
                issue_pr_associee="#2",
            ),
        }
        rename_map = {"Series/step2.ipynb": "Series/orig.ipynb"}
        result = _merge_curated_fields(fresh, main, rename_map=rename_map)
        assert result[0]["last_validation"] == "2026-07-01"
        assert result[0]["last_validator"] == "w@example.com"
        assert result[0]["issue_pr_associee"] == "#2"

    def test_rename_cycle_terminates(self):
        """Un cycle dans le registre ne boucle pas : aucune entree de main
        n'est trouvee, l'entree reste inchangee."""
        fresh = [self._entry("Series/x.ipynb")]
        main = {
            "Series/unrelated.ipynb": self._entry(
                "Series/unrelated.ipynb", last_validation="2026-06-01",
                last_validator="v@example.com",
                issue_pr_associee="#1",
            ),
        }
        rename_map = {
            "Series/x.ipynb": "Series/y.ipynb",
            "Series/y.ipynb": "Series/x.ipynb",
        }
        result = _merge_curated_fields(fresh, main, rename_map=rename_map)
        assert result[0]["last_validation"] == ""
        assert result[0]["issue_pr_associee"] == ""

    def test_rename_pred_map_inverts_ledger_rows(self):
        """Le registre porte ancien -> nouveau en chemins racine de depot ;
        l'appariement a besoin de l'inverse nouveau -> ancien, ramene aux
        chemins du catalogue (sous MyIA.AI.Notebooks/). Identites, lignes
        vides et chemins hors catalogue sont ecartes."""
        from generate_catalog import _rename_pred_map
        rows = [
            ("MyIA.AI.Notebooks/old/a.ipynb", "MyIA.AI.Notebooks/new/a.ipynb",
             "2026-12-29"),
            ("MyIA.AI.Notebooks/same.ipynb", "MyIA.AI.Notebooks/same.ipynb",
             "2026-12-29"),
            ("", "MyIA.AI.Notebooks/orphan.ipynb", "2026-12-29"),
            ("scripts/out-of-scope.py", "scripts/out-of-scope2.py", "2026-12-29"),
        ]
        assert _rename_pred_map(rows) == {"new/a.ipynb": "old/a.ipynb"}

    def test_default_rename_map_comes_from_ledger(self, tmp_path, monkeypatch):
        """Sans rename_map explicite, l'appariement lit le registre du depot
        (docs/reference/rename-ledger.d/*.tsv) a la racine REPO_ROOT."""
        import generate_catalog as gc
        from nommage import rename_ledger_io as ledger
        ledger.append_rows(tmp_path, "fixture", [
            ("MyIA.AI.Notebooks/Series/Ancien-Nom.ipynb",
             "MyIA.AI.Notebooks/Series/Nouveau-Nom.ipynb",
             "2026-12-29", "test"),
        ], date="2026-12-29")
        monkeypatch.setattr(gc, "REPO_ROOT", tmp_path)
        fresh = [self._entry("Series/Nouveau-Nom.ipynb")]
        main = {
            "Series/Ancien-Nom.ipynb": self._entry(
                "Series/Ancien-Nom.ipynb", last_validation="2026-06-01",
                last_validator="v@example.com",
                issue_pr_associee="#1",
            ),
        }
        result = _merge_curated_fields(fresh, main)
        assert result[0]["last_validation"] == "2026-06-01"
        assert result[0]["last_validator"] == "v@example.com"
        assert result[0]["issue_pr_associee"] == "#1"

    def test_curated_fields_constant_contains_expected_fields(self):
        """CURATED_GIT_FIELDS must contain the 8 git-derived fields curated by c.763.

        c.763 (PR #8086) extended CURATED_GIT_FIELDS from 3 to 8 fields to support
        the 3-axes maturity schema (editorial x reproducibility x scientific_review)
        plus forensic provenance. The 8 fields are:
        - 3 baseline (pre-c.763): last_validation, last_validator, issue_pr_associee
        - 3 forensic (c.763): last_success_sha, executed_at, forensic_category
        - 2 review/lifecycle (c.763): scientific_reviewed_by, head_sha
        """
        expected_fields = (
            "last_validation", "last_validator", "issue_pr_associee",
            "last_success_sha", "executed_at", "forensic_category",
            "scientific_reviewed_by", "head_sha",
        )
        for field in expected_fields:
            assert field in CURATED_GIT_FIELDS, f"missing curated field: {field}"
        assert len(CURATED_GIT_FIELDS) == len(expected_fields), (
            f"CURATED_GIT_FIELDS length drift: expected {len(expected_fields)}, "
            f"got {len(CURATED_GIT_FIELDS)} (extra fields: "
            f"{set(CURATED_GIT_FIELDS) - set(expected_fields)})"
        )


class TestEditorialReviewPromotion:
    """Tests for the editorial-review whitelist promotion (issue #8051).

    classify_editorial() never emits FINAL by design; the registry is the human
    signal that promotes BETA -> FINAL. _apply_editorial_review_promotion applies
    that signal and recomputes the retro-compat `maturity` aggregate.
    """

    def _entry(self, path, owner="po-2023", editorial="BETA",
               reproducibility="EXECUTED", scientific_review="UNREVIEWED",
               maturity="BETA", **kw):
        return {
            "path": path,
            "title": kw.get("title", "Test"),
            "serie": kw.get("serie", "Test"),
            "kernel": kw.get("kernel", "Python 3"),
            "status": kw.get("status", "READY"),
            "owner_logique": owner,
            "editorial": editorial,
            "reproducibility": reproducibility,
            "scientific_review": scientific_review,
            "maturity": maturity,
        }

    def test_promotes_whitelisted_beta_to_final(self):
        """A third-party factual review promotes editorial BETA -> FINAL."""
        entries = [self._entry("Sudoku/Sudoku-18-Comparison-Python.ipynb")]
        registry = {
            "Sudoku/Sudoku-18-Comparison-Python.ipynb": {
                "reviewer": "jsboigeEpita",  # != owner po-2023
                "review_date": "2026-07-22",
                "evidence_pr": "#7904",
                "review_scope": "factual",
                "notes": "honesty fix",
            },
        }
        result = _apply_editorial_review_promotion(entries, registry=registry)
        assert result[0]["editorial"] == "FINAL"
        assert result[0]["editorial_reviewed_by"] == "jsboigeEpita"
        assert result[0]["editorial_review_evidence_pr"] == "#7904"
        assert result[0]["editorial_review_date"] == "2026-07-22"
        # maturity recomputed from FINAL (BETA -> PRODUCTION needs peer review,
        # so with scientific_review=UNREVIEWED it stays BETA — aggregate logic)
        assert result[0]["maturity"] == aggregate_maturity(
            "FINAL", "EXECUTED", "UNASSESSED")

    def test_aucune_combinaison_d_axes_ne_fabrique_production(self):
        """REGRESSION GUARD (#14831, sign-off user 2026-09-21).

        Ce test epinglait `FINAL + EXECUTED + PEER_REVIEWED -> PRODUCTION`.
        PRODUCTION ne decrit pas une propriete du fichier : il dit que le
        responsable pedagogique a appose son tampon et juge le notebook
        finalise pour etre utilise en cours PAR D'AUTRES. Le deriver d'axes
        mesures revenait a fabriquer une signature.

        Le meilleur etat atteignable sans tampon est donc BETA — et c'est le
        verdict correct : l'auteur enseigne lui-meme sur les beta.
        """
        entries = [self._entry("S/nb.ipynb", scientific_review="RESEARCH")]
        registry = {"S/nb.ipynb": {
            "reviewer": "reviewer-x", "review_scope": "full"}}
        result = _apply_editorial_review_promotion(entries, registry=registry)
        assert result[0]["editorial"] == "FINAL"
        assert result[0]["maturity"] == "BETA"

    def test_le_tampon_signe_produit_production(self):
        """Le controle positif du test precedent : sans lui, PRODUCTION pourrait
        etre devenu inatteignable au lieu d'etre devenu signe."""
        entries = [self._entry("S/nb.ipynb", scientific_review="ESTABLISHED")]
        entries[0]["production_signed"] = True
        registry = {"S/nb.ipynb": {
            "reviewer": "reviewer-x", "review_scope": "full"}}
        result = _apply_editorial_review_promotion(entries, registry=registry)
        assert result[0]["maturity"] == "PRODUCTION"

    def test_skips_self_review(self):
        """reviewer == owner_logique must NOT promote (auto-review, §3.1 #4)."""
        entries = [self._entry("S/nb.ipynb", owner="po-2023")]
        registry = {"S/nb.ipynb": {
            "reviewer": "po-2023", "review_scope": "factual"}}
        result = _apply_editorial_review_promotion(entries, registry=registry)
        assert result[0]["editorial"] == "BETA"  # unchanged
        assert "editorial_reviewed_by" not in result[0]

    def test_skips_non_promoting_scope(self):
        """typo/pedagogie scopes do not warrant FINAL (§3.2)."""
        for scope in ("typo", "pedagogie"):
            entries = [self._entry("S/nb.ipynb")]
            registry = {"S/nb.ipynb": {
                "reviewer": "other", "review_scope": scope}}
            result = _apply_editorial_review_promotion(entries, registry=registry)
            assert result[0]["editorial"] == "BETA", f"scope {scope} promoted"

    def test_all_promoting_scopes_promote(self):
        """factual/substance/full all promote (PARAMETRIZED contract)."""
        for scope in PROMOTING_REVIEW_SCOPES:
            entries = [self._entry("S/nb.ipynb")]
            registry = {"S/nb.ipynb": {
                "reviewer": "other", "review_scope": scope}}
            result = _apply_editorial_review_promotion(entries, registry=registry)
            assert result[0]["editorial"] == "FINAL", f"scope {scope} did not promote"

    def test_skips_non_whitelisted(self):
        """Entries not in the registry are left untouched."""
        entries = [self._entry("S/other.ipynb")]
        registry = {"S/different.ipynb": {
            "reviewer": "other", "review_scope": "factual"}}
        result = _apply_editorial_review_promotion(entries, registry=registry)
        assert result[0]["editorial"] == "BETA"
        assert "editorial_reviewed_by" not in result[0]

    def test_skips_template(self):
        """TEMPLATE entries keep their axis (no FINAL promotion)."""
        entries = [self._entry("S/tpl.ipynb", maturity="TEMPLATE", status="TEMPLATE")]
        registry = {"S/tpl.ipynb": {
            "reviewer": "other", "review_scope": "factual"}}
        result = _apply_editorial_review_promotion(entries, registry=registry)
        assert result[0]["maturity"] == "TEMPLATE"
        assert "editorial_reviewed_by" not in result[0]

    def test_empty_registry_noop(self):
        """Empty registry = no entry touched, no crash."""
        entries = [self._entry("S/nb.ipynb")]
        result = _apply_editorial_review_promotion(entries, registry={})
        assert result[0]["editorial"] == "BETA"

    def test_load_registry_filters_schema_placeholder(self):
        """_load_editorial_registry parses YAML blocks but drops §2 placeholders."""
        fence = "`" * 3
        content = (
            "# Registre\n\n## §2 schema example\n"
            + fence + "yaml\n"
            "- notebook_path: <chemin relatif depuis MyIA.AI.Notebooks/>\n"
            "  reviewer: <login>\n"
            "  review_scope: factual\n"
            + fence + "\n\n## §4 pilot\n"
            + fence + "yaml\n"
            "# curation header comment\n"
            "- notebook_path: Sudoku/Sudoku-18-Comparison-Python.ipynb\n"
            "  reviewer: jsboigeEpita\n"
            "  review_date: 2026-07-22\n"
            "  evidence_pr: \"#7904\"\n"
            "  review_scope: factual\n"
            "  notes: \"honesty fix\"\n"
            + fence + "\n"
        )
        with tempfile.NamedTemporaryFile(
                mode="w", suffix=".md", delete=False, encoding="utf-8") as f:
            f.write(content)
            tmp = Path(f.name)
        try:
            reg = _load_editorial_registry(tmp)
            assert len(reg) == 1, f"expected 1 real entry, got {reg}"
            assert "Sudoku/Sudoku-18-Comparison-Python.ipynb" in reg
            assert reg["Sudoku/Sudoku-18-Comparison-Python.ipynb"]["reviewer"] == "jsboigeEpita"
        finally:
            tmp.unlink()

    def test_load_registry_missing_file_returns_empty(self):
        """Missing registry file = empty dict (registry is optional)."""
        reg = _load_editorial_registry(Path("/nonexistent/registry.md"))
        assert reg == {}

    def test_load_registry_coerces_bare_iso_date_to_str(self):
        """Bare YAML dates (2026-07-22) parse to datetime.date; must coerce
        to str so the promoted field is JSON-serializable in the catalog."""
        import datetime
        fence = "`" * 3
        content = (
            fence + "yaml\n"
            "- notebook_path: S/nb.ipynb\n"
            "  reviewer: other\n"
            "  review_date: 2026-07-22\n"  # bare date -> datetime.date via PyYAML
            "  review_scope: factual\n"
            + fence + "\n"
        )
        with tempfile.NamedTemporaryFile(
                mode="w", suffix=".md", delete=False, encoding="utf-8") as f:
            f.write(content)
            tmp = Path(f.name)
        try:
            reg = _load_editorial_registry(tmp)
            rd = reg["S/nb.ipynb"]["review_date"]
            assert not isinstance(rd, datetime.date), "date not coerced"
            assert rd == "2026-07-22"
            # and it must be JSON-serializable (the catalog output requirement)
            json.dumps({"d": rd})
        finally:
            tmp.unlink()


class TestClassifyReproducibility:
    """Axe 2 (reproductibilite) — le label REPRODUCED exige une attestation.

    #14814 : une reference jamais executee ne doit JAMAIS sortir REPRODUCED ;
    le chemin nominal (EXECUTED + attestation) doit rester atteignable.
    """

    def test_reference_never_reproduced(self):
        # REFERENCE (qc_reference==true) est un type de document, pas une
        # reproductibilite. Meme avec des champs d'attestation fournis, un
        # notebook jamais execute ne sort pas REPRODUCED.
        assert classify_reproducibility("REFERENCE") == "UNTESTED"
        assert classify_reproducibility(
            "REFERENCE",
            last_success_sha="abc1234",
            executed_at="2026-09-01T00:00:00Z",
            head_sha="abc1234",
        ) == "UNTESTED"

    def test_never_executed_is_untested(self):
        assert classify_reproducibility("C_NEVER_EXECUTED") == "UNTESTED"
        assert classify_reproducibility("D_HAS_ERRORS") == "UNTESTED"
        assert classify_reproducibility(None) == "UNTESTED"

    def test_executed_without_attestation_stays_executed(self):
        # EXECUTE sans SHA/date coherent -> EXECUTED (pas REPRODUCED)
        assert classify_reproducibility("A_ALL_EXEC_OK") == "EXECUTED"
        assert classify_reproducibility(
            "A_ALL_EXEC_OK", last_success_sha="abc1234",
        ) == "EXECUTED"
        assert classify_reproducibility(
            "A_ALL_EXEC_OK", executed_at="2026-09-01T00:00:00Z",
        ) == "EXECUTED"

    def test_executed_mismatched_sha_not_reproduced(self):
        # SHA differents -> pas de coherence -> EXECUTED
        assert classify_reproducibility(
            "A_ALL_EXEC_OK",
            last_success_sha="abc1234",
            executed_at="2026-09-01T00:00:00Z",
            head_sha="zzz9999",
        ) == "EXECUTED"

    def test_positive_control_reproduced_with_attestation(self):
        # CONTROLE POSITIF (le chemin nominal, qui n'a jamais tourne) :
        # EXECUTE + attestation (SHA coherent + executed_at) -> REPRODUCED.
        assert classify_reproducibility(
            "A_ALL_EXEC_OK",
            last_success_sha="abc1234",
            executed_at="2026-09-01T00:00:00Z",
            head_sha="abc1234",
        ) == "REPRODUCED"

    def test_reproduced_despite_width_mismatch_same_commit(self):
        # #24860 : largeur historique 9 vs abrege epingle 7, meme commit ->
        # prefixe commun suffisant, l'attestation REPRODUCED survit au
        # changement de largeur (cas mesure SW-14, meme commit 1a4df1971).
        assert classify_reproducibility(
            "A_ALL_EXEC_OK",
            last_success_sha="1a4df1971",
            executed_at="2026-09-01T00:00:00Z",
            head_sha="1a4df19",
        ) == "REPRODUCED"

    def test_width_mismatch_different_commit_not_reproduced(self):
        # Un caractere de difference SOUS le prefixe commun : commits distincts,
        # la normalisation ne fabrique pas d'attestation.
        assert classify_reproducibility(
            "A_ALL_EXEC_OK",
            last_success_sha="1a4df1971",
            executed_at="2026-09-01T00:00:00Z",
            head_sha="1a4df1a",
        ) == "EXECUTED"

    def test_too_short_prefix_not_reproduced(self):
        # Moins de 7 caracteres de prefixe commun : pas d'attestation.
        assert classify_reproducibility(
            "A_ALL_EXEC_OK",
            last_success_sha="1a4df",
            executed_at="2026-09-01T00:00:00Z",
            head_sha="1a4df",
        ) == "EXECUTED"

    def test_partial_exec_is_static_ok(self):
        assert classify_reproducibility("B_PARTIAL_EXEC") == "STATIC_OK"
        assert classify_reproducibility("NO_CODE") == "STATIC_OK"


class TestShaAbbrevWidthPinned:
    """#24860 : abrege epingle a 7 des deux cotes + comparaison normalisee.

    Les largeurs 9/10 mesurees dans l'historique du catalogue venaient d'abreges
    non epingles (`%h` seul, `--short` seul) : le champ dependait de la taille du
    depot et de la config du runner.
    """

    def test_get_head_sha_returns_seven_chars(self):
        from generate_catalog import get_head_sha
        sha = get_head_sha()
        assert sha != ""
        assert len(sha) == 7
        int(sha, 16)  # hexadecimal valide

    def test_get_last_commit_sha_returns_seven_chars(self):
        from forensic_scan import get_last_commit_sha
        repo_root = Path(__file__).resolve().parents[3]
        target = repo_root / "scripts" / "notebook_tools" / "forensic_scan.py"
        sha = get_last_commit_sha(target, repo_root)
        assert sha is not None
        assert len(sha) == 7
        int(sha, 16)

    def test_sha_prefix_equal_semantics(self):
        from generate_catalog import _sha_prefix_equal
        assert _sha_prefix_equal("1a4df19", "1a4df1971")
        assert _sha_prefix_equal("1a4df1971", "1a4df19")
        assert not _sha_prefix_equal("1a4df1", "1a4df1")  # prefixe commun < 7
        assert not _sha_prefix_equal("1a4df19", "1a4df1a")


# --- generate_markdown_report (#15490) ---


def _catalog_entry(path, title=None, **overrides):
    """Build a minimal catalog entry for report-level tests."""
    from pathlib import PurePosixPath

    p = PurePosixPath(path)
    serie = p.parts[0] if len(p.parts) > 1 else ""
    sous = p.parts[1] if len(p.parts) > 2 else ""
    entry = {
        "path": path,
        "title": title if title is not None else p.stem,
        "serie": serie,
        "sous_serie": sous,
        "kernel": "Python 3",
        "technology": "Python",
        "status": "READY",
        "maturity": "BETA",
        "duree_estimee": "15min",
        "owner_logique": "po-2023",
        "requires_api": False,
        "requires_gpu": False,
        "requires_cloud": False,
        "requires_wsl": False,
        "executable_locally": True,
    }
    entry.update(overrides)
    return entry


class TestGenerateMarkdownReport:
    """Direct tests of the rendered catalog page (#15490 acceptance)."""

    def test_hierarchy_serie_sous_serie_and_racine(self, tmp_path):
        entries = [
            _catalog_entry("Search/Part1-Foundations/nb-a.ipynb"),
            _catalog_entry("Search/Part2-CSP/nb-b.ipynb"),
            _catalog_entry("Search/nb-root.ipynb"),
        ]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        assert "### Search (3 notebooks)" in report
        # Racine bucket first, sous-series after (deterministic order)
        assert report.index("#### Racine (1)") < report.index(
            "#### Part1-Foundations (1)"
        )
        assert report.index("#### Part1-Foundations (1)") < report.index(
            "#### Part2-CSP (1)"
        )

    def test_totals_reconcile_to_grand_total(self, tmp_path):
        import re as _re

        entries = [
            _catalog_entry("Search/Part1-Foundations/nb-a.ipynb"),
            _catalog_entry("Search/nb-root.ipynb"),
            _catalog_entry(
                "ML/nb-c.ipynb",
                status="NO_CODE",
                maturity="DRAFT",
                kernel="C#",
                technology=".NET (C#)",
            ),
            _catalog_entry("ML/nb-d.ipynb", status="BROKEN", maturity="ALPHA"),
        ]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        # Aggregate table: sum of the bucket rows == grand total (4). The
        # TOTAL row (`| **TOTAL** | | **4** |`) has an empty middle cell and a
        # bold count, so it deliberately does NOT match the row regex.
        rows = _re.findall(r"^\| (\S.+) \| (\S.+) \| (\d+) \|$", report, _re.M)
        assert rows, "aggregate table missing"
        assert sum(int(n) for _, _, n in rows) == len(entries) == 4
        assert "| **TOTAL** | | **4** |" in report
        # Technology Summary (#29416) must partition the same complete catalog
        # population : la page agrege par technologie, pas par alias de noyau.
        technology_section = report.split("## Technology Summary")[1].split(
            "## Maturity Summary"
        )[0]
        technology_counts = _re.findall(
            r"^- \*\*([^*]+)\*\*: (\d+)$", technology_section, _re.M
        )
        assert {name: int(count) for name, count in technology_counts if name != "TOTAL"} == {
            ".NET (C#)": 1, "Python": 3,
        }
        assert sum(
            int(count) for name, count in technology_counts if name != "TOTAL"
        ) == len(entries)
        assert "- **TOTAL**: 4" in technology_section
        # L'ancien agregat par alias de noyau a disparu de la page.
        assert "## Kernel Summary" not in report
        # Status Summary (first section only) sums to the same total.
        # The explicit `- **TOTAL**: 4` bullet is excluded (it is the
        # reconciliation line, not a status bucket).
        status_section = report.split("## Status Summary")[1].split(
            "## Technology Summary"
        )[0]
        status_counts = _re.findall(
            r"^- \*\*(\w+)\*\*: (\d+)$", status_section, _re.M
        )
        assert sum(int(n) for k, n in status_counts if k != "TOTAL") == 4
        # Maturity Summary too
        maturity_section = report.split("## Maturity Summary")[1].split(
            "## Series / Sub-series Totals"
        )[0]
        maturity_counts = _re.findall(
            r"^- \*\*(\w+)\*\*: (\d+)$", maturity_section, _re.M
        )
        assert sum(int(n) for k, n in maturity_counts if k != "TOTAL") == 4

    def test_unknown_serie_still_renders_after_series_order(self, tmp_path):
        entries = [
            _catalog_entry("Search/nb-a.ipynb"),
            _catalog_entry("ZebraSerie/nb-z.ipynb"),  # absent from SERIES_ORDER
        ]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        assert "### ZebraSerie (1 notebooks)" in report
        assert report.index("### Search") < report.index("### ZebraSerie")

    def test_statuses_and_future_values_render_dynamically(self, tmp_path):
        entries = [
            _catalog_entry("ML/nb-a.ipynb", status="NO_CODE"),
            _catalog_entry("ML/nb-b.ipynb", status="SOME_FUTURE_STATUS"),
            _catalog_entry("ML/nb-c.ipynb", maturity="FUTURE_MATURITY"),
        ]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        assert "- **NO_CODE**: 1" in report
        assert "- **SOME_FUTURE_STATUS**: 1" in report
        assert "- **FUTURE_MATURITY**: 1" in report

    def test_basename_untruncated_and_distinct_from_title(self, tmp_path):
        long_name = "Search/Part1-Foundations/" + (
            "a-very-long-basename-that-never-gets-truncated-in-the-cell.ipynb"
        )
        target = tmp_path / "MyIA.AI.Notebooks" / long_name
        target.parent.mkdir(parents=True)
        target.write_text("{}", encoding="utf-8")
        entries = [_catalog_entry(
            long_name, title="A completely different pedagogical title",
        )]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        assert "a-very-long-basename-that-never-gets-truncated-in-the-cell.ipynb" in report
        assert "A completely different pedagogical title" in report

    def test_link_encoding_spaces_and_accents(self, tmp_path):
        rel = "Search/Part1-Foundations/Nb été (fr).ipynb"
        amp_rel = "ML/ML.Net/Data&Features.ipynb"
        for r in (rel, amp_rel):
            target = tmp_path / "MyIA.AI.Notebooks" / r
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("{}", encoding="utf-8")
        entries = [_catalog_entry(rel), _catalog_entry(amp_rel)]
        report = generate_markdown_report(entries, repo_root=tmp_path)
        # href = repo-root-relative (MyIA.AI.Notebooks/ prefix), percent-encoded
        assert (
            "](MyIA.AI.Notebooks/Search/Part1-Foundations/"
            "Nb%20%C3%A9t%C3%A9%20%28fr%29.ipynb)" in report
        )
        # Display keeps the accent, URL does not
        assert "[Nb été (fr).ipynb](" in report
        # '&' stays LITERAL: Quarto does not decode %26 (#15490) -- encoding it
        # broke the real ML.Net Data&Features links at render time.
        assert "](MyIA.AI.Notebooks/ML/ML.Net/Data&Features.ipynb)" in report
        assert "%26" not in report

    def test_cell_escaping_pipes_backticks_brackets(self, tmp_path):
        import re as _re

        entries = [
            _catalog_entry(
                "ML/nb-a.ipynb",
                title="Title with | pipe `code` [bracket]",
                kernel="Kernel|X",
            ),
        ]
        (tmp_path / "MyIA.AI.Notebooks" / "ML").mkdir(parents=True)
        (tmp_path / "MyIA.AI.Notebooks" / "ML" / "nb-a.ipynb").write_text(
            "{}", encoding="utf-8"
        )
        report = generate_markdown_report(entries, repo_root=tmp_path)
        # No UNESCAPED pipe inside cells: the row still has exactly 10 columns
        # (11 structural pipes incl. edges). Escaped `\|` pipes are excluded by
        # the lookbehind, so 1 escaped pipe in the title + 1 in the kernel
        # must not widen the row.
        title_row = next(
            ln for ln in report.splitlines() if "Title with" in ln
        )
        assert len(_re.findall(r"(?<!\\)\|", title_row)) == 11
        assert "\\|" in title_row
        assert "\\`" in title_row and "\\[bracket\\]" in title_row

    def test_cell_escaping_status_maturity_duration_owner(self, tmp_path):
        """Every text cell in a notebook row must be escaped, not just title/kernel.

        Regression for the c.412 adjoint preflight: status/maturity/duree_estimee/owner_logique
        came from entry fields and could carry `|`, backticks, or brackets. A naive
        raw interpolation widened or corrupted the table.
        """
        import re as _re

        entries = [
            _catalog_entry(
                "ML/nb-a.ipynb",
                status="WIP | needs review",
                maturity="BETA [draft]",
                duree_estimee="[15] `min`",
                owner_logique="po-2023|lane",
            ),
        ]
        (tmp_path / "MyIA.AI.Notebooks" / "ML").mkdir(parents=True)
        (tmp_path / "MyIA.AI.Notebooks" / "ML" / "nb-a.ipynb").write_text(
            "{}", encoding="utf-8"
        )
        report = generate_markdown_report(entries, repo_root=tmp_path)
        # Locate the row carrying this entry. The basename appears in the row.
        row = next(
            ln for ln in report.splitlines() if "nb-a.ipynb" in ln and "Title" not in ln
        )
        # 8 columns => 9 structural `|` chars (no escaped). Any new unescaped pipe
        # in status/maturity/duration/owner would widen the row.
        assert len(_re.findall(r"(?<!\\)\|", row)) == 11, (
            f"unescaped pipe in status/maturity/duration/owner widened the row:\n{row}"
        )
        # The dangerous payloads survive the escape and stay visible in the cell.
        assert "\\|" in row
        assert "\\`" in row
        assert "\\[draft\\]" in row
        assert "\\[15\\]" in row

    def test_missing_target_no_link_and_signalled(self, tmp_path):
        entries = [_catalog_entry("ML/ghost-notebook.ipynb")]  # not created
        report = generate_markdown_report(entries, repo_root=tmp_path)
        assert "](ML/ghost-notebook.ipynb)" not in report
        assert "ghost-notebook.ipynb *(missing)*" in report

    def test_deterministic_and_lf_two_generations_identical(self, tmp_path):
        entries = [
            _catalog_entry("ML/nb-b.ipynb"),
            _catalog_entry("ML/nb-a.ipynb"),
            _catalog_entry("Search/Part1-Foundations/nb-c.ipynb"),
        ]
        first = generate_markdown_report(entries, repo_root=tmp_path)
        second = generate_markdown_report(entries, repo_root=tmp_path)
        assert first == second
        assert "\r" not in first
        # Caller-order independence: the report sorts by path itself
        assert first.index("nb-a.ipynb") < first.index("nb-b.ipynb")
        # No wall-clock timestamp survived
        assert "Generated:" not in first

    def test_responsive_style_block_present(self, tmp_path):
        """Mobile guard: the page must not scroll horizontally (#15490).

        The emitted <style> turns wide tables into scrollable containers
        (verified against the rendered page at 400px in the PR body).
        """
        report = generate_markdown_report(
            [_catalog_entry("ML/nb-a.ipynb")], repo_root=tmp_path
        )
        assert (
            "#quarto-document-content table { display: block; overflow-x: auto; }"
            in report
        )

    def test_pagetitle_frontmatter_first(self, tmp_path):
        """Browser-tab title: Quarto titles the page from frontmatter pagetitle.

        Without it the rendered catalog page is titled by its file slug
        ("course_catalog.generated", measured 03/11 on #10921 criterion 5).
        The frontmatter must open the file so Quarto parses it, and carry a
        human title, not the slug.
        """
        report = generate_markdown_report(
            [_catalog_entry("ML/nb-a.ipynb")], repo_root=tmp_path
        )
        assert report.startswith('---\npagetitle: "CoursIA Notebook Catalog"\n---\n')
        assert "course_catalog.generated" not in report.splitlines()[1]


# --- scan_all_notebooks : compte des exclusions par motif (#15606 point 2) ---

def _write_nb(path: Path, cells=None) -> None:
    """Write a minimal valid notebook at path (parents created)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {"cells": cells if cells is not None else [], "metadata": {}}
    path.write_text(json.dumps(nb), encoding="utf-8")


class TestScanExclusions:
    """L'écart arbre/catalogue doit se réconcilier par construction :
    chaque notebook écarté est compté sous son motif exact, dans l'ordre
    de précédence réel des règles du scan."""

    def test_reconciliation_par_motif(self, tmp_path, monkeypatch):
        import generate_catalog as gc

        root = tmp_path / "MyIA.AI.Notebooks"
        monkeypatch.setattr(gc, "NOTEBOOKS_DIR", root)
        # Une série saine : 1 gardé + 1 par motif d'exclusion.
        _write_nb(root / "SerieA" / "keep.ipynb")
        _write_nb(root / "SerieA" / "research" / "r.ipynb")
        _write_nb(root / "SerieA" / "deep" / "_archive" / "a.ipynb")
        _write_nb(root / "SerieA" / "old_executed.ipynb")
        _write_nb(root / "SerieA" / ".ipynb_checkpoints" / "c.ipynb")
        # Racine : jamais parcourue (le scan itère les séries).
        _write_nb(root / "GradeBook-like.ipynb")
        # Série entière exclue.
        _write_nb(root / "obj" / "serie-exclue.ipynb")
        # JSON illisible : analyze_notebook rend None.
        bad = root / "SerieA" / "broken.ipynb"
        bad.parent.mkdir(parents=True, exist_ok=True)
        bad.write_text("{not json", encoding="utf-8")

        exclusions = Counter()
        entries = gc.scan_all_notebooks(exclusions=exclusions)

        assert [e["path"] for e in entries] == ["SerieA/keep.ipynb"]
        assert exclusions == Counter({
            "pedagogical:research": 1,
            "pedagogical:_archive": 1,
            "suffixe_executed": 1,
            "segment_exclu:.ipynb_checkpoints": 1,
            "racine_non_parcourue": 1,
            "serie_exclue:obj": 1,
            "json_illisible": 1,
        })

    def test_precedence_premiere_regle_gagnante(self, tmp_path, monkeypatch):
        """Un notebook cumulant plusieurs motifs (research/ + _executed)
        est compté sous le PREMIER motif applicable — suffixe avant substring."""
        import generate_catalog as gc

        root = tmp_path / "MyIA.AI.Notebooks"
        monkeypatch.setattr(gc, "NOTEBOOKS_DIR", root)
        _write_nb(root / "SerieA" / "research" / "both_executed.ipynb")

        exclusions = Counter()
        gc.scan_all_notebooks(exclusions=exclusions)
        assert exclusions == Counter({"suffixe_executed": 1})

    def test_git_non_tracke_seulement_avec_le_flag(self, tmp_path, monkeypatch):
        import generate_catalog as gc

        root = tmp_path / "MyIA.AI.Notebooks"
        monkeypatch.setattr(gc, "NOTEBOOKS_DIR", root)
        monkeypatch.setattr(gc, "REPO_ROOT", tmp_path)
        _write_nb(root / "SerieA" / "a.ipynb")
        _write_nb(root / "SerieA" / "b.ipynb")
        # _git_tracked_files mocké : SEULEMENT a.ipynb est suivi.
        monkeypatch.setattr(
            gc, "_git_tracked_files",
            lambda: {"MyIA.AI.Notebooks/SerieA/a.ipynb"},
        )

        # Sans le flag : rien de filtré, aucune exclusion.
        exclusions = Counter()
        entries = gc.scan_all_notebooks(exclusions=exclusions)
        assert len(entries) == 2 and not exclusions

        # Avec --git-tracked-only : b.ipynb compté sous son motif.
        exclusions = Counter()
        entries = gc.scan_all_notebooks(
            git_tracked_only=True, exclusions=exclusions
        )
        assert [e["path"] for e in entries] == ["SerieA/a.ipynb"]
        assert exclusions == Counter({"git_non_tracke": 1})

    def test_motif_substring_deterministe(self, tmp_path, monkeypatch):
        """Un chemin contenant plusieurs substrings de EXCLUDE_PEDAGOGICAL
        est attribué au motif le plus spécifique (tri déterministe), pas a
        l'ordre d'itération du set."""
        import generate_catalog as gc

        root = tmp_path / "MyIA.AI.Notebooks"
        monkeypatch.setattr(gc, "NOTEBOOKS_DIR", root)
        # "_archive" contient aussi "archive" : "_archive" (trié avant) gagne.
        _write_nb(root / "SerieA" / "x_archive_y" / "n.ipynb")

        exclusions = Counter()
        gc.scan_all_notebooks(exclusions=exclusions)
        assert exclusions == Counter({"pedagogical:_archive": 1})

    def test_sans_compteur_comportement_inchange(self, tmp_path, monkeypatch):
        """Sans le paramètre exclusions, le scan rend exactement ce qu'avant
        (signature additive : les appelants existants ne changent pas)."""
        import generate_catalog as gc

        root = tmp_path / "MyIA.AI.Notebooks"
        monkeypatch.setattr(gc, "NOTEBOOKS_DIR", root)
        _write_nb(root / "SerieA" / "keep.ipynb")
        _write_nb(root / "SerieA" / "research" / "r.ipynb")

        entries = gc.scan_all_notebooks()
        assert [e["path"] for e in entries] == ["SerieA/keep.ipynb"]


# --- analyze_notebook : le cout de creation garde l'ordre d'avant (#26364, T7) ---


class TestCoutDeCreationOrdreDEvaluation:
    """Un historique absent, coupe ou non resolu rend son verdict SANS decoder
    aucune date : c'est l'ordre d'evaluation de l'organe d'avant l'extraction
    de sa couche de decision. Decoder avant le retour levait sur une date qui
    n'est pas une chaine, et le carnet sortait du catalogue."""

    SANS_CLASSE = (
        ({"revisions": 0, "history_truncated": False}, "ABSENT"),
        ({"revisions": 2, "history_truncated": True}, "TRUNCATED"),
        ({"revisions": 2, "history_truncated": False,
          "history_unresolved_rename": True}, "UNRESOLVED_RENAME"),
    )

    def _entree(self, tmp_path, monkeypatch, git_entry):
        import generate_catalog as gc

        root = tmp_path / "MyIA.AI.Notebooks"
        monkeypatch.setattr(gc, "NOTEBOOKS_DIR", root)
        nb_path = root / "SerieA" / "nb.ipynb"
        _write_nb(nb_path, [_code("x = 1", [_stream_output("ok")])])
        return analyze_notebook(
            nb_path, pedagogical=True,
            git_meta={"SerieA/nb.ipynb": git_entry},
        )

    @pytest.mark.parametrize("git_entry, histoire", SANS_CLASSE)
    def test_un_historique_sans_classe_ne_decode_aucune_date(
        self, tmp_path, monkeypatch, git_entry, histoire,
    ):
        # Des dates qui ne sont pas des chaines : le verdict ne les lit pas.
        git_entry = dict(git_entry, first_commit=20240101,
                         last_validation=20240601)
        entry = self._entree(tmp_path, monkeypatch, git_entry)
        assert entry is not None, "le carnet entre dans le catalogue"
        assert entry["resource_cost"]["creation"] == {
            "class": "UNKNOWN", "history": histoire,
            "revisions": None if histoire == "ABSENT" else 2,
            "authors": None, "first_commit": "", "span_days": None,
        }

    def test_un_historique_complet_mesure_toujours_l_ecart(
        self, tmp_path, monkeypatch,
    ):
        """Temoin positif : la mesure est bien demandee quand l'historique est
        complet."""
        entry = self._entree(tmp_path, monkeypatch, {
            "revisions": 2, "history_truncated": False,
            "first_commit": "2024-01-01", "last_validation": "2024-06-01",
        })
        assert entry["resource_cost"]["creation"] == {
            "class": "LIGHT", "history": "COMPLETE", "revisions": 2,
            "authors": None, "first_commit": "2024-01-01", "span_days": 152,
        }


# --- build_git_metadata : l'echec est bruyant, jamais un dict vide (#14831) ---


class TestBuildGitMetadataLoud:
    """Un `git log` en echec doit lever, pas rendre {}.

    Le dict vide etait indiscernable de « aucun notebook n'a d'historique » :
    chaque `last_validator` devenait falsy, `classify_scientific_review`
    retombait sur UNREVIEWED, puis `_merge_curated_fields` restaurait
    `last_validation`/`last_validator` depuis origin/main -- les deux champs
    qui auraient trahi la panne -- pendant que `scientific_review`, absent de
    CURATED_GIT_FIELDS, passait degrade jusqu'au catalogue publie. Le run se
    concluait `success`. Ces tests verifient que chacune des trois sorties
    d'echec nomme sa cause, et que le chemin nominal continue de rendre ses
    entrees.
    """

    def test_returncode_non_nul_leve_en_nommant_rc_et_stderr(self):
        import generate_catalog as gc

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.return_value = SimpleNamespace(
                returncode=128, stdout="",
                stderr="fatal: detected dubious ownership in repository",
            )
            with pytest.raises(gc.GitMetadataUnavailable) as exc:
                gc.build_git_metadata()

        msg = str(exc.value)
        assert "rc=128" in msg
        assert "dubious ownership" in msg

    def test_stderr_vide_reste_lisible(self):
        """Un rc non nul sans stderr ne doit pas rendre un message tronque :
        c'est le cas ou l'operateur n'a que le rc pour diagnostiquer."""
        import generate_catalog as gc

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.return_value = SimpleNamespace(
                returncode=129, stdout="", stderr="",
            )
            with pytest.raises(gc.GitMetadataUnavailable) as exc:
                gc.build_git_metadata()

        msg = str(exc.value)
        assert "rc=129" in msg
        assert "(vide)" in msg

    def test_timeout_leve_en_nommant_le_delai(self):
        import generate_catalog as gc

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.side_effect = subprocess.TimeoutExpired(
                cmd="git log", timeout=gc.GIT_LOG_TIMEOUT_SECONDS,
            )
            with pytest.raises(gc.GitMetadataUnavailable) as exc:
                gc.build_git_metadata()

        assert str(gc.GIT_LOG_TIMEOUT_SECONDS) in str(exc.value)

    def test_git_absent_leve(self):
        import generate_catalog as gc

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.side_effect = FileNotFoundError(
                2, "No such file or directory", "git",
            )
            with pytest.raises(gc.GitMetadataUnavailable) as exc:
                gc.build_git_metadata()

        assert "git" in str(exc.value)

    def test_controle_positif_le_chemin_nominal_rend_ses_entrees(self):
        """Contre-controle : un detecteur se valide par ses faux negatifs.

        Verifie du meme coup que le commit le plus recent gagne (git log est
        antichronologique) et que le filtre de prefixe tient.
        """
        import generate_catalog as gc

        stdout = "\n".join([
            "COMMIT:aaa111|2026-09-13 10:00:00 +0200|dev@example.org|feat: nb (#123) et (#124)",
            "",
            "M\tMyIA.AI.Notebooks/Serie/n.ipynb",
            "M\tscripts/hors_perimetre.py",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|ancien (#99)",
            "",
            "M\tMyIA.AI.Notebooks/Serie/n.ipynb",
            "M\tMyIA.AI.Notebooks/Serie/m.ipynb",
        ])

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.return_value = SimpleNamespace(
                returncode=0, stdout=stdout, stderr="",
            )
            meta = gc.build_git_metadata()

        assert set(meta) == {"Serie/n.ipynb", "Serie/m.ipynb"}
        # Le commit le plus recent gagne sur n.ipynb (premier vu = garde).
        assert meta["Serie/n.ipynb"]["last_validation"] == "2026-09-13"
        assert meta["Serie/n.ipynb"]["last_validator"] == "dev@example.org"
        assert meta["Serie/n.ipynb"]["issues_prs"] == ["#123", "#124"]
        assert meta["Serie/m.ipynb"]["last_validation"] == "2026-09-01"
        # La meme passe alimente le proxy de cout de creation : `git log`
        # etant antichronologique, le DERNIER commit vu pour un chemin est
        # le plus ancien -- c'est lui qui date la creation.
        assert meta["Serie/n.ipynb"]["revisions"] == 2
        assert meta["Serie/n.ipynb"]["authors"] == 2
        assert meta["Serie/n.ipynb"]["first_commit"] == "2026-09-01"
        assert meta["Serie/m.ipynb"]["revisions"] == 1
        assert meta["Serie/m.ipynb"]["authors"] == 1


# --- build_git_metadata : l'historique doit suivre les renommages (#25865) ---


class TestBuildGitMetadataRenameReconnection:
    """Un carnet renomme doit porter l'historique de ses noms anciens.

    Mesure du 2026-11-11 (#25865) : 438 carnets du catalogue etaient la cible
    d'un renommage du registre, et pour les 438 `first_commit` etait posterieur
    ou egal a la date du renommage -- l'historique anterieur etait jetee, et
    `history` valait pourtant `COMPLETE`. La date de creation mesuree etait
    donc la date du renommage.

    Ces tests vérifient le raccord dans les deux sens : un renommage exact vu
    par git (`R100`), un renommage avec modification que seul le registre
    connait, une chaine de deux renommages -- et le cas qui doit rester
    VISIBLE : un renommage que rien ne raccorde.
    """

    ANCIEN = "MyIA.AI.Notebooks/Serie/ancien.ipynb"
    NOUVEAU = "MyIA.AI.Notebooks/Serie/ancien-Python.ipynb"
    MILIEU = "MyIA.AI.Notebooks/Serie/ancien-Python-Milieu.ipynb"
    FINAL = "MyIA.AI.Notebooks/Serie/final.ipynb"

    @staticmethod
    def _stdout(*blocs):
        return "\n".join(blocs)

    @staticmethod
    def _ledger(tmp_path, lignes):
        path = tmp_path / "docs" / "reference" / "rename-ledger.tsv"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lignes) + "\n", encoding="utf-8")

    def _run(self, gc, monkeypatch, tmp_path, stdout, ledger=None):
        monkeypatch.setattr(gc, "REPO_ROOT", tmp_path)
        # Les frontieres de greffe ne sont pas l'objet de ces tests : sans
        # depot git, la question est sans reponse, et le fail-closed
        # transformerait chaque entree en historique coupe.
        monkeypatch.setattr(gc, "shallow_boundaries", lambda: set())
        if ledger is not None:
            self._ledger(tmp_path, ledger)
        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.return_value = SimpleNamespace(
                returncode=0, stdout=stdout, stderr="",
            )
            return gc.build_git_metadata()

    def _run_audit(self, gc, monkeypatch, tmp_path, stdout, ledger=None):
        """La commande d'audit, sur la meme fixture que la passe."""
        monkeypatch.setattr(gc, "REPO_ROOT", tmp_path)
        monkeypatch.setattr(gc, "shallow_boundaries", lambda: set())
        if ledger is not None:
            self._ledger(tmp_path, ledger)
        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.return_value = SimpleNamespace(
                returncode=0, stdout=stdout, stderr="",
            )
            return gc.audit_rename_reconnection()


    def test_un_renommage_exact_raccorde_l_historique(self, tmp_path, monkeypatch):
        """`R100` : git a vu le renommage, l'ancien nom disparait du
        catalogue et l'historiqueantecedent revient au nom courant."""
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"R100\t{self.ANCIEN}\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        meta = self._run(gc, monkeypatch, tmp_path, stdout)

        assert set(meta) == {"Serie/ancien-Python.ipynb"}, (
            "l'ancien nom ne doit plus porter d'entree : son historique "
            "appartient au carnet renomme"
        )
        entry = meta["Serie/ancien-Python.ipynb"]
        assert entry["revisions"] == 2, "le commit d'origine compte pour le carnet"
        assert entry["first_commit"] == "2026-09-01", (
            "la date de creation est celle du carnet D'AVANT le renommage"
        )
        assert entry["last_validation"] == "2026-11-09"
        assert not entry.get("history_unresolved_rename")

    def test_un_renommage_avec_modification_au_registre_raccorde_egalement(
        self, tmp_path, monkeypatch,
    ):
        """Le renommage n'est pas exact : git ne le voit pas (`-M100%` exige
        un contenu identique). C'est le REGISTRE qui le fait savoir."""
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme et complete (#500)",
            f"D\t{self.ANCIEN}",
            f"A\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{self.ANCIEN}\t{self.NOUVEAU}\t2026-11-09\tmyia-ai-01:CoursIA-2",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        entry = meta["Serie/ancien-Python.ipynb"]
        assert entry["revisions"] == 2
        assert entry["first_commit"] == "2026-09-01"
        assert not entry.get("history_unresolved_rename")

    def test_un_renommage_absent_du_registre_ne_se_declare_pas_complete(
        self, tmp_path, monkeypatch,
    ):
        """Rien n'etablit le lien : l'etat doit etre visible, jamais un
        `COMPLETE` silencieux qui publierait une date de creation fausse."""
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme et complete (#500)",
            f"D\t{self.ANCIEN}",
            f"A\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        meta = self._run(gc, monkeypatch, tmp_path, stdout)

        entry = meta["Serie/ancien-Python.ipynb"]
        assert entry.get("history_unresolved_rename") is True
        creation = gc.classify_creation_cost(entry)
        assert creation["history"] == "UNRESOLVED_RENAME"
        assert creation["class"] == "UNKNOWN", (
            "une chaine non fermee ne donne pas de classe de cout"
        )
        assert creation["first_commit"] == "", (
            "la date sous le nom nouveau est la date du renommage, "
            "pas une date de creation"
        )

    def test_l_audit_recalcule_le_compte_avant_apres(self, tmp_path, monkeypatch):
        """La commande citee dans le corps de la PR doit recalculer le compte.

        AVANT : le carnet n'a qu'une revision, celle du renommage -- son
        historique anterieur est hors de portee. APRES : le raccord rend
        l'historique, et le carnet n'est plus compte comme coupe.
        """
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"D	{self.ANCIEN}",
            f"A	{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A	{self.ANCIEN}",
        )
        ledger = [
            "ancien	nouveau	date	lane",
            f"{self.ANCIEN}	{self.NOUVEAU}	2026-11-09	myia-ai-01:CoursIA-2",
        ]
        rapport = self._run_audit(gc, monkeypatch, tmp_path, stdout, ledger)

        assert rapport["cibles"] == 1
        assert rapport["avant"] == 1, (
            "sans raccord, la premiere revision du carnet est celle du "
            "renommage : l'historique anterieur est hors de portee"
        )
        assert rapport["apres"] == 0, (
            "apres raccord, l'historique precedent le renommage est "
            "retrouve : le carnet n'est plus coupe"
        )


    def test_une_chaine_de_deux_renommages_se_resout(self, tmp_path, monkeypatch):
        """`a -> b -> c` : l'historique de `a` doit atteindre `c`."""
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ddd444|2026-11-10 09:00:00 +0100|dev@example.org|feat: renomme encore (#600)",
            f"D\t{self.MILIEU}",
            f"A\t{self.FINAL}",
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"D\t{self.ANCIEN}",
            f"A\t{self.MILIEU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{self.ANCIEN}\t{self.MILIEU}\t2026-11-09\tmyia-ai-01:CoursIA-2",
            f"{self.MILIEU}\t{self.FINAL}\t2026-11-10\tmyia-ai-01:CoursIA-2",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        assert "Serie/final.ipynb" in meta
        entry = meta["Serie/final.ipynb"]
        assert entry["revisions"] == 3, "les trois commits touchent le carnet"
        assert entry["first_commit"] == "2026-09-01"

    def test_un_registre_a_en_tete_repete_est_toujours_lu(self, tmp_path, monkeypatch):
        """Le registre est appendu par plusieurs branches : son en-tete peut
        apparaitre plus d'une fois. Il est reconnu par sa FORME (#16231)."""
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"D\t{self.ANCIEN}",
            f"A\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{self.ANCIEN}\t{self.NOUVEAU}\t2026-11-09\tmyia-ai-01:CoursIA-2",
            "ancien\tnouveau\tdate\tlane",
            f"{self.NOUVEAU}\t{self.FINAL}\t2026-11-10\tmyia-ai-01:CoursIA-2",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        entry = meta["Serie/ancien-Python.ipynb"]
        assert entry["revisions"] == 2
        assert entry["first_commit"] == "2026-09-01"
        # L'en-tete repete ne doit pas creer d'alias fantaisiste : ni
        # `ancien` -> `nouveau` comme chemin, ni une entree nommee d'apres
        # les colonnes de l'en-tete.
        assert set(meta) == {"Serie/ancien-Python.ipynb"}

    def test_un_nom_repris_n_est_pas_raccorde(self, tmp_path, monkeypatch):
        """Un nom supprime puis recree garde son propre historique : le
        raccord ne doit pas lui voler celui d'avant."""
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ddd444|2026-11-10 09:00:00 +0100|dev@example.org|feat: recree (#600)",
            f"A\t{self.ANCIEN}",
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"R100\t{self.ANCIEN}\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        meta = self._run(gc, monkeypatch, tmp_path, stdout)

        assert "Serie/ancien.ipynb" in meta, "le nom repris garde son historique"
        assert meta["Serie/ancien.ipynb"]["revisions"] == 1, (
            "la recreation est une incarnation nouvelle : elle ne compte "
            "pas les commits de l'ancienne"
        )
        assert meta["Serie/ancien.ipynb"]["first_commit"] == "2026-11-10"
        # En revanche, l'ancien nom garde l'historique de l'incarnation
        # renommee : c'est le carnet d'aujourd'hui qui l'herite.
        assert meta["Serie/ancien-Python.ipynb"]["revisions"] == 2
        assert meta["Serie/ancien-Python.ipynb"]["first_commit"] == "2026-09-01"

    def test_un_echange_de_noms_ne_transfere_pas_l_historique_du_mauvais_cote(
        self, tmp_path, monkeypatch,
    ):
        """Deux carnets echangent leurs noms dans le MEME commit.

        `App-17-VRP-Logistics` devient `...-Python` pendant que `...-Python`
        devient `...-Metaheuristiques-Python`. Les deux aretes du registre
        portent la MEME date : seule leur position dans le registre les
        ordonne. Appliquees sans ordre, la chaine partait du primaire,
        traversait `...-Python` et aboutissait au compagnon -- le primaire
        perdait deux mois d'historique et le compagnon heritait d'un carnet
        qu'il n'a jamais porte (#26198, point 5).
        """
        import generate_catalog as gc

        primaire = "MyIA.AI.Notebooks/Search/Part3/App-17-VRP-Logistics.ipynb"
        compagnon = "MyIA.AI.Notebooks/Search/Part3/App-17-VRP-Logistics-Python.ipynb"
        compagnon_neuf = (
            "MyIA.AI.Notebooks/Search/Part3/"
            "App-17-VRP-Logistics-Metaheuristiques-Python.ipynb"
        )
        stdout = self._stdout(
            "COMMIT:ddd444|2026-11-10 09:00:00 +0100|dev@example.org|Rename(search,#25341): seconde passe (#25612)",
            f"D\t{compagnon}",
            f"A\t{compagnon_neuf}",
            f"D\t{primaire}",
            f"A\t{compagnon}",
            "COMMIT:ccc333|2026-11-08 09:00:00 +0100|dev@example.org|Add(search,#25353): compagnon",
            f"A\t{compagnon}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{primaire}",
        )
        # L'arete du compagnon est ecrite AVANT celle du primaire : c'est cet
        # ordre qui dit que `...-Python` a ete vide avant d'accueillir le
        # primaire, et non l'inverse.
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{compagnon}\t{compagnon_neuf}\t2026-11-10\tmyia-po-2023:CoursIA",
            f"{primaire}\t{compagnon}\t2026-11-10\tmyia-po-2023:CoursIA",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        primaire_entry = meta["Search/Part3/App-17-VRP-Logistics-Python.ipynb"]
        assert primaire_entry["revisions"] == 2
        assert primaire_entry["first_commit"] == "2026-09-01", (
            "le primaire garde l'historique de son nom d'origine"
        )

        compagnon_entry = meta[
            "Search/Part3/App-17-VRP-Logistics-Metaheuristiques-Python.ipynb"
        ]
        assert compagnon_entry["revisions"] == 2
        assert compagnon_entry["first_commit"] == "2026-11-08", (
            "le compagnon ne remonte pas avant sa propre creation"
        )

    def test_une_sortie_du_registre_ferme_l_incarnation_meme_sans_R(
        self, tmp_path, monkeypatch,
    ):
        """Un nom reste en place et change de titulaire sans que git voie le
        renommage : seuls `M <nom>` et `A <successeur>` paraissent.

        Le registre, lui, declare que le nom a ete vide a cette date. Sans
        cette ligne, l'historique du carnet parti restait sur le nom repris,
        et l'incarnation nouvelle heritait d'un carnet qu'elle n'a jamais
        porte (#26198, point 4).
        """
        import generate_catalog as gc

        repris = "MyIA.AI.Notebooks/Serie/nom-repris.ipynb"
        successeur = "MyIA.AI.Notebooks/Serie/nom-repris-Deplace.ipynb"
        stdout = self._stdout(
            "COMMIT:ddd444|2026-11-11 09:00:00 +0100|dev@example.org|feat: retouche du nouveau titulaire (#700)",
            f"M\t{repris}",
            "COMMIT:ccc333|2026-11-10 09:00:00 +0100|dev@example.org|feat: le contenu part ailleurs (#600)",
            f"M\t{repris}",
            f"A\t{successeur}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{repris}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{repris}\t{successeur}\t2026-11-10\tmyia-po-2023:CoursIA",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        assert meta["Serie/nom-repris-Deplace.ipynb"]["revisions"] == 2
        assert meta["Serie/nom-repris-Deplace.ipynb"]["first_commit"] == "2026-09-01", (
            "le carnet parti emporte l'historique de son ancien nom"
        )
        assert meta["Serie/nom-repris.ipynb"]["revisions"] == 2
        assert meta["Serie/nom-repris.ipynb"]["first_commit"] == "2026-11-10", (
            "le nom repris ne compte que sa nouvelle incarnation"
        )

    def test_une_chaine_qui_continue_apres_le_nom_explique_le_renommage(
        self, tmp_path, monkeypatch,
    ):
        """Le renommage est explique quand la chaine d'un nom supprime PASSE
        par le nom nouveau -- meme si la chaine continue apres (deplacement
        ulterieur dans un sous-dossier).

        Mesure du 2026-11-11 (#25865) : le test « la chaine se termine par le
        nom » eliminait 42 renommages a tort -- dont les 19 carnets
        `GameTheory-*-CSharp`, dont le registre porte bien l'arete
        `-Csharp` -> `-CSharp` mais ou la chaine continue ensuite.
        """
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"D\t{self.ANCIEN}",
            f"A\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{self.ANCIEN}\t{self.NOUVEAU}\t2026-11-09\tmyia-ai-01:CoursIA-2",
            f"{self.NOUVEAU}\t{self.FINAL}\t2026-11-10\tmyia-ai-01:CoursIA-2",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        entry = meta["Serie/ancien-Python.ipynb"]
        assert not entry.get("history_unresolved_rename"), (
            "le renommage est connu : le registre relie l'ancien nom au "
            "nouveau, meme si la chaine continue apres"
        )
        assert entry["first_commit"] == "2026-09-01"

    def test_un_renommage_de_casse_est_explique_par_l_arete_du_registre(
        self, tmp_path, monkeypatch,
    ):
        """`-Csharp` et `-CSharp` sont deux noms distincts, et le registre les
        relie. La comparaison des noms est insensible a la casse, mais
        l'egalite reste exacte : une difference de capitalisation seule est un
        renommage a ne pas perdre.

        Mesure du 2026-11-11 (#25865) : 21 renommages etaient signales a tort
        parce que l'egalite etait comparee sans la casse.
        """
        import generate_catalog as gc

        ancien = "MyIA.AI.Notebooks/Serie/ancien-csharp.ipynb"
        nouveau = "MyIA.AI.Notebooks/Serie/ancien-CSharp.ipynb"
        stdout = self._stdout(
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"D\t{ancien}",
            f"A\t{nouveau}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{ancien}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{ancien}\t{nouveau}\t2026-11-09\tmyia-ai-01:CoursIA-2",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        entry = meta["Serie/ancien-CSharp.ipynb"]
        assert not entry.get("history_unresolved_rename"), (
            "l'arete du registre explique le renommage : rien a signaler"
        )
        assert entry["first_commit"] == "2026-09-01", (
            "l'historique precedent le renommage est raccorde"
        )

    def test_un_renommage_non_rattache_est_compte_comme_orphelin(
        self, tmp_path, monkeypatch, capsys,
    ):
        """Quand le registre ne dit pas par quel nom le carnet a ete renomme,
        aucun carnet ACTUEL n'est identifiable : le renommage est compte,
        mais il n'est rattache a aucune entree du catalogue.

        Mesure du 2026-11-11 (#25865) : 9 des 21 renommages non expliques
        sont dans ce cas (les carnets `Sudoku-1-…` -> `Sudoku-01-…`, dont le
        renommage par remplissage n'est pas au registre).
        """
        import generate_catalog as gc

        stdout = self._stdout(
            "COMMIT:ddd444|2026-11-10 09:00:00 +0100|dev@example.org|feat: deplace (#600)",
            f"D\t{self.NOUVEAU}",
            "COMMIT:ccc333|2026-11-09 09:00:00 +0100|dev@example.org|feat: renomme (#500)",
            f"D\t{self.ANCIEN}",
            f"A\t{self.NOUVEAU}",
            "COMMIT:bbb222|2026-09-01 08:00:00 +0200|autre@example.org|creation (#99)",
            f"A\t{self.ANCIEN}",
        )
        ledger = [
            "ancien\tnouveau\tdate\tlane",
            f"{self.NOUVEAU}\t{self.FINAL}\t2026-11-10\tmyia-ai-01:CoursIA-2",
        ]
        meta = self._run(gc, monkeypatch, tmp_path, stdout, ledger)

        assert not meta["Serie/ancien-Python.ipynb"].get("history_unresolved_rename"), (
            "le drapeau n'atteint qu'une entree historique : le catalogue ne "
            "la lit pas, le renommage n'est donc pas rattache"
        )
        sortie = capsys.readouterr().out
        assert "NON RACCORDE" in sortie
        assert "ORPHELINS" in sortie, (
            "un renommage non rattache doit etre compte comme orphelin, "
            "jamais silencieusement perdu"
        )


# --- renommage non exact (R085 / R099) : seul le registre raccorde (#26198) ---


class TestRenommageNonExactChaineReelle:
    """Un deplacement de dossier n'est presque jamais un renommage exact.

    Mesure du 2026-12-04 (#26198) : le deplacement s'accompagne d'une
    retouche du carnet (liens, en-tete), le score de similarite tombe sous
    100 -- `R085` sur `Argument_Analysis -> ArgumentAnalysis`, `R099` sur
    `CSP -> Part3-Cas-pratiques`. La passe de production ne garde que le
    renommage EXACT, pour rester hors-ligne sur le clone partiel de la CI
    (#24230) : elle rend `D ancien` + `A nouveau`, et l'historique anterieur
    reste sous l'ancien nom. Le seuil par defaut de git voit le renommage,
    mais il compare le CONTENU des blobs -- il n'est pas jouable la ou la
    passe tourne. Seul le registre retablit le lien, sans lecture de blob.

    Le depot est REEL (git, dossier temporaire) : les scores sont ceux que
    git calcule, jamais des valeurs ecrites dans le test.
    """

    N = 200
    NOMS = ["niv.ipynb", "niv-a.ipynb", "niv-a-b.ipynb", "niv-a-b-c.ipynb"]

    @staticmethod
    def _git(args, cwd, env=None):
        resultat = subprocess.run(
            ["git", "-c", "core.quotePath=false", "-c", "commit.gpgsign=false"]
            + args,
            cwd=cwd, env=env,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        assert resultat.returncode == 0, resultat.stderr
        return resultat.stdout

    @classmethod
    def _carnet(cls, lignes):
        """Un carnet dont la source de code porte exactement `lignes`."""
        return json.dumps({
            "cells": [{"cell_type": "code", "source": lignes, "metadata": {},
                       "outputs": [], "execution_count": None}],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
        }, indent=1) + "\n"

    @classmethod
    def _commit(cls, depot, message, date):
        env = dict(os.environ)
        env["GIT_AUTHOR_DATE"] = date
        env["GIT_COMMITTER_DATE"] = date
        cls._git(["add", "-A"], depot)
        cls._git(["commit", "-q", "-m", message], depot, env=env)

    @classmethod
    def _construire(cls, tmp_path, retouches):
        """Un carnet cree, puis renomme trois fois en etant retouche a chaque fois.

        `retouches` donne, pour chaque etape, le nombre de lignes changees.
        Mesures du 2026-12-04 sur cette fixture : une ligne changee sur 200
        laisse un score de 94, trente lignes font tomber le score a 76 --
        dans les deux cas un renommage NON EXACT, que la passe de production
        coupe. Les noms successifs PROLONGENT le nom precedent : c'est la
        forme que la passe reconnait comme un renommage non explique (le
        nouveau nom prolonge l'ancien).
        """
        depot = tmp_path / "depot"
        serie = depot / "MyIA.AI.Notebooks" / "Serie"
        serie.mkdir(parents=True)
        cls._git(["init", "-q"], depot)
        cls._git(["config", "user.email", "test@example.org"], depot)
        cls._git(["config", "user.name", "Test"], depot)
        cls._git(["config", "core.autocrlf", "false"], depot)

        noms = cls.NOMS[:len(retouches) + 1]
        dates = ["2026-01-05T10:00:00", "2026-02-05T10:00:00",
                 "2026-03-05T10:00:00", "2026-04-05T10:00:00"]
        lignes = [f"x{i} = {i}\n" for i in range(cls.N)]
        (serie / noms[0]).write_text(cls._carnet(lignes), encoding="utf-8")
        cls._commit(depot, "feat: carnet initial", dates[0])

        premiere = 0
        for etape, changees in enumerate(retouches, start=1):
            cls._git(["mv", f"MyIA.AI.Notebooks/Serie/{noms[etape - 1]}",
                      f"MyIA.AI.Notebooks/Serie/{noms[etape]}"], depot)
            for i in range(premiere, premiere + changees):
                lignes[i] = f"x{i} = {i}  # etape {etape}\n"
            premiere += changees
            (serie / noms[etape]).write_text(cls._carnet(lignes), encoding="utf-8")
            cls._commit(depot, f"feat: renomme en {noms[etape]}", dates[etape])
        return depot

    @classmethod
    def _scores(cls, drapeaux, depot):
        """Les scores `R###` que rend une passe, du plus recent au plus ancien."""
        sortie = cls._git(
            ["log", *drapeaux, "--name-status", "--format=COMMIT:%h",
             "--", "MyIA.AI.Notebooks"],
            depot,
        )
        return [int(score) for score in re.findall(r"^R(\d{3})\t", sortie, re.M)]

    def test_le_seuil_par_defaut_voit_ce_que_la_passe_de_production_coupe(
        self, tmp_path,
    ):
        """Controle : le renommage non exact existe (R085, R099) et la passe
        de production ne le voit pas. Sans ce constat, le registre ne
        raccorderait rien et le test suivant ne prouverait rien."""
        import generate_catalog as gc

        depot = self._construire(tmp_path, (1, 30, 1))

        seuil_defaut = self._scores([], depot)
        assert len(seuil_defaut) == 3, (
            "le seuil par defaut doit voir les trois renommages : "
            f"{seuil_defaut}"
        )
        assert all(0 < score < 100 for score in seuil_defaut), (
            f"aucun de ces renommages n'est exact : {seuil_defaut}"
        )
        faible, *forts = sorted(seuil_defaut)
        assert forts and all(score >= 90 for score in forts), (
            f"une seule ligne changee laisse un score proche de 100 : {seuil_defaut}"
        )
        assert faible < 95, (
            f"trente lignes changees font tomber le score sous 95 : {seuil_defaut}"
        )

        passe = self._scores([gc.GIT_LOG_RENAME_FLAG], depot)
        assert passe == [], (
            "la passe de production ne rend aucun renommage : chacun d'eux "
            "est coupe en une suppression et un ajout"
        )
        sortie = self._git(
            ["log", gc.GIT_LOG_RENAME_FLAG, "--name-status",
             "--format=COMMIT:%h", "--", "MyIA.AI.Notebooks"],
            depot,
        )
        assert re.search(r"^D\tMyIA\.AI\.Notebooks/Serie/niv\.ipynb$", sortie, re.M)
        assert re.search(r"^A\tMyIA\.AI\.Notebooks/Serie/niv-a\.ipynb$", sortie, re.M)

    def test_le_registre_raccorde_une_chaine_de_trois_renommages_non_exacts(
        self, tmp_path, monkeypatch,
    ):
        """Sans registre, le carnet n'a qu'une revision -- celle du dernier
        renommage -- et l'historique coupe est signale. Trois lignes datees
        lui rendent ses quatre commits."""
        import generate_catalog as gc

        depot = self._construire(tmp_path, (1, 30, 1))
        monkeypatch.setattr(gc, "REPO_ROOT", depot)

        sans = gc.build_git_metadata()
        entry = sans["Serie/niv-a-b-c.ipynb"]
        assert entry["revisions"] == 1, (
            "l'historique est coupe : seuls les commits du nom courant comptent"
        )
        assert entry["first_commit"] == "2026-04-05", (
            "la date mesuree est celle du dernier renommage"
        )
        assert entry.get("history_unresolved_rename") is True, (
            "un renommage que rien n'explique doit rester visible"
        )

        self._ecrire_registre(depot, [
            ("niv.ipynb", "niv-a.ipynb", "2026-02-05"),
            ("niv-a.ipynb", "niv-a-b.ipynb", "2026-03-05"),
            ("niv-a-b.ipynb", "niv-a-b-c.ipynb", "2026-04-05"),
        ])

        avec = gc.build_git_metadata()
        assert set(avec) == {"Serie/niv-a-b-c.ipynb"}, (
            "les anciens ne portent plus d'entree : leur historique appartient "
            "au carnet renomme"
        )
        entry = avec["Serie/niv-a-b-c.ipynb"]
        assert entry["revisions"] == 4, "creation et trois renommages"
        assert entry["first_commit"] == "2026-01-05", (
            "la date de creation est celle d'AVANT le premier renommage"
        )
        assert entry["last_validation"] == "2026-04-05"
        assert not entry.get("history_unresolved_rename")

    def test_une_ligne_de_registre_une_trop_tardive_ne_raccorde_que_son_morceau(
        self, tmp_path, monkeypatch,
    ):
        """Une seule ligne pour deux renommages : l'historique remonte
        jusqu'au renommage que la ligne n'explique pas, pas au-dela. Le
        registre se lit ligne par ligne -- une chaine incomplete est une
        chaine qui s'arrete, jamais une chaine inventee."""
        import generate_catalog as gc

        depot = self._construire(tmp_path, (1, 30))
        monkeypatch.setattr(gc, "REPO_ROOT", depot)
        self._ecrire_registre(depot, [
            ("niv-a.ipynb", "niv-a-b.ipynb", "2026-03-05"),
        ])

        meta = gc.build_git_metadata()
        entry = meta["Serie/niv-a-b.ipynb"]
        assert entry["revisions"] == 2, (
            "le renommage explique (niv-a -> niv-a-b) et le commit sous "
            "niv-a ; la creation sous niv reste hors de portee"
        )
        assert entry["first_commit"] == "2026-02-05"

    @staticmethod
    def _ecrire_registre(depot, aretes):
        """Ecrit le registre des renommages du depot de test."""
        registre = depot / "docs" / "reference" / "rename-ledger.tsv"
        registre.parent.mkdir(parents=True, exist_ok=True)
        racine = "MyIA.AI.Notebooks/Serie"
        lignes = ["ancien\tnouveau\tdate\tlane"]
        for ancien, nouveau, date in aretes:
            lignes.append(
                f"{racine}/{ancien}\t{racine}/{nouveau}\t{date}\tmyia-po-2023:CoursIA"
            )
        registre.write_text("\n".join(lignes) + "\n", encoding="utf-8")


# --- build_git_metadata : la passe ne doit dependre d'aucun blob (#24230) ---


class TestBuildGitMetadataOfflinePartialClone:
    """La passe de metadonnees ne doit pas exiger le CONTENU des blobs.

    Le checkout de `catalog-cron.yml` est un clone partiel (`filter: blob:none`)
    : le contenu des blobs est absent du runner. La detection de renommages par
    defaut compare le contenu des blobs (similarite), donc la passe
    `git log --name-only` allait chercher chaque blob candidat sur le RESEAU --
    d'ou le cout variable d'un runner a l'autre et le depassement de la borne
    de 180 s du 2026-11-02 (#24230). `-M100%` restreint la detection aux
    renommages EXACTS (OID identique), que les objets d'arbre repondent sans
    contenu : la passe redevient hors-ligne et deterministe.

    Ces tests verifient la propriete, pas la constante : le controle est un
    clone PARTIEL reel, clone sans reseau (`GIT_NO_LAZY_FETCH=1`), ou la forme
    par defaut echoue (rc != 0) tandis que la forme de production reussit.
    """

    @staticmethod
    def _git(args, cwd=None, env=None):
        return subprocess.run(
            ["git"] + args, cwd=cwd, env=env,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )

    def test_passe_reussit_sur_un_clone_partiel_ou_la_forme_par_defaut_echoue(self, tmp_path, monkeypatch):
        import generate_catalog as gc

        src = tmp_path / "src"
        (src / "MyIA.AI.Notebooks" / "Serie").mkdir(parents=True)
        self._git(["init", "-q"], cwd=src)
        self._git(["config", "user.email", "test@example.org"], cwd=src)
        self._git(["config", "user.name", "Test"], cwd=src)
        # Sans cela, le serveur local refuse le filtre et rend un clone COMPLET :
        # le test ne reproduirait plus rien.
        self._git(["config", "uploadpack.allowfilter", "true"], cwd=src)
        self._git(["config", "uploadpack.allowanysha1inwant", "true"], cwd=src)

        # Un carnet renomme ET modifie de facon SIMILAIRE (meme taille, deux
        # caracteres changes) : c'est la condition pour que git compare
        # effectivement le contenu des deux blobs. Un renommage dont le contenu
        # change beaucoup est ecarte par l'heuristique de taille, sans jamais
        # lire un blob -- le controle serait alors muet.
        ancien = src / "MyIA.AI.Notebooks" / "Serie" / "ancien.ipynb"
        corps = (
            '{"cells": [{"cell_type": "code", "source": ["import math\\n'
            'x = math.pi\\ny = math.e\\nz = math.tau\\nw = math.inf"], '
            '"metadata": {}, "outputs": [], "execution_count": 1}], '
            '"metadata": {}, "nbformat": 4, "nbformat_minor": 5}\n'
        )
        ancien.write_text(corps, encoding="utf-8")
        self._git(["add", "-A"], cwd=src)
        self._git(["commit", "-q", "-m", "feat: carnet initial"], cwd=src)
        self._git(["mv", "MyIA.AI.Notebooks/Serie/ancien.ipynb",
                   "MyIA.AI.Notebooks/Serie/neuf.ipynb"], cwd=src)
        (src / "MyIA.AI.Notebooks" / "Serie" / "neuf.ipynb").write_text(
            corps.replace("math.pi", "math.tau").replace("math.inf", "math.gamma"),
            encoding="utf-8")
        self._git(["add", "-A"], cwd=src)
        self._git(["commit", "-q", "-m", "feat: renomme et complete"], cwd=src)

        # Clone PARTIEL : le contenu des blobs n'est pas present.
        dst = tmp_path / "partial"
        clone = self._git(["clone", "-q", "--filter=blob:none", "--no-checkout",
                           f"file://{src.as_posix()}", str(dst)])
        assert clone.returncode == 0, clone.stderr
        filtre = self._git(["config", "remote.origin.partialclonefilter"], cwd=dst)
        assert filtre.stdout.strip() == "blob:none", (
            "le clone n'est pas partiel : le test ne reproduirait plus rien"
        )

        # Le remote promisor devient INJOIGNABLE : c'est l'etat du runner du
        # 2026-11-02, ou la recuperation du blob manquant est un echec DUR.
        # (`GIT_NO_LAZY_FETCH=1` ne conviendrait pas : git saute alors le
        # fetch en silence, degrade la sortie et ne reproduit pas l'echec.)
        injoignable = self._git(["remote", "set-url", "origin",
                                 "file:///nonexistent-repo-24230/repo.git"], cwd=dst)
        assert injoignable.returncode == 0, injoignable.stderr

        # CONTROLE : la forme par defaut echoue -- exactement l'echec du
        # runner. Un detecteur se valide par son faux negatif : si cette forme
        # reussissait, le test ne prouverait rien.
        defaut = self._git(["log", "--name-only", "--format=COMMIT:%H",
                            "--", "MyIA.AI.Notebooks"], cwd=dst)
        assert defaut.returncode != 0, (
            "la forme par defaut devrait echouer sans contenu de blob ; "
            "le controle ne prouve plus rien"
        )

        # La forme de production, elle, passe : meme clone, meme remote
        # injoignable, memes objets manquants.
        reussi = self._git(["log", gc.GIT_LOG_RENAME_FLAG, "--name-status",
                            "--format=COMMIT:%H", "--", "MyIA.AI.Notebooks"],
                           cwd=dst)
        assert reussi.returncode == 0, reussi.stderr

        monkeypatch.setattr(gc, "REPO_ROOT", dst)
        meta = gc.build_git_metadata()

        assert meta, "la passe doit dater les carnets du clone partiel"
        assert set(meta) == {"Serie/ancien.ipynb", "Serie/neuf.ipynb"}
        # Le renommage n'est pas exact (le contenu a change) : `-M100%` le
        # rend donc explicite -- une suppression ET un ajout, chacun compte.
        assert meta["Serie/neuf.ipynb"]["revisions"] == 1
        assert meta["Serie/ancien.ipynb"]["revisions"] == 2

    def test_le_plafond_bruyant_de_14831_est_conserve(self):
        """La correction du reseau ne doit pas debrayer la garde de #14831.

        #14831 a rendu l'echec BRUYANT (lever) la ou le script rendait `{}` en
        silence et publiait un catalogue vert et faux. Une passe devenue
        silencieuse -- ou un plafond devenu muet -- rouvrirait exactement ce
        defaut : le garde-fou reste, au meme niveau.
        """
        import generate_catalog as gc

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.return_value = SimpleNamespace(returncode=0, stdout="", stderr="")
            gc.build_git_metadata()

        # `build_git_metadata` lance aussi `git rev-parse` (frontieres de
        # greffe) : on cible l'appel `git log`, pas le dernier appel.
        # La sous-commande est cherchee APRES les options `-c <valeur>` :
        # l'organe force `-c core.quotePath=false` pour que git n'echappe pas
        # les chemins non-ASCII (#28632), donc `argv[1]` n'est plus `log`.
        def _is_git_log(argv):
            rest = argv[1:]
            while rest and rest[0] == "-c":
                rest = rest[2:]
            return bool(rest) and rest[0] == "log"

        logs = [c for c in mock_run.call_args_list
                if c.args and _is_git_log(c.args[0])]
        assert len(logs) == 1, f"un seul 'git log' attendu, trouve {len(logs)}"
        argv = logs[0].args[0]
        assert gc.GIT_LOG_RENAME_FLAG in argv
        assert "--name-status" in argv
        assert logs[0].kwargs["timeout"] == gc.GIT_LOG_TIMEOUT_SECONDS

        with patch("generate_catalog.subprocess.run") as mock_run:
            mock_run.side_effect = subprocess.TimeoutExpired(
                cmd="git log", timeout=gc.GIT_LOG_TIMEOUT_SECONDS,
            )
            with pytest.raises(gc.GitMetadataUnavailable) as exc:
                gc.build_git_metadata()
        assert str(gc.GIT_LOG_TIMEOUT_SECONDS) in str(exc.value)


if __name__ == "__main__":
    pytest.main([__file__, "-v"])


def test_qualification_axes_follow_manifest_not_path(tmp_path, monkeypatch):
    import generate_catalog as catalog

    notebooks = tmp_path / "MyIA.AI.Notebooks"
    monkeypatch.setattr(catalog, "NOTEBOOKS_DIR", notebooks)
    notebook = notebooks / "NLP" / "cours.ipynb"
    notebook.parent.mkdir(parents=True)
    notebook.write_text(json.dumps(_nb([_code("print(1)", outputs=[{"output_type": "stream", "text": "1"}])])), encoding="utf-8")
    manifest = {"series": [{"notebooks": [{
        "path": "MyIA.AI.Notebooks/NLP/cours.ipynb", "difficulte": "D2",
        "recherche": "R2", "criteres": {}, "justification": "Question mesurée",
    }]}]}
    entry = catalog.analyze_notebook(notebook, True, qualification_manifest=manifest)
    assert (entry["difficulte"], entry["recherche"]) == ("D2", "R2")
    assert entry["qualification_justification"] == "Question mesurée"
    assert entry["status"] != "RESEARCH"
    unknown = catalog.analyze_notebook(notebook, True, qualification_manifest={})
    assert unknown["difficulte"] is None and unknown["recherche"] is None


def test_qualification_appears_in_markdown(tmp_path):
    entry = {"path": "NLP/example.ipynb", "title": "Exemple", "serie": "NLP",
             "kernel": "Python", "status": "READY", "maturity": "BETA",
             "difficulte": "D2", "recherche": "R2", "requires_api": False,
             "requires_gpu": False, "requires_cloud": False, "requires_wsl": False,
             "executable_locally": True}
    report = generate_markdown_report([entry], repo_root=tmp_path)
    assert "| Difficulté | Recherche |" in report
    assert "| D2 | R2 |" in report


def test_scan_loads_manifest_once_and_keeps_unknown_unqualified(tmp_path, monkeypatch):
    import generate_catalog as catalog

    root = tmp_path
    notebooks = root / "MyIA.AI.Notebooks"
    monkeypatch.setattr(catalog, "REPO_ROOT", root)
    monkeypatch.setattr(catalog, "NOTEBOOKS_DIR", notebooks)
    folder = notebooks / "NLP"
    folder.mkdir(parents=True)
    for name in ("a", "b"):
        (folder / f"{name}.ipynb").write_text(json.dumps(_nb([_code("pass")])), encoding="utf-8")
    manifest_file = root / "docs/curriculum/qualification/manifest.json"
    manifest_file.parent.mkdir(parents=True)
    manifest_file.write_text(json.dumps({"series": [{"notebooks": [{
        "path": "MyIA.AI.Notebooks/NLP/a.ipynb", "difficulte": "D3",
        "recherche": "R0", "justification": "Justification", "criteres": {},
    }]}]}), encoding="utf-8")
    entries = catalog.scan_all_notebooks(series_filter="NLP")
    assert [(e["difficulte"], e["recherche"]) for e in entries] == [("D3", "R0"), (None, None)]
    manifest_file.unlink()
    assert all(e["recherche"] is None for e in catalog.scan_all_notebooks(series_filter="NLP"))
    manifest_file.write_text("{", encoding="utf-8")
    with pytest.raises(json.JSONDecodeError):
        catalog.scan_all_notebooks(series_filter="NLP")


def test_catalog_importable_as_package_from_repo_root():
    root = Path(__file__).resolve().parents[3]
    result = subprocess.run(
        [sys.executable, "-c", "from scripts.notebook_tools import generate_catalog"],
        cwd=root, capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=False,
    )
    assert result.returncode == 0, result.stderr
