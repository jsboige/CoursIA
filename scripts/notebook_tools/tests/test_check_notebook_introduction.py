from __future__ import annotations

import importlib.util
import json
import subprocess
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "check_notebook_introduction.py"
SPEC = importlib.util.spec_from_file_location("check_notebook_introduction", SCRIPT)
checker = importlib.util.module_from_spec(SPEC)
assert SPEC and SPEC.loader
SPEC.loader.exec_module(checker)


def markdown(source: str) -> dict:
    return {"cell_type": "markdown", "source": source}


def code() -> dict:
    return {"cell_type": "code", "source": "print('ok')"}


def test_objective_sentence_before_first_code_passes() -> None:
    cells = [
        markdown("# Titre\n\nCe notebook explore les graphes de contraintes."),
        code(),
    ]

    assert checker.analyze(cells) == []


def test_objectifs_heading_requires_an_actual_statement() -> None:
    assert not checker.has_purpose_statement("## Objectifs d'apprentissage")
    assert checker.has_purpose_statement(
        "## Objectifs d'apprentissage\n\n- Comprendre les graphes et leurs contraintes."
    )


def test_title_and_navigation_are_not_a_purpose_statement() -> None:
    cells = [markdown("# Graphes\n\n**Navigation** : [Index](README.md)"), code()]

    assert checker.analyze(cells) == [{"kind": "MISSING_PURPOSE_STATEMENT", "cell": 1}]


def test_opening_markdown_after_first_code_does_not_count() -> None:
    cells = [code(), markdown("Ce carnet présente les bases de la programmation.")]

    assert checker.analyze(cells) == [{"kind": "MISSING_OPENING_MARKDOWN", "cell": 0}]


def test_empty_or_title_only_opening_is_reported() -> None:
    assert checker.analyze([code()]) == [
        {"kind": "MISSING_OPENING_MARKDOWN", "cell": 0}
    ]
    assert checker.analyze([markdown("# Introduction"), code()]) == [
        {"kind": "MISSING_PURPOSE_STATEMENT", "cell": 1}
    ]


def test_notebook_without_code_is_out_of_scope() -> None:
    assert checker.analyze([markdown("# Page de ressources")]) == []


def test_inherited_missing_purpose_is_not_reported_again() -> None:
    inherited = [markdown("# Titre"), code()]

    assert checker.analyze(inherited, inherited) == []


def test_new_missing_purpose_is_reported_against_valid_base() -> None:
    base_cells = [markdown("Ce carnet présente les graphes."), code()]
    head_cells = [markdown("# Titre"), code()]

    assert checker.analyze(head_cells, base_cells) == [
        {"kind": "MISSING_PURPOSE_STATEMENT", "cell": 1}
    ]


def test_english_objective_statement_is_supported() -> None:
    assert checker.has_purpose_statement(
        "This notebook explores introductory graph algorithms."
    )


def test_git_loading_and_changed_notebook_detection(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def git(*args: str) -> str:
        result = subprocess.run(
            ["git", *args],
            cwd=tmp_path,
            capture_output=True,
            check=True,
            text=True,
            encoding="utf-8",
        )
        return result.stdout.strip()

    git("init")
    git("config", "user.name", "Notebook guard test")
    git("config", "user.email", "notebook-guard-test@example.invalid")
    (tmp_path / "README.md").write_text("Fixture repository\n", encoding="utf-8")
    git("add", "README.md")
    git("commit", "-m", "test: create base")
    base = git("rev-parse", "HEAD")

    notebook = {
        "cells": [
            markdown("Ce carnet présente les bases de la programmation."),
            code(),
        ]
    }
    (tmp_path / "Nouveau.ipynb").write_text(
        json.dumps(notebook, ensure_ascii=False), encoding="utf-8"
    )
    git("add", "Nouveau.ipynb")
    git("commit", "-m", "test: add notebook")
    head = git("rev-parse", "HEAD")
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    paths = checker.changed_notebooks(base, head)
    assert paths == ["Nouveau.ipynb"]
    base_cells = checker.load_cells(base, paths[0], allow_missing=True)
    head_cells = checker.load_cells(head, paths[0])
    assert base_cells is None
    assert head_cells is not None
    assert checker.analyze(head_cells, base_cells) == []
