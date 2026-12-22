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
    return {"cell_type": "markdown", "source": source.splitlines(keepends=True)}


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
    assert not checker.has_purpose_statement(
        "## Objectifs d’apprentissage\n\n## Exercices pratiques de programmation"
    )
    assert checker.has_purpose_statement(
        "## Objectifs d'apprentissage\n\n- Comprendre les graphes et leurs contraintes."
    )


def test_inline_objectifs_statement_is_recognized() -> None:
    assert checker.has_purpose_statement(
        "**Objectifs** : comprendre les graphes et leurs contraintes."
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


def test_main_returns_two_for_unreadable_base(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    assert checker.main(["--base", "missing", "--head", "HEAD"]) == 2
    assert "Erreur de mesure" in capsys.readouterr().err


def test_load_cells_converts_invalid_utf8_to_measurement_error(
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
    invalid_notebook = tmp_path / "Invalid.ipynb"
    invalid_notebook.write_bytes(b"\xff")
    git("add", "Invalid.ipynb")
    git("commit", "-m", "test: add invalid notebook")
    ref = git("rev-parse", "HEAD")
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    with pytest.raises(RuntimeError, match="format de carnet illisible"):
        checker.load_cells(ref, "Invalid.ipynb")


def test_load_cells_rejects_non_list_cells(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def run(*args: object, **kwargs: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(
            args=["git", "show", "HEAD:Malformed.ipynb"],
            returncode=0,
            stdout=b'{"cells": {}}',
            stderr=b"",
        )

    monkeypatch.setattr(checker.subprocess, "run", run)

    with pytest.raises(TypeError, match="liste de cellules invalide"):
        checker.load_cells("HEAD", "Malformed.ipynb")


def test_main_reports_non_list_cells_as_measurement_error(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(
        checker, "changed_notebooks", lambda _base, _head: [("bad.ipynb", None)]
    )

    def load_cells(
        _ref: str, _path: str, *, allow_missing: bool = False
    ) -> list[dict] | None:
        if allow_missing:
            return None
        raise TypeError("liste de cellules invalide: bad.ipynb")

    monkeypatch.setattr(checker, "load_cells", load_cells)

    assert checker.main(["--base", "BASE", "--head", "HEAD"]) == 2
    assert "Erreur de mesure : liste de cellules invalide" in capsys.readouterr().err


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
    (tmp_path / "Nouveau leçon.ipynb").write_text(
        json.dumps(notebook, ensure_ascii=False), encoding="utf-8"
    )
    git("add", "Nouveau leçon.ipynb")
    git("commit", "-m", "test: add notebook")
    head = git("rev-parse", "HEAD")
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    paths = checker.changed_notebooks(base, head)
    assert paths == [("Nouveau leçon.ipynb", None)]
    path, old_path = paths[0]
    base_path = old_path if old_path is not None else path
    base_cells = checker.load_cells(base, base_path, allow_missing=True)
    head_cells = checker.load_cells(head, path)
    assert base_cells is None
    assert head_cells is not None
    assert checker.analyze(head_cells, base_cells) == []


def test_rename_uses_the_old_path_for_base_comparison(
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
    old_path = tmp_path / "Ancien" / "Leçon.ipynb"
    old_path.parent.mkdir()
    notebook = {
        "cells": [markdown("# Titre"), code()],
    }
    old_path.write_text(json.dumps(notebook), encoding="utf-8")
    git("add", "Ancien/Leçon.ipynb")
    git("commit", "-m", "test: create inherited notebook")
    base = git("rev-parse", "HEAD")

    new_path = tmp_path / "Nouveau" / "Leçon.ipynb"
    new_path.parent.mkdir()
    git("mv", "Ancien/Leçon.ipynb", "Nouveau/Leçon.ipynb")
    git("commit", "-m", "test: move inherited notebook")
    head = git("rev-parse", "HEAD")
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    paths = checker.changed_notebooks(base, head)
    assert paths == [("Nouveau/Leçon.ipynb", "Ancien/Leçon.ipynb")]
    path, old_path = paths[0]
    base_cells = checker.load_cells(base, old_path, allow_missing=True)
    head_cells = checker.load_cells(head, path)
    assert base_cells is not None
    assert head_cells is not None
    assert checker.analyze(head_cells, base_cells) == []


def test_deleted_notebooks_are_not_returned(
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
    notebook = tmp_path / "Supprime.ipynb"
    notebook.write_text('{"cells": []}', encoding="utf-8")
    git("add", "Supprime.ipynb")
    git("commit", "-m", "test: create notebook")
    base = git("rev-parse", "HEAD")
    git("rm", "Supprime.ipynb")
    git("commit", "-m", "test: delete notebook")
    head = git("rev-parse", "HEAD")
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    assert checker.changed_notebooks(base, head) == []


def test_changed_notebooks_uses_three_dot_diff(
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
    shared_notebook = tmp_path / "Partage.ipynb"
    shared_notebook.write_text('{"cells": []}', encoding="utf-8")
    git("add", "Partage.ipynb")
    git("commit", "-m", "test: create common base")
    git("branch", "pr-base")
    common = git("rev-parse", "HEAD")

    shared_notebook.write_text('{"cells": [], "main": true}', encoding="utf-8")
    git("commit", "-am", "test: change notebook on base")
    base = git("rev-parse", "HEAD")
    git("checkout", "-b", "pr-head", common)
    feature_notebook = tmp_path / "Ajoute.ipynb"
    feature_notebook.write_text('{"cells": []}', encoding="utf-8")
    git("add", "Ajoute.ipynb")
    git("commit", "-m", "test: add PR notebook")
    head = git("rev-parse", "HEAD")
    monkeypatch.setattr(checker, "REPO_ROOT", tmp_path)

    assert checker.changed_notebooks(base, head) == [("Ajoute.ipynb", None)]
