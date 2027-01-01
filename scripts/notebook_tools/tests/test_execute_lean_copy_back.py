"""Recopie du carnet exécuté sur la source, noyaux Lean et noyaux ordinaires.

Les deux exécuteurs sont couverts : ``notebook_helpers`` (chemin normal de
``notebook_tools.py execute``) et le repli de ``notebook_tools``. Papermill est
bouchonné : aucun noyau n'est nécessaire.
"""

import json
import os
import sys
from pathlib import Path
from unittest.mock import MagicMock, patch

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import notebook_tools  # noqa: E402

pytest.importorskip("papermill")


def _notebook(outputs):
    return {
        "cells": [{"cell_type": "code", "execution_count": 1, "metadata": {},
                   "source": ["#eval 1"], "outputs": outputs}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }


OLD = _notebook([{"output_type": "stream", "name": "stdout", "text": ["old\n"]}])
NEW = _notebook([{"output_type": "stream", "name": "stdout", "text": ["new\n"]}])
BAD = _notebook([{"output_type": "error", "ename": "LeanError",
                  "evalue": "boom", "traceback": []}])


@pytest.fixture
def source(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("BATCH_MODE", raising=False)
    path = tmp_path / "carnet.ipynb"
    path.write_text(json.dumps(OLD), encoding="utf-8")
    return path


@pytest.fixture(params=["helpers", "fallback"])
def executor(request, source, monkeypatch):
    monkeypatch.setattr(notebook_tools, "HELPERS_AVAILABLE",
                        request.param == "helpers")
    return notebook_tools.NotebookExecutor(source.name)


def _run(executor, produced, kernel, seen=None, **kwargs):
    """Exécute avec un Papermill factice qui écrit ``produced``."""
    def _write(out):
        Path(out).write_text(json.dumps(produced), encoding="utf-8")

    def _in_process(input_path, output_path, **_):
        if seen is not None:
            seen.update(BATCH_MODE=os.environ.get("BATCH_MODE"),
                        paths=(input_path, output_path))
        _write(output_path)

    def _subprocess(cmd, **_):
        _write(cmd[4])
        return MagicMock(returncode=0, stderr="")

    with patch("papermill.execute_notebook", side_effect=_in_process), \
            patch("subprocess.run", side_effect=_subprocess):
        return executor.execute_with_papermill(kernel_override=kernel, **kwargs)


def _content(path):
    return json.loads(path.read_text(encoding="utf-8"))


@pytest.mark.parametrize("kernel", ["lean4-wsl", "python3"])
def test_success_is_copied_back(executor, source, kernel):
    result = _run(executor, NEW, kernel)
    assert result.success is True
    assert _content(source) == NEW


@pytest.mark.parametrize("kernel", ["lean4-wsl", "python3"])
def test_cell_error_fails_and_is_copied_back(executor, source, kernel):
    result = _run(executor, BAD, kernel)
    assert result.success is False
    assert "LeanError: boom" in result.message
    assert _content(source) == BAD


def test_lean_output_can_be_the_notebook_itself(executor, source):
    result = _run(executor, NEW, "lean4-wsl", output_path=Path(source.name))
    assert result.success is True
    assert _content(source) == NEW


def test_lean_paths_are_absolute(executor, source):
    seen = {}
    _run(executor, NEW, "lean4-wsl", seen=seen)
    assert all(os.path.isabs(p) for p in seen["paths"])


def test_lean_batch_mode_is_an_env_var_then_restored(executor, source):
    seen = {}
    _run(executor, NEW, "lean4-wsl", seen=seen, batch_mode=True)
    assert seen["BATCH_MODE"] == "true"
    assert "BATCH_MODE" not in os.environ


def test_lean_batch_mode_restores_previous_value(executor, source, monkeypatch):
    monkeypatch.setenv("BATCH_MODE", "avant")
    seen = {}
    _run(executor, NEW, "lean4-wsl", seen=seen, batch_mode=True)
    assert seen["BATCH_MODE"] == "true"
    assert os.environ["BATCH_MODE"] == "avant"


def test_lean_key_both_scrubbed_and_injected_is_restored(executor, source, monkeypatch):
    monkeypatch.setenv("OPENAI_API_KEY", "valeur-de-test")
    _run(executor, NEW, "lean4-wsl", scrub_keys=True,
         env_extra={"OPENAI_API_KEY": "autre"})
    assert os.environ["OPENAI_API_KEY"] == "valeur-de-test"


def _lean_output(severity, data):
    """Sortie telle que la rend ``lean4_jupyter`` : le JSON du REPL en fin."""
    raw = json.dumps({"messages": [{"severity": severity, "data": data}], "env": 0},
                     indent=1).replace("\n", "\r\n")
    text = f'#eval x\n\nRaw input:\n{{"cmd": "#eval x"}}\nRaw output:\n{raw}'
    return {"output_type": "display_data", "metadata": {},
            "data": {"text/plain": text.splitlines(keepends=True)}}


def test_lean_error_is_reported_without_changing_the_verdict(executor, source):
    produced = _notebook([_lean_output("error", "Unknown identifier `inconnu`")])
    result = _run(executor, produced, "lean4-wsl")
    assert result.success is True
    assert result.message.startswith("SUCCESS")
    assert result.message.endswith(
        " ; 1 message d'erreur Lean : Cell 0: Unknown identifier `inconnu`")


def test_lean_errors_are_counted_truncated_and_capped(executor, source):
    produced = _notebook([_lean_output("error", "e" * 150) for _ in range(5)])
    result = _run(executor, produced, "lean4-wsl")
    assert " ; 5 messages d'erreur Lean : " in result.message
    assert result.message.count("Cell 0: ") == 3
    assert "e" * 101 not in result.message


@pytest.mark.parametrize("output", [
    _lean_output("warning", "declaration uses 'sorry'"),
    _lean_output("info", "error"),
    {"output_type": "stream", "name": "stdout", "text": ["error: rien de grave\n"]},
    {"output_type": "display_data", "metadata": {},
     "data": {"text/plain": ["severity error"]}},
])
def test_other_outputs_are_not_reported(executor, source, output):
    result = _run(executor, _notebook([output]), "lean4-wsl")
    assert result.success is True
    assert "Lean :" not in result.message
