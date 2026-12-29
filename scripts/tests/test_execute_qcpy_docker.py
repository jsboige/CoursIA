"""Tests for scripts/notebook_tools/execute_qcpy_docker.py — QC-Py Docker executor.

Tests focus on: cell_needs_execution (pure predicate), constants.
No Docker / websocket / network calls required.
"""

import json
import sys
from pathlib import Path
from unittest.mock import MagicMock

import pytest

# Mock optional dependencies before importing the module.
# Save the prior binding and restore it after the import. Without save/restore,
# the MagicMock stays in sys.modules["requests"] for the rest of the session and
# contaminates any later module that does `import requests` at its top level
# (e.g. docker.py -> _dk_mod.requests becomes a MagicMock, breaking
# test_genai_docker::TestCheckServiceHealth under the full ubuntu collection
# order). See #2871.
_mocked_optional_deps = {}
for mod_name in ("websocket", "requests"):
    if mod_name not in sys.modules:
        _mocked_optional_deps[mod_name] = None  # sentinel: was absent
        sys.modules[mod_name] = MagicMock()

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "notebook_tools"))
from execute_qcpy_docker import (
    BASE_URL_DEFAULT,
    QCPY_DIR,
    REPO_ROOT,
    _stream_output,
    cell_needs_execution,
    exec_code,
)

# Restore sys.modules so the optional-dep mocks don't leak to sibling suites.
for mod_name in list(_mocked_optional_deps):
    sys.modules.pop(mod_name, None)


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

class TestConstants:
    def test_base_url_default(self):
        """Default base URL is localhost:8888."""
        assert BASE_URL_DEFAULT == "http://localhost:8888"

    def test_repo_root_is_path(self):
        """REPO_ROOT is a valid Path."""
        assert isinstance(REPO_ROOT, Path)

    def test_qcpy_dir_under_repo(self):
        """QCPY_DIR is under REPO_ROOT."""
        assert QCPY_DIR.is_relative_to(REPO_ROOT)

    def test_qcpy_dir_points_to_quantconnect_python(self):
        """QCPY_DIR points to QuantConnect/Python."""
        assert QCPY_DIR == REPO_ROOT / "MyIA.AI.Notebooks" / "QuantConnect" / "Python"


# ---------------------------------------------------------------------------
# cell_needs_execution
# ---------------------------------------------------------------------------

class TestCellNeedsExecution:
    def _make_cell(self, cell_type="code", source=None, **kwargs):
        """Build a minimal notebook cell dict."""
        if source is None:
            source = ["print('hello')"]
        cell = {"cell_type": cell_type, "source": source}
        cell.update(kwargs)
        return cell

    def test_markdown_cell_skipped(self):
        """Markdown cells are never executed."""
        assert cell_needs_execution(self._make_cell(cell_type="markdown")) is False

    def test_empty_code_cell_skipped(self):
        """Empty code cells are skipped."""
        assert cell_needs_execution(self._make_cell(source=[])) is False

    def test_whitespace_only_cell_skipped(self):
        """Whitespace-only code cells are skipped."""
        assert cell_needs_execution(self._make_cell(source=["   ", "  "])) is False

    def test_comment_only_cell_executed(self):
        """All-comment cells are executed: they occupy a kernel rank (#35342)."""
        cell = self._make_cell(source=["# comment", "# another"])
        assert cell_needs_execution(cell) is True

    def test_normal_code_needs_execution(self):
        """Regular code cells need execution."""
        assert cell_needs_execution(self._make_cell(source=["x = 1"])) is True

    def test_mixed_code_and_comments_needs_execution(self):
        """Cells with comments and code need execution."""
        cell = self._make_cell(source=["# setup\n", "x = 1"])
        assert cell_needs_execution(cell) is True

    def test_reference_qc_cell_executed(self):
        """[REFERENCE QC] cells run without error in QuantBook (#35342, QC-Py-11)."""
        cell = self._make_cell(source=["class QCAlgorithm:", "    # [REFERENCE QC]"])
        assert cell_needs_execution(cell) is True

    def test_reference_qc_in_comment_not_skipped(self):
        """[REFERENCE QC] in a comment-only cell is still non-empty code: executed."""
        cell = self._make_cell(source=["# [REFERENCE QC] implementation"])
        assert cell_needs_execution(cell) is True

    def test_reference_qc_with_code_executed(self):
        """[REFERENCE QC] marker no longer skips a cell that carries code."""
        cell = self._make_cell(source=["# [REFERENCE QC]", "qb = QuantBook()"])
        assert cell_needs_execution(cell) is True

    def test_string_source(self):
        """Source as a single string works."""
        cell = {"cell_type": "code", "source": "x = 42"}
        assert cell_needs_execution(cell) is True

    def test_missing_source_key(self):
        """Missing source defaults to empty."""
        assert cell_needs_execution({"cell_type": "code"}) is False

    def test_missing_cell_type(self):
        """Missing cell_type defaults to not code."""
        assert cell_needs_execution({"source": ["x = 1"]}) is False

    def test_multiline_code(self):
        """Multi-line code cells need execution."""
        cell = self._make_cell(source=["import numpy as np\n", "x = np.array([1, 2, 3])"])
        assert cell_needs_execution(cell) is True

    def test_single_line_comment(self):
        """Single comment line is executed: it occupies a kernel rank (#35342)."""
        assert cell_needs_execution(self._make_cell(source=["# just a note"])) is True

    def test_code_with_leading_comment(self):
        """Code after a comment is executed."""
        cell = self._make_cell(source=["# compute\n", "result = 42"])
        assert cell_needs_execution(cell) is True

    def test_multiline_string_source(self):
        """Multi-line string source with code."""
        cell = {"cell_type": "code", "source": "line1\nline2\nline3"}
        assert cell_needs_execution(cell) is True


# ---------------------------------------------------------------------------
# _stream_output: lines keep their newline (#21836)
# ---------------------------------------------------------------------------

class TestStreamOutput:
    def test_lines_keep_newline(self):
        """nbformat joins list items with no separator: each line keeps its newline."""
        out = _stream_output("\nREPORT\nreturn: -2.60%\n")
        assert out["text"] == ["\n", "REPORT\n", "return: -2.60%\n"]

    def test_rendered_text_round_trips(self):
        """The joined list equals the kernel text, unterminated tail included."""
        text = "a\nb\nc"
        assert "".join(_stream_output(text)["text"]) == text

    def test_shape(self):
        """Output is a stdout stream in nbformat shape."""
        out = _stream_output("x\n")
        assert out["output_type"] == "stream"
        assert out["name"] == "stdout"


# ---------------------------------------------------------------------------
# exec_code: execute_reply and idle in either order (#21836)
# ---------------------------------------------------------------------------

class _FakeWs:
    """Replays kernel messages addressed to the last execute_request."""

    def __init__(self, script):
        self._script = script
        self._queue = []

    def send(self, raw):
        msg_id = json.loads(raw)["header"]["msg_id"]
        self._queue = [json.dumps({"parent_header": {"msg_id": msg_id},
                                   "msg_type": mt, "content": content})
                       for mt, content in self._script]

    def settimeout(self, _):
        pass

    def recv(self):
        if not self._queue:
            raise AssertionError("exec_code kept reading after both signals")
        return self._queue.pop(0)


class TestExecCodeOrdering:
    STREAM = ("stream", {"name": "stdout", "text": "ok\n"})
    REPLY = ("execute_reply", {"status": "ok"})
    IDLE = ("status", {"execution_state": "idle"})

    def test_reply_then_idle(self):
        result = exec_code(_FakeWs([self.STREAM, self.REPLY, self.IDLE]), "x", "s", timeout=5)
        assert result["status"] == "ok"
        assert result["streams"] == ["ok\n"]
        assert result["errors"] == []

    def test_idle_then_reply(self):
        """An idle that overtakes the reply no longer runs the loop to its timeout."""
        result = exec_code(_FakeWs([self.STREAM, self.IDLE, self.REPLY]), "x", "s", timeout=5)
        assert result["status"] == "ok"
        assert result["streams"] == ["ok\n"]
        assert result["errors"] == []


# ---------------------------------------------------------------------------
# execute_notebook : sequence rendue sur un carnet a cellules sautees (#35342)
# ---------------------------------------------------------------------------

class TestExecuteNotebookSequence:
    """Le ratchet exec-sequence exige 1..N sur toutes les cellules non vides.

    Temoin mesure (#35322, QC-Py-11) : une cellule sautee entre deux cellules
    executees gardait son ancien compteur, les cellules executees etaient
    renumerotees depuis 1, et la sequence rendue devenait DUPLICATE.
    """

    @staticmethod
    def _cell(source, cell_type="code", execution_count=None):
        return {"cell_type": cell_type, "metadata": {}, "source": source,
                "outputs": [], "execution_count": execution_count}

    def test_sequence_stays_clean_across_comment_and_reference_cells(
            self, tmp_path, monkeypatch):
        import execute_qcpy_docker as mod
        from check_exec_sequence import code_exec_counts, sequence_verdict

        nb = {
            "cells": [
                self._cell(["# Titre"], "markdown"),
                self._cell(["x = 1"]),
                # Les deux cellules que l'ancienne regle sautait gardent un
                # ancien compteur : 1, 2, 3, 2 -> DUPLICATE sous l'ancien code.
                self._cell(["# note seule"], execution_count=2),
                self._cell(["class QCAlgorithm:", "    # [REFERENCE QC]"],
                           execution_count=3),
                self._cell(["print(x)"]),
                self._cell(["   "]),
            ],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
        }
        path = tmp_path / "demo.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")

        calls = []

        def fake_exec_code(ws, code, session_id, timeout=120):
            calls.append(code)
            return {"status": "ok", "streams": [], "errors": [],
                    "result": None, "display_data": []}

        monkeypatch.setattr(mod, "exec_code", fake_exec_code)
        monkeypatch.setattr(mod, "REPO_ROOT", tmp_path)

        result, n = mod.execute_notebook(path, "http://localhost:8888", "k", 5)

        saved = json.loads(path.read_text(encoding="utf-8"))
        counts = code_exec_counts(saved)
        assert sequence_verdict(counts) == "CLEAN"
        assert counts == [1, 2, 3, 4]
        assert n == 4
        assert result["cells_err"] == 0
        assert "# note seule" in calls and "[REFERENCE QC]" in calls[-2]
