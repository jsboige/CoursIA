"""Tests for scripts/notebook_tools/check_c2_compliance.py — C.2 compliance checker.

Tests focus on the pure check_notebook function, covering:
- Missing execution_count violations
- Missing outputs violations
- Empty/comment-only cell skipping
- Import cell handling
- Invalid JSON handling
- Edge cases (empty notebook, markdown cells, etc.)
"""

import json
import sys
from pathlib import Path
from unittest.mock import patch

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check_c2_compliance import (
    EXCLUDE_ALWAYS,
    EXCLUDE_PEDAGOGICAL,
    check_notebook,
    get_target_notebooks,
    main,
)


# ---------------------------------------------------------------------------
# main() --json contract on an empty target list (#20198)
# ---------------------------------------------------------------------------

class TestJsonContractEmptyTarget:
    """``--json`` must always emit parseable JSON on stdout.

    The CI job in notebook-validation.yml redirects the scanner's stdout into
    a file it parses as JSON. Before #20198 an empty target list printed the
    human sentence ``No notebooks to check.`` and exited 0, which the parser
    read as non-JSON and reported as a broken notebook. The contract asserted
    here is the one the job depends on: valid JSON, and the human message kept
    on the non-JSON path.
    """

    def _run(self, capsys, argv):
        with patch.object(sys, "argv", ["check_c2_compliance.py", *argv]):
            rc = main()
        return rc, capsys.readouterr().out

    def test_json_empty_target_emits_empty_array(self, tmp_path, capsys):
        """Empty target + --json -> stdout parses as [], rc 0 (no violations)."""
        missing = tmp_path / "missing.ipynb"
        rc, out = self._run(capsys, ["--json", "--path", str(missing)])
        assert json.loads(out) == []
        assert rc == 0

    def test_human_empty_target_keeps_message(self, tmp_path, capsys):
        """Empty target without --json keeps the human sentence (unchanged)."""
        missing = tmp_path / "missing.ipynb"
        rc, out = self._run(capsys, ["--path", str(missing)])
        assert out.strip() == "No notebooks to check."
        assert rc == 0

    def test_json_non_empty_unchanged(self, tmp_path, capsys):
        """Non-regression: a real notebook still yields a JSON array of results."""
        nb = _write_nb(tmp_path / "nb.ipynb", [_code("x = 1", exec_count=1)])
        rc, out = self._run(capsys, ["--json", "--path", str(nb)])
        data = json.loads(out)
        assert isinstance(data, list) and len(data) == 1
        assert data[0]["path"].endswith("nb.ipynb")
        assert rc == 0


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _code(source: str, exec_count: int | None = None, outputs: list | None = None) -> dict:
    return {
        "cell_type": "code",
        "source": [source],
        "execution_count": exec_count,
        "outputs": outputs or [],
    }


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source]}


def _write_nb(path: Path, cells: list[dict], metadata: dict | None = None) -> Path:
    """Write a minimal .ipynb file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {"cells": cells, "metadata": metadata or {}, "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


# ---------------------------------------------------------------------------
# check_notebook — missing execution_count
# ---------------------------------------------------------------------------

class TestMissingExecCount:
    """Tests for missing execution_count detection."""

    def test_compliant_notebook(self, tmp_path):
        """Notebook with exec_count and outputs -> no violations."""
        nb_path = _write_nb(tmp_path / "good.ipynb", [
            _code("x = 1", exec_count=1, outputs=[{"output_type": "execute_result", "data": {"text/plain": "1"}}]),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []
        assert result["total_code"] == 1

    def test_missing_exec_count(self, tmp_path):
        """Code cell without exec_count -> violation."""
        nb_path = _write_nb(tmp_path / "bad.ipynb", [
            _code("x = 1"),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert result["violations"][0]["reason"] == "missing execution_count"
        assert result["violations"][0]["cell_index"] == 0

    def test_exec_count_null(self, tmp_path):
        """execution_count: null treated as missing."""
        nb_path = _write_nb(tmp_path / "null.ipynb", [
            _code("x = 1", exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1

    def test_exec_count_zero_ok(self, tmp_path):
        """execution_count: 0 is valid (not None)."""
        nb_path = _write_nb(tmp_path / "zero.ipynb", [
            _code("x = 1", exec_count=0, outputs=[{"output_type": "execute_result"}]),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_multiple_cells_one_missing(self, tmp_path):
        """Only the cell missing exec_count is flagged."""
        nb_path = _write_nb(tmp_path / "mixed.ipynb", [
            _code("x = 1", exec_count=1, outputs=[{"output_type": "stream"}]),
            _code("y = 2"),  # missing
            _code("z = 3", exec_count=3, outputs=[{"output_type": "stream"}]),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert result["violations"][0]["cell_index"] == 1
        assert result["total_code"] == 3


# ---------------------------------------------------------------------------
# check_notebook — missing outputs
# ---------------------------------------------------------------------------

class TestMissingOutputs:
    """Tests for missing outputs detection (exec_count set but no outputs)."""

    def test_print_without_output(self, tmp_path):
        """Cell with print() but no outputs -> violation."""
        nb_path = _write_nb(tmp_path / "no_out.ipynb", [
            _code("print('hello')", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert "no outputs" in result["violations"][0]["reason"]

    def test_display_without_output(self, tmp_path):
        """Cell with display() but no outputs -> violation."""
        nb_path = _write_nb(tmp_path / "disp.ipynb", [
            _code("display(x)", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1

    def test_plt_without_output(self, tmp_path):
        """Cell with plt. but no outputs -> violation."""
        nb_path = _write_nb(tmp_path / "plt.ipynb", [
            _code("plt.plot([1,2,3])", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1

    def test_import_no_output_ok(self, tmp_path):
        """Import cell without outputs -> OK (expected)."""
        nb_path = _write_nb(tmp_path / "import.ipynb", [
            _code("import os", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_from_import_no_output_ok(self, tmp_path):
        """from X import Y without outputs -> OK."""
        nb_path = _write_nb(tmp_path / "from_import.ipynb", [
            _code("from pathlib import Path", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_assignment_no_output_ok(self, tmp_path):
        """Pure assignment `x = ...` with no print/display -> NOT flagged.

        A bare assignment produces no Jupyter output by design (the binding
        lives in the kernel namespace, the value is not auto-displayed).
        The historical detector had `has_output_statement` matching any
        cell containing `=` (over-broad) and gated on a `is_assignment`
        flag that was computed but never used (dead code, #10120). The
        fix removes the `=` from `has_output_statement` and treats pure
        assignment as no-output-by-design.
        """
        nb_path = _write_nb(tmp_path / "assign.ipynb", [
            _code("x = compute_value()", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_pure_function_call_no_output_flagged(self, tmp_path):
        """Bare function call (no assignment, no print) -> flagged.

        A top-level expression is the canonical Jupyter auto-output
        pattern; the kernel displays the return value (or ``None`` for
        void). When the cell shows no outputs, the notebook was not
        re-executed after the call — a real C.2 violation. This is the
        inverse of the pre-#10120 detector, which missed this case.
        """
        nb_path = _write_nb(tmp_path / "func.ipynb", [
            _code("setup_environment()", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert "no outputs" in result["violations"][0]["reason"]

    def test_return_statement_no_output(self, tmp_path):
        """Cell with return statement but no outputs -> violation."""
        nb_path = _write_nb(tmp_path / "ret.ipynb", [
            _code("return value", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1

    def test_cell_with_outputs_ok(self, tmp_path):
        """Cell with exec_count AND outputs -> OK."""
        nb_path = _write_nb(tmp_path / "ok.ipynb", [
            _code("print('hello')", exec_count=1, outputs=[{"output_type": "stream"}]),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []


# ---------------------------------------------------------------------------
# check_notebook — heuristic carve-outs (papermill, REFERENCE-QC, function/class
# stubs, C# declarations). These cover the cases the historical detector
# over-reported (see #10120: 671 → 87 violations after the fix).
# ---------------------------------------------------------------------------

class TestHeuristicCarveOuts:
    """Heuristic carve-outs: cells that should NOT be flagged as missing
    outputs even when exec_count is set and outputs is empty."""

    # --- papermill parameters ----------------------------------------------

    def test_papermill_parametres_no_output_ok(self, tmp_path):
        """`# Parametres Papermill` cell with no output -> OK.

        Papermill injects values via API at execution time, the cell body
        intentionally produces no output. GenAI convention header.
        """
        nb_path = _write_nb(tmp_path / "papermill_genai.ipynb", [
            _code(
                "# Parametres Papermill - JAMAIS modifier ce commentaire\n"
                'BATCH_MODE = "true"\n'
                "skip_widgets = \"true\"",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_papermill_jamais_modifier_no_exec_count_ok(self, tmp_path):
        """`# Parametres Papermill - JAMAIS modifier` cell with no exec_count
        AND no output -> OK (skipped in BOTH branches).
        """
        nb_path = _write_nb(tmp_path / "papermill_unexec.ipynb", [
            _code(
                "# Parametres Papermill - JAMAIS modifier ce commentaire\n"
                'BATCH_MODE = "true"',
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_papermill_hash_parameters_no_output_ok(self, tmp_path):
        """`# Parameters` (qc-strategies convention) cell with no output -> OK."""
        nb_path = _write_nb(tmp_path / "papermill_qc.ipynb", [
            _code(
                "# Parameters\n"
                "ticker = \"SPY\"\n"
                "start_date = \"2020-01-01\"",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    # --- REFERENCE QC -------------------------------------------------------

    def test_reference_qc_with_exec_count_ok(self, tmp_path):
        """`# [REFERENCE QC]` cell with no output -> OK."""
        nb_path = _write_nb(tmp_path / "ref_qc.ipynb", [
            _code(
                "# [REFERENCE QC] Code a copier dans main.py QC Lab\n"
                "from AlgorithmImports import *\n"
                "class MyAlgo(QCAlgorithm):\n"
                "    pass",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_reference_qc_no_exec_count_ok(self, tmp_path):
        """`# Code a copier` cell with no exec_count -> OK (skipped upstream)."""
        nb_path = _write_nb(tmp_path / "ref_qc_unexec.ipynb", [
            _code(
                "# [REFERENCE QC] Code a copier (non executable ici)\n"
                "from AlgorithmImports import *",
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    # --- function/class stubs ----------------------------------------------

    def test_function_def_no_return_ok(self, tmp_path):
        """`def foo(): ...` (no `return`) -> OK (C.1 stub)."""
        nb_path = _write_nb(tmp_path / "stub.ipynb", [
            _code(
                "def solve_dispatch(network, params):\n"
                "    \"\"\"Dispatch with spinning reserve.\"\"\"\n"
                "    result = None  # TODO etudiant\n"
                "    pass",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_function_def_with_return_ok(self, tmp_path):
        """`def foo(): ... return ...` (not a stub) and no output -> OK.

        A function definition — even one with ``return`` — is a
        top-level *declaration*, not an expression. Jupyter does not
        auto-display ``def`` blocks; the cell produces no output by
        design. The cell is correctly skipped regardless of the
        presence of ``return`` (the ``is_function_stub`` heuristic
        exists to distinguish a *deliberate stub* from a *complete
        function*, not to enforce a missing caller).
        """
        nb_path = _write_nb(tmp_path / "func.ipynb", [
            _code(
                "def add(a, b):\n"
                "    return a + b",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_function_def_body_print_no_output_ok(self, tmp_path):
        """`def foo(): ... print(...) ... return` -> OK (PRINT_IN_DEF_FP).

        A ``print(`` nested INSIDE a def body is not a top-level output:
        it only fires when the function is called. Scanning the whole
        source for ``print(`` (the pre-fix behaviour) flagged 73 pure
        function-definition cells whose body merely happened to call
        print. Only column-0 (top-level) output calls count.
        """
        nb_path = _write_nb(tmp_path / "func_print.ipynb", [
            _code(
                "def summarize(scores):\n"
                "    print('mean:', sum(scores) / len(scores))\n"
                "    return sum(scores)",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_async_function_def_no_return_ok(self, tmp_path):
        """`async def foo(): ...` (no call) -> OK (C.1 stub).

        Twin of ``test_function_def_no_return_ok``: the kernel treats an
        ``async def`` as a declaration exactly like ``def``, so the cell
        displays nothing. Matching only ``"def "`` classified this cell as an
        *expression statement* and reported it as "execution_count set but no
        outputs" — a violation against a conformant stub.
        """
        nb_path = _write_nb(tmp_path / "async_stub.ipynb", [
            _code(
                "async def oublie_et_redemarre(agent, marqueur):\n"
                "    \"\"\"Reopens a fresh conversation.\"\"\"\n"
                "    result = None  # TODO etudiant\n"
                "    pass",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_async_function_def_body_print_no_output_ok(self, tmp_path):
        """The Lab12e stub shape, verbatim -> OK.

        Reproduces ``OA-12e-Session-Persistence-Python.ipynb`` cell 21 in full: the
        indented ``print("Exercice a completer")`` inside the coroutine body
        AND the commented-out call site whose ``# print(resultats)`` sits at
        column 0. Both detail matter — an earlier version of this fixture left
        the commented call out and passed while the real notebook still failed,
        because the substring scan counted the comment's ``print(`` as a
        top-level output call. A fixture that is not faithful to the notebook
        it claims to model proves nothing about it.
        """
        nb_path = _write_nb(tmp_path / "async_stub_lab12e.ipynb", [
            _code(
                "# Exercice 1 : a completer\n"
                "# Etape 1 : poser un contexte marqueur dans une conversation.\n"
                "\n"
                "async def oublie_et_redemarre(agent, marqueur):\n"
                "    \"\"\"Renvoie (historique_avant, reponse_apres_oubli).\"\"\"\n"
                "    # TODO etudiant : implementer avec deux ConversationRunner\n"
                "    print(\"Exercice a completer\")\n"
                "    return None, None\n"
                "\n"
                "# resultats = await oublie_et_redemarre(build_data_agent(), \"m\")\n"
                "# print(resultats)",
                exec_count=8,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_commented_out_print_call_no_output_ok(self, tmp_path):
        """A commented-out call at column 0 is not a top-level output call.

        Orthogonal to ``async``: the same *synchronous* stub flips from
        compliant to violation as soon as a commented ``# print(...)`` line is
        added, because the indentation filter alone cannot tell a column-0
        comment from column-0 code.
        """
        body = (
            "# Exercice 1 : a completer\n"
            "def compute_scores(rows):\n"
            "    \"\"\"doc\"\"\"\n"
            "    print(\"Exercice a completer\")\n"
            "    return None\n"
        )
        without = _write_nb(tmp_path / "nocomment.ipynb", [
            _code(body, exec_count=1),
        ])
        with_comment = _write_nb(tmp_path / "withcomment.ipynb", [
            _code(body + "\n# print(compute_scores(rows))\n", exec_count=1),
        ])
        assert check_notebook(without)["violations"] == []
        assert check_notebook(with_comment)["violations"] == []

    def test_async_toplevel_await_still_flagged(self, tmp_path):
        """Regression guard: a top-level `await` with no outputs -> violation.

        Recognising ``async def`` must not turn the async branch into a
        blanket exemption: a cell that *calls* something at column 0 and
        outputs nothing is still a genuine C.2 violation.
        """
        nb_path = _write_nb(tmp_path / "await.ipynb", [
            _code(
                "await run_pipeline(dataset)",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert "no outputs" in result["violations"][0]["reason"]

    def test_top_level_print_still_flagged(self, tmp_path):
        """Regression guard: a column-0 print() with no outputs -> violation.

        The PRINT_IN_DEF_FP fix restricts output-call detection to
        top-level lines; a genuine top-level ``print(`` must still be
        flagged (no false-negative regression).
        """
        nb_path = _write_nb(tmp_path / "toplevel.ipynb", [
            _code(
                "x = 42\n"
                "print('result', x)",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert "no outputs" in result["violations"][0]["reason"]

    # --- C# declarations ----------------------------------------------------

    def test_csharp_using_no_output_ok(self, tmp_path):
        """`using System.Text.Json;` -> OK (declaration, no output)."""
        nb_path = _write_nb(tmp_path / "cs.ipynb", [
            _code(
                'using System.Text.Json;\n'
                'using Microsoft.SemanticKernel;\n'
                "namespace MyApp {\n"
                "    public class Foo {\n"
                "        public string Bar { get; set; }\n"
                "    }\n"
                "}",
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_csharp_r_nuget_no_output_ok(self, tmp_path):
        """`#r "nuget: ..."` package reference -> OK."""
        nb_path = _write_nb(tmp_path / "nuget.ipynb", [
            _code(
                '#r "nuget: Microsoft.SemanticKernel"\n'
                '#r "nuget: Microsoft.SemanticKernel.Agents.Core, *-*"',
                exec_count=1,
            ),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    # --- expression statements ---------------------------------------------

    def test_top_level_expression_no_output_flagged(self, tmp_path):
        """Top-level expression `setup_environment()` -> flagged.

        A bare function call (no assignment to capture the return value)
        is the canonical Jupyter auto-output pattern; if the cell has no
        output, the notebook was not re-executed after the call.
        """
        nb_path = _write_nb(tmp_path / "expr.ipynb", [
            _code("setup_environment()", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert "no outputs" in result["violations"][0]["reason"]

    def test_assignment_with_call_no_output_ok(self, tmp_path):
        """`x = compute_value()` (assignment captures return) -> OK.

        The return value is bound to a name; Jupyter does not auto-display
        the assignment. No output expected.
        """
        nb_path = _write_nb(tmp_path / "assign_call.ipynb", [
            _code("x = compute_value()", exec_count=1),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []


# ---------------------------------------------------------------------------
# check_notebook — skipping rules
# ---------------------------------------------------------------------------

class TestSkippingRules:
    """Tests for cells that should be skipped."""

    def test_empty_cell_skipped(self, tmp_path):
        """Empty code cell -> skipped."""
        nb_path = _write_nb(tmp_path / "empty.ipynb", [
            _code("", exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []
        assert result["total_code"] == 1

    def test_whitespace_only_cell_skipped(self, tmp_path):
        """Whitespace-only code cell -> skipped."""
        nb_path = _write_nb(tmp_path / "ws.ipynb", [
            _code("   \n  \n  ", exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_comment_only_cell_skipped(self, tmp_path):
        """Code cell with only comments -> skipped."""
        nb_path = _write_nb(tmp_path / "comment.ipynb", [
            _code("# This is just a comment", exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_multiline_comment_only_skipped(self, tmp_path):
        """Code cell with only comments across multiple lines -> skipped."""
        nb_path = _write_nb(tmp_path / "multi_comment.ipynb", [
            _code("# line 1\n# line 2\n# line 3", exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_csharp_comment_only_skipped(self, tmp_path):
        """C# (.NET Interactive) `//`-comment-only cell -> skipped, like Python `#`.

        A `.net-csharp` cell whose body is all `//` comments is a non-executable
        transition/explanation cell — the C# mirror of a Python `#`-comment-only
        cell. C.2 targets executable code, so it must be skipped on the same
        grounds (the prior Python-only check flagged it "missing execution_count").
        """
        nb_path = _write_nb(tmp_path / "cs_comment.ipynb", [
            _code("// Cellule de transition pedagogique\n"
                  "// Explique le prochain concept sans executer de code",
                  exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_csharp_multiline_comment_only_skipped(self, tmp_path):
        """C# `//`-comment-only cell with exec_count set and no outputs -> skipped.

        The common real-world case: dotnet-interactive runs the (comment-only)
        cell, sets exec_count, produces no stdout. Without the C# comment skip
        this falls through to the has_output_statement check and, if any comment
        mentions `=`/`return `/`print(`, is falsely flagged "execution_count set
        but no outputs". Skipping comment-only C# cells upstream avoids the FP.
        """
        nb_path = _write_nb(tmp_path / "cs_multi.ipynb", [
            _code("// Section: analyse du resultat\n"
                  "// (note: x = valeur attendue, cf. plus bas)\n"
                  "// Suite de l'explication",
                  exec_count=3),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []

    def test_markdown_cells_ignored(self, tmp_path):
        """Markdown cells are not counted as code cells."""
        nb_path = _write_nb(tmp_path / "md.ipynb", [
            _md("# Title"),
            _md("Some text"),
        ])
        result = check_notebook(nb_path)
        assert result["violations"] == []
        assert result["total_code"] == 0

    def test_mixed_markdown_and_code(self, tmp_path):
        """Markdown cells don't affect code cell indexing."""
        nb_path = _write_nb(tmp_path / "mixed.ipynb", [
            _md("# Title"),
            _code("x = 1", exec_count=None),
            _md("## Section"),
            _code("y = 2", exec_count=2, outputs=[{"output_type": "stream"}]),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert result["violations"][0]["cell_index"] == 1  # 2nd cell overall, 1st code
        assert result["total_code"] == 2


# ---------------------------------------------------------------------------
# check_notebook — edge cases
# ---------------------------------------------------------------------------

class TestEdgeCases:
    """Edge cases for check_notebook."""

    def test_invalid_json(self, tmp_path):
        """Non-JSON file -> error violation."""
        p = tmp_path / "bad.ipynb"
        p.write_text("not valid json{{{", encoding="utf-8")
        result = check_notebook(p)
        assert len(result["violations"]) == 1
        assert "error" in result["violations"][0]
        assert "Cannot parse" in result["violations"][0]["error"]

    def test_empty_notebook(self, tmp_path):
        """Notebook with no cells -> no violations."""
        nb_path = _write_nb(tmp_path / "empty.ipynb", [])
        result = check_notebook(nb_path)
        assert result["violations"] == []
        assert result["total_code"] == 0

    def test_source_as_list(self, tmp_path):
        """Source as list of strings (standard nbformat)."""
        nb = {
            "cells": [{
                "cell_type": "code",
                "source": ["print('hello')\n"],
                "execution_count": 1,
                "outputs": [],
            }],
        }
        p = tmp_path / "list_src.ipynb"
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps({"cells": nb["cells"], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}), encoding="utf-8")
        result = check_notebook(p)
        assert len(result["violations"]) == 1  # print but no outputs

    def test_source_preview_truncation(self, tmp_path):
        """Source preview is truncated to 80 chars."""
        long_code = "x = " + "a" * 200
        nb_path = _write_nb(tmp_path / "long.ipynb", [
            _code(long_code, exec_count=None),
        ])
        result = check_notebook(nb_path)
        assert len(result["violations"]) == 1
        assert len(result["violations"][0]["source_preview"]) <= 80

    def test_code_cell_numbering(self, tmp_path):
        """code_cell counts only code cells (not markdown)."""
        nb_path = _write_nb(tmp_path / "numbered.ipynb", [
            _md("# Title"),
            _code("a = 1"),
            _md("## Break"),
            _code("b = 2"),
        ])
        result = check_notebook(nb_path)
        assert result["violations"][0]["code_cell"] == 1  # 1st code cell
        assert result["violations"][1]["code_cell"] == 2  # 2nd code cell

    def test_unicode_decode_error(self, tmp_path):
        """Binary file that can't be decoded -> error violation."""
        p = tmp_path / "binary.ipynb"
        p.write_bytes(b"\x00\x01\x02\x03\xff\xfe")
        result = check_notebook(p)
        assert len(result["violations"]) == 1
        assert "error" in result["violations"][0]


# ---------------------------------------------------------------------------
# get_target_notebooks
# ---------------------------------------------------------------------------

class TestGetTargetNotebooks:
    """Tests for get_target_notebooks discovery."""

    def _make_args(self, **kwargs):
        """Build a namespace-like object for args."""
        import argparse
        defaults = {
            "path": None, "serie": None, "maturity": None,
            "exclude_broken": False, "no_catalog": True,
            "fix": False, "json": False,
        }
        defaults.update(kwargs)
        return argparse.Namespace(**defaults)

    def test_no_catalog_fallback(self, tmp_path):
        """Without catalog, scan filesystem."""
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path), \
             patch("check_c2_compliance.CATALOG_PATH", tmp_path / "nonexistent.json"):
            (tmp_path / "good.ipynb").write_text("{}", encoding="utf-8")
            bad = tmp_path / ".ipynb_checkpoints"
            bad.mkdir()
            (bad / "bad.ipynb").write_text("{}", encoding="utf-8")
            args = self._make_args(no_catalog=True)
            result = get_target_notebooks(args)
            names = [p.name for p in result]
            assert "good.ipynb" in names
            assert "bad.ipynb" not in names

    def test_specific_path(self, tmp_path):
        """--path returns single notebook."""
        nb = tmp_path / "specific.ipynb"
        nb.write_text("{}", encoding="utf-8")
        with patch("check_c2_compliance.REPO_ROOT", tmp_path):
            args = self._make_args(path=str(nb))
            result = get_target_notebooks(args)
            assert len(result) == 1
            assert result[0].name == "specific.ipynb"

    def test_specific_path_not_found(self, tmp_path):
        """--path with nonexistent file -> empty list."""
        args = self._make_args(path=str(tmp_path / "missing.ipynb"))
        result = get_target_notebooks(args)
        assert result == []

    def test_excluded_pedagogical_dirs(self, tmp_path):
        """research/archive dirs are excluded in pedagogical mode."""
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path), \
             patch("check_c2_compliance.CATALOG_PATH", tmp_path / "nonexistent.json"):
            (tmp_path / "good.ipynb").write_text("{}", encoding="utf-8")
            research = tmp_path / "research"
            research.mkdir()
            (research / "bad.ipynb").write_text("{}", encoding="utf-8")
            args = self._make_args(no_catalog=True)
            result = get_target_notebooks(args)
            names = [p.name for p in result]
            assert "good.ipynb" in names
            assert "bad.ipynb" not in names


# ---------------------------------------------------------------------------
# get_target_notebooks — catalog branch (serie/maturity/exclude_broken filters
# + existence check). This is the PRODUCTION path (no --no-catalog) and was
# previously 0% covered: every test above set no_catalog=True.
# ---------------------------------------------------------------------------

class TestGetTargetNotebooksCatalog:
    """Tests for the catalog-driven branch of get_target_notebooks.

    Exercises the serie/maturity/exclude_broken filters, the on-disk
    existence check, and the missing-``path`` guard. All tests mock
    CATALOG_PATH to a synthetic catalog under tmp_path.
    """

    def _make_args(self, **kwargs):
        import argparse
        defaults = {
            "path": None, "serie": None, "maturity": None,
            "exclude_broken": False, "no_catalog": False,
            "fix": False, "json": False,
        }
        defaults.update(kwargs)
        return argparse.Namespace(**defaults)

    def _write_catalog(self, catalog_path: Path, entries: list[dict]) -> None:
        catalog_path.parent.mkdir(parents=True, exist_ok=True)
        catalog_path.write_text(json.dumps(entries), encoding="utf-8")

    def test_catalog_no_filters_returns_existing(self, tmp_path):
        """All catalog entries that exist on disk are returned (no filters)."""
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks" / "GenAI").mkdir(parents=True)
        (tmp_path / "notebooks" / "GenAI" / "a.ipynb").write_text("{}", encoding="utf-8")
        self._write_catalog(cat, [{"path": "GenAI/a.ipynb"}])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args())
        assert len(result) == 1
        assert result[0].name == "a.ipynb"

    def test_catalog_missing_on_disk_filtered_out(self, tmp_path):
        """Catalog entry whose file does not exist on disk is skipped."""
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks").mkdir(parents=True)
        (tmp_path / "notebooks" / "a.ipynb").write_text("{}", encoding="utf-8")
        # b.ipynb is in the catalog but absent on disk.
        self._write_catalog(cat, [
            {"path": "a.ipynb"},
            {"path": "b.ipynb"},
        ])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args())
        names = [p.name for p in result]
        assert names == ["a.ipynb"]

    def test_serie_filter(self, tmp_path):
        """--serie keeps only entries matching that serie."""
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks").mkdir(parents=True)
        (tmp_path / "notebooks" / "a.ipynb").write_text("{}", encoding="utf-8")
        (tmp_path / "notebooks" / "b.ipynb").write_text("{}", encoding="utf-8")
        self._write_catalog(cat, [
            {"path": "a.ipynb", "serie": "GenAI"},
            {"path": "b.ipynb", "serie": "Search"},
        ])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args(serie="GenAI"))
        assert [p.name for p in result] == ["a.ipynb"]

    def test_maturity_filter(self, tmp_path):
        """--maturity keeps only entries matching that maturity."""
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks").mkdir(parents=True)
        (tmp_path / "notebooks" / "a.ipynb").write_text("{}", encoding="utf-8")
        (tmp_path / "notebooks" / "b.ipynb").write_text("{}", encoding="utf-8")
        self._write_catalog(cat, [
            {"path": "a.ipynb", "maturity": "PRODUCTION"},
            {"path": "b.ipynb", "maturity": "DRAFT"},
        ])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args(maturity="PRODUCTION"))
        assert [p.name for p in result] == ["a.ipynb"]

    def test_exclude_broken_filter(self, tmp_path):
        """--exclude-broken drops entries with status=BROKEN."""
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks").mkdir(parents=True)
        (tmp_path / "notebooks" / "a.ipynb").write_text("{}", encoding="utf-8")
        (tmp_path / "notebooks" / "b.ipynb").write_text("{}", encoding="utf-8")
        self._write_catalog(cat, [
            {"path": "a.ipynb", "status": "READY"},
            {"path": "b.ipynb", "status": "BROKEN"},
        ])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args(exclude_broken=True))
        assert [p.name for p in result] == ["a.ipynb"]

    def test_combined_filters(self, tmp_path):
        """serie + maturity + exclude_broken compose (AND semantics)."""
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks").mkdir(parents=True)
        for n in ("a.ipynb", "b.ipynb", "c.ipynb", "d.ipynb"):
            (tmp_path / "notebooks" / n).write_text("{}", encoding="utf-8")
        self._write_catalog(cat, [
            {"path": "a.ipynb", "serie": "GenAI", "maturity": "PRODUCTION", "status": "READY"},
            {"path": "b.ipynb", "serie": "GenAI", "maturity": "PRODUCTION", "status": "BROKEN"},
            {"path": "c.ipynb", "serie": "GenAI", "maturity": "DRAFT", "status": "READY"},
            {"path": "d.ipynb", "serie": "Search", "maturity": "PRODUCTION", "status": "READY"},
        ])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args(
                serie="GenAI", maturity="PRODUCTION", exclude_broken=True))
        assert [p.name for p in result] == ["a.ipynb"]

    def test_missing_path_key_does_not_crash(self, tmp_path):
        """A malformed catalog entry without ``path`` is skipped, not crashed.

        Regression guard mirroring catalog_coverage (#7473): the sibling
        filters use ``.get()` defensively, but the raw ``e["path"]`` access
        would raise KeyError and abort the whole scan on a partial/manual
        catalog. The entry is skipped instead.
        """
        cat = tmp_path / "cat.json"
        (tmp_path / "notebooks").mkdir(parents=True)
        (tmp_path / "notebooks" / "a.ipynb").write_text("{}", encoding="utf-8")
        self._write_catalog(cat, [
            {"path": "a.ipynb"},
            {"title": "malformed, no path key"},  # KeyError surface pre-fix
        ])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            # Pre-fix: KeyError: 'path'. Post-fix: malformed entry skipped.
            result = get_target_notebooks(self._make_args())
        assert [p.name for p in result] == ["a.ipynb"]

    def test_empty_catalog(self, tmp_path):
        """An empty catalog yields no targets."""
        cat = tmp_path / "cat.json"
        self._write_catalog(cat, [])
        with patch("check_c2_compliance.NOTEBOOKS_DIR", tmp_path / "notebooks"), \
             patch("check_c2_compliance.CATALOG_PATH", cat):
            result = get_target_notebooks(self._make_args())
        assert result == []


# ---------------------------------------------------------------------------
# check_notebook — declared PII carve-out (metadata.pii_no_output)
# ---------------------------------------------------------------------------

class TestPiiNoOutput:
    """Second half of the carve-out introduced in validate_pr_notebooks.py.
    Honouring the declaration in only one of the two scanners would leave this
    one still reporting "missing execution_count" on a grading notebook — i.e.
    still telling an agent to execute it and commit student PII."""

    def test_declared_pii_notebook_is_compliant_while_empty(self, tmp_path):
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable();"),
            _code("evaluations.DisplayTable();"),
        ], metadata={"pii_no_output": True})
        assert check_notebook(nb)["violations"] == []

    def test_declared_pii_notebook_with_output_is_a_violation(self, tmp_path):
        """Symmetric: the flag excuses emptiness and criminalises non-emptiness."""
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable();", outputs=[
                {"output_type": "stream", "name": "stdout",
                 "text": ["login prenom nom email\n"]}]),
        ], metadata={"pii_no_output": True})
        violations = check_notebook(nb)["violations"]
        assert len(violations) == 1
        assert "git history" in violations[0]["reason"]

    def test_without_the_flag_missing_exec_count_still_flagged(self, tmp_path):
        """Control: opt-in, never inferred."""
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable();"),
        ])
        violations = check_notebook(nb)["violations"]
        assert len(violations) == 1
        assert violations[0]["reason"] == "missing execution_count"


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

class TestConstants:
    """Tests for module constants."""

    def test_exclude_always_set(self):
        assert isinstance(EXCLUDE_ALWAYS, set)
        assert ".ipynb_checkpoints" in EXCLUDE_ALWAYS
        assert ".git" in EXCLUDE_ALWAYS

    def test_exclude_pedagogical_set(self):
        assert isinstance(EXCLUDE_PEDAGOGICAL, set)
        assert "research" in EXCLUDE_PEDAGOGICAL
        assert "archive" in EXCLUDE_PEDAGOGICAL
