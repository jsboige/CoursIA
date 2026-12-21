"""Tests for scripts/notebook_tools/validate_pr_notebooks.py — PR notebook validator.

Tests focus on pure functions: get_kernel_name, validate_notebook — covering
kernel detection, H.1/H.3/C.1 checks, edge cases, skip-kernel logic.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from validate_pr_notebooks import get_kernel_name, validate_notebook


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _write_nb(path: Path, cells: list[dict], kernelspec: dict | None = None,
              extra_metadata: dict | None = None) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    metadata = {}
    if kernelspec:
        metadata["kernelspec"] = kernelspec
    if extra_metadata:
        metadata.update(extra_metadata)
    nb = {"cells": cells, "metadata": metadata, "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


def _code(source: str, exec_count: int | None = 1,
          outputs: list | None = None) -> dict:
    return {
        "cell_type": "code",
        "source": [source],
        "execution_count": exec_count,
        "outputs": outputs or [],
    }


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source]}


# ---------------------------------------------------------------------------
# get_kernel_name
# ---------------------------------------------------------------------------

class TestGetKernelName:
    """Tests for kernel name extraction from notebook metadata."""

    def test_python3_kernel(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [],
                       kernelspec={"name": "python3", "language": "python"})
        assert get_kernel_name(nb) == "python3"

    def test_dotnet_csharp_kernel(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [],
                       kernelspec={"name": ".net-csharp", "language": "C#"})
        assert get_kernel_name(nb) == ".net-csharp"

    def test_lean4_kernel(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [],
                       kernelspec={"name": "lean4", "language": "lean4"})
        assert get_kernel_name(nb) == "lean4"

    def test_no_metadata(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [])
        assert get_kernel_name(nb) == "python3"  # default

    def test_empty_kernelspec(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [], kernelspec={})
        assert get_kernel_name(nb) == "python3"  # default

    def test_invalid_json(self, tmp_path):
        bad = tmp_path / "bad.ipynb"
        bad.write_text("not json{{{", encoding="utf-8")
        assert get_kernel_name(bad) == "unknown"

    def test_unicode_decode_error(self, tmp_path):
        bad = tmp_path / "binary.ipynb"
        bad.write_bytes(b"\xff\xfe\x00\x00invalid")
        assert get_kernel_name(bad) == "unknown"


# ---------------------------------------------------------------------------
# validate_notebook — H.3 checks (execution_count)
# ---------------------------------------------------------------------------

class TestValidateNotebookH3:
    """Tests for execution_count validation (H.3)."""

    def test_all_cells_have_exec_count(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("x = 1", exec_count=1),
            _code("y = 2", exec_count=2),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 2
        assert result["errors"] == []
        assert result["forensic_verdict"] == "EXEC_PROVED"

    def test_null_exec_count_fails(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("x = 1", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("execution_count is null" in e for e in result["errors"])
        assert result["forensic_verdict"] == "STRUCTURAL_ONLY"

    def test_dotnet_null_exec_count_fails_5214(self, tmp_path):
        """A .NET Interactive notebook with a null execution_count FAILS —
        dotnet-interactive runs locally on every worker, so a committed .NET
        cell must prove execution (#5214: "CI skip .NET" != "outputs may be
        empty"). Regression guard for the Tweety-3 cluster (#5194/#5199/#5202)
        merged at execution_count:null + outputs:[]."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("Console.WriteLine(\"hi\")", exec_count=None),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("execution_count is null" in e and "#5214" in e
                   for e in result["errors"])
        assert result["forensic_verdict"] == "STRUCTURAL_ONLY"

    def test_dotnet_exec_proved_passes(self, tmp_path):
        """A .NET notebook executed locally (execution_count set) PASSes and is
        stamped EXEC_PROVED — the verdict a reviewer/bot trusts (#5214, H.5)."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("Console.WriteLine(\"hi\")", exec_count=1,
                  outputs=[{"output_type": "stream", "name": "stdout",
                            "text": ["hi"]}]),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["forensic_verdict"] == "EXEC_PROVED"

    def test_dotnet_empty_outputs_with_exec_count_passes(self, tmp_path):
        """A .NET cell that ran but produced no display output (e.g. a pure
        assignment `var x = 5;`) still PASSes — execution_count is the proof
        of execution, NOT a non-empty outputs list. This is the crucial
        distinction: null exec_count (never ran) FAILs, but exec_count set +
        empty outputs (ran, no output) is legitimate (#5214)."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("var x = 5;", exec_count=1),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["forensic_verdict"] == "EXEC_PROVED"

    def test_csharp_comment_only_cell_skipped(self, tmp_path):
        """A .NET C# cell that is purely '//'-comments is a transition note,
        not executable code — it is skipped (not counted in total_code, not
        flagged for a null execution_count), consistent with Lean '--' (#5151)
        and the '//' awareness of scan_c1_source (#5261). Previously the gate
        used 'comment_prefix = # if not lean', so a '//'-only cell with
        execution_count null was a false H.3/C.2 hit."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("// Exercice : le solveur est introduit ci-dessous.\n"
                  "// (cellule de transition, aucun enonce executable)",
                  exec_count=None),
            _code('Console.WriteLine("ok");', exec_count=1,
                  outputs=[{"output_type": "stream", "name": "stdout",
                            "text": ["ok"]}]),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["total_code"] == 1  # comment-only cell skipped, real cell counted
        assert result["passed"] is True

    def test_skip_exec_for_lean_kernel(self, tmp_path):
        """Lean notebooks tolerate a null execution_count (kept advisory — own
        rendering subtleties via lean4_jupyter/alectryon, out of #5214 scope)."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("#check Nat", exec_count=None),
        ], kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["forensic_verdict"] == "ADVISORY_NON_EXEC"

    def test_skip_exec_for_qc_cloud_path(self, tmp_path):
        """Notebooks in QuantConnect/ paths skip execution check (need QC Cloud)."""
        qc_path = tmp_path / "QuantConnect" / "Python" / "test.ipynb"
        nb = _write_nb(qc_path, [
            _code("qb = QuantBook()", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["forensic_verdict"] == "ADVISORY_NON_EXEC"

    def test_skip_exec_for_qc_projects_path(self, tmp_path):
        qc_path = tmp_path / "QuantConnect" / "projects" / "test.ipynb"
        nb = _write_nb(qc_path, [
            _code("self.Debug('test')", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_skip_exec_for_qc_reference_metadata(self, tmp_path):
        """A notebook flagged metadata.qc_reference=True skips H.3 even outside
        QC_CLOUD_PATHS (content-aware unification with regression_scan.py:261,
        #3776). E.g. partner-course reference templates."""
        # Path deliberately OUTSIDE QuantConnect/Python|projects
        ref_path = tmp_path / "partner-course" / "examples" / "research.ipynb"
        nb = _write_nb(ref_path, [
            _code("qb = QuantBook()", exec_count=None),
        ], extra_metadata={"qc_reference": True})
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_no_skip_exec_without_qc_reference_metadata(self, tmp_path):
        """Without the qc_reference flag, a non-QC-path notebook with null
        execution_count must still FAIL H.3 (content-aware check is opt-in)."""
        ref_path = tmp_path / "partner-course" / "examples" / "research.ipynb"
        nb = _write_nb(ref_path, [
            _code("print('hi')", exec_count=None),
        ])  # no qc_reference flag
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("execution_count is null" in e for e in result["errors"])

    def test_skip_exec_for_quantbook_content_outside_qc_paths(self, tmp_path):
        """A notebook that instantiates QuantBook() can only run on QC Cloud,
        wherever it lives. The carve-out follows the RUNTIME REQUIREMENT, not
        the directory: anchoring on the path alone left 16 QuantBook notebooks
        outside it (ESGF-2026/lean-workspace, QuantConnect/research,
        kit-transitoire), 8 with null execution_count — a landmine firing on
        whoever next touched one of those files. See #8056."""
        # Neither under QC_CLOUD_PATHS nor flagged qc_reference.
        odd_path = tmp_path / "ESGF-2026" / "lean-workspace" / "research.ipynb"
        nb = _write_nb(odd_path, [
            _code("from QuantConnect.Research import *\nqb = QuantBook()",
                  exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_skip_exec_for_self_quantbook_attribute(self, tmp_path):
        """`self.QuantBook` is the other spelling of the same requirement
        (kept in sync with check_cost_metadata.detect_quantbook_usage)."""
        odd_path = tmp_path / "elsewhere" / "research.ipynb"
        nb = _write_nb(odd_path, [
            _code("qb = self.QuantBook", exec_count=None),
        ])
        assert validate_notebook(nb)["passed"] is True

    def test_no_skip_when_quantbook_only_mentioned_in_markdown(self, tmp_path):
        """Narrowness guard: prose ABOUT QuantBook is not a runtime
        requirement. Only a code cell instantiating it opts out of H.3 —
        otherwise any tutorial mentioning QC would silently gain the right to
        ship empty outputs."""
        odd_path = tmp_path / "elsewhere" / "tutorial.ipynb"
        nb = _write_nb(odd_path, [
            _md("On instancie ensuite `QuantBook()` sur QC Cloud."),
            _code("print('local, executable here')", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("execution_count is null" in e for e in result["errors"])


# ---------------------------------------------------------------------------
# validate_notebook — PII carve-out (metadata.pii_no_output)
# ---------------------------------------------------------------------------

class TestValidateNotebookPiiNoOutput:
    """A grading notebook renders student logins, e-mails and marks. For it an
    EMPTY output is the compliant state (CLAUDE.md §E), yet the gate used to
    answer `.net-csharp executes locally; commit execution proof, See #5214` —
    an instruction that, obeyed together with rule F, commits student PII to a
    public repo. The carve-out is DECLARED (PII is undetectable from source)
    and, crucially, symmetric: it excuses emptiness and forbids non-emptiness.

    Both directions are exercised here on purpose. A guard nobody has seen fail
    is not yet a guard (#8681/#8820)."""

    def test_declared_pii_notebook_with_empty_outputs_passes(self, tmp_path):
        """The trap that was armed on MyIA.AI.Notebooks/GradeBook.ipynb:
        12/12 code cells null, 0 outputs, .net-csharp — FAIL before, PASS once
        the notebook declares why it is empty."""
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable()", exec_count=None),
            _code("evaluations.DisplayTable()", exec_count=None),
        ], kernelspec={"name": ".net-csharp", "language": "C#"},
            extra_metadata={"pii_no_output": True})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["errors"] == []

    def test_declared_pii_notebook_gets_its_own_verdict(self, tmp_path):
        """Not ADVISORY_NON_EXEC: 'we could not execute here' and 'empty ON
        PURPOSE, any output is a data-protection incident' must not read alike
        to a reviewer."""
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable()", exec_count=None),
        ], kernelspec={"name": ".net-csharp", "language": "C#"},
            extra_metadata={"pii_no_output": True})
        assert validate_notebook(nb)["forensic_verdict"] == "PII_NO_OUTPUT"

    def test_declared_pii_notebook_with_committed_output_fails(self, tmp_path):
        """The self-tripping half. An output on a notebook that renders student
        rosters is the signature of personal data already in git history — so
        the declaration makes it a HARD failure instead of hiding it."""
        roster = {"output_type": "stream", "name": "stdout",
                  "text": ["login  prenom  nom  email\n"]}
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable()", exec_count=None,
                  outputs=[roster]),
        ], kernelspec={"name": ".net-csharp", "language": "C#"},
            extra_metadata={"pii_no_output": True})
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("pii_no_output" in e and "git history" in e
                   for e in result["errors"])

    def test_flag_cannot_smuggle_a_half_executed_notebook(self, tmp_path):
        """The abuse the carve-out must not enable: bolting the flag onto an
        ordinary notebook to buy silence on #5214. Execution_count present, so
        H.3 alone would pass — the committed output still fails it."""
        nb = _write_nb(tmp_path / "ordinary.ipynb", [
            _code("print('hello')", exec_count=1,
                  outputs=[{"output_type": "stream", "name": "stdout",
                            "text": ["hello\n"]}]),
        ], extra_metadata={"pii_no_output": True})
        assert validate_notebook(nb)["passed"] is False

    def test_without_the_flag_the_same_notebook_still_fails_h3(self, tmp_path):
        """Control: the exemption is opt-in, never inferred. Same cells, no
        declaration — the #5214 instruction fires exactly as before."""
        nb = _write_nb(tmp_path / "GradeBook.ipynb", [
            _code("studentRecords.DisplayTable()", exec_count=None),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("execution_count is null" in e for e in result["errors"])

    def test_flag_must_be_true_not_merely_present(self, tmp_path):
        """`is True`, not truthiness: a stray "false"/"" string must not open
        the carve-out by accident."""
        for value in (False, "true", 1, None):
            nb = _write_nb(tmp_path / f"g{value}.ipynb", [
                _code("studentRecords.DisplayTable()", exec_count=None),
            ], kernelspec={"name": ".net-csharp", "language": "C#"},
                extra_metadata={"pii_no_output": value})
            assert validate_notebook(nb)["passed"] is False, value


# ---------------------------------------------------------------------------
# validate_notebook — C.1 checks (forbidden patterns)
# ---------------------------------------------------------------------------

class TestValidateNotebookC1:
    """Tests for C.1 forbidden pattern detection."""

    def test_raise_not_implemented_detected(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("raise NotImplementedError('TODO')", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("C.1 violation" in e for e in result["errors"])

    def test_assert_false_detected(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("assert False", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("C.1 violation" in e for e in result["errors"])

    def test_clean_code_passes(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("x = 1\ny = 2\nprint(x + y)", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_pass_stub_passes(self, tmp_path):
        """pass is a valid stub pattern (C.1 compliant)."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("pass", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_print_stub_passes(self, tmp_path):
        """print('Exercice a completer') is a valid stub."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("print('Exercice a completer')", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_return_none_stub_passes(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("return None  # TODO", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_date_not_flagged(self, tmp_path):
        """Dates like 21/02/2022 should NOT be flagged as 1/0 (#1505)."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("date = '21/02/2022'", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True


# ---------------------------------------------------------------------------
# validate_notebook — H.1 checks (error outputs)
# ---------------------------------------------------------------------------

class TestValidateNotebookH1:
    """Tests for error output detection (H.1)."""

    def test_error_output_fails(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("x = 1", exec_count=1,
                  outputs=[{"output_type": "error", "ename": "NameError",
                            "evalue": "foo", "traceback": []}]),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("error output" in e and "NameError" in e for e in result["errors"])

    def test_stream_output_passes(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("print('hello')", exec_count=1,
                  outputs=[{"output_type": "stream", "name": "stdout", "text": ["hello"]}]),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_execute_result_passes(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("1 + 1", exec_count=1,
                  outputs=[{"output_type": "execute_result", "data": {"text/plain": ["2"]}}]),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_error_in_skip_kernel_is_advisory(self, tmp_path):
        """Error output in dotnet kernel = advisory, not failure."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("invalid code", exec_count=1,
                  outputs=[{"output_type": "error", "ename": "Error",
                            "evalue": "bad", "traceback": []}]),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        # Advisory = error listed but passed=True
        assert result["passed"] is True
        assert any("advisory" in e.lower() or "QC Cloud" in e for e in result["errors"])


# ---------------------------------------------------------------------------
# validate_notebook — archive exemption (suffix #6803 + directory #21058)
# ---------------------------------------------------------------------------

class TestValidateNotebookArchiveExemption:
    """Error outputs in frozen archive snapshots are advisory, not failures.

    Two opt-in forms: the `*_archive.ipynb` filename suffix (#6803) and any
    notebook under an exact `_archive/` path segment (#21058 — the directory
    convention of `_archive-convention.md`, which the suffix alone missed).
    """

    ERR = {"output_type": "error", "ename": "SyntaxError",
           "evalue": "unterminated f-string", "traceback": []}

    def _err_cell(self) -> dict:
        return _code("x = 1", exec_count=1, outputs=[self.ERR])

    def test_error_output_in_archive_dir_is_advisory(self, tmp_path):
        """Directory form: `_archive/Tweety.ipynb` — the exact case of #21058."""
        nb = _write_nb(tmp_path / "_archive" / "Tweety.ipynb", [self._err_cell()])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert any("research archive" in e for e in result["errors"])

    def test_error_output_in_nested_archive_dir_is_advisory(self, tmp_path):
        """The segment matches at any depth, as the convention emplacements do."""
        nb = _write_nb(tmp_path / "SymbolicAI" / "_archive" / "Tweety.ipynb",
                       [self._err_cell()])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert any("research archive" in e for e in result["errors"])

    def test_error_output_in_archive_suffix_is_advisory(self, tmp_path):
        """Suffix form (`#6803`) — regression guard for the pre-existing rule."""
        nb = _write_nb(tmp_path / "exploration_archive.ipynb", [self._err_cell()])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert any("research archive" in e for e in result["errors"])

    def test_archive_substring_dir_still_fails(self, tmp_path):
        """Tight scope: `archives/`, `my_archive_v2/` are NOT `_archive` segments."""
        for dirname in ("archives", "my_archive_v2"):
            nb = _write_nb(tmp_path / dirname / "foo.ipynb", [self._err_cell()])
            result = validate_notebook(nb)
            assert result["passed"] is False, dirname
            assert not any("research archive" in e for e in result["errors"]), dirname

    def test_h3_still_enforced_in_archive_dir(self, tmp_path):
        """The exemption relaxes H.1 only — a null execution_count still fails."""
        nb = _write_nb(tmp_path / "_archive" / "never_run.ipynb",
                       [_code("x = 1", exec_count=None)])
        result = validate_notebook(nb)
        assert result["passed"] is False


# ---------------------------------------------------------------------------
# validate_notebook — structural checks
# ---------------------------------------------------------------------------

class TestValidateNotebookStructural:
    """Tests for structural notebook checks."""

    def test_empty_notebook_passes(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 0

    def test_markdown_only_passes(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _md("# Title"),
            _md("Some text"),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 0

    def test_empty_code_cell_skipped(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 0

    def test_comment_only_code_cell_skipped(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("# just a comment", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 0

    def test_mixed_content_notebook(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _md("# Title"),
            _code("x = 1", exec_count=1,
                  outputs=[{"output_type": "stream", "name": "stdout", "text": ["1"]}]),
            _md("## Section"),
            _code("y = 2", exec_count=2),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 2

    def test_invalid_json_fails(self, tmp_path):
        bad = tmp_path / "bad.ipynb"
        bad.write_text("not json{{{", encoding="utf-8")
        result = validate_notebook(bad)
        assert result["passed"] is False
        assert any("Cannot parse JSON" in e for e in result["errors"])

    def test_result_has_required_keys(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("x = 1", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert "path" in result
        assert "kernel" in result
        assert "total_code" in result
        assert "passed" in result
        assert "errors" in result

    def test_multiple_violations_reported(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("raise NotImplementedError('TODO')", exec_count=None),
            _code("x = 1", exec_count=1),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is False
        # Both C.1 and H.3 violations in cell 0
        violations = [e for e in result["errors"] if "cell 0" in e]
        assert len(violations) >= 2


# ---------------------------------------------------------------------------
# validate_notebook — path normalization (Windows backslash)
# ---------------------------------------------------------------------------

class TestValidateNotebookPaths:
    """Tests for path handling in validate_notebook."""

    def test_backslash_path_in_qc_cloud(self, tmp_path):
        """Windows backslash paths should match QC_CLOUD_PATHS."""
        qc_path = tmp_path / "QuantConnect" / "Python" / "test.ipynb"
        nb = _write_nb(qc_path, [
            _code("qb = QuantBook()", exec_count=None),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_kernel_in_result(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("x = 1", exec_count=1),
        ], kernelspec={"name": "python3", "language": "python"})
        result = validate_notebook(nb)
        assert result["kernel"] == "python3"


# ---------------------------------------------------------------------------
# validate_notebook — Lean/alectryon text-rendered errors (H.1, #5151)
# ---------------------------------------------------------------------------

class TestValidateNotebookLeanTextErrors:
    """Lean via lean4_jupyter/alectryon renders compile errors as TEXT
    (display_data / execute_result), never as output_type=="error". A whole
    Lean notebook can be red (every cell ❌) while CI stays green. The
    detector anchors on the toolchain-emitted `severity: error` message.
    Regression guard for #5151 (Sudoku-19-Lean-Propagation-Lean: failed import ->
    48 unknown-identifier + 12 unknown-constant cascade, CI all green)."""

    def _lean_err_output(self) -> dict:
        # Shape mirrors the real lean4_jupyter/alectryon output on #5151:
        # the compiler's own JSON message is embedded in text/plain.
        return {
            "output_type": "display_data",
            "data": {
                "text/plain": [
                    "import Sudoku.Basic\n     ──────▶ ❌ unknown namespace `Sudoku`\n",
                    'Raw output:\n{"messages": [{"severity": "error", '
                    '"pos": {"line": 4, "column": 5}, "data": "unknown namespace `Sudoku`"}]}',
                ],
            },
        }

    def test_lean_text_error_blocks_even_though_skip_exec(self, tmp_path):
        """The #5151 case: lean4 kernel is skip_exec, but a text-rendered
        toolchain error is BLOCKING (never advisory — Lean compile errors are
        never 'expected', and QC notebooks are Python)."""
        nb = _write_nb(tmp_path / "Sudoku-7b.ipynb", [
            _code("import Sudoku.Basic\nopen Sudoku", exec_count=1,
                  outputs=[self._lean_err_output()]),
        ], kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert any("Lean toolchain error" in e for e in result["errors"])

    def test_lean_text_error_in_html_output(self, tmp_path):
        """severity:error embedded in text/html is caught too."""
        html_out = {
            "output_type": "display_data",
            "data": {"text/html": [
                '<pre class="alectryon-io">... {"severity": "error", '
                '"data": "unknown identifier"} ...</pre>'
            ]},
        }
        nb = _write_nb(tmp_path / "lean.ipynb", [
            _code("#check Foo", exec_count=1, outputs=[html_out]),
        ], kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is False

    def test_clean_lean_output_passes(self, tmp_path):
        """A successful #check with a normal alectryon output (no severity
        error) must PASS — no false positive."""
        ok_out = {
            "output_type": "display_data",
            "data": {"text/plain": ["#check Nat\nNat : Type"]},
        }
        nb = _write_nb(tmp_path / "lean.ipynb", [
            _code("#check Nat", exec_count=1, outputs=[ok_out]),
        ], kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_raises_exception_tag_opts_out(self, tmp_path):
        """A cell tagged 'raises-exception' (intentional error demo) is exempt
        from the Lean text-error gate."""
        cell = _code("import Sudoku.Basic", exec_count=1,
                     outputs=[self._lean_err_output()])
        cell["metadata"] = {"tags": ["raises-exception"]}
        nb = _write_nb(tmp_path / "lean.ipynb", [cell],
                       kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is True

    def test_python_checkmark_emoji_no_false_positive(self, tmp_path):
        """A Python cell that prints a ❌ glyph in a legit result table (e.g.
        a pass/fail summary) must NOT be flagged — the detector keys on the
        Lean 'severity: error' string, not on the emoji."""
        out = {"output_type": "stream", "name": "stdout",
               "text": ["Test 1: ✅ passed\nTest 2: ❌ failed\n"]}
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("run_checks()", exec_count=1, outputs=[out]),
        ])
        result = validate_notebook(nb)
        assert result["passed"] is True


# ---------------------------------------------------------------------------
# validate_notebook — collapse guard / source-newline regression (#11752)
# ---------------------------------------------------------------------------
#
# Repro context: a notebook whose `source` list lost its trailing '\n' on
# each element collapses to a single line when joined. If that line starts
# with the kernel's comment prefix, the old skip-shortcut treated the whole
# cell as a comment — even when the cell carried a real Lean compile error
# in its output. The fix: when the cell looks like a comment but ITS OUTPUT
# bears an error, do NOT skip — fall through to the H.1 check. The acceptance
# mirrors the issue's checklist (5 points: a, b, c, d, e).


class TestValidateNotebookLeanSkipCollapseGuard:
    """Regression for #11752 — validate_pr_notebooks.py is blind to Lean
    errors in cells whose source list lost its trailing newline (the cell
    collapses to one line that starts with '--' and is mistaken for a
    --comment). The validator must NEVER skip a cell whose output carries
    an error, regardless of how the source reads."""

    def _lean_err_output(self) -> dict:
        # Same shape as TestValidateNotebookLeanTextErrors._lean_err_output
        # — the Lean compiler's severity:error embedded in text/plain.
        return {
            "output_type": "display_data",
            "data": {
                "text/plain": [
                    "import Sudoku.Basic\n     ──────▶ ❌ unknown namespace `Sudoku`\n",
                    'Raw output:\n{"messages": [{"severity": "error", '
                    '"pos": {"line": 4, "column": 5}, "data": "unknown namespace `Sudoku`"}]}',
                ],
            },
        }

    def test_a_collapsing_lean_cell_with_error_is_not_skipped(self, tmp_path):
        """Acceptance (a): a Lean cell whose source is a single `'-- ...'`
        element WITHOUT a trailing newline (the malformed form) and whose
        output carries a severity:error MUST be flagged. Before the fix,
        the source collapsed to one line and the cell was skipped; the
        validator rendered a notebook with 10 error cells as green."""
        # Source is a single element, no trailing '\n' — the exact form
        # reported on the Lean-15c notebook.
        cell = {
            "cell_type": "code",
            "source": ["-- this is actually a malformed Lean command cell"],
            "execution_count": 1,
            "outputs": [self._lean_err_output()],
        }
        nb = _write_nb(tmp_path / "gth.ipynb", [cell],
                       kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is False, (
            "Compression was unambiguous: a cell whose source collapsed to "
            "'-- ...' but whose output carries a severity:error must fail."
        )
        assert result["total_code"] == 1, (
            "The cell must count as code (skip should not have triggered)."
        )
        assert any("Lean toolchain error" in e for e in result["errors"])

    def test_b_real_comment_cell_still_skipped(self, tmp_path):
        """Acceptance (b): a well-formed comment cell with no output (cell 22
        in the original Lean-15c report) must STILL be skipped — not gated
        into the code path. The skip must remain a pure structural shortcut
        when the source is unambiguous AND the output carries no error."""
        cell = {
            "cell_type": "code",
            # Multi-element source, each ending with '\n' — well-formed.
            "source": ["-- a real comment\n", "-- second line"],
            "execution_count": None,
            "outputs": [],
        }
        nb = _write_nb(tmp_path / "lean.ipynb", [cell],
                       kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["total_code"] == 0

    def test_c_total_code_reflects_real_cell_count(self, tmp_path):
        """Acceptance (c): a 10-cell notebook with 1 real comment + 9
        error-bearing collapse-shaped cells must report total_code >= 9
        (the comment is skipped, the 9 errors are NOT)."""
        cells = []
        # 1 well-formed comment (cell 22 of the original).
        cells.append({
            "cell_type": "code",
            "source": ["-- transition note\n", "-- second line"],
            "execution_count": None,
            "outputs": [],
        })
        # 9 malformed-source cells with error output.
        for _ in range(9):
            cells.append({
                "cell_type": "code",
                "source": ["-- collapsed skew"],
                "execution_count": 1,
                "outputs": [self._lean_err_output()],
            })
        nb = _write_nb(tmp_path / "lean.ipynb", cells,
                       kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert result["total_code"] == 9, (
            f"Expected 9 (comment skipped + 9 errors counted), "
            f"got {result['total_code']}"
        )

    def test_d_lean_command_with_hash_is_not_treated_as_comment(self, tmp_path):
        """Acceptance (d): the #5151 fix is preserved. A cell whose source is
        a real Lean command (#check / #eval / #print / #reduce) must NOT
        be skipped — those are commands, not comments, even though they
        start with '#' (Python's comment glyph)."""
        # Cell with a successful #check — should pass AND not be skipped.
        cell = {
            "cell_type": "code",
            "source": ["#check Nat"],
            "execution_count": 1,
            "outputs": [{
                "output_type": "display_data",
                "data": {"text/plain": ["Nat : Type"]},
            }],
        }
        nb = _write_nb(tmp_path / "lean.ipynb", [cell],
                       kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        # A clean #check is counted as code (not skipped). The H.1 check
        # does not flag a successful output.
        assert result["total_code"] == 1

    def test_e_output_text_used_not_json_dumps(self, tmp_path):
        """Acceptance (e): the Lean error detector must use _output_text
        (the helper that joins text/plain + text/html + stream), not
        json.dumps over the raw output — the latter double-escapes the
        toolchain's own JSON inside text/plain and breaks the match.

        Constructed cell: output is a stream whose text contains the
        literal string `\"severity\":\"error\"` (with escaped quotes,
        as it would appear AFTER json.dumps). The literal detector must
        NOT match this, but the inner `'severity: error'` (with the
        colon-space, native to the Lean compiler) DOES match — and
        _output_text is what the detector uses on the inner payload."""
        # Output: a display_data whose text/plain is the JSON-escaped form
        # of the toolchain's severity message. _output_text would join it
        # as a single string; the detector looks for the un-escaped form
        # of the severity key, which is what the compiler emits (the
        # escaping added by json.dumps goes through the JSON encoder and
        # would not match the un-escaped pattern).
        out = {
            "output_type": "display_data",
            "data": {"text/plain": [
                '{"messages": [{"severity": "error", '
                '"data": "unknown identifier"}]}',
            ]},
        }
        cell = {
            "cell_type": "code",
            "source": ["-- collapsed"],
            "execution_count": 1,
            "outputs": [out],
        }
        nb = _write_nb(tmp_path / "lean.ipynb", [cell],
                       kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        # The native Lean toolchain message — un-escaped form — is in the
        # payload; _output_text preserves it and the detector matches.
        assert result["passed"] is False
        assert any("Lean toolchain error" in e for e in result["errors"])


# ---------------------------------------------------------------------------
# validate_notebook — blank-render forensic verdict (#6971 / L644-L1)
# ---------------------------------------------------------------------------

class TestBlankRenderVerdict:
    """A .NET `display(chart)` cell that ran (execution_count set) but committed
    an EMPTY output renders BLANK on GitHub — the exact #6927 defect. Before this
    guard the forensic verdict falsely read EXEC_PROVED because H.3 only checks
    execution_count != null (po-2025, #7009/#7016)."""

    def test_empty_display_downgrades_verdict_and_fails(self, tmp_path):
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("display(SvgChartHelper.Bar(\"t\", xs, ys));", exec_count=9),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is False
        assert result["forensic_verdict"] == "STRUCTURAL_ONLY"
        assert any("output is EMPTY" in e and "#6971" in e
                   for e in result["errors"])

    def test_display_with_svg_output_stays_exec_proved(self, tmp_path):
        """The same display(chart) cell WITH a real <svg> output is legitimate —
        it must stay EXEC_PROVED (guards against over-flagging rendered figures)."""
        svg_out = {"output_type": "display_data",
                   "data": {"text/html": ["<svg width='100' height='80'></svg>"]}}
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("display(SvgChartHelper.Bar(\"t\", xs, ys));", exec_count=9,
                  outputs=[svg_out]),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["forensic_verdict"] == "EXEC_PROVED"

    def test_non_chart_empty_output_unaffected(self, tmp_path):
        """A plain empty-output cell (no display(chart) source) is NOT the
        blank-render signature — stays EXEC_PROVED (zero-FP contract of #6971)."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("var x = 5;", exec_count=1),
        ], kernelspec={"name": ".net-csharp", "language": "C#"})
        result = validate_notebook(nb)
        assert result["passed"] is True
        assert result["forensic_verdict"] == "EXEC_PROVED"

    def test_empty_display_advisory_kernel_unaffected(self, tmp_path):
        """Lean/QC (allow_null_exec_count) stay advisory — the blank-render guard
        is gated on locally-executable kernels only, matching the H.3 carve-out."""
        nb = _write_nb(tmp_path / "test.ipynb", [
            _code("display(SvgChartHelper.Bar(\"t\", xs, ys));", exec_count=None),
        ], kernelspec={"name": "lean4", "language": "lean4"})
        result = validate_notebook(nb)
        assert result["forensic_verdict"] == "ADVISORY_NON_EXEC"


# ---------------------------------------------------------------------------
# get_changed_notebooks — perimeter anchored on merge-base (#9672)
# ---------------------------------------------------------------------------

class TestGetChangedNotebooksPerimeter:
    """A file that changed on *base* after the branch was cut must NOT enter
    the validation perimeter (#9672 blast radius: pre-existing main-side
    violations failed unrelated PRs #9650/#9656/#9671/#9673)."""

    @staticmethod
    def _git(repo: Path, *args: str) -> str:
        import subprocess
        return subprocess.run(
            ["git", *args], capture_output=True, check=True,
            encoding="utf-8", errors="replace",
            cwd=str(repo),
        ).stdout.strip()

    def _make_repo(self, tmp_path: Path) -> Path:
        repo = tmp_path / "repo"
        repo.mkdir()
        self._git(repo, "init", "-b", "main")
        self._git(repo, "config", "user.email", "t@t")
        self._git(repo, "config", "user.name", "t")
        _write_nb(repo / "on_main.ipynb", [_code("x = 1")])
        _write_nb(repo / "on_branch.ipynb", [_code("y = 2")])
        self._git(repo, "add", "-A")
        self._git(repo, "commit", "-m", "init")
        # branch cut here, then main moves on: on_main.ipynb changes on main
        self._git(repo, "branch", "feature")
        _write_nb(repo / "on_main.ipynb", [_code("x = 111")])
        self._git(repo, "add", "-A")
        self._git(repo, "commit", "-m", "main-side change")
        # the branch changes only its own file
        self._git(repo, "checkout", "feature")
        _write_nb(repo / "on_branch.ipynb", [_code("y = 222")])
        self._git(repo, "add", "-A")
        self._git(repo, "commit", "-m", "branch-side change")
        return repo

    def test_main_side_change_excluded(self, tmp_path, monkeypatch):
        import validate_pr_notebooks as vpn
        repo = self._make_repo(tmp_path)
        monkeypatch.setattr(vpn, "REPO_ROOT", repo)
        names = [p.name for p in vpn.get_changed_notebooks("main")]
        assert names == ["on_branch.ipynb"]

    def test_uncommitted_worktree_change_included(self, tmp_path, monkeypatch):
        """Diffing against the merge-base commit (not base..HEAD) keeps the
        local pre-commit use case: uncommitted edits still enter the perimeter."""
        import validate_pr_notebooks as vpn
        repo = self._make_repo(tmp_path)
        _write_nb(repo / "uncommitted.ipynb", [_code("z = 3")])
        self._git(repo, "add", "uncommitted.ipynb")
        monkeypatch.setattr(vpn, "REPO_ROOT", repo)
        names = sorted(p.name for p in vpn.get_changed_notebooks("main"))
        assert names == ["on_branch.ipynb", "uncommitted.ipynb"]


# ---------------------------------------------------------------------------
# Renames (#29283, founding case). A notebook RENAMED *and* MODIFIED by the
# same PR is reported by git as R<score>; the perimeter filter used to keep
# only A/C/M, so such a notebook entered NO perimeter and the H.1/H.3/C.1
# rules were silently blind to it. A PURE rename (R100) stays out on purpose:
# the content did not move in meaning, it cannot have gained a defect, and
# re-reporting its inherited sites would blame the PR for what it did not
# touch (#24068's doctrine -- the one the sibling hooks apply).
# ---------------------------------------------------------------------------

def _git(repo: Path, *args: str) -> str:
    import subprocess
    return subprocess.run(
        ["git", "-c", "core.quotePath=false", *args], capture_output=True, check=True,
        encoding="utf-8", errors="replace",
        cwd=str(repo),
    ).stdout.strip()


def _write_nb_multiline(path: Path, source: str) -> Path:
    """A notebook as it sits on disk: JSON indented, hence SEVERAL lines.

    The line count is not cosmetic -- it is what makes the rename visible
    to git. A notebook serialised on ONE line has no common line with its
    predecessor once a character changes, so git scores the similarity at
    0% and reports the pair as D+A instead of R<score>: the founding
    defect then does not reproduce. A real .ipynb is indented, and a real
    rename of a real notebook is reported as R (measured: R083 for the
    witness below, and the old --diff-filter=ACM then returned NOTHING).
    """
    data = {
        "cells": [{"cell_type": "code", "source": [source],
                   "execution_count": 1, "outputs": []}],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }
    path.write_text(json.dumps(data, indent=1), encoding="utf-8")
    return path


class TestRenamesInThePerimeter:
    """A renamed-and-modified notebook must be VALIDATED (#29283)."""

    @staticmethod
    def _repo_with_rename(tmp_path: Path, *, edited: bool, source: str = "x = 1") -> Path:
        repo = tmp_path / "repo"
        repo.mkdir()
        _git(repo, "init", "-b", "main")
        _git(repo, "config", "user.email", "t@t")
        _git(repo, "config", "user.name", "t")
        _write_nb_multiline(repo / "TV-2c-ancien.ipynb", source)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-m", "init")
        _git(repo, "checkout", "-b", "feature")
        # the rename MOVES the notebook (the kernel suffix travelled with it,
        # as in #29283), and -- edited -- its content changes too
        _git(repo, "mv", "TV-2c-ancien.ipynb", "TV-2c-nouveau.ipynb")
        if edited:
            _write_nb_multiline(repo / "TV-2c-nouveau.ipynb", source + "\ny = 2")
        _git(repo, "add", "-A")
        _git(repo, "commit", "-m", "rename")
        return repo

    def test_renamed_and_modified_notebook_enters_the_perimeter(
        self, tmp_path, monkeypatch
    ):
        import validate_pr_notebooks as vpn
        repo = self._repo_with_rename(tmp_path, edited=True)
        monkeypatch.setattr(vpn, "REPO_ROOT", repo)
        names = sorted(p.name for p in vpn.get_changed_notebooks("main"))
        assert names == ["TV-2c-nouveau.ipynb"]

    def test_pure_rename_stays_out_of_the_perimeter(self, tmp_path, monkeypatch):
        """A pure move did not change the content: it cannot have gained a
        defect, so it must not be reported as a change of substance."""
        import validate_pr_notebooks as vpn
        repo = self._repo_with_rename(tmp_path, edited=False)
        monkeypatch.setattr(vpn, "REPO_ROOT", repo)
        assert vpn.get_changed_notebooks("main") == []

    def test_renamed_notebook_carrying_a_c1_violation_is_caught(
        self, tmp_path, monkeypatch
    ):
        """End-to-end: the defect the gate must see. Before the fix the
        notebook never entered the perimeter, so the violation passed."""
        import validate_pr_notebooks as vpn
        repo = self._repo_with_rename(
            tmp_path, edited=True, source="raise NotImplementedError"
        )
        monkeypatch.setattr(vpn, "REPO_ROOT", repo)
        changed = vpn.get_changed_notebooks("main")
        assert [p.name for p in changed] == ["TV-2c-nouveau.ipynb"]
        result = vpn.validate_notebook(changed[0])
        assert result["passed"] is False
        assert any("C.1 violation" in e for e in result["errors"]), result["errors"]

    def test_git_reports_the_rename_with_its_similarity(self, tmp_path):
        """The git-level fact the perimeter filter rests on: --name-status
        reports the pair and the score, --name-only reports the
        destination alone."""
        repo = self._repo_with_rename(tmp_path, edited=True)
        status = _git(repo, "diff", "--find-renames", "--name-status", "main", "HEAD")
        assert status.startswith("R"), status
        assert "TV-2c-nouveau.ipynb" in status
        names = _git(repo, "diff", "--name-only", "--diff-filter=ACMR", "main", "HEAD")
        assert names == "TV-2c-nouveau.ipynb"
        # the OLD filter dropped the rename entirely -- the founding defect
        old = _git(repo, "diff", "--name-only", "--diff-filter=ACM", "main", "HEAD")
        assert old == ""

    def test_the_ci_detect_step_reads_the_renames(self):
        """The workflow's detect step gates the validation job: if IT drops
        the rename, the organ never runs. Both sides must read the renames."""
        workflow = (
            Path(__file__).resolve().parents[3]
            / ".github" / "workflows" / "notebook-execution-required.yml"
        ).read_text(encoding="utf-8")
        assert "--diff-filter=ACM" not in workflow, (
            "the detect step still drops every R status (#29283)"
        )
        assert "--find-renames --name-status" in workflow
        assert "$1 !~ /^R100$/" in workflow, (
            "the pure rename (R100) must stay out of the perimeter (#24068)"
        )


# ---------------------------------------------------------------------------
# CLI seam: a green exit must mean "nothing to validate", never "I failed to
# validate what you asked me to". `base` is an OPTIONAL positional declared
# before `paths`, so `validate_pr_notebooks.py a.ipynb b.ipynb` binds
# base=a.ipynb and validates only b.ipynb — N requested, N-1 checked, exit 0.
# ---------------------------------------------------------------------------

class TestCliRefusesToFakeAGreenRun:
    def test_four_paths_without_base_do_not_report_three_of_three(
        self, tmp_path, capsys
    ):
        """Founding case: 4 paths pasted with no base → "3/3 passed", exit 0."""
        import validate_pr_notebooks as vpn
        nbs = [
            _write_nb(tmp_path / f"nb{i}.ipynb", [_code("x = 1")])
            for i in range(1, 5)
        ]
        with pytest.raises(SystemExit) as exc:
            vpn.main([str(p) for p in nbs])
        assert exc.value.code == 2
        err = capsys.readouterr().err
        assert "3 of 4" in err, err
        assert "not a git ref" in err

    def test_ambiguous_call_names_the_fix(self, tmp_path, capsys):
        import validate_pr_notebooks as vpn
        nb = _write_nb(tmp_path / "a.ipynb", [_code("x = 1")])
        with pytest.raises(SystemExit):
            vpn.main([str(nb)])
        err = capsys.readouterr().err
        assert "validate_pr_notebooks.py origin/main" in err, err

    def test_base_then_paths_still_validates_every_file(self, tmp_path):
        import validate_pr_notebooks as vpn
        nbs = [
            _write_nb(tmp_path / f"nb{i}.ipynb", [_code("x = 1")])
            for i in range(1, 5)
        ]
        assert vpn.main(["origin/main", *[str(p) for p in nbs]]) == 0

    def test_dropped_requested_path_is_an_error_not_green(self, tmp_path, capsys):
        """A typo'd path in an explicit list must not shrink the run silently."""
        import validate_pr_notebooks as vpn
        good = _write_nb(tmp_path / "good.ipynb", [_code("x = 1")])
        missing = tmp_path / "typo.ipynb"
        assert vpn.main(["origin/main", str(good), str(missing)]) == 2
        assert "dropped" in capsys.readouterr().err

    def test_unresolvable_base_is_not_green(self, capsys):
        import validate_pr_notebooks as vpn
        assert vpn.main(["no-such-ref-xyz"]) == 2
        assert "does not resolve" in capsys.readouterr().err

    def test_non_notebook_positional_is_not_green(self, capsys):
        import validate_pr_notebooks as vpn
        assert vpn.main(["README.md"]) == 2
        assert "does not resolve" in capsys.readouterr().err

    def test_nothing_changed_is_still_exit_0(self, monkeypatch, capsys):
        """The legitimate empty result keeps its green exit — the guard must
        not turn 'nothing to do' into an error."""
        import validate_pr_notebooks as vpn
        monkeypatch.setattr(vpn, "_ref_exists", lambda ref: True)
        monkeypatch.setattr(vpn, "get_changed_notebooks", lambda *a, **k: [])
        assert vpn.main(["origin/main"]) == 0
        assert "No notebooks changed" in capsys.readouterr().out
