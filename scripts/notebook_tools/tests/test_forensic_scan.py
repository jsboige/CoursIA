"""Tests for scripts/notebook_tools/forensic_scan.py — notebook forensic scanner.

Tests focus on pure functions: categorize_notebook, is_excluded, get_series.
Filesystem methods use tmp_path for isolation.
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import forensic_scan
from forensic_scan import (
    EXCLUDE_DIRS,
    RULE_C2_DATE,
    categorize_notebook,
    collect_notebooks,
    get_last_commit_date,
    get_last_commit_sha,
    get_series,
    is_excluded,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _write_nb(path: Path, cells: list[dict], metadata: dict | None = None) -> Path:
    """Write a minimal .ipynb file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {"cells": cells, "metadata": metadata or {}, "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


def _code(source: str, exec_count: int | None = None, outputs: list | None = None) -> dict:
    return {
        "cell_type": "code",
        "source": [source],
        "execution_count": exec_count,
        "outputs": outputs or [],
        "metadata": {},
    }


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source], "metadata": {}}


# ---------------------------------------------------------------------------
# categorize_notebook
# ---------------------------------------------------------------------------

class TestCategorizeNotebook:
    def test_all_exec_ok(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1", exec_count=1),
            _code("y = 2", exec_count=2),
        ])
        result = categorize_notebook(nb_path)
        assert result["category"] == "A_ALL_EXEC_OK"
        assert result["n_code"] == 2
        assert result["n_exec"] == 2
        assert result["n_err"] == 0

    def test_partial_exec(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1", exec_count=1),
            _code("y = 2"),
        ])
        result = categorize_notebook(nb_path)
        assert result["category"] == "B_PARTIAL_EXEC"
        assert result["n_exec"] == 1

    def test_never_executed(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1"),
            _code("y = 2"),
        ])
        result = categorize_notebook(nb_path)
        assert result["category"] == "C_NEVER_EXECUTED"
        assert result["n_exec"] == 0

    def test_has_errors(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1", exec_count=1, outputs=[{"output_type": "error", "ename": "Err"}]),
        ])
        result = categorize_notebook(nb_path)
        assert result["category"] == "D_HAS_ERRORS"
        assert result["n_err"] == 1

    def test_error_takes_priority(self, tmp_path):
        """Error takes priority over partial execution."""
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1", exec_count=1),
            _code("y = 2", exec_count=2, outputs=[{"output_type": "error"}]),
        ])
        result = categorize_notebook(nb_path)
        assert result["category"] == "D_HAS_ERRORS"

    def test_no_code_cells(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [_md("# Title")])
        result = categorize_notebook(nb_path)
        assert result["category"] == "NO_CODE"
        assert result["n_code"] == 0

    def test_reference_notebook(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [_code("x = 1")],
                             metadata={"qc_reference": True})
        result = categorize_notebook(nb_path)
        assert result["category"] == "REFERENCE"
        # qc_reference changes the category (document type), never the counting (#14814)
        assert result["n_code"] == 1
        assert result["n_exec"] == 0
        assert result["n_outputs"] == 0

    def test_reference_notebook_counts_code_cells(self, tmp_path):
        # Real-world reference notebook (cf #14814): several code cells, none
        # executed (no output, no exec_count). Category stays REFERENCE; the
        # code-cell count is measured, not fabricated as 0.
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1"),
            _code("y = 2"),
            _code("z = 3"),
            _md("# note"),
        ], metadata={"qc_reference": True})
        result = categorize_notebook(nb_path)
        assert result["category"] == "REFERENCE"
        assert result["n_code"] == 3
        assert result["n_exec"] == 0
        assert result["n_err"] == 0
        assert result["n_outputs"] == 0

    def test_parse_error(self, tmp_path):
        bad = tmp_path / "bad.ipynb"
        bad.write_text("{invalid json!!!", encoding="utf-8")
        result = categorize_notebook(bad)
        assert result["category"] == "PARSE_ERROR"
        assert "error" in result

    def test_missing_file(self, tmp_path):
        result = categorize_notebook(tmp_path / "missing.ipynb")
        assert result["category"] == "PARSE_ERROR"

    def test_outputs_count(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [
            _code("x = 1", exec_count=1, outputs=[{"output_type": "execute_result"}]),
            _code("y = 2"),
        ])
        result = categorize_notebook(nb_path)
        assert result["n_outputs"] == 1

    def test_empty_cells_list(self, tmp_path):
        nb_path = _write_nb(tmp_path / "a.ipynb", [])
        result = categorize_notebook(nb_path)
        assert result["category"] == "NO_CODE"


# ---------------------------------------------------------------------------
# is_excluded
# ---------------------------------------------------------------------------

class TestIsExcluded:
    def test_normal_notebook(self):
        assert is_excluded(Path("MyIA.AI.Notebooks/GenAI/nb.ipynb")) is False

    def test_archive_dir(self):
        assert is_excluded(Path("_archives/old.ipynb")) is True

    def test_archive_obsoletes(self):
        assert is_excluded(Path("_archive_obsoletes/x.ipynb")) is True

    def test_trashbin(self):
        assert is_excluded(Path("TrashBin/x.ipynb")) is True

    def test_checkpoints(self):
        assert is_excluded(Path(".ipynb_checkpoints/nb.ipynb")) is True

    def test_node_modules(self):
        assert is_excluded(Path("node_modules/ext/nb.ipynb")) is True

    def test_output_artifact(self):
        assert is_excluded(Path("series/nb_output.ipynb")) is True

    def test_pending_execution(self):
        assert is_excluded(Path("series/_pending_execution/nb.ipynb")) is True

    def test_normal_name_not_excluded(self):
        assert is_excluded(Path("series/nb.ipynb")) is False

    def test_old_dir(self):
        assert is_excluded(Path("_old/legacy.ipynb")) is True


# ---------------------------------------------------------------------------
# collect_notebooks SKIP_DIRS guard (#8858-class)
# ---------------------------------------------------------------------------

class TestCollectNotebooksSkipdirParent:
    """``collect_notebooks`` must NOT be silenced when the scan root sits
    under a parent whose name is in ``EXCLUDE_DIRS``.

    ``main`` resolves an absolute ``root`` and used to pass absolute rglob
    paths to ``is_excluded``, which checks ``path.parts`` (absolute
    components). A checkout cloned under e.g. ``archive/`` would match
    every path and silence the whole forensic scan. The fix passes the
    path RELATIVE to ``root`` (matching ``is_excluded``'s relative-path
    semantics exercised by ``TestIsExcluded`` above).
    """

    def test_collect_under_archives_parent_not_silenced(self, tmp_path):
        nb_root = tmp_path / "_archives" / "repo" / "MyIA.AI.Notebooks"
        nb_root.mkdir(parents=True)
        (nb_root / "nb.ipynb").write_text("{}", encoding="utf-8")
        found = collect_notebooks(nb_root)
        assert [p.name for p in found] == ["nb.ipynb"]

    def test_collect_still_skips_in_repo_archives_dir(self, tmp_path):
        """A legit in-repo ``_archives/`` subdir IS still skipped (the fix
        must not weaken real SKIP_DIRS filtering)."""
        nb_root = tmp_path / "MyIA.AI.Notebooks"
        (nb_root / "good").mkdir(parents=True)
        (nb_root / "good" / "keep.ipynb").write_text("{}", encoding="utf-8")
        (nb_root / "_archives").mkdir()
        (nb_root / "_archives" / "hide.ipynb").write_text("{}", encoding="utf-8")
        found = collect_notebooks(nb_root)
        names = [p.name for p in found]
        assert "keep.ipynb" in names
        assert "hide.ipynb" not in names


# ---------------------------------------------------------------------------
# get_series
# ---------------------------------------------------------------------------

class TestGetSeries:
    def test_nested_path(self):
        root = Path("MyIA.AI.Notebooks")
        path = Path("MyIA.AI.Notebooks/GenAI/Image/nb.ipynb")
        assert get_series(path, root) == "GenAI"

    def test_direct_child(self):
        root = Path("MyIA.AI.Notebooks")
        path = Path("MyIA.AI.Notebooks/Search/nb.ipynb")
        assert get_series(path, root) == "Search"

    def test_top_level_notebook(self):
        root = Path("MyIA.AI.Notebooks")
        path = Path("MyIA.AI.Notebooks/lonely.ipynb")
        assert get_series(path, root) == "TOP"

    def test_root_path(self):
        """Edge case: path == root (should not happen in practice)."""
        root = Path("MyIA.AI.Notebooks")
        # Simulate by making path relative to itself
        assert get_series(root, root) == "ROOT"


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

class TestConstants:
    def test_rule_c2_date(self):
        assert RULE_C2_DATE.year == 2026
        assert RULE_C2_DATE.month == 4
        assert RULE_C2_DATE.day == 26

    def test_exclude_dirs_has_expected(self):
        assert "_archives" in EXCLUDE_DIRS
        assert ".ipynb_checkpoints" in EXCLUDE_DIRS
        assert "node_modules" in EXCLUDE_DIRS


# ---------------------------------------------------------------------------
# Batched last-commit index (#35747)
# ---------------------------------------------------------------------------

def _git(repo: Path, *args: str, env_extra: dict | None = None) -> str:
    import os
    env = dict(os.environ)
    env.update({
        "GIT_AUTHOR_NAME": "Test", "GIT_AUTHOR_EMAIL": "t@example.com",
        "GIT_COMMITTER_NAME": "Test", "GIT_COMMITTER_EMAIL": "t@example.com",
    })
    if env_extra:
        env.update(env_extra)
    out = subprocess.run(["git", "-C", str(repo), *args], capture_output=True,
                         text=True, env=env, check=True)
    return out.stdout.strip()


class TestLastCommitIndex:
    def test_rename_attributed_to_both_names(self, tmp_path, monkeypatch):
        """A commit touching a file before a rename belongs to both names."""
        repo = tmp_path / "repo"
        repo.mkdir()
        _git(repo, "init", "-q", "-b", "main")
        (repo / "sub").mkdir()
        (repo / "sub" / "nb.ipynb").write_text("{}", encoding="utf-8")
        _git(repo, "add", ".")
        _git(repo, "commit", "-q", "-m", "initial", env_extra={
            "GIT_AUTHOR_DATE": "2026-01-01T00:00:00+00:00",
            "GIT_COMMITTER_DATE": "2026-01-01T00:00:00+00:00"})
        initial_sha = _git(repo, "rev-parse", "--short=7", "HEAD")
        _git(repo, "mv", "sub/nb.ipynb", "nb.ipynb")
        _git(repo, "commit", "-q", "-m", "rename", env_extra={
            "GIT_AUTHOR_DATE": "2026-02-01T00:00:00+00:00",
            "GIT_COMMITTER_DATE": "2026-02-01T00:00:00+00:00"})
        rename_sha = _git(repo, "rev-parse", "--short=7", "HEAD")
        forensic_scan._LAST_COMMIT_INDEX.clear()

        # Current name: last commit is the rename itself.
        assert get_last_commit_sha(repo / "nb.ipynb", repo) == rename_sha
        assert get_last_commit_date(repo / "nb.ipynb", repo).startswith("2026-02-01")
        # Old name: `git log -1 -- sub/nb.ipynb` also returns the rename
        # commit (the path is present on its deleted side), so the index
        # attributes the rename commit to both names -- same as per-file.
        assert get_last_commit_sha(repo / "sub" / "nb.ipynb", repo) == rename_sha
        assert get_last_commit_date(repo / "sub" / "nb.ipynb", repo).startswith("2026-02-01")
        assert initial_sha != rename_sha

    def test_uncommitted_file_returns_none(self, tmp_path):
        repo = tmp_path / "repo"
        repo.mkdir()
        _git(repo, "init", "-q", "-b", "main")
        (repo / "nb.ipynb").write_text("{}", encoding="utf-8")
        forensic_scan._LAST_COMMIT_INDEX.clear()
        assert get_last_commit_sha(repo / "nb.ipynb", repo) is None
        assert get_last_commit_date(repo / "nb.ipynb", repo) is None

    def test_index_matches_per_file_on_real_repo(self, monkeypatch):
        """Indexed lookups equal per-file `git log -1` on a real sample."""
        repo_root = Path(__file__).resolve().parents[3]
        samples = [
            "scripts/notebook_tools/generate_catalog.py",
            "scripts/notebook_tools/forensic_scan.py",
            "README.md",
        ]
        expected = {}
        for rel in samples:
            path = repo_root / rel
            if not path.is_file():
                continue
            sha = subprocess.run(
                ["git", "-C", str(repo_root), "log", "-1", "--abbrev=7",
                 "--format=%h", "--", rel],
                capture_output=True, text=True, check=True).stdout.strip()[:7]
            date = subprocess.run(
                ["git", "-C", str(repo_root), "log", "-1", "--format=%cI",
                 "--", rel],
                capture_output=True, text=True, check=True).stdout.strip()
            expected[rel] = (sha, date)
        if not expected:
            pytest.skip("no sample files present")
        forensic_scan._LAST_COMMIT_INDEX.clear()
        for rel, (sha, date) in expected.items():
            assert get_last_commit_sha(repo_root / rel, repo_root) == sha
            assert get_last_commit_date(repo_root / rel, repo_root) == date
