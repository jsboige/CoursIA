"""Tests for scripts/notebook_tools/forensic_scan.py — notebook forensic scanner.

Tests focus on pure functions: categorize_notebook, is_excluded, get_series.
Filesystem methods use tmp_path for isolation.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from forensic_scan import (
    EXCLUDE_DIRS,
    RULE_C2_DATE,
    _last_commit_date_per_file,
    _last_commit_sha_per_file,
    _parse_commit_index,
    categorize_notebook,
    collect_notebooks,
    get_commit_index,
    get_last_commit_date,
    get_last_commit_sha,
    get_series,
    is_excluded,
    reset_commit_index_cache,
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
# Index git batche des derniers commits (#35747)
# ---------------------------------------------------------------------------

def _git(repo: Path, *args: str, env: dict | None = None) -> str:
    return subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=Test",
         "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
         "-c", "core.autocrlf=false", *args],
        check=True, capture_output=True, text=True, encoding="utf-8",
        env={**os.environ, **(env or {})},
    ).stdout


def _commit(repo: Path, day: int, message: str) -> None:
    stamp = f"2026-12-{day:02d}T08:00:00+00:00"
    _git(repo, "add", "--all")
    _git(repo, "commit", "-q", "-m", message,
         env={"GIT_AUTHOR_DATE": stamp, "GIT_COMMITTER_DATE": stamp})


def _repo_with_rename(tmp_path: Path) -> Path:
    """Depot jetable : ajout, renommage commite, modification, renommage non commite.

    c1 : a.ipynb + b.ipynb ajoutes
    c2 : b.ipynb renomme en b-renamed.ipynb (commit de renommage)
    c3 : a.ipynb modifie
    puis b-renamed.ipynb est renomme SUR DISQUE sans commit (le cas des
    4 ecarts mesures pendant le geste C2 de #17417).
    """
    _git(tmp_path, "init", "-q")
    (tmp_path / "series").mkdir()
    (tmp_path / "series" / "a.ipynb").write_text('{"cells": []}', encoding="utf-8")
    (tmp_path / "series" / "b.ipynb").write_text('{"cells": []}', encoding="utf-8")
    _commit(tmp_path, 10, "c1")
    _git(tmp_path, "mv", "series/b.ipynb", "series/b-renamed.ipynb")
    _commit(tmp_path, 11, "c2 rename")
    (tmp_path / "series" / "a.ipynb").write_text('{"cells": [1]}', encoding="utf-8")
    _commit(tmp_path, 12, "c3")
    (tmp_path / "series" / "b-renamed.ipynb").rename(
        tmp_path / "series" / "b-uncommitted.ipynb")
    return tmp_path


class TestParseCommitIndex:
    def test_first_occurrence_wins_and_rename_attributes_both_names(self):
        raw = (
            b"a" * 40 + b"\tabcdef1\t2026-12-12T08:00:00+00:00\x00"
            + b"\nR100\x00old.ipynb\x00new.ipynb\x00"
            + b"b" * 40 + b"\t1234567\t2026-12-11T08:00:00+00:00\x00"
            + b"\nM\x00other.ipynb\x00A\x00old.ipynb\x00"
            + b"D\x00gone.ipynb\x00"
        )
        index = _parse_commit_index(raw)
        # le commit de renommage est attribue aux deux noms
        assert index["new.ipynb"] == ("abcdef1", "2026-12-12T08:00:00+00:00")
        assert index["old.ipynb"] == ("abcdef1", "2026-12-12T08:00:00+00:00")
        # un chemin plus ancien garde le commit du plus recent
        assert index["other.ipynb"] == ("1234567", "2026-12-11T08:00:00+00:00")
        assert index["gone.ipynb"] == ("1234567", "2026-12-11T08:00:00+00:00")

    def test_short_sha_pinned_to_seven_chars(self):
        raw = (
            b"c" * 40 + b"\tabcdef1234\t2026-12-12T08:00:00+00:00\x00"
            b"\nA\x00wide.ipynb\x00"
        )
        assert _parse_commit_index(raw)["wide.ipynb"][0] == "abcdef1"


class TestCommitIndex:
    def test_index_matches_per_file_including_renames(self, tmp_path):
        """Equivalence index batche vs `git log -1` par fichier, sur un
        echantillon qui porte un renommage commite et un renommage non commite."""
        repo = _repo_with_rename(tmp_path)
        reset_commit_index_cache()
        assert get_commit_index(repo) is not None
        rels = [
            "series/a.ipynb",
            "series/b-renamed.ipynb",
            "series/b.ipynb",
            "series/b-uncommitted.ipynb",
            "series/never-committed.ipynb",
        ]
        for rel in rels:
            path = repo / rel
            assert get_last_commit_sha(path, repo) == _last_commit_sha_per_file(rel, repo)
            assert get_last_commit_date(path, repo) == _last_commit_date_per_file(rel, repo)
        # le commit de renommage (c2 = HEAD~1) est le dernier a toucher les DEUX noms
        rename_sha = _git(repo, "rev-parse", "--short=7", "HEAD~1").strip()
        assert get_last_commit_sha(repo / "series/b.ipynb", repo) == rename_sha
        assert get_last_commit_sha(repo / "series/b-renamed.ipynb", repo) == rename_sha
        # chemin non commite : None des deux cotes (le per-fichier rend '' -> None)
        assert get_last_commit_sha(repo / "series/b-uncommitted.ipynb", repo) is None
        assert get_last_commit_date(repo / "series/never-committed.ipynb", repo) is None

    def test_index_built_once_per_repo(self, tmp_path, monkeypatch):
        """Un seul git log batche pour tous les carnets d'un meme depot."""
        repo = _repo_with_rename(tmp_path)
        reset_commit_index_cache()
        real_run = subprocess.run
        batch_calls: list[list[str]] = []

        def spy(cmd, *args, **kwargs):
            if isinstance(cmd, list) and "--name-status" in cmd:
                batch_calls.append(list(cmd))
            return real_run(cmd, *args, **kwargs)

        monkeypatch.setattr("forensic_scan.subprocess.run", spy)
        for rel in ("series/a.ipynb", "series/b-renamed.ipynb", "series/b.ipynb"):
            path = repo / rel
            assert get_last_commit_sha(path, repo) is not None
            assert get_last_commit_date(path, repo) is not None
        assert len(batch_calls) == 1

    def test_falls_back_to_per_file_when_batch_log_fails(self, tmp_path, monkeypatch):
        """Si le git log batche echoue, l'index vaut None et chaque appel
        rejoue le `git log -1` par fichier d'avant : meme resultat."""
        repo = _repo_with_rename(tmp_path)
        reset_commit_index_cache()
        real_run = subprocess.run

        def failing_batch(cmd, *args, **kwargs):
            if isinstance(cmd, list) and "--name-status" in cmd:
                return subprocess.CompletedProcess(
                    cmd, returncode=128, stdout=b"", stderr=b"fatal: simulated")
            return real_run(cmd, *args, **kwargs)

        monkeypatch.setattr("forensic_scan.subprocess.run", failing_batch)
        assert get_commit_index(repo) is None
        sha = get_last_commit_sha(repo / "series/a.ipynb", repo)
        assert sha == _last_commit_sha_per_file("series/a.ipynb", repo)
        assert len(sha) == 7
        date = get_last_commit_date(repo / "series/b-renamed.ipynb", repo)
        assert date == _last_commit_date_per_file("series/b-renamed.ipynb", repo)
        assert get_last_commit_sha(repo / "series/never-committed.ipynb", repo) is None
