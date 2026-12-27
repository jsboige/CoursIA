"""Tests for check_output_flood.py — output-object explosion axis (2026-09-06).

Pins the two-axis ratchet: a code cell whose output-object count GREW beyond
CELL_CAP, or one ADDED by the branch already above CELL_CAP, is the finding;
plus a notebook whose TOTAL output-object count GREW beyond TOTAL_CAP. Each
half alone, a benign sub-cap growth, a flood REDUCTION (improvement), a benign
new cell, and a notebook ADDED by the branch (advisory, not gated) are all
silent. The logic under test is the pure ``analyze`` — no git, no kernel.

The DECLARED RESTORATION door (#34061, PR #34220) is tested apart, on a
throwaway git repository: v1 (60 output objects, published) -> v2 (2 objects,
the base) -> v1 again (the head). The ratchet sees a growth; a restoration
opens it only with BOTH halves — a marker naming the notebook AND a current
content already published at that path.
"""
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_output_flood as flood
from check_output_flood import (CELL_CAP, TOTAL_CAP, analyze, _cell_counts,
                                _cell_key)

NB_REL = "Series/NB.ipynb"


def code_cell(cid, outputs):
    return {"cell_type": "code", "id": cid, "outputs": [{}] * outputs}


def nb(code_cells):
    return {"cells": [code_cell(k, n) for k, n in code_cells],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def base(code_cells, added=False):
    """None when the notebook is ADDED by the branch (no baseline)."""
    return None if added else nb(code_cells)


def test_existing_cell_flood_fires():
    got = analyze(base([("a", 3)]), nb([("a", 3018)]))
    assert got["regressed"]
    assert got["cells"] == [{"cell": "a", "kind": "grew",
                             "base": 3, "head": 3018}]


def test_added_cell_above_cap_fires():
    got = analyze(base([("a", 3)]), nb([("a", 3), ("b", 80)]))
    assert got["regressed"]
    assert got["cells"] == [{"cell": "b", "kind": "added", "head": 80}]


def test_benign_subcap_growth_silent():
    got = analyze(base([("a", 5)]), nb([("a", 12)]))
    assert got["cells"] == []
    assert not got["regressed"]


def test_flood_reduction_silent():
    # Restoration direction (3018 -> 500) is never a finding.
    got = analyze(base([("a", 3018)]), nb([("a", 500)]))
    assert got["cells"] == []
    assert not got["regressed"]


def test_benign_new_cell_silent():
    got = analyze(base([("a", 3)]), nb([("a", 3), ("b", 40)]))
    assert got["cells"] == []
    assert not got["regressed"]


def test_index_shift_not_misattributed():
    # Insert a new cell (id zz) BEFORE a legacy flooded-but-unchanged cell
    # (id a at 3000): id-alignment must NOT flag the unchanged cell a.
    got = analyze(base([("a", 3000)]), nb([("zz", 10), ("a", 3000)]))
    assert got["cells"] == []
    # TOTAL keeps the pure-ratchet semantics: the notebook went 3000 -> 3010,
    # both above TOTAL_CAP, so the total axis fires (same as the sibling's
    # 0 -> N = regression). This is NOT an index-shift artifact.
    assert got["regressed"] is True
    assert got["total"] == {"base": 3000, "head": 3010, "delta": 10}


def test_diffuse_flood_catches_total():
    # 40 cells each growing 5 -> 30 stays under CELL_CAP but blows TOTAL.
    got = analyze(base([(f"c{i}", 5) for i in range(40)]),
                  nb([(f"c{i}", 30) for i in range(40)]))
    assert got["cells"] == []
    assert got["total"] == {"base": 200, "head": 1200, "delta": 1000}
    assert got["regressed"]


def test_added_notebook_advisory_not_gated():
    # A fresh notebook with an 800-object cell is ADVISORY: reported, not gated.
    got = analyze(None, nb([("a", 800)]))
    assert got["added"]
    assert got["cells"], "le signal doit rester visible en advisory"
    assert not got["regressed"], "mais ne doit jamais faire échouer la gate"


def test_unchanged_flooded_total_silent():
    # A legacy notebook already above TOTAL_CAP (5583) that does NOT grow is a
    # pre-existing debt, never a regression.
    got = analyze(base([("a", 3018), ("b", 2243), ("c", 322)]),
                  nb([("a", 3018), ("b", 2243), ("c", 322)]))
    assert got["total"] is None
    assert not got["regressed"]


def test_cell_counts_uses_id_then_positional():
    # id-aligned key when present, else positional (@index) — both shapes must
    # be counted and never collide with a real nbformat id.
    cells = [{"cell_type": "code", "id": "x", "outputs": [{}] * 2},
             {"cell_type": "code", "outputs": [{}]},
             {"cell_type": "markdown", "outputs": [{}] * 9}]
    counts = _cell_counts({"cells": cells})
    assert counts == {"x": 2, "@1": 1}
    assert _cell_key(cells[0], 0) == "x"
    assert _cell_key(cells[1], 1) == "@1"


# ---------------------------------------------------------------------------
# Declared restoration (#34061)
# ---------------------------------------------------------------------------

def _nb_text(n):
    """A one-cell notebook carrying ``n`` output objects."""
    return json.dumps({"cells": [{"cell_type": "code", "id": "a",
                                  "outputs": [{}] * n}],
                       "metadata": {}, "nbformat": 4, "nbformat_minor": 5})


def _git(repo, *args):
    proc = subprocess.run(
        ["git", "-c", "user.name=self-test",
         "-c", "user.email=self-test@example.invalid",
         "-c", "commit.gpgsign=false", *args],
        cwd=str(repo), capture_output=True, encoding="utf-8",
        errors="replace", check=True)
    return proc.stdout.strip()


@pytest.fixture
def restoration_repo(tmp_path):
    """v1 (60 objects, published) -> v2 (2 objects, the base) -> v1 again.

    HEAD restores the published v1 over the base v2: the ratchet sees a
    growth (2 -> 60 on the same cell) that IS a restoration. Yields
    ``(repo, base_sha, published_blob)``.
    """
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q")
    target = repo / NB_REL
    target.parent.mkdir(parents=True)

    def commit(n, message):
        target.write_bytes(_nb_text(n).encode("utf-8"))
        _git(repo, "add", NB_REL)
        _git(repo, "commit", "-q", "-m", message)

    commit(60, "v1 published")
    commit(2, "v2 migrated")
    base = _git(repo, "rev-parse", "HEAD")
    commit(60, "v1 restored")
    published = _git(repo, "rev-parse", "HEAD:" + NB_REL)
    return repo, base, published


def _body(tmp_path, text):
    path = tmp_path / "body.md"
    path.write_bytes(text.encode("utf-8"))
    return str(path)


MARKER = ("output-flood: restauration assumee -- " + NB_REL
          + " : ancienne copie ramenee (#34220)\n")


def test_declared_and_published_restoration_is_accepted(restoration_repo,
                                                         tmp_path,
                                                         monkeypatch, capsys):
    repo, base, published = restoration_repo
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file", _body(tmp_path, MARKER)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "RESTORED " + NB_REL + " = blob " + published[:12] in out


def test_marker_without_a_published_blob_stays_blocked(restoration_repo,
                                                       tmp_path,
                                                       monkeypatch, capsys):
    # The marker alone opens nothing: a content never published is a new
    # flood, and the gate says so.
    repo, base, _ = restoration_repo
    (repo / NB_REL).write_bytes(_nb_text(80).encode("utf-8"))
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file", _body(tmp_path, MARKER)])
    out = capsys.readouterr().out
    assert rc == 1
    assert "RESTORATION REFUSED" in out
    assert "RESTORED " not in out


def test_published_blob_without_a_marker_stays_blocked(restoration_repo,
                                                        tmp_path,
                                                        monkeypatch, capsys):
    # The identity alone opens nothing: an old copy brought back by a late
    # branch is a regression to catch; the gate names the marker to write.
    repo, base, published = restoration_repo
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file", _body(tmp_path, "rien ici\n")])
    out = capsys.readouterr().out
    assert rc == 1
    assert "RESTORATION UNDECLARED" in out
    assert "output-flood: restauration assumee" in out
    assert published[:12] in out


def test_marker_without_a_reason_stays_blocked(restoration_repo, tmp_path,
                                                monkeypatch, capsys):
    repo, base, _ = restoration_repo
    body = ("output-flood: restauration assumee -- " + NB_REL + " :   \n")
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file", _body(tmp_path, body)])
    assert rc == 1
    assert "RESTORED " not in capsys.readouterr().out


def test_marker_of_another_notebook_stays_blocked(restoration_repo, tmp_path,
                                                   monkeypatch, capsys):
    repo, base, _ = restoration_repo
    body = ("output-flood: restauration assumee -- Series/Autre.ipynb "
            + ": autre carnet\n")
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file", _body(tmp_path, body)])
    assert rc == 1
    assert "RESTORED " not in capsys.readouterr().out


def test_without_a_body_file_the_gate_is_unchanged(restoration_repo,
                                                    monkeypatch, capsys):
    repo, base, _ = restoration_repo
    monkeypatch.chdir(repo)
    rc = flood.main([base])
    out = capsys.readouterr().out
    assert rc == 1
    assert "RESTORED " not in out
    assert "FAIL " + NB_REL in out


def test_unreadable_body_file_leaves_the_gate_unchanged(restoration_repo,
                                                         tmp_path,
                                                         monkeypatch, capsys):
    repo, base, _ = restoration_repo
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file",
                     str(tmp_path / "absent" / "body.md")])
    assert rc == 1
    assert "RESTORED " not in capsys.readouterr().out


def test_json_keeps_the_restored_row_with_an_explicit_field(restoration_repo,
                                                            tmp_path,
                                                            monkeypatch,
                                                            capsys):
    repo, base, published = restoration_repo
    monkeypatch.chdir(repo)
    rc = flood.main([base, "--pr-body-file", _body(tmp_path, MARKER),
                     "--json"])
    payload = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert payload["regressions"] == 0
    assert payload["restored"] == 1
    row = payload["rows"][0]
    assert row["notebook"] == NB_REL
    assert row["regressed"] is True
    assert row["restored"] is True
    assert row["restored_blob"] == published
    assert "ramenee" in row["restored_reason"]


def test_unreadable_history_is_unverified_not_never_published(restoration_repo):
    # A shallow or broken clone cannot establish the identity: the notebook
    # stays blocked, but the note must not claim "never published" -- which
    # would send the author to re-execute the restoration.
    repo, base, _ = restoration_repo
    rows = flood.compare(base, "HEAD", [NB_REL], cwd=str(repo))
    assert rows and rows[0]["regressed"]
    blocking, restored = flood.apply_restorations(
        rows, "0" * 40, MARKER, cwd=str(repo))
    assert restored == []
    assert len(blocking) == 1
    assert "RESTORATION UNVERIFIED" in blocking[0]["restoration_note"]
    assert "never published" not in blocking[0]["restoration_note"]


def test_marker_parser_accepts_the_documented_variants():
    body = ("output-flood: restauration assumee -- Series/NB.ipynb : raison A\n"
            "output-flood: restauration assumée — Series/NB.ipynb : raison B\n")
    assert flood._parse_restoration_markers(body, NB_REL) == ["raison A",
                                                               "raison B"]
    # The notebook may be named by its file name or by its full path.
    body2 = ("output-flood: restauration assumee -- MyIA.AI.Notebooks/Series"
             "/NB.ipynb : raison\n")
    assert flood._parse_restoration_markers(body2, NB_REL) == ["raison"]
    # Another notebook opens nothing.
    assert flood._parse_restoration_markers(body2, "Series/Autre.ipynb") == []


def test_marker_parser_needs_the_beginning_of_a_line():
    body = ("voir output-flood: restauration assumee -- Series/NB.ipynb "
            + ": raison\n")
    assert flood._parse_restoration_markers(body, NB_REL) == []
