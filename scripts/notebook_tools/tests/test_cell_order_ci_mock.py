#!/usr/bin/env python3
"""Pytest suite for `scripts/notebook_tools/cell_order_ci.py`.

Per-PR cell-ordering REGRESSION gate (Epic #3240). The module compares HIGH
cell-ordering findings of a notebook between its base revision and its PR
(head) revision and fails (exit 1) only on a *regression* -- a HIGH finding
present in head that was NOT already present in base. Pre-existing HIGH
findings in legacy notebooks therefore do NOT block unrelated PRs.

The module imports `scan_notebook` from `scan_cell_ordering`; we mock it via
monkeypatch (no real notebook parsing needed) to exercise the gate's pure
diff logic deterministically.

Strategy:
  - high_signatures: NONE / None -> empty set; a provided path that does not
    exist is a usage error (git refs are not file paths) and raises SystemExit
    (issue #11213); otherwise {(category, message)} filtered to severity ==
    HIGH. A scan error is NOT an empty set: it raises SystemExit (#32114 cas
    2 — un carnet illisible n'est pas un carnet propre).
  - regressions: multiplicity-aware (revue NanoClaw P2-1) — une paire dont le
    compte a crû de base a head est une regression, repetee par le delta
    positif ; base=NONE compte chaque head HIGH comme regression
    (new-notebook semantics). With --base-ref, a blob absent at head_path is
    matched to a Git-confirmed rename (`git diff -M`, #32114 cas 1 — le stock
    herite est attribue a la destination, jamais reporte comme neuf ; une
    homonymie dont l'ancien chemin persiste n'est PAS un renommage).
  - main(): exit 0 on no regression, exit 1 + formatted print on regression;
    --base optional (defaults to NONE-equivalent); a --head/--base that is not
    an existing file path -> SystemExit (never "nothing to gate" silently).

G.9 honesty: bug-hunt firsthand BEFORE tests (c.534 lesson). One functional
defect found 2026-08-16 (issue #11213): a provided-but-absent path returned
an empty set instead of failing, so a git ref (`--head HEAD`) silently passed
the gate. Fixed: SystemExit on absent path. The mock-based coverage below
keeps the gate's pure set logic tested deterministically.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

# cell_order_ci.py does sys.path.insert on its own dir at import, but we load
# it explicitly to control the import path.
_MODULE_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(_MODULE_DIR))

import cell_order_ci as ci  # noqa: E402


def _finding(category: str, message: str, severity: str = "HIGH", cell_index: int = 0) -> dict:
    """Build a scan_notebook-style finding dict."""
    return {
        "category": category,
        "message": message,
        "severity": severity,
        "cell_index": cell_index,
    }


def _mock_scan(monkeypatch, findings: list, error: str | None = None):
    """Replace ci.scan_notebook with a stub returning the given findings/error."""
    def _fake(path: Path) -> dict:
        rep = {"path": str(path), "findings": findings}
        if error is not None:
            rep["error"] = error
        return rep
    monkeypatch.setattr(ci, "scan_notebook", _fake)


# ── high_signatures ─────────────────────────────────────────────────────────


class TestHighSignatures:
    """{(category, message)} for HIGH findings; empty for NONE/missing/error."""

    def test_none_path_returns_empty(self, monkeypatch):
        _mock_scan(monkeypatch, [_finding("c", "m")])
        assert ci.high_signatures(None) == set()

    def test_none_literal_returns_empty(self, monkeypatch):
        _mock_scan(monkeypatch, [_finding("c", "m")])
        assert ci.high_signatures("NONE") == set()

    def test_missing_file_raises(self, monkeypatch, tmp_path):
        # A provided path that does not exist (git ref) must fail loudly.
        _mock_scan(monkeypatch, [_finding("c", "m")])
        with pytest.raises(SystemExit, match="n'existe pas"):
            ci.high_signatures(str(tmp_path / "does_not_exist.ipynb"))

    def test_scan_error_raises_not_empty(self, monkeypatch, tmp_path):
        # Réserve #32114 (cas 2) : une erreur de scan n'est jamais « aucun
        # constat ». high_signatures lève au lieu de rendre un ensemble vide --
        # un carnet illisible ne doit pas passer le gate en silence.
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [], error="json decode failed")
        with pytest.raises(SystemExit, match="scan impossible"):
            ci.high_signatures(str(nb))

    def test_filters_to_high_severity_only(self, monkeypatch, tmp_path):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [
            _finding("section_order", "S1 before S2", severity="HIGH"),
            _finding("exercise_order", "Exo before course", severity="MEDIUM"),
            _finding("consecutive_code", "two code cells", severity="LOW"),
        ])
        out = ci.high_signatures(str(nb))
        assert out == {("section_order", "S1 before S2")}

    def test_returns_category_message_tuples(self, monkeypatch, tmp_path):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [
            _finding("section_order", "S3 before S1"),
            _finding("exercise_order", "Exo 2 before Exo 1"),
        ])
        out = ci.high_signatures(str(nb))
        assert out == {
            ("section_order", "S3 before S1"),
            ("exercise_order", "Exo 2 before Exo 1"),
        }

    def test_no_findings_returns_empty(self, monkeypatch, tmp_path):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [])
        assert ci.high_signatures(str(nb)) == set()


# ── regressions ─────────────────────────────────────────────────────────────


class TestRegressions:
    """Sorted head - base; base=NONE => every head HIGH is a regression."""

    def test_empty_head_empty_base_no_regressions(self, monkeypatch, tmp_path):
        _mock_scan(monkeypatch, [])
        # Both paths must exist on disk (absent path = usage error, #11213).
        a = tmp_path / "a.ipynb"
        b = tmp_path / "b.ipynb"
        a.write_text("{}")
        b.write_text("{}")
        assert ci.regressions(str(a), str(b)) == []

    def test_head_subset_of_base_no_regressions(self, monkeypatch, tmp_path):
        # Pre-existing HIGH in base -> not a regression even if in head.
        nb_a = tmp_path / "a.ipynb"
        nb_a.write_text("{}")
        nb_b = tmp_path / "b.ipynb"
        nb_b.write_text("{}")
        calls = {"a": 0, "b": 0}

        def _fake(path: Path) -> dict:
            key = "a" if path.name == "a.ipynb" else "b"
            calls[key] += 1
            return {"path": str(path), "findings": [_finding("c", "pre-existing")]}
        monkeypatch.setattr(ci, "scan_notebook", _fake)
        assert ci.regressions(str(nb_a), str(nb_b)) == []

    def test_new_high_in_head_is_regression(self, monkeypatch, tmp_path):
        nb_a = tmp_path / "a.ipynb"  # base
        nb_a.write_text("{}")
        nb_b = tmp_path / "b.ipynb"  # head
        nb_b.write_text("{}")

        def _fake(path: Path) -> dict:
            if path.name == "b.ipynb":
                return {"path": str(path), "findings": [_finding("c", "NEW bug")]}
            return {"path": str(path), "findings": []}
        monkeypatch.setattr(ci, "scan_notebook", _fake)
        assert ci.regressions(str(nb_a), str(nb_b)) == [("c", "NEW bug")]

    def test_base_none_all_head_high_are_regressions(self, monkeypatch, tmp_path):
        # New notebook (no base): every HIGH finding counts as a regression.
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [_finding("c1", "m1"), _finding("c2", "m2")])
        out = ci.regressions(None, str(nb))
        assert out == [("c1", "m1"), ("c2", "m2")]

    def test_result_is_sorted_deterministic(self, monkeypatch, tmp_path):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        # Insert in non-sorted order to verify sorted output.
        _mock_scan(monkeypatch, [
            _finding("zeta", "zz"),
            _finding("alpha", "aa"),
            _finding("mid", "mm"),
        ])
        out = ci.regressions(None, str(nb))
        assert out == [("alpha", "aa"), ("mid", "mm"), ("zeta", "zz")]

    def test_duplicate_findings_counted_by_multiplicity(self, monkeypatch, tmp_path):
        # P2-1 (revue NanoClaw) : les messages MED sont des chaines constantes,
        # donc deux occurrences de la meme paire sont DEUX regressions
        # (multiplicite), pas une entree fusionnee par un ensemble. Carnet neuf
        # (base NONE) + deux constats identiques : les deux comptent.
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [
            _finding("c", "dup"),
            _finding("c", "dup"),
        ])
        assert ci.regressions(None, str(nb)) == [("c", "dup"), ("c", "dup")]


# ── main() ──────────────────────────────────────────────────────────────────


class TestMain:
    """CLI exit codes: 0 clean / nothing-to-gate, 1 on regression."""

    def test_no_regression_exit_0(self, monkeypatch, tmp_path, capsys):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [])
        rc = ci.main(["--head", str(nb)])
        assert rc == 0
        assert "REGRESSION" not in capsys.readouterr().out

    def test_regression_exit_1_and_prints_findings(self, monkeypatch, tmp_path, capsys):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [_finding("section_order", "S2 before S1")])
        rc = ci.main(["--base", "NONE", "--head", str(nb)])
        assert rc == 1
        out = capsys.readouterr().out
        assert "REGRESSION" in out
        assert "1 new HIGH" in out
        assert "[section_order]" in out
        assert "S2 before S1" in out

    def test_base_none_literal_new_notebook(self, monkeypatch, tmp_path):
        # --base NONE: all HIGH in head count (new-notebook semantics).
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [_finding("c", "m")])
        assert ci.main(["--base", "NONE", "--head", str(nb)]) == 1

    def test_missing_head_file_raises(self, monkeypatch, tmp_path):
        # A head path that does not exist (e.g. a git ref) must fail loudly,
        # never report "no regression" (issue #11213).
        _mock_scan(monkeypatch, [_finding("c", "m")])
        with pytest.raises(SystemExit, match="n'existe pas"):
            ci.main(["--head", str(tmp_path / "ghost.ipynb")])

    def test_pre_existing_high_not_a_regression(self, monkeypatch, tmp_path, capsys):
        # Same HIGH in base and head -> exit 0 (the core regression-gate promise).
        nb_base = tmp_path / "base.ipynb"
        nb_base.write_text("{}")
        nb_head = tmp_path / "head.ipynb"
        nb_head.write_text("{}")

        def _fake(path: Path) -> dict:
            return {"path": str(path), "findings": [_finding("c", "legacy bug")]}
        monkeypatch.setattr(ci, "scan_notebook", _fake)
        rc = ci.main(["--base", str(nb_base), "--head", str(nb_head)])
        assert rc == 0
        assert "REGRESSION" not in capsys.readouterr().out

    def test_head_required_argument(self):
        # argparse should error if --head is missing.
        with pytest.raises(SystemExit) as exc:
            ci.main([])
        # argparse exits with code 2 on missing required args.
        assert exc.value.code == 2

    def test_multiple_new_regressions_counted(self, monkeypatch, tmp_path, capsys):
        nb = tmp_path / "nb.ipynb"
        nb.write_text("{}")
        _mock_scan(monkeypatch, [_finding("c1", "m1"), _finding("c2", "m2"), _finding("c3", "m3")])
        rc = ci.main(["--head", str(nb)])
        assert rc == 1
        out = capsys.readouterr().out
        assert "3 new HIGH" in out
