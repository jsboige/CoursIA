"""Contrat de la porte de collapse de sortie de `merge_ready` (#21424 T7).

`output_collapse_reason` rejoue l'organe `check_output_collapse.py` a la
tete exacte de la PR : un finding SIGNATURE/MAGNITUDE non justifie dans le
body de la PR est un refus ; un finding justifie, ou l'absence de carnet
touche, est un feu vert. Les echecs de mesure sont fail-closed
(`output-collapse-unreadable`), jamais un feu vert silencieux.

L'organe est injecte en module factice dans `sys.modules` : le contrat
garde le cablage de `merge_ready` (fetch, merge-base, filtrage des
chemins, motifs de refus), pas les seuils de l'organe, qui ont leurs
propres tests.
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "coordination"))
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import merge_ready as mr  # noqa: E402

NOTEBOOK = "MyIA.AI.Notebooks/Search/Search-11-Metaheuristics-Python.ipynb"


class FakeRunner:
    """Runner minimal : fetch et merge-base repondus, rien d'autre."""

    def __init__(self, fetch_rc: int = 0, merge_base: str = "base-sha\n"):
        self.fetch_rc = fetch_rc
        self.merge_base = merge_base
        self.calls: list[list[str]] = []

    def run(self, cmd, env=None):
        self.calls.append([str(part) for part in cmd])
        joined = " ".join(str(part) for part in cmd)
        if "merge-base" in joined:
            return mr.RunResult(0, self.merge_base, "")
        return mr.RunResult(self.fetch_rc, "", "")


def _organ_stub(monkeypatch, *, rows, justified=None, compare_exc=None):
    """Installe un module `check_output_collapse` factice pour le test."""
    stub = types.ModuleType("check_output_collapse")

    def renamed_notebooks(base, head, cwd=None):  # noqa: ARG001
        return {}

    def compare(base, head, paths, cwd=None, renames=None):  # noqa: ARG001
        if compare_exc is not None:
            raise compare_exc
        return rows

    def parse_collapse_justification(body):  # noqa: ARG001
        return justified or {}

    def _unaddressed(bad, just):  # noqa: ARG001
        if not bad:
            return []
        return [{"notebook": bad[0]["notebook"], "cell": bad[0]["cells"][0]["cell"]}]

    stub.renamed_notebooks = renamed_notebooks
    stub.compare = compare
    stub.parse_collapse_justification = parse_collapse_justification
    stub._unaddressed = _unaddressed
    monkeypatch.setitem(sys.modules, "check_output_collapse", stub)
    return stub


BAD_ROW = {
    "notebook": NOTEBOOK,
    "regressed": True,
    "cells": [{"kind": "signature", "cell": "c-7", "base": 3000, "head": 40}],
}


def test_no_notebook_touched_is_clear_without_runner_calls():
    runner = FakeRunner()
    assert mr.output_collapse_reason(runner, 42, "head-sha", "body",
                                     [{"path": "scripts/ci/x.py"}]) is None
    assert runner.calls == []


def test_output_sibling_is_not_a_source_notebook():
    runner = FakeRunner()
    files = [{"path": "MyIA.AI.Notebooks/X_nb_output.ipynb"}]
    assert mr.output_collapse_reason(runner, 42, "head-sha", None, files) is None
    assert runner.calls == []


def test_fetch_failure_is_fail_closed():
    runner = FakeRunner(fetch_rc=1)
    assert mr.output_collapse_reason(
        runner, 42, "head-sha", None, [{"path": NOTEBOOK}]
    ) == "output-collapse-unreadable:fetch"


def test_missing_merge_base_is_fail_closed():
    runner = FakeRunner(merge_base="")
    assert mr.output_collapse_reason(
        runner, 42, "head-sha", None, [{"path": NOTEBOOK}]
    ) == "output-collapse-unreadable:merge-base"


def test_unjustified_finding_refuses_and_names_the_cell(monkeypatch):
    _organ_stub(monkeypatch, rows=[BAD_ROW])
    reason = mr.output_collapse_reason(
        FakeRunner(), 42, "head-sha", "Grain: MED/notebook", [{"path": NOTEBOOK}]
    )
    assert reason is not None
    assert reason.startswith(f"output-collapse-unjustified:{NOTEBOOK}:cell c-7")
    assert "## Output-collapse justification" in reason


def test_justified_finding_passes(monkeypatch):
    _organ_stub(monkeypatch, rows=[BAD_ROW],
                justified={(NOTEBOOK, "c-7"): "allegement declare"})
    # _unaddressed factice rend un finding ouvert quand bad est non vide ;
    # simuler la couverture en vidant bad via un stub plus permissif :
    stub = sys.modules["check_output_collapse"]
    stub._unaddressed = lambda bad, just: []
    assert mr.output_collapse_reason(
        FakeRunner(), 42, "head-sha", "## Output-collapse justification",
        [{"path": NOTEBOOK}],
    ) is None


def test_clean_comparison_passes(monkeypatch):
    _organ_stub(monkeypatch, rows=[{"notebook": NOTEBOOK, "regressed": False,
                                    "cells": []}])
    assert mr.output_collapse_reason(
        FakeRunner(), 42, "head-sha", None, [{"path": NOTEBOOK}]
    ) is None


def test_invalid_notebook_is_fail_closed(monkeypatch):
    _organ_stub(monkeypatch, rows=[], compare_exc=ValueError("bad json"))
    assert mr.output_collapse_reason(
        FakeRunner(), 42, "head-sha", None, [{"path": NOTEBOOK}]
    ) == "output-collapse-unreadable:ValueError"
