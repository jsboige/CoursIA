"""merge_ready attend le verdict du lot quand la suite lourde est sautee (#25510)."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_merge_ready as base  # noqa: E402

SAUTEE = "\n".join(json.dumps(row) for row in (
    {"name": "PR gate", "conclusion": "success", "status": "completed",
     "started_at": "2026-12-22T10:00:00Z", "id": 4},
    {"name": "Scripts Tests (CPU)", "conclusion": "skipped", "status": "completed",
     "started_at": "2026-12-22T10:00:00Z", "id": 5},
))


class RunnerDeLot(base.ScriptedRunner):
    def __init__(self, statut: str, **kw):
        super().__init__(**kw)
        self.statut = statut

    def run(self, cmd, *args, **kw):
        if cmd[:2] == ["gh", "api"] and cmd[2].split("?")[0].endswith("/status"):
            return base.mr.RunResult(0, self.statut, "")
        return super().run(cmd, *args, **kw)


@pytest.fixture(autouse=True)
def _pile_vide(monkeypatch):
    monkeypatch.setattr(base.mr.gate, "default_stack_index", base._index_de_pile_vide)


@pytest.mark.parametrize("statut, verdict, motif", [
    ("", "skipped", "lot:en-attente"),
    ("failure\n", "skipped", "lot:rouge"),
    ("success\n", "merged", None),
])
def test_une_suite_sautee_attend_le_verdict_du_lot(tmp_path, statut, verdict, motif):
    runner = RunnerDeLot(statut, check_runs=SAUTEE)
    rc, lines, _ = base.run_organ(tmp_path, runner, extra=("--apply",))
    assert rc == 0
    assert lines[-1]["verdict"] == verdict, lines[-1]
    if motif:
        assert lines[-1]["reason"] == motif
        # Le motif tombe avant les organes couteux.
        assert not any("check_unaddressed_nits.py" in f for f in runner.flat())
