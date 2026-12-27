"""La porte twin-index absorbee juge l'arbre de fusion (#34050).

`run_absorbed_gate.py twin-index-collision` doit passer `--merged` a
`check_twin_index_collisions.py` : sans lui, la porte ne compare que base x
tete, et une inversion ordinal/date visible seulement dans la fusion
(base : 0030 du 17/12 ; tete : 0031 du 13/12) passait, puis rougissait
`main` au merge (#32015 x #32738).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import run_absorbed_gate  # noqa: E402


def test_gate_twin_index_collision_juge_l_arbre_de_fusion(monkeypatch):
    seen: dict[str, list[str]] = {}

    def fake_run(argv, **kwargs):
        seen.setdefault("argv", list(argv))
        return subprocess.CompletedProcess(
            argv, 0, stdout=json.dumps({"gate_fail": False}), stderr="")

    monkeypatch.setattr(run_absorbed_gate, "run", fake_run)
    args = argparse.Namespace(base="origin/main", head="abc123", pr=0)
    assert run_absorbed_gate.gate_twin_index_collision(args) == 0
    argv = seen["argv"]
    assert "--merged" in argv
    assert "--gate" in argv
    assert argv[argv.index("--base") + 1] == "origin/main"
    assert argv[argv.index("--head") + 1] == "abc123"
