"""Tests de contrat du rejeu + quarantaine du gauntlet a la tete exacte (#30167).

Couvre les deux cas de la spec :
  1. PR approuvee a la tete exacte, gauntlet ROUGE et le rejeu reste rouge
     -> le verdict de `merge_ready` porte une ACTION (quarantaine, avec
     echeance) et le journal nomme la trace ;
  2. PR approuvee a la tete exacte, gauntlet rouge mais le rejeu est VERT a la
     meme tete -> la PR n'est pas sautee.

Le runner est fable : il distingue l'appel principal (sans `--test`), le rejeu
(`--test`) et la lecture de tete (`.head.sha`), et rend les sorties JSON
correspondantes -- aucun sous-processus reel.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
COORDINATION_DIR = REPO_ROOT / "scripts" / "coordination"
if str(COORDINATION_DIR) not in sys.path:
    sys.path.insert(0, str(COORDINATION_DIR))

import merge_ready  # noqa: E402

GAUNTLET = "scripts/tests/test_guard_gauntlet.py::test_original_intact_under_all_faults"
HEAD = "0" * 40


class _Res:
    def __init__(self, returncode: int, stdout: str = "", stderr: str = "") -> None:
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr


class _FakeRunner:
    """Runner fable : principal (sans --test) / rejeu (--test) / tete (.head.sha)."""

    def __init__(self, main_res: _Res, replay_res: _Res) -> None:
        self._main = main_res
        self._replay = replay_res
        self.calls: list[list[str]] = []

    def run(self, cmd: list[str], env: dict[str, str] | None = None) -> _Res:
        self.calls.append(list(cmd))
        joined = " ".join(cmd)
        if ".head.sha" in joined:
            return _Res(0, HEAD + "\n")
        if "--test" in cmd:
            return self._replay
        return self._main


def _main_red() -> _Res:
    """Sortie JSON de l'organe sur l'arbre combine : gauntlet ROUGE a la tete."""
    return _Res(1, json.dumps({
        "verdict": "RED",
        "failed": [GAUNTLET],
        "output_tail": "FAILED " + GAUNTLET + " - TimeoutError: sandbox-copy-lock",
        "failure_detail": "FAILURES\n_ test _\nTimeoutError: sandbox-copy-lock",
    }) + "\n")


def test_red_at_exact_head_quarantines_with_action_and_trace(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Gauntlet rouge + rejeu rouge -> quarantaine (action + echeance + trace)."""
    monkeypatch.setenv("MERGE_READY_COMBINED_CHECK", "1")
    monkeypatch.setattr(merge_ready, "COMBINED_CTX", None)
    replay_red = _Res(1, json.dumps({
        "verdict": "RED", "failed": [GAUNTLET],
        "failure_detail": "TimeoutError: sandbox-copy-lock",
    }) + "\n")
    runner = _FakeRunner(_main_red(), replay_red)

    reason, detail = merge_ready._combined_tree(runner, 42, HEAD, {})

    assert reason is not None
    # Le verdict garde le prefixe `combined-tree-red` ET porte une ACTION
    # (quarantaine + echeance), pas seulement un motif de saut.
    assert "combined-tree-red:" in reason
    assert "action: quarantaine" in reason
    assert "echeance:" in reason
    # Le journal nomme la trace (cause du rouge), pas seulement l'identifiant.
    assert "pytest-tail:" in reason
    assert "sandbox-copy-lock" in reason
    assert detail is not None


def test_red_replayed_green_at_same_head_is_not_dropped(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Gauntlet rouge mais rejeu VERT a la meme tete -> la PR n'est pas sautee."""
    monkeypatch.setenv("MERGE_READY_COMBINED_CHECK", "1")
    monkeypatch.setattr(merge_ready, "COMBINED_CTX", None)
    replay_green = _Res(0, json.dumps({"verdict": "GREEN"}) + "\n")
    runner = _FakeRunner(_main_red(), replay_green)

    reason, detail = merge_ready._combined_tree(runner, 42, HEAD, {})

    # (None, None) = l'organe rend GREEN : la PR passe, elle n'est pas sautee.
    assert reason is None
    assert detail is None
