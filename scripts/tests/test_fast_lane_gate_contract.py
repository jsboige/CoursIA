"""Ce que `PR gate` LIT quand une garde de la voie rapide rougit (#25510).

Regrouper des workflows ne vaut que si la porte voit la meme chose qu'avant. Le
chemin est joue en entier, sans doublure entre les deux organes : le moteur lance
la garde, le corps du POST qu'il envoie a l'API Checks est capture, et ce corps
exact est rendu a la vraie lecture de la porte (`fetch_checks`, `classify`,
`verdict`), avec le vrai recensement des workflows consultatifs. Seuls sont
simules le code de sortie de l'organe et le reseau.

Deux proprietes, pour CHAQUE garde de la tranche 61 :
  - bloquante et rouge : la porte refuse, et elle nomme la garde ;
  - avis et rouge : la porte passe, et le signal reste lisible sur la PR.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import fast_lane  # noqa: E402
import fast_lane_registry  # noqa: E402
import pr_gate  # noqa: E402

HEAD = "a" * 40
GUARDS = fast_lane_registry.TRANCHE61
BLOCKING = [g for g in GUARDS if g.blocking]
ADVISORY = [g for g in GUARDS if not g.blocking]


@pytest.fixture(scope="module")
def advisory_jobs() -> frozenset[str]:
    """Le recensement reel : une garde bloquante homonyme d'un job de workflow
    consultatif serait rangee parmi les avis, donc eteinte."""
    return pr_gate.derive_advisory_jobs()


@pytest.fixture
def lane(monkeypatch, tmp_path):
    """Lance une garde du vrai registre ; rend (code du job, corps des POST)."""
    def play(guard, rc: int) -> tuple[int, list[dict]]:
        posted: list[dict] = []

        def organ(argv, _ctx):
            return (0 if argv == guard.pre_argv else rc), "journal de l'organe"

        def organ_iter(*_args, **_kwargs):
            return rc, "journal de l'organe"

        def fake_git(*args):
            return subprocess.CompletedProcess(args, 0, HEAD, "")

        def gh(argv, input=None, **_kwargs):
            if "POST" in argv:
                posted.append(json.loads(input))
                return subprocess.CompletedProcess(argv, 0, "{}", "")
            return subprocess.CompletedProcess(argv, 0, '{"check_runs": []}', "")

        monkeypatch.setattr(fast_lane, "changed_files", lambda _ref: ["README.md"])
        monkeypatch.setattr(fast_lane, "guard_applies", lambda _g, _c: True)
        monkeypatch.setattr(fast_lane, "run_argv", organ)
        monkeypatch.setattr(fast_lane, "run_iter", organ_iter)
        monkeypatch.setattr(fast_lane, "git", fake_git)
        monkeypatch.setattr(fast_lane, "subprocess", SimpleNamespace(run=gh))
        monkeypatch.setenv("RUNNER_TEMP", str(tmp_path))
        code = fast_lane.main(
            ["--repo", "o/r", "--pr-number", "7", "--base-sha", HEAD,
             "--head-sha", HEAD, "--no-cache", "--only", guard.name]
            + (["--body-lane"] if guard.body_lane else []))
        return code, posted
    return play


def _gate(monkeypatch, posted: list[dict], advisory_jobs) -> tuple[int, str, list[str]]:
    """La porte lit ces check-runs comme l'API les rend, puis decide."""
    runs = [dict(p, id=n, started_at="2026-12-22T00:00:00Z",
                 completed_at="2026-12-22T00:00:01Z", details_url="")
            for n, p in enumerate(posted, 1)]

    def api(path: str):
        if "/check-runs" in path:
            return {"total_count": len(runs), "check_runs": runs}
        return {"statuses": []}

    monkeypatch.setattr(pr_gate, "_gh_api", api)
    pending, bad, ok, _adv = pr_gate.classify(
        pr_gate.fetch_checks("o/r", HEAD), advisory_jobs=advisory_jobs)
    assert not pending
    code, message = pr_gate.verdict(pending, bad, True)
    return code, message, ok


def test_both_kinds_are_present():
    assert BLOCKING and ADVISORY


@pytest.mark.parametrize("guard", BLOCKING, ids=lambda g: g.name)
def test_a_red_blocking_guard_is_named_by_the_gate(
        guard, lane, monkeypatch, advisory_jobs):
    job, posted = lane(guard, rc=1)
    assert [(p["name"], p["conclusion"], p["head_sha"]) for p in posted] == [
        (guard.name, "failure", HEAD)]
    assert job == 1, ("le job hote rougit aussi : une publication refusee par "
                      "l'API ne doit pas rendre la PR verte")
    code, message, _ok = _gate(monkeypatch, posted, advisory_jobs)
    assert code == 1
    assert f"{guard.name} (failure)" in message


@pytest.mark.parametrize("guard", ADVISORY, ids=lambda g: g.name)
def test_a_red_advisory_guard_never_blocks(
        guard, lane, monkeypatch, advisory_jobs):
    job, posted = lane(guard, rc=1)
    assert [(p["name"], p["conclusion"]) for p in posted] == [
        (guard.name, "neutral")]
    assert "signale" in posted[0]["output"]["title"], "l'avis doit rester lisible"
    assert "journal" in posted[0]["output"]["summary"]
    assert job == 0
    code, message, _ok = _gate(monkeypatch, posted, advisory_jobs)
    assert code == 0, message


@pytest.mark.parametrize("guard", GUARDS, ids=lambda g: g.name)
def test_a_green_guard_is_read_as_green(guard, lane, monkeypatch, advisory_jobs):
    job, posted = lane(guard, rc=0)
    assert [p["conclusion"] for p in posted] == ["success"]
    code, _message, ok = _gate(monkeypatch, posted, advisory_jobs)
    assert (job, code) == (0, 0)
    if guard.blocking:
        assert guard.name in ok
