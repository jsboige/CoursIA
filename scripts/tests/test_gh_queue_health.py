#!/usr/bin/env python3
"""Offline tests for scripts/ci/gh_queue_health.py.

All tests use the `--input` snapshot mode so they are hermetic -- no live
`gh run list` calls. They cover the interesting behaviors:

1. Pure ghost floor (the CoursIA 18-of-2026-08-19 pre-cutoff scenario).
2. Pure live cohort (no ghosts, no parse failures -> CLEAN).
3. Mixed cohort with parse failures -> INCOMPLETE, exit 2.
4. Snapshot envelope unwrapping (`{snapshot: {workflow_runs: [...]}}`).
5. The pr-closed ghost class (#18215): a queued pull_request run whose PR
   is closed is a permanent ghost regardless of age, and a prior-analysis
   snapshot replays its ghost class through `_ghost_reason`.
6. The no-job class (#26357): a queued comment/review-triggered run whose
   job list is EMPTY was never admitted to a runner, so it carries no
   check-run and can be cancelled without turning any check red. The class
   requires a positive proof (an empty job list): a failed probe excludes
   the run, and a run that gained a job before the cancellation is dropped
   from the batch.

Plus direct CLI tests asserting EXIT_GHOST / EXIT_OK on CoursIA-shaped
snapshots.
"""
from __future__ import annotations

import base64
import datetime as dt
import json
import subprocess
import sys
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / "ci" / "gh_queue_health.py"


def _run(*args: str, stdin_payload: str | None = None) -> subprocess.CompletedProcess:
    cmd = [sys.executable, str(SCRIPT), *args]
    return subprocess.run(
        cmd,
        input=stdin_payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )


def _make_snapshot(runs: list[dict], *, envelope: bool = False) -> str:
    body: dict | list = (
        {"snapshot": {"workflow_runs": runs}} if envelope
        else {"workflow_runs": runs}
    )
    return json.dumps(body)


# ---------------------------------------------------------------------------
# classify_runs / verdict via module import (fast path)
# ---------------------------------------------------------------------------

def test_classify_pure_ghost_floor() -> None:
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433 (intentional import-after-path)

    runs = [
        {"id": i, "name": f"ghost-{i}", "created_at": f"2026-08-19T03:{i:02d}:00Z",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]
    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    out = mod.classify_runs(runs, cutoff)
    assert len(out["ghosts"]) == 18
    assert len(out["live"]) == 0
    assert len(out["parse_failures"]) == 0
    assert mod.verdict(18, 0, 0) == "STALE_FLOOR"


def test_classify_pure_live_yields_clean() -> None:
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 100, "name": "live-1", "created_at": "2026-08-25T12:00:00Z",
         "html_url": "https://gh/live/100"},
        {"id": 101, "name": "live-2", "created_at": "2026-08-25T12:05:00Z",
         "html_url": "https://gh/live/101"},
    ]
    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    out = mod.classify_runs(runs, cutoff)
    assert len(out["ghosts"]) == 0
    assert len(out["live"]) == 2
    assert mod.verdict(0, 2, 0) == "CLEAN"


def test_classify_mixed_with_parse_failure_is_incomplete() -> None:
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 200, "name": "live", "created_at": "2026-08-25T12:00:00Z",
         "html_url": "https://gh/live/200"},
        {"id": 201, "name": "no-date"},  # missing created_at
        {"id": 202, "name": "bad-date", "created_at": "not-a-timestamp"},
    ]
    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    out = mod.classify_runs(runs, cutoff)
    assert len(out["ghosts"]) == 0
    assert len(out["live"]) == 1
    assert len(out["parse_failures"]) == 2
    assert mod.verdict(0, 1, 2) == "INCOMPLETE"


def test_classify_uses_cutoff_inclusive_for_live_bucket() -> None:
    """A run created exactly at midnight on the cutoff is treated as live.

    Defensive against off-by-one floor contamination -- the docs of
    classify_runs call this out explicitly.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [{"id": 300, "name": "edge", "created_at": "2026-08-20T00:00:00Z",
             "html_url": "https://gh/edge/300"}]
    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    out = mod.classify_runs(runs, cutoff)
    assert len(out["ghosts"]) == 0
    assert len(out["live"]) == 1


# ---------------------------------------------------------------------------
# parse_date
# ---------------------------------------------------------------------------

def test_parse_date_rejects_invalid_format() -> None:
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    try:
        mod.parse_date("08/20/2026")
    except mod.InstrumentError as exc:
        assert "invalid date" in str(exc)
    else:
        raise AssertionError("expected InstrumentError for slash format")


# ---------------------------------------------------------------------------
# CLI tests (offline snapshot mode)
# ---------------------------------------------------------------------------

def test_cli_ghost_floor_snapshot_exits_one(tmp_path: Path) -> None:
    runs = [
        {"id": i, "name": f"ghost-{i}", "created_at": f"2026-08-19T03:{i:02d}:00Z",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]
    snapshot = tmp_path / "ghost.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    assert proc.returncode == mod.EXIT_GHOST if False else proc.returncode == 1, (
        f"expected EXIT_GHOST=1, got {proc.returncode}; stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict"] == "STALE_FLOOR"
    assert body["counts"]["ghosts"] == 18
    assert body["counts"]["live"] == 0
    assert body["counts"]["parse_failures"] == 0
    assert body["snapshot_size"] == 18


def test_cli_clean_snapshot_exits_zero(tmp_path: Path) -> None:
    runs = [{"id": 1, "name": "live", "created_at": "2026-08-25T00:00:00Z",
             "html_url": "https://gh/live/1"}]
    snapshot = tmp_path / "clean.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    assert proc.returncode == 0, f"expected EXIT_OK=0, got {proc.returncode}; stderr={proc.stderr}"
    body = json.loads(proc.stdout)
    assert body["verdict"] == "CLEAN"


def test_cli_envelope_snapshot_is_unwrapped(tmp_path: Path) -> None:
    """A `{snapshot: {workflow_runs: [...]}}` envelope is accepted and unwrapped."""
    runs = [{"id": 9, "name": "live", "created_at": "2026-08-25T00:00:00Z",
             "html_url": "https://gh/live/9"}]
    snapshot = tmp_path / "env.json"
    snapshot.write_text(_make_snapshot(runs, envelope=True), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    assert proc.returncode == 0
    body = json.loads(proc.stdout)
    assert body["counts"]["total"] == 1


def test_cli_writes_output_file_when_flag_given(tmp_path: Path) -> None:
    runs = [{"id": 1, "name": "live", "created_at": "2026-08-25T00:00:00Z",
             "html_url": "https://gh/live/1"}]
    snapshot = tmp_path / "in.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    out = tmp_path / "out.json"
    proc = _run("--input", str(snapshot), "--output", str(out))
    assert proc.returncode == 0
    assert out.exists()
    body = json.loads(out.read_text(encoding="utf-8"))
    assert body["verdict"] == "CLEAN"


def test_cli_parse_failure_exits_two(tmp_path: Path) -> None:
    runs = [{"id": 1, "name": "no-date"}]
    snapshot = tmp_path / "broken.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    assert proc.returncode == 2, f"expected EXIT_BROKEN=2, got {proc.returncode}"
    assert "BROKEN INSTRUMENT" in proc.stderr


def test_cli_repo_without_input_rejects(tmp_path: Path) -> None:
    """The --repo/--input group is required, so the parser rejects both-empty."""
    proc = _run()
    assert proc.returncode != 0
    assert "one of the arguments" in proc.stderr or "required" in proc.stderr


# ---------------------------------------------------------------------------
# #18215: pr-closed ghost class, two-incident steady state, replay fidelity
# ---------------------------------------------------------------------------


def test_18215_classify_pr_closed_ghost_class() -> None:
    """A post-cutoff pull_request run whose PR is closed is a permanent ghost.

    The measured incident: PR #15946 (wt/vibe-g2-quantconnect) closed
    2026-09-13T18:05Z while 35 of its runs awaited admission -- the API
    reports them queued forever and refuses to cancel a run "that has not
    been queued yet". An open PR (or a missing one) stays live: an open PR
    can still be admitted, so a wedged open-PR run must surface as a live
    queue that never drains (the 2026-08-19 detection shape).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    runs = [
        {"id": 1, "name": "closed-pr-run", "created_at": "2026-09-13T09:10:00Z",
         "event": "pull_request", "head_branch": "wt/vibe-g2-quantconnect"},
        {"id": 2, "name": "open-pr-run", "created_at": "2026-09-13T09:10:00Z",
         "event": "pull_request", "head_branch": "feature/still-open"},
        {"id": 3, "name": "no-pr-run", "created_at": "2026-09-13T09:10:00Z",
         "event": "push", "head_branch": "wt/stray"},
    ]
    states = {"wt/vibe-g2-quantconnect": "closed", "feature/still-open": "open",
              "wt/stray": "missing"}
    out = mod.classify_runs(runs, cutoff, states)
    assert [g["reason"] for g in out["ghosts"]] == ["pr-closed"]
    assert out["ghosts"][0]["id"] == 1
    assert {entry["id"] for entry in out["live"]} == {2, 3}
    # Entries carry the classification context for replay and audit.
    assert out["ghosts"][0]["event"] == "pull_request"
    assert out["ghosts"][0]["head_branch"] == "wt/vibe-g2-quantconnect"


def test_18215_classify_without_pr_states_keeps_post_cutoff_live() -> None:
    """Control: no pr_states passed (snapshot replay) -> cutoff-only split.

    A raw-shape replay is offline by design -- it has no PR-state channel,
    so a pr-closed run created after the cutoff replays as live. The prior-
    analysis replay (which carries `reason`) is the fidelity-preserving
    path, pinned by its own test below.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    runs = [{"id": 1, "name": "would-be-pr-closed", "created_at": "2026-09-13T09:10:00Z",
             "event": "pull_request", "head_branch": "wt/vibe-g2-quantconnect"}]
    out = mod.classify_runs(runs, cutoff)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1


def test_20249_classify_scheduled_orphan_ghost_class() -> None:
    """A no-PR-event run queued past SCHEDULED_ORPHAN_HOURS is a ghost.

    The measured shape (issue #20249): 4 "Linux runner starvation advisory"
    runs created 2026-10-07 15:08-15:11Z stayed queued across 4 consecutive
    daily snapshots (~12 days), while a 5th run of the same workflow drained
    on its own -- so the class must be structural (event set + age), never an
    ID set. The live API measures the event as `workflow_run` (not
    `schedule`; the workflow name misleads), so both are covered. Non-
    regression: a young run of that kind stays live, and a non-PR event
    outside the set (`push`) of the same age stays live too.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    now = dt.datetime(2026, 10, 20, 12, 0, tzinfo=dt.timezone.utc)
    runs = [
        {"id": 1, "name": "starvation-advisory-old",
         "created_at": "2026-10-07T15:08:59Z", "event": "schedule",
         "head_branch": "main"},
        {"id": 2, "name": "starvation-advisory-fresh",
         "created_at": "2026-10-19T15:08:59Z", "event": "schedule",
         "head_branch": "main"},
        {"id": 3, "name": "old-push-run",
         "created_at": "2026-10-07T15:08:59Z", "event": "push",
         "head_branch": "main"},
        {"id": 4, "name": "starvation-advisory-workflow-run",
         "created_at": "2026-10-07T15:09:12Z", "event": "workflow_run",
         "head_branch": "main"},
    ]
    out = mod.classify_runs(runs, cutoff, now=now)
    assert [g["reason"] for g in out["ghosts"]] == ["scheduled-orphan",
                                                    "scheduled-orphan"]
    assert [g["id"] for g in out["ghosts"]] == [1, 4]
    assert {entry["id"] for entry in out["live"]} == {2, 3}


def test_20249_classify_without_now_keeps_scheduled_live() -> None:
    """Control: no `now` passed (raw snapshot replay) -> scheduled stays live.

    Mirrors the pr-closed control: an offline replay has no reference
    instant, so the age class cannot be derived. The prior-analysis replay
    (`_ghost_reason`) is the fidelity-preserving path.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    runs = [{"id": 1, "name": "would-be-scheduled-orphan",
             "created_at": "2026-10-07T15:08:59Z", "event": "schedule",
             "head_branch": "main"}]
    out = mod.classify_runs(runs, cutoff)
    assert out["ghosts"] == []
    assert len(out["live"]) == 1


def test_20249_cli_replay_without_now_keeps_scheduled_live(tmp_path: Path) -> None:
    """#20249 review -- the CLI replay path, not just classify_runs.

    main() used to resolve `now` unconditionally (wall clock) and pass it
    to classify_runs on every path, `--input` included: replaying the same
    prior-analysis snapshot at D+0 and at D+10 rendered different verdicts
    once a scheduled/workflow_run live entry crossed SCHEDULED_ORPHAN_HOURS.
    The fix keeps the classification instant None on a replay without an
    explicit --now, so the verdict survives replay unchanged (#13966).
    """
    analysis = {
        "cutoff": "2026-08-20",
        "verdict": "CLEAN",
        "counts": {"total": 1, "ghosts": 0, "live": 1, "parse_failures": 0},
        "snapshot_size": 1,
        "ghosts": [],
        "live": [
            {"id": 1, "name": "starvation-advisory",
             "created_at": "2026-10-07T15:08:59Z", "event": "workflow_run",
             "head_branch": "main", "html_url": "https://gh/live/1"},
        ],
        "parse_failures": [],
    }
    snapshot = tmp_path / "replay.json"
    snapshot.write_text(json.dumps(analysis), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    # created_at is fixed and already > 168 h old at any wall clock after
    # 2026-10-14: with a wall-clock classification instant this flips to
    # scheduled-orphan -> STALE_FLOOR / exit 1. The frozen replay stays
    # CLEAN / exit 0.
    assert proc.returncode == 0, (
        f"expected EXIT_OK=0 (CLEAN), got {proc.returncode}; stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict"] == "CLEAN"
    assert body["counts"]["live"] == 1
    assert body["counts"]["ghosts"] == 0


def test_18215_classify_replayed_reason_is_authoritative() -> None:
    """A synthesized ghost entry with `_ghost_reason` replays as that class.

    Without this, a pr-closed ghost created after the cutoff would replay
    as live and flip the verdict class -- the exact replay-fidelity failure
    #13966 fixed for parse_failures, reborn for ghost classes.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    runs = [{"id": 1, "name": "replayed", "created_at": "2026-09-13T09:10:00Z",
             "event": "pull_request", "head_branch": "wt/vibe-g2-quantconnect",
             "_ghost_reason": "pr-closed"}]
    out = mod.classify_runs(runs, cutoff)
    assert [g["reason"] for g in out["ghosts"]] == ["pr-closed"]
    assert out["live"] == []


def test_18215_fetch_pr_states_closed_open_missing(monkeypatch) -> None:
    """fetch_pr_states maps each distinct branch to open/closed/missing.

    One `gh api pulls?head=` call per distinct branch, via the shared
    transport; a non-list payload is an InstrumentError (fail loud, never
    guess a state that would misclassify a live run as ghost).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    calls: list[str] = []

    class _Proc:
        def __init__(self, payload):
            self.returncode, self.stdout, self.stderr = 0, json.dumps(payload), ""

    def fake_run(cmd, **kwargs):
        endpoint = cmd[-1]
        calls.append(endpoint)
        if "wt/closed-branch" in endpoint:
            return _Proc([{"state": "closed"}])
        if "wt/open-branch" in endpoint:
            return _Proc([{"state": "open"}])
        if "wt/gone-branch" in endpoint:
            return _Proc([])
        return _Proc({"unexpected": "dict"})

    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    states = mod.fetch_pr_states(
        "jsboige/CoursIA",
        ["wt/open-branch", "wt/closed-branch", "wt/gone-branch", "wt/closed-branch"],
    )
    assert states == {"wt/closed-branch": "closed", "wt/open-branch": "open",
                      "wt/gone-branch": "missing"}
    # Deduplicated: one call per DISTINCT branch.
    assert len(calls) == 3
    assert all("head=jsboige:" in c for c in calls)
    # Non-list payload -> broken instrument, not a silent guess.
    try:
        mod.fetch_pr_states("jsboige/CoursIA", ["wt/bad"])
    except mod.InstrumentError:
        pass
    else:
        raise AssertionError("expected InstrumentError on non-list pulls payload")


def test_18215_two_incident_steady_state_is_stale_floor() -> None:
    """Ghost COUNT carries no signal since #18215 -- classes do.

    The floor grew from 18 (pre-cutoff, #13579) to 55 when the pr-closed
    class absorbed the 37 runs stranded by PR #15946 (#18215), and any
    future closed-PR wave grows it further. What must stay sharp is: an
    empty live queue with explained ghosts is steady state (STALE_FLOOR /
    watch OK), and any live queue coexisting with ghosts is drift.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    # Historical floor alone, queue empty.
    assert mod.verdict(18, 0, 0) == "STALE_FLOOR"
    # Two-incident floor (18 pre-cutoff + 37 pr-closed), queue empty.
    assert mod.verdict(55, 0, 0) == "STALE_FLOOR"
    # A different repo's smaller explained floor is steady state too.
    assert mod.verdict(5, 0, 0) == "STALE_FLOOR"
    # Ghosts WITH a live queue -> drift, whatever the floor size.
    assert mod.verdict(18, 1, 0) == "GHOST_RUNS_DETECTED"
    assert mod.verdict(55, 31, 0) == "GHOST_RUNS_DETECTED"
    # The watch collapses the steady states to OK and the drifts to DRIFT.
    assert mod.watch_verdict(55, 0, 0) == "OK"
    assert mod.watch_verdict(55, 1, 0) == "DRIFT"


def test_13966_load_snapshot_returns_tuple_with_parse_failures_preserved() -> None:
    """#13966 follow-up 3 -- load_snapshot returns (runs, preserved_pf).

    A prior analysis output (the shape written by --output) carries a
    `parse_failures` bucket that cannot be re-derived from the synthesized
    runs. The new signature preserves it so replay reproduces the verdict.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    analysis = {
        "cutoff": "2026-08-20",
        "verdict": "INCOMPLETE",
        "counts": {"total": 3, "ghosts": 0, "live": 1, "parse_failures": 2},
        "snapshot_size": 3,
        "ghosts": [],
        "live": [
            {"id": 200, "name": "live", "created_at": "2026-08-25T12:00:00Z",
             "html_url": "https://gh/live/200"},
        ],
        "parse_failures": [
            {"id": 201, "reason": "missing created_at"},
            {"id": 202, "reason": "bad created_at 'not-a-timestamp'"},
        ],
    }
    tmp = SCRIPT.parent / "_tmp_13966_analysis.json"
    try:
        tmp.write_text(json.dumps(analysis), encoding="utf-8")
        runs, preserved_pf = mod.load_snapshot(tmp)
        # The 1 live run is synthesized into the runs list
        assert len(runs) == 1
        assert runs[0]["id"] == 200
        # The 2 parse_failures are preserved verbatim
        assert len(preserved_pf) == 2
        assert preserved_pf[0]["id"] == 201
        assert preserved_pf[1]["id"] == 202
    finally:
        if tmp.exists():
            tmp.unlink()


def test_13966_replay_of_incomplete_snapshot_keeps_incomplete_verdict(tmp_path: Path) -> None:
    """#13966 follow-up 3 -- replaying an INCOMPLETE snapshot must stay INCOMPLETE.

    Before this fix, `load_snapshot` synthesized only ghosts + live, dropping
    parse_failures. The replayed verdict then computed as `CLEAN` or
    `GHOST_RUNS_DETECTED` -- the verdict CLASS changed across replay, which
    defeats the purpose of replaying a snapshot. The fix preserves the
    parse_failures bucket, so the replayed verdict matches the original.
    """
    analysis = {
        "cutoff": "2026-08-20",
        "verdict": "INCOMPLETE",
        "counts": {"total": 3, "ghosts": 0, "live": 1, "parse_failures": 2},
        "snapshot_size": 3,
        "ghosts": [],
        "live": [
            {"id": 200, "name": "live", "created_at": "2026-08-25T12:00:00Z",
             "html_url": "https://gh/live/200"},
        ],
        "parse_failures": [
            {"id": 201, "reason": "missing created_at"},
            {"id": 202, "reason": "bad created_at 'not-a-timestamp'"},
        ],
    }
    snapshot = tmp_path / "incomplete.json"
    snapshot.write_text(json.dumps(analysis), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    # INCOMPLETE -> EXIT_BROKEN = 2 (per main() / verdict() mapping)
    assert proc.returncode == 2, (
        f"expected EXIT_BROKEN=2 (INCOMPLETE), got {proc.returncode}; "
        f"stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict"] == "INCOMPLETE"
    assert body["counts"]["parse_failures"] == 2


def test_13966_replay_of_stale_floor_snapshot_keeps_stale_floor(tmp_path: Path) -> None:
    """#13966 follow-up 3 (control positive) -- replay of STALE_FLOOR still works.

    Sanity check: the prior behavior on a clean STALE_FLOOR snapshot
    (no parse_failures) is preserved by the fix.
    """
    analysis = {
        "cutoff": "2026-08-20",
        "verdict": "STALE_FLOOR",
        "counts": {"total": 18, "ghosts": 18, "live": 0, "parse_failures": 0},
        "snapshot_size": 18,
        "ghosts": [
            {"id": i, "name": f"ghost-{i}",
             "created_at": f"2026-08-19T03:{i:02d}:00Z",
             "html_url": f"https://gh/ghost/{i}"}
            for i in range(18)
        ],
        "live": [],
        "parse_failures": [],
    }
    snapshot = tmp_path / "stale.json"
    snapshot.write_text(json.dumps(analysis), encoding="utf-8")
    proc = _run("--input", str(snapshot))
    assert proc.returncode == 1, f"expected EXIT_GHOST=1, got {proc.returncode}"
    body = json.loads(proc.stdout)
    assert body["verdict"] == "STALE_FLOOR"
    assert body["counts"]["ghosts"] == 18


def test_13966_load_snapshot_raw_shape_returns_empty_preserved(tmp_path: Path) -> None:
    """#13966 follow-up 3 (control) -- raw snapshot shape returns [] preserved.

    A raw snapshot (list of runs, {workflow_runs: [...]}, or envelope) does
    not have a pre-classified `parse_failures` bucket; `classify_runs`
    derives them from the runs. `load_snapshot` must return an empty
    preserved list so the caller does not double-count.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    raw_list = [{"id": 1, "name": "r1", "created_at": "2026-08-25T00:00:00Z",
                 "html_url": "https://gh/r/1"}]
    snapshot = tmp_path / "raw.json"
    snapshot.write_text(json.dumps(raw_list), encoding="utf-8")
    runs, preserved = mod.load_snapshot(snapshot)
    assert len(runs) == 1
    assert preserved == []


# ---------------------------------------------------------------------------
# watch_verdict / --watch CLI  (#14367 guard anti-derive)
# ---------------------------------------------------------------------------

def test_watch_verdict_clean_collapses_to_ok() -> None:
    """No ghosts at all -> watch verdict OK (matches measurement CLEAN)."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.watch_verdict(0, 5, 0) == "OK"
    assert mod.watch_verdict(0, 0, 0) == "OK"


def test_watch_verdict_stale_floor_collapses_to_ok() -> None:
    """The historical 18 ghosts + 0 live -> watch verdict OK (steady state).

    This is the routine CoursIA signature: the 18 ghosts of 2026-08-19 are
    unpurgeable, but the queue is otherwise empty. The watch should NOT
    fire an alert on this shape -- only on genuine drift.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.watch_verdict(18, 0, 0) == "OK"


def test_watch_verdict_count_drift_with_empty_queue_is_ok() -> None:
    """Ghost count drift with an empty live queue -> watch verdict OK (#18215).

    Before #18215 the watch fired DRIFT whenever the ghost count left the
    pinned 18. That pinned the SECOND incident (37 pr-closed runs) into a
    permanent false alert: every closed-PR wave grows the explained floor
    by construction. The count is no longer a signal -- an empty live queue
    is, whatever the floor size.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.watch_verdict(19, 0, 0) == "OK"
    assert mod.watch_verdict(55, 0, 0) == "OK"


def test_watch_verdict_drift_on_live_activity() -> None:
    """18 ghosts + live activity -> watch verdict DRIFT.

    The historical floor is 18 ghosts with 0 live. Live activity (jobs in
    the queue) means the runner pool is being asked to do work -- this is
    the actionable signal even if the floor count is unchanged.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.watch_verdict(18, 1, 0) == "DRIFT"


def test_watch_verdict_incomplete_collapses_to_broken() -> None:
    """Parse failures -> watch verdict BROKEN (instrument cannot conclude).

    The watch must not silently collapse INCOMPLETE to DRIFT: a broken
    instrument and a real drift require different responses (redeploy vs
    investigate).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.watch_verdict(0, 0, 1) == "BROKEN"
    assert mod.watch_verdict(18, 0, 3) == "BROKEN"


def test_cli_watch_stale_floor_exits_zero(tmp_path: Path) -> None:
    """--watch on the steady-state CoursIA shape exits 0 (no alert)."""
    runs = [
        {"id": i, "name": f"ghost-{i}", "created_at": f"2026-08-19T03:{i:02d}:00Z",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]
    snapshot = tmp_path / "ghost.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--watch", "--input", str(snapshot))
    assert proc.returncode == 0, (
        f"expected watch OK=0 on STALE_FLOOR, got {proc.returncode}; "
        f"stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    assert body["verdict_measurement"] == "STALE_FLOOR"


def test_cli_watch_drift_exits_one(tmp_path: Path) -> None:
    """--watch on ghosts coexisting with a STALE live run exits 1 (alert).

    Since #18215 the alert condition is the live queue, not a count drift:
    a queued run that belongs to no ghost class (here a post-cutoff run on
    an open PR) sits in live and pins the watch at DRIFT until it drains
    or gets classified -- the shape that caught the 2026-08-19 class.
    Since #18131 (union avec #18215), only the STALE slice of live alarms:
    the run is aged 3+ days so it clears --stale-hours (24h) -- a fresh
    backlog of a saturated pool stays OK (cf test_cli_watch_fresh_backlog_ok).
    """
    runs = [
        {"id": i, "name": f"ghost-{i}", "created_at": f"2026-08-19T03:{i:02d}:00Z",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]
    runs.append({"id": 99, "name": "stuck-open-pr", "created_at": "2026-09-25T04:15:00Z",
                 "html_url": "https://gh/live/99", "event": "pull_request",
                 "head_branch": "feature/stuck"})
    snapshot = tmp_path / "drift.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--watch", "--input", str(snapshot))
    assert proc.returncode == 1, (
        f"expected watch DRIFT=1, got {proc.returncode}; stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "DRIFT"
    assert body["verdict_measurement"] == "GHOST_RUNS_DETECTED"
    assert body["counts"]["live"] == 1
    assert body["counts"]["stale_live"] == 1
    assert body["counts"]["fresh_live"] == 0


def test_cli_watch_fresh_backlog_ok(tmp_path: Path) -> None:
    """--watch on a FRESH live backlog (saturated pool) stays OK (#18131 x #18215).

    The union semantics: a live run younger than --stale-hours is ordinary
    backlog, not drift -- it must not alarm even with a ghost floor present.
    This pins the #18131 behavior the #18215 pr-closed merge keeps intact.
    """
    runs = [
        {"id": i, "name": f"ghost-{i}", "created_at": f"2026-08-19T03:{i:02d}:00Z",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]
    runs.append({"id": 98, "name": "fresh-backlog", "created_at": "2026-09-28T14:15:00Z",
                 "html_url": "https://gh/live/98", "event": "pull_request",
                 "head_branch": "feature/busy-pool"})
    snapshot = tmp_path / "fresh.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--watch", "--input", str(snapshot), "--now", "2026-09-28T16:30:00Z")
    assert proc.returncode == 0, (
        f"expected watch OK=0, got {proc.returncode}; stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    assert body["counts"]["live"] == 1
    assert body["counts"]["stale_live"] == 0
    assert body["counts"]["fresh_live"] == 1


def test_cli_watch_two_incident_floor_replay_exits_zero(tmp_path: Path) -> None:
    """--watch on the two-incident steady state (prior-analysis replay) exits 0.

    The replay path that must NOT flip verdict class (#13966 fidelity,
    extended to ghost reasons in #18215): a prior output's ghosts carry
    their `reason`, the synthesized entries replay through `_ghost_reason`,
    and the 55-ghost 0-live shape stays STALE_FLOOR/OK even though 37 of
    those ghosts were created AFTER the cutoff.
    """
    analysis = {
        "cutoff": "2026-08-20",
        "verdict": "STALE_FLOOR",
        "counts": {"total": 55, "ghosts": 55, "live": 0, "parse_failures": 0},
        "snapshot_size": 55,
        "ghosts": (
            [{"id": i, "name": f"corruption-{i}",
              "created_at": f"2026-08-19T03:{i:02d}:00Z",
              "html_url": f"https://gh/ghost/{i}", "reason": "pre-cutoff"}
             for i in range(18)]
            + [{"id": 400 + i, "name": f"limbo-{i}",
                "created_at": f"2026-09-13T09:{i:02d}:00Z",
                "html_url": f"https://gh/limbo/{i}", "reason": "pr-closed",
                "event": "pull_request", "head_branch": "wt/vibe-g2-quantconnect"}
               for i in range(37)]
        ),
        "live": [],
        "parse_failures": [],
    }
    snapshot = tmp_path / "twofloor.json"
    snapshot.write_text(json.dumps(analysis), encoding="utf-8")
    proc = _run("--watch", "--input", str(snapshot))
    assert proc.returncode == 0, (
        f"expected watch OK=0 on two-incident STALE_FLOOR, got {proc.returncode}; "
        f"stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    assert body["verdict_measurement"] == "STALE_FLOOR"
    assert body["counts"]["ghosts"] == 55
    assert body["counts"]["live"] == 0


def test_cli_watch_broken_exits_two(tmp_path: Path) -> None:
    """--watch on a parse failure exits 2 (broken instrument, do not alert).

    Without the BROKEN collapse, the watch would fire DRIFT alerts on
    transient API hiccups -- alert fatigue is the failure mode the
    three-bucket split exists to prevent.
    """
    runs = [{"id": 1, "name": "no-date"}]  # missing created_at
    snapshot = tmp_path / "broken.json"
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    proc = _run("--watch", "--input", str(snapshot))
    assert proc.returncode == 2, (
        f"expected watch BROKEN=2, got {proc.returncode}; stderr={proc.stderr}"
    )
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "BROKEN"


# ---------------------------------------------------------------------------
# #18131 -- second incident (2026-09-13 zombies) recognised by identity, and
# fresh backlog of a saturated pool no longer counted as drift.
# ---------------------------------------------------------------------------

_NOW = "2026-09-27T21:30:00Z"


def _floor_runs() -> list[dict]:
    """The 18 historical ghosts of 2026-08-19 (before the cutoff)."""
    return [
        {"id": 900 + i, "name": f"ghost-{i}", "created_at": f"2026-08-19T03:{i:02d}:00Z",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]


def _known_zombie_runs() -> list[dict]:
    import importlib.util
    spec = importlib.util.spec_from_file_location("gh_queue_health", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return [
        {"id": rid, "name": "zombie-13-09", "created_at": "2026-09-13T08:50:00Z",
         "html_url": f"https://gh/zombie/{rid}"}
        for rid in sorted(mod.KNOWN_ZOMBIE_RUN_IDS)
    ]


def _watch(
    tmp_path: Path, runs: list[dict], name: str, now: str = _NOW,
) -> subprocess.CompletedProcess:
    snapshot = tmp_path / name
    snapshot.write_text(_make_snapshot(runs), encoding="utf-8")
    return _run("--watch", "--input", str(snapshot), "--now", now)


def test_18131_known_zombie_set_is_the_measured_incident() -> None:
    """The set holds exactly the 37 run IDs measured on 2026-09-27."""
    runs = _known_zombie_runs()
    assert len(runs) == 37
    assert 34749036117 in {r["id"] for r in runs}  # cancel and force-cancel -> 409


def test_18131_floor_plus_known_zombies_is_ok(tmp_path: Path) -> None:
    """Negative control: the 18 ghosts + the 37 known zombies = steady state."""
    proc = _watch(tmp_path, _floor_runs() + _known_zombie_runs(), "known.json")
    assert proc.returncode == 0, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    # the measurement verdict is unchanged: it still sees 37 live runs
    assert body["verdict_measurement"] == "GHOST_RUNS_DETECTED"
    assert body["counts"]["known_zombies"] == 37
    assert body["counts"]["stale_live"] == 0


def test_18131_fresh_backlog_is_ok(tmp_path: Path) -> None:
    """Negative control: a saturated pool's recent queue is backlog, not drift."""
    fresh = [
        {"id": 5000 + i, "name": f"fresh-{i}", "created_at": "2026-09-27T21:20:00Z",
         "html_url": f"https://gh/fresh/{i}"}
        for i in range(259)  # the 2026-09-25 alert counted 259 live
    ]
    proc = _watch(tmp_path, _floor_runs() + _known_zombie_runs() + fresh, "fresh.json")
    assert proc.returncode == 0, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    assert body["counts"]["fresh_live"] == 259


def test_18131_unknown_stale_run_is_drift(tmp_path: Path) -> None:
    """Positive control: an unknown run queued past the threshold is a new zombie."""
    stale = [{"id": 7777, "name": "new-zombie", "created_at": "2026-09-25T10:00:00Z",
              "html_url": "https://gh/new/7777"}]
    proc = _watch(tmp_path, _floor_runs() + _known_zombie_runs() + stale, "stale.json")
    assert proc.returncode == 1, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "DRIFT"
    assert [r["id"] for r in body["stale_live"]] == [7777]


def test_18131_stale_threshold_is_configurable(tmp_path: Path) -> None:
    """The same run is backlog under a wider threshold."""
    run = [{"id": 7778, "name": "slow", "created_at": "2026-09-27T09:30:00Z",
            "html_url": "https://gh/slow/7778"}]  # 12 h before _NOW
    snapshot = tmp_path / "slow.json"
    snapshot.write_text(_make_snapshot(_floor_runs() + run), encoding="utf-8")
    tight = _run("--watch", "--input", str(snapshot), "--now", _NOW, "--stale-hours", "6")
    wide = _run("--watch", "--input", str(snapshot), "--now", _NOW, "--stale-hours", "24")
    assert tight.returncode == 1 and wide.returncode == 0, tight.stdout + wide.stdout


def test_18131_invalid_now_is_broken(tmp_path: Path) -> None:
    """A malformed reference time is an instrument failure, never a verdict."""
    snapshot = tmp_path / "now.json"
    snapshot.write_text(_make_snapshot(_floor_runs()), encoding="utf-8")
    proc = _run("--watch", "--input", str(snapshot), "--now", "yesterday")
    assert proc.returncode == 2, proc.stdout + proc.stderr


# ---------------------------------------------------------------------------
# #26357 -- third admission incident (the 2026-11-11 stock) recognised by
# identity. `--watch` never pays the per-run probe of the no-job class, so a
# dead stock outside any pull request stayed in `stale_live` and the watch
# reported DRIFT every day.
# ---------------------------------------------------------------------------

_NOW_1111 = "2026-11-26T07:15:00Z"


def _limbo_runs() -> list[dict]:
    """The 2026-11-11 stock as the watch reads it: queued, job list unprobed."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("gh_queue_health", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return [
        {"id": rid, "name": "limbo-11-11", "created_at": "2026-11-11T20:45:00Z",
         "event": "issue_comment", "head_branch": "main",
         "html_url": f"https://gh/limbo/{rid}"}
        for rid in sorted(mod.LIMBO_2026_11_11_RUN_IDS)
    ]


def test_26357_limbo_set_is_the_measured_incident() -> None:
    """The set holds exactly the 82 run IDs probed job-less on 2026-11-26."""
    runs = _limbo_runs()
    assert len(runs) == 82
    ids = {r["id"] for r in runs}
    assert 43096520914 in ids and 43098738366 in ids  # first and last of the evening
    # one stock per incident: the two identity sets never overlap
    assert not ids & {r["id"] for r in _known_zombie_runs()}


def test_26357_explained_stocks_no_longer_alarms(tmp_path: Path) -> None:
    """Negative control: the ghost floor + the three explained stocks = steady state."""
    fresh = [
        {"id": 43150000000 + i, "name": f"fresh-{i}", "created_at": "2026-11-26T07:12:00Z",
         "event": "push", "head_branch": "main", "html_url": f"https://gh/fresh/{i}"}
        for i in range(3)
    ]
    runs = _floor_runs() + _known_zombie_runs() + _limbo_runs() + fresh
    proc = _watch(tmp_path, runs, "limbo.json", now=_NOW_1111)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    # the measurement verdict is unchanged: it still sees the two live stocks
    assert body["verdict_measurement"] == "GHOST_RUNS_DETECTED"
    assert body["counts"]["known_zombies"] == 37 + 82
    assert body["counts"]["stale_live"] == 0
    # recognition touches the 82 IDs and nothing else: the backlog stays fresh
    assert body["counts"]["fresh_live"] == 3
    assert body["counts"]["live"] == 37 + 82 + 3


def test_26357_job_less_sibling_outside_the_set_still_alarms(tmp_path: Path) -> None:
    """Positive control: recognition is by identity, never by shape.

    A run created the same evening, same event, same branch, but outside the
    set is a candidate NEW zombie: the watch alarms on it as before.
    """
    sibling = [{"id": 43098738399, "name": "limbo-sibling",
                "created_at": "2026-11-11T20:50:00Z", "event": "issue_comment",
                "head_branch": "main", "html_url": "https://gh/limbo/sibling"}]
    runs = _floor_runs() + _known_zombie_runs() + _limbo_runs() + sibling
    proc = _watch(tmp_path, runs, "sibling.json", now=_NOW_1111)
    assert proc.returncode == 1, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "DRIFT"
    assert [r["id"] for r in body["stale_live"]] == [43098738399]
    assert body["counts"]["known_zombies"] == 37 + 82


def test_26357_prior_analysis_replay_keeps_the_verdict(tmp_path: Path) -> None:
    """Replaying the watch's own output (no `jobs` field, no PR) gives the same answer."""
    first = _watch(tmp_path, _floor_runs() + _limbo_runs(), "first.json", now=_NOW_1111)
    assert first.returncode == 0, first.stdout + first.stderr
    replay = tmp_path / "replay.json"
    replay.write_text(first.stdout, encoding="utf-8")
    proc = _run("--watch", "--input", str(replay), "--now", _NOW_1111)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    assert body["counts"]["known_zombies"] == 82


def test_26357_replay_without_now_keeps_the_stock_known(tmp_path: Path) -> None:
    """The scheduled watch passes no `--now`: ages run against the wall clock.

    Identity does not depend on the clock, so the stock stays explained
    whatever day the replay runs. A run outside the set, created 30 h before
    the clock and so stale on any execution day, still alarms.
    """
    stocks = _floor_runs() + _known_zombie_runs() + _limbo_runs()
    snapshot = tmp_path / "wall.json"
    snapshot.write_text(_make_snapshot(stocks), encoding="utf-8")
    ok = _run("--watch", "--input", str(snapshot))
    assert ok.returncode == 0, ok.stdout + ok.stderr
    assert json.loads(ok.stdout)["counts"]["known_zombies"] == 37 + 82

    created = (
        dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=30)
    ).strftime("%Y-%m-%dT%H:%M:%SZ")
    new_zombie = [
        {"id": 43098738400, "name": "new-zombie", "created_at": created,
         "event": "issue_comment", "head_branch": "main",
         "html_url": "https://gh/limbo/new"},
    ]
    snapshot.write_text(_make_snapshot(stocks + new_zombie), encoding="utf-8")
    alarm = _run("--watch", "--input", str(snapshot))
    assert alarm.returncode == 1, alarm.stdout + alarm.stderr
    body = json.loads(alarm.stdout)
    assert body["verdict_watch"] == "DRIFT"
    assert [r["id"] for r in body["stale_live"]] == [43098738400]


# ---------------------------------------------------------------------------
# #26357 -- fourth admission incident (the 2026-12-07 stock) recognised by
# identity, each run registered WITH the workflow it belongs to. Measured on
# 2026-12-24: 29 runs created between 19:12Z and 19:29Z, all `queued` with an
# EMPTY `jobs` list (29 on 29) -- never admitted to a runner, hence no
# check-run and no cancellation. Five of them sit on `main` and had no
# structural class: they kept the watch in DRIFT every day.
# ---------------------------------------------------------------------------

_NOW_1207 = "2026-12-24T01:40:00Z"


def _limbo_1207_runs() -> list[dict]:
    """The 2026-12-07 stock as the watch reads it: queued, job list unprobed."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("gh_queue_health", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return [
        {"id": rid, "name": "limbo-12-07", "created_at": "2026-12-07T19:22:00Z",
         "event": "push", "head_branch": "main",
         "html_url": f"https://gh/limbo/{rid}"}
        for rid in sorted(mod.LIMBO_2026_12_07_RUN_IDS)
    ]


def test_26357_stock_1207_is_the_measured_incident() -> None:
    """The set holds exactly the 29 run IDs probed job-less on 2026-12-24."""
    runs = _limbo_1207_runs()
    assert len(runs) == 29
    ids = {r["id"] for r in runs}
    assert 47900732027 in ids and 47900240257 in ids  # the two ends of the evening
    # one stock per incident: the identity sets never overlap
    assert not ids & {r["id"] for r in _known_zombie_runs()}
    assert not ids & {r["id"] for r in _limbo_runs()}


def test_26357_stock_1207_carries_its_workflow() -> None:
    """Each registered run names the workflow it belongs to (its 'test')."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("gh_queue_health", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert len(mod.LIMBO_2026_12_07_RUNS) == 29
    assert mod.LIMBO_2026_12_07_RUN_IDS == frozenset(mod.LIMBO_2026_12_07_RUNS)
    for rid, workflow in mod.LIMBO_2026_12_07_RUNS.items():
        assert workflow.strip(), rid
        assert ".github/workflows/" in workflow, (rid, workflow)


def test_26357_stock_1207_no_longer_alarms(tmp_path: Path) -> None:
    """Negative control: the ghost floor + the four explained stocks = steady state."""
    fresh = [
        {"id": 51480000000 + i, "name": f"fresh-{i}", "created_at": "2026-12-24T01:35:00Z",
         "event": "push", "head_branch": "main", "html_url": f"https://gh/fresh/{i}"}
        for i in range(9)
    ]
    runs = (
        _floor_runs() + _known_zombie_runs() + _limbo_runs()
        + _limbo_1207_runs() + fresh
    )
    proc = _watch(tmp_path, runs, "limbo-1207.json", now=_NOW_1207)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "OK"
    # the measurement verdict is unchanged: it still sees the four live stocks
    assert body["verdict_measurement"] == "GHOST_RUNS_DETECTED"
    assert body["counts"]["known_zombies"] == 37 + 82 + 29
    assert body["counts"]["stale_live"] == 0
    assert body["counts"]["fresh_live"] == 9


def test_26357_sibling_outside_the_stock_1207_still_alarms(tmp_path: Path) -> None:
    """Positive control: recognition is by identity, never by shape.

    A run created the same evening, same event, same branch, but outside the
    set is a candidate NEW zombie: the watch alarms on it as before.
    """
    sibling = [{"id": 47900240299, "name": "limbo-sibling",
                "created_at": "2026-12-07T19:22:00Z", "event": "push",
                "head_branch": "main", "html_url": "https://gh/limbo/sibling"}]
    runs = (
        _floor_runs() + _known_zombie_runs() + _limbo_runs()
        + _limbo_1207_runs() + sibling
    )
    proc = _watch(tmp_path, runs, "sibling-1207.json", now=_NOW_1207)
    assert proc.returncode == 1, proc.stdout + proc.stderr
    body = json.loads(proc.stdout)
    assert body["verdict_watch"] == "DRIFT"
    assert [r["id"] for r in body["stale_live"]] == [47900240299]
    assert body["counts"]["known_zombies"] == 37 + 82 + 29


def test_26357_stock_1207_is_recognised_without_a_clock(tmp_path: Path) -> None:
    """The scheduled watch passes no `--now`: identity must not depend on it.

    The stock stays explained whatever day the replay runs, while a run
    outside the set, aged past the threshold, still alarms.
    """
    stocks = _floor_runs() + _known_zombie_runs() + _limbo_runs() + _limbo_1207_runs()
    snapshot = tmp_path / "wall-1207.json"
    snapshot.write_text(_make_snapshot(stocks), encoding="utf-8")
    ok = _run("--watch", "--input", str(snapshot))
    assert ok.returncode == 0, ok.stdout + ok.stderr
    assert json.loads(ok.stdout)["counts"]["known_zombies"] == 37 + 82 + 29


# ---------------------------------------------------------------------------
# #17397 -- stale-runs-on ghost class. A run was queued against a workflow
# that requested runners X; main HEAD now requests Y. The API will never
# admit the run (it waits for X, the workflow asks for Y). Cancellation
# is safe (no 409 "has not been queued yet" because the run IS queued --
# it's just queued against the wrong pool). Detection is structural: the
# (job, runs-on) fingerprint at head_sha vs at main HEAD. The function
# is pure -- the test injects a fake runs_on_at_ref so the test never
# touches the API.
# ---------------------------------------------------------------------------


def test_17397_normalize_runs_on_accepts_known_shapes() -> None:
    """Scalar, list of scalars, selector dict, list of selectors."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod._normalize_runs_on("ubuntu-latest") == ["ubuntu-latest"]
    assert mod._normalize_runs_on(["self-hosted", "linux", "x64"]) == [
        "self-hosted", "linux", "x64"]
    assert mod._normalize_runs_on(
        {"group": "my-group", "labels": ["self-hosted", "linux"]}) == [
            "self-hosted", "linux"]
    # List of selectors -- the typical mixed-OS shape.
    assert mod._normalize_runs_on([
        "ubuntu-latest",
        {"labels": ["self-hosted", "gpu"]},
    ]) == ["ubuntu-latest", "self-hosted", "gpu"]


def test_17397_normalize_runs_on_returns_none_for_unknown_shapes() -> None:
    """A runs-on of a shape the function doesn't recognize is a hard None.

    The caller treats None as 'skip the comparison' -- never as 'empty list'
    or 'no runs-on at all'. This is the contract that keeps a malformed
    workflow from being misclassified as fresh-maintained.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod._normalize_runs_on(42) is None
    assert mod._normalize_runs_on([{"no-labels-here": True}]) is None
    # A label of unknown type in a list -> None (caller skips).
    assert mod._normalize_runs_on([42]) is None


def test_17397_workflow_runs_on_fingerprint() -> None:
    """The fingerprint captures (job, runs-on) pairs, order-independent.

    The same workflow with jobs reordered or with extra whitespace must
    produce the same fingerprint -- a class is a property of the workflow
    file, not a property of its serialization.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    yaml_a = """
jobs:
  build:
    runs-on: ubuntu-latest
  test:
    runs-on: [self-hosted, linux]
"""
    yaml_b = """
jobs:
  test:
    runs-on:
      - self-hosted
      - linux
  build:
    runs-on: ubuntu-latest
"""
    fp_a = mod._workflow_runs_on_fingerprint(yaml_a)
    fp_b = mod._workflow_runs_on_fingerprint(yaml_b)
    assert fp_a == fp_b
    assert ("build", ("ubuntu-latest",)) in fp_a
    assert ("test", ("self-hosted", "linux")) in fp_a


def test_17397_workflow_runs_on_fingerprint_inherits_default() -> None:
    """Jobs without `runs-on` inherit the workflow top-level default."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    yaml_text = """
runs-on: ubuntu-latest
jobs:
  a:
  b:
    runs-on: self-hosted
"""
    fp = mod._workflow_runs_on_fingerprint(yaml_text)
    assert ("a", ("ubuntu-latest",)) in fp
    assert ("b", ("self-hosted",)) in fp


def test_17397_workflow_runs_on_fingerprint_returns_none_on_bad_yaml() -> None:
    """A workflow file that doesn't parse -> None (caller skips the run)."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod._workflow_runs_on_fingerprint("not: valid: yaml: [") is None
    assert mod._workflow_runs_on_fingerprint("") == frozenset()
    assert mod._workflow_runs_on_fingerprint("just a string") == frozenset()


def test_17397_detect_stale_runs_on_when_fingerprints_differ() -> None:
    """The defining case: a run's head_sha fingerprint != main fingerprint."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    head_fp = frozenset({("build", ("self-hosted", "linux"))})
    main_fp = frozenset({("build", ("ubuntu-latest",))})
    runs = [
        {"id": 1, "path": "ci.yml", "head_sha": "abc123"},
        {"id": 2, "path": "ci.yml", "head_sha": "def456"},
    ]

    def lookup(path: str, ref: str) -> frozenset | None:
        if ref == "abc123" or ref == "def456":
            return head_fp
        if ref == "main":
            return main_fp
        return None

    stale = mod.detect_stale_runs_on(runs, lookup)
    assert stale == {1, 2}


def test_17397_detect_stale_runs_on_when_fingerprints_match() -> None:
    """Control: same fingerprint on both sides -> empty stale set.

    A run whose workflow was re-pinned to the new runner pool before
    being queued would not be stale -- the lookup returns the same set
    on both sides.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    same = frozenset({("build", ("ubuntu-latest",))})
    runs = [{"id": 1, "path": "ci.yml", "head_sha": "abc123"}]

    def lookup(path: str, ref: str) -> frozenset | None:
        return same

    assert mod.detect_stale_runs_on(runs, lookup) == set()


def test_17397_detect_stale_runs_on_skips_when_either_side_unknown() -> None:
    """A None on either side skips the run -- never synthesizes a verdict."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 1, "path": "ci.yml", "head_sha": "abc123"},
        {"id": 2, "path": "ci.yml", "head_sha": "def456"},
        {"id": 3, "path": "ci.yml", "head_sha": "ghi789"},
    ]

    def lookup(path: str, ref: str) -> frozenset | None:
        if ref == "abc123":
            return None  # head unknown
        if ref == "def456":
            return frozenset({("build", ("self-hosted",))})
        if ref == "main":
            return frozenset({("build", ("ubuntu-latest",))})  # only id=2 lands
        return None  # ghi789 unknown

    stale = mod.detect_stale_runs_on(runs, lookup)
    assert stale == {2}


def test_17397_detect_stale_runs_on_skips_runs_without_path_or_sha() -> None:
    """A run without `path` or `head_sha` is skipped -- it cannot be classified.

    This is the row-shape discipline the live API gives us: pre-cutoff
    ghosts and older API versions sometimes lack `path` or `head_sha` in
    the workflow_runs payload. They stay live until the next watch cycle
    repopulates them -- a measured, non-fatal failure.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 1},  # no path, no head_sha
        {"id": 2, "path": "ci.yml"},  # no head_sha
        {"id": 3, "head_sha": "abc"},  # no path
    ]
    assert mod.detect_stale_runs_on(runs, lambda p, r: frozenset()) == set()


def test_17397_classify_routes_stale_runs_on_to_ghosts() -> None:
    """The stale_runs_on set moves runs from `live` to `ghosts`.

    The classify_runs integration: a run whose ID is in the stale set
    becomes a `stale-runs-on` ghost, regardless of cutoff / PR state.
    The pr-closed and pre-cutoff classes still take precedence -- a
    closed-PR run is a permanent ghost even if it also happens to be
    stale-runs-on.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 1, "created_at": "2026-09-15T10:00:00Z"},
        {"id": 2, "created_at": "2026-09-15T10:00:00Z"},
        {"id": 3, "created_at": "2026-08-19T03:00:00Z"},  # pre-cutoff
    ]
    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    out = mod.classify_runs(runs, cutoff, stale_runs_on={1, 2})
    reasons = {g["id"]: g["reason"] for g in out["ghosts"]}
    assert reasons == {1: "stale-runs-on", 2: "stale-runs-on",
                       3: "pre-cutoff"}
    assert out["live"] == []


def test_17397_cancel_runs_parallel_invokes_per_run(monkeypatch) -> None:
    """8-worker parallelism: each ID calls cancel_run once.

    Uses a fake cancel_run so the test is hermetic. The test asserts:
    (1) the per-run result carries its ID; (2) exactly the input IDs are
    processed; (3) parallel execution is requested (we set max_workers=8
    to make the contract explicit).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    seen: list[int] = []

    def fake_cancel(repo: str, run_id: int) -> dict:
        seen.append(run_id)
        return {"ok": True, "status": "cancelled", "id": run_id}

    monkeypatch.setattr(mod, "cancel_run", fake_cancel)
    results = mod.cancel_runs_parallel("jsboige/CoursIA",
                                       [11, 22, 33, 44, 55],
                                       max_workers=8)
    assert sorted(seen) == [11, 22, 33, 44, 55]
    assert sorted(r["id"] for r in results) == [11, 22, 33, 44, 55]
    assert all(r["ok"] for r in results)


def test_17397_cancel_runs_parallel_handles_empty_list() -> None:
    """An empty input is a no-op -- no workers spawned, no calls made."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.cancel_runs_parallel("jsboige/CoursIA", []) == []


def test_17397_fetch_workflow_runs_on_at_ref_handles_bad_payload(monkeypatch) -> None:
    """The API path returns None on any structural failure -- never raises.

    A non-dict payload, a missing `content` field, an invalid base64
    string, or a non-UTF-8 decode all flow to None. The caller treats
    None as 'skip the comparison'.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    class _Proc:
        def __init__(self, payload):
            self.returncode, self.stdout, self.stderr = 0, json.dumps(payload), ""

    def fake_run(cmd, **kwargs):
        endpoint = cmd[-1] if cmd else ""
        if "non-dict" in endpoint:
            return _Proc(["not a dict"])
        if "no-content" in endpoint:
            return _Proc({"encoding": "base64"})
        if "bad-b64" in endpoint:
            return _Proc({"content": "!!!not base64!!!"})
        return _Proc({"unexpected": "shape"})

    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    assert mod.fetch_workflow_runs_on_at_ref("o/r", "non-dict", "main") is None
    assert mod.fetch_workflow_runs_on_at_ref("o/r", "no-content", "main") is None
    assert mod.fetch_workflow_runs_on_at_ref("o/r", "bad-b64", "main") is None


def test_17397_fetch_workflow_runs_on_at_ref_returns_fingerprint(monkeypatch) -> None:
    """Happy path: a base64-encoded workflow yields its (job, runs-on) pairs."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    yaml_text = "jobs:\n  build:\n    runs-on: ubuntu-latest\n"
    b64 = base64.b64encode(yaml_text.encode("utf-8")).decode("ascii")

    class _Proc:
        returncode, stdout, stderr = 0, json.dumps({"content": b64}), ""

    def fake_run(cmd, **kwargs):
        return _Proc()

    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    fp = mod.fetch_workflow_runs_on_at_ref("o/r", "ci.yml", "main")
    assert fp == frozenset({("build", ("ubuntu-latest",))})


def test_17397_cli_cancel_rejects_input_mode(tmp_path: Path) -> None:
    """--cancel on a snapshot is rejected -- the fingerprint isn't in the snapshot.

    The fingerprint is computed from `git show` of the workflow at a ref,
    which requires live API access. Snapshot mode has no channel for it,
    so the option is rejected with an explicit message.
    """
    snapshot = tmp_path / "snap.json"
    snapshot.write_text(_make_snapshot(_floor_runs()), encoding="utf-8")
    proc = _run("--cancel", "stale-runs-on", "--input", str(snapshot))
    assert proc.returncode == 2, (
        f"expected EXIT_BROKEN=2, got {proc.returncode}; stderr={proc.stderr}"
    )
    assert "stale-runs-on requires --repo" in proc.stderr


# ---------------------------------------------------------------------------
# no-job class (#26357): queued runs with no job created
# ---------------------------------------------------------------------------

def test_26357_fetch_run_jobs_returns_none_on_bad_payload(monkeypatch) -> None:
    """A failed probe returns None -- never an empty list.

    None means "unknown"; an empty list means "proved job-less". The
    distinction is the whole safety argument of the class, so a broken
    payload must never masquerade as a proof.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    class _Proc:
        def __init__(self, payload):
            self.returncode, self.stdout, self.stderr = 0, json.dumps(payload), ""

    def fake_run(cmd, **kwargs):
        endpoint = cmd[-1] if cmd else ""
        if "not-a-dict" in endpoint:
            return _Proc(["nope"])
        if "no-jobs-key" in endpoint:
            return _Proc({"total_count": 0})
        if "bad-jobs" in endpoint:
            return _Proc({"jobs": "not-a-list"})
        if "failed" in endpoint:
            class _Fail:
                returncode, stdout, stderr = 1, "", "HTTP 404"
            return _Fail()
        return _Proc({"jobs": []})

    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    assert mod.fetch_run_jobs("o/r", 1) == []
    assert mod.fetch_run_jobs("o/r", "not-a-dict") is None
    assert mod.fetch_run_jobs("o/r", "no-jobs-key") is None
    assert mod.fetch_run_jobs("o/r", "bad-jobs") is None
    assert mod.fetch_run_jobs("o/r", "failed") is None


def test_26357_detect_no_job_runs_requires_an_empty_job_list(monkeypatch) -> None:
    """Only a PROVED empty job list enters the class.

    A run with a job is excluded (it carries a live check-run), and a
    failed probe is excluded too (unknown, never a proof).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    probed: list[int] = []

    def fake_jobs(repo: str, run_id: int):
        probed.append(run_id)
        if run_id == 11:
            return []           # proved job-less
        if run_id == 22:
            return [{"name": "build"}]  # has a job -> carries a check-run
        return None            # unknown -> excluded

    monkeypatch.setattr(mod, "fetch_run_jobs", fake_jobs)
    now = dt.datetime(2026, 11, 14, 6, 0, tzinfo=dt.timezone.utc)
    runs = [
        {"id": 11, "event": "issue_comment", "created_at": "2026-11-11T10:00:00Z"},
        {"id": 22, "event": "issue_comment", "created_at": "2026-11-11T10:00:00Z"},
        {"id": 33, "event": "issue_comment", "created_at": "2026-11-11T10:00:00Z"},
    ]
    out = mod.detect_no_job_runs("jsboige/CoursIA", runs,
                                 events=mod.NO_JOB_EVENTS,
                                 min_age_hours=24.0, now=now)
    assert out["ids"] == {11}
    assert out["checked"] == 3
    assert out["unknown"] == 2
    assert sorted(probed) == [11, 22, 33]


def test_26357_detect_no_job_runs_skips_other_events_and_fresh_runs(monkeypatch) -> None:
    """Only comment/review events older than the threshold are probed.

    A `pull_request` run is never eligible: admitting it would create a
    real check-run on the head SHA, and cancelling it could suppress a
    gate the branch protection expects. A fresh run is ordinary backlog.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    probed: list[int] = []

    def fake_jobs(repo: str, run_id: int):
        probed.append(run_id)
        return []

    monkeypatch.setattr(mod, "fetch_run_jobs", fake_jobs)
    now = dt.datetime(2026, 11, 14, 6, 0, tzinfo=dt.timezone.utc)
    runs = [
        {"id": 41, "event": "pull_request", "created_at": "2026-11-01T10:00:00Z"},
        {"id": 42, "event": "push", "created_at": "2026-11-01T10:00:00Z"},
        {"id": 43, "event": "issue_comment", "created_at": "2026-11-14T04:00:00Z"},
        {"id": 44, "event": "issue_comment", "created_at": "2026-11-01T10:00:00Z"},
    ]
    out = mod.detect_no_job_runs("jsboige/CoursIA", runs,
                                 events=mod.NO_JOB_EVENTS,
                                 min_age_hours=24.0, now=now)
    assert probed == [44]
    assert out["ids"] == {44}
    assert out["checked"] == 1


def test_26357_classify_routes_no_job_to_ghosts() -> None:
    """The no_job set moves runs from `live` to `ghosts`.

    The permanent classes keep their precedence: a pre-cutoff run stays
    `pre-cutoff` even when it also carries no job.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 1, "created_at": "2026-09-15T10:00:00Z"},
        {"id": 2, "created_at": "2026-09-15T10:00:00Z"},
        {"id": 3, "created_at": "2026-08-19T03:00:00Z"},  # pre-cutoff
    ]
    cutoff = dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc)
    out = mod.classify_runs(runs, cutoff, no_job={1, 2})
    reasons = {g["id"]: g["reason"] for g in out["ghosts"]}
    assert reasons == {1: "no-job", 2: "no-job", 3: "pre-cutoff"}
    assert out["live"] == []


def test_26357_verify_no_job_before_cancel_drops_admitted_runs(monkeypatch) -> None:
    """A run that gained a job between detection and cancellation is dropped.

    Cancelling an admitted run would cancel its live job, and a CANCELLED
    check-run blocks the merge like a failure (c.925). The re-probe is the
    guard that keeps the class safe.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    def fake_jobs(repo: str, run_id: int):
        if run_id == 22:
            return [{"name": "check-variation-adjacency-comment"}]
        return []

    monkeypatch.setattr(mod, "fetch_run_jobs", fake_jobs)
    keep, dropped = mod.verify_no_job_before_cancel("jsboige/CoursIA", [11, 22])
    assert keep == [11]
    assert dropped == [22]


def test_26357_cli_cancel_no_job_rejects_input_mode(tmp_path: Path) -> None:
    """--cancel no-job on a snapshot is rejected -- the job state is live-only.

    The proof that a run carries no job comes from the API, not from the
    snapshot: a snapshot cannot answer it, so the option refuses rather
    than guessing.
    """
    snapshot = tmp_path / "snap.json"
    snapshot.write_text(_make_snapshot(_floor_runs()), encoding="utf-8")
    proc = _run("--cancel", "no-job", "--input", str(snapshot))
    assert proc.returncode == 2, (
        f"expected EXIT_BROKEN=2, got {proc.returncode}; stderr={proc.stderr}"
    )
    assert "no-job requires --repo" in proc.stderr


def test_26357_no_job_events_exclude_pr_and_push() -> None:
    """The eligible events carry no PR head by construction.

    A `pull_request` or `push` run decides something on a head SHA: if it
    is admitted it creates a real check-run, and cancelling it could
    suppress a gate the branch protection expects to see. Comment- and
    review-triggered runs do not.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert "issue_comment" in mod.NO_JOB_EVENTS
    assert "pull_request" not in mod.NO_JOB_EVENTS
    assert "push" not in mod.NO_JOB_EVENTS


def test_26357_count_by_event_sorts_and_labels_unknown() -> None:
    """The free proxy: the live queue's share per event.

    No API call, so the scheduled watch can always afford it. The
    comment- and review-triggered share is the padding signal (#26357).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    runs = [
        {"id": 1, "event": "pull_request"},
        {"id": 2, "event": "issue_comment"},
        {"id": 3, "event": "issue_comment"},
        {"id": 4, "event": None},
    ]
    assert mod._count_by_event(runs) == {
        "issue_comment": 2, "pull_request": 1, "unknown": 1,
    }


# ---------------------------------------------------------------------------
# #26718 -- la profondeur VIVANTE de la file (pagination + fantomes exclus)
# ---------------------------------------------------------------------------

def _queued_run(run_id: int, created: str, event: str = "pull_request",
                branch: str = "feature/x") -> dict:
    return {"id": run_id, "created_at": created, "event": event,
            "head_branch": branch, "name": "PR gate",
            "path": ".github/workflows/pr-gate.yml",
            "html_url": f"https://github.com/jsboige/CoursIA/actions/runs/{run_id}"}


def test_26718_paging_continues_past_a_short_page(monkeypatch) -> None:
    """A SHORT page is not the end of the population.

    The queue churns while it is read: measured 2026-11-15 on
    jsboige/CoursIA, pages of 99, 100, 100 and 59 items for a
    `total_count` of 358. The former stop condition (a page shorter than
    `PER_PAGE`) truncated the collection at 99 of 358 -- three quarters of
    the population invisible to EVERY class.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    pages = {1: 99, 2: 100, 3: 100, 4: 59}
    next_id = 1

    def fake_api(endpoint: str) -> dict:
        nonlocal next_id
        page = int(endpoint.rsplit("page=", 1)[1])
        if page > len(pages):
            return {"workflow_runs": [], "total_count": 358}
        batch = []
        for _ in range(pages[page]):
            batch.append(_queued_run(next_id, "2026-11-01T00:00:00Z"))
            next_id += 1
        return {"workflow_runs": batch, "total_count": 358}

    monkeypatch.setattr(mod, "_gh_api_json", fake_api)
    population = mod.fetch_queued_population("jsboige/CoursIA")
    assert len(population["runs"]) == 358
    assert population["total_count"] == 358
    assert population["pages"] == 4          # the empty fifth page ends it
    assert population["duplicate_ids"] == 0


def test_26718_paging_dedups_a_repeated_run_id(monkeypatch) -> None:
    """A run seen twice is counted once (the queue is read while it churns).

    The population is a SET of runs, not a list of pages: the same run
    appearing on two pages must not inflate the depth.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    def fake_api(endpoint: str) -> dict:
        page = int(endpoint.rsplit("page=", 1)[1])
        if page == 1:
            return {"workflow_runs": [_queued_run(1, "2026-11-01T00:00:00Z"),
                                      _queued_run(2, "2026-11-01T00:00:00Z")],
                    "total_count": 3}
        if page == 2:
            return {"workflow_runs": [_queued_run(2, "2026-11-01T00:00:00Z"),
                                      _queued_run(3, "2026-11-01T00:00:00Z")],
                    "total_count": 3}
        return {"workflow_runs": [], "total_count": 3}

    monkeypatch.setattr(mod, "_gh_api_json", fake_api)
    population = mod.fetch_queued_population("jsboige/CoursIA")
    assert [r["id"] for r in population["runs"]] == [1, 2, 3]
    assert population["duplicate_ids"] == 1


def test_26718_fetch_queued_runs_wrapper_returns_the_population(monkeypatch) -> None:
    """The historical entry point still returns the raw run list."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    monkeypatch.setattr(mod, "fetch_queued_population",
                        lambda repo: {"runs": [{"id": 7}], "total_count": 1,
                                      "pages": 1, "duplicate_ids": 0})
    assert mod.fetch_queued_runs("jsboige/CoursIA") == [{"id": 7}]


def _depth_runs() -> list[dict]:
    return [
        _queued_run(1, "2026-11-01T00:00:00Z", event="push"),      # live
        _queued_run(2, "2026-11-01T00:00:00Z", event="push"),      # live
        _queued_run(3, "2026-11-01T00:00:00Z", event="push"),      # live
        _queued_run(4, "2026-08-01T00:00:00Z"),                    # pre-cutoff
        _queued_run(5, "2026-11-01T00:00:00Z", branch="closed-br"),  # pr-closed
        _queued_run(6, "2026-11-01T00:00:00Z", event="schedule"),  # scheduled-orphan
        _queued_run(7, "2026-11-01T00:00:00Z", event="issue_comment"),  # no-job
    ]


def _depth_population() -> dict:
    return {"runs": _depth_runs(), "total_count": 7, "pages": 1,
            "duplicate_ids": 0}


def test_26718_live_depth_excludes_every_measured_ghost_class(monkeypatch) -> None:
    """The live depth is the population MINUS every measured ghost class.

    Measured 2026-11-15 on jsboige/CoursIA: 326 queued runs, 234 of them
    measured ghosts (142 pr-closed, 88 no-job, 4 scheduled-orphan) -- the
    live depth was 92, and it is THAT number the lanes cite.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    monkeypatch.setattr(mod, "fetch_queued_population", lambda repo: _depth_population())
    monkeypatch.setattr(mod, "fetch_pr_states",
                        lambda repo, branches: {"closed-br": "closed"})
    monkeypatch.setattr(
        mod, "detect_no_job_runs",
        lambda repo, runs, **kw: {"ids": {7}, "checked": 1, "probed": 1,
                                  "unknown": 0})
    report = mod.live_depth_report(
        repo="jsboige/CoursIA",
        cutoff=dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc),
        cutoff_date="2026-08-20",
        now=dt.datetime(2026, 11, 15, 12, 0, tzinfo=dt.timezone.utc),
        no_job_events=frozenset({"issue_comment"}),
        no_job_min_age_hours=24.0)
    assert report["live_depth"] == 3
    assert report["population"] == 7
    assert report["ghosts"] == 4
    assert report["ghosts_by_class"] == {
        "pre-cutoff": 1, "pr-closed": 1, "scheduled-orphan": 1, "no-job": 1}
    assert report["parse_failures"] == 0


def test_26718_cli_live_depth_prints_a_bare_integer(monkeypatch, capsys) -> None:
    """The command the lanes cite prints ONE integer on stdout.

    `$(python3 scripts/ci/gh_queue_health.py --repo X --live-depth)` must
    yield the depth and nothing else -- the sweep captures it verbatim.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    monkeypatch.setattr(mod, "fetch_queued_population", lambda repo: _depth_population())
    monkeypatch.setattr(mod, "fetch_pr_states",
                        lambda repo, branches: {"closed-br": "closed"})
    monkeypatch.setattr(
        mod, "detect_no_job_runs",
        lambda repo, runs, **kw: {"ids": {7}, "checked": 1, "probed": 1,
                                  "unknown": 0})
    rc = mod.main(["--repo", "jsboige/CoursIA", "--live-depth"])
    captured = capsys.readouterr()
    assert rc == 0
    assert captured.out.strip() == "3"


def test_26718_cli_live_depth_json_carries_the_whole_report(monkeypatch, capsys) -> None:
    """`--json` renders the report: population, ghosts per class, churn."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    monkeypatch.setattr(mod, "fetch_queued_population", lambda repo: _depth_population())
    monkeypatch.setattr(mod, "fetch_pr_states",
                        lambda repo, branches: {"closed-br": "closed"})
    monkeypatch.setattr(
        mod, "detect_no_job_runs",
        lambda repo, runs, **kw: {"ids": {7}, "checked": 1, "probed": 1,
                                  "unknown": 0})
    rc = mod.main(["--repo", "jsboige/CoursIA", "--live-depth", "--json"])
    payload = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert payload["live_depth"] == 3
    assert payload["total_count"] == 7
    assert payload["ghosts_by_class"]["pr-closed"] == 1


def test_26718_cli_live_depth_refuses_a_snapshot(capsys) -> None:
    """A snapshot cannot prove the job state of a run: it is refused."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    rc = mod.main(["--input", "snapshot.json", "--live-depth"])
    captured = capsys.readouterr()
    assert rc == 2
    assert "--live-depth requires --repo" in captured.err


def test_26718_cli_live_depth_exit_two_on_an_incomplete_population(monkeypatch, capsys) -> None:
    """A run whose `created_at` cannot be parsed is not a depth: exit 2.

    An incomplete measurement is never published as a depth (the caller
    then falls back to the age-only verdict).
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    broken = {"runs": [{"id": 9, "created_at": "not-a-date",
                        "event": "push", "head_branch": "b"}],
              "total_count": 1, "pages": 1, "duplicate_ids": 0}
    monkeypatch.setattr(mod, "fetch_queued_population", lambda repo: broken)
    monkeypatch.setattr(mod, "fetch_pr_states", lambda repo, branches: {})
    monkeypatch.setattr(
        mod, "detect_no_job_runs",
        lambda repo, runs, **kw: {"ids": set(), "checked": 0, "probed": 0,
                                  "unknown": 0})
    rc = mod.main(["--repo", "jsboige/CoursIA", "--live-depth"])
    captured = capsys.readouterr()
    assert rc == 2
    assert "BROKEN INSTRUMENT" in captured.err


# ---------------------------------------------------------------- #26739 --
# Le cout de la mesure vivante (114 appels API par invocation) et la porte
# qui l'evite : le BRUT majore la profondeur VIVANTE, donc un brut sous le
# seuil PROUVE que la file n'est pas saturee -- la mesure ne peut pas
# changer le verdict et n'est pas payee.

def _raw_api(total_count: int):
    """A fake `_gh_api_json` serving ONE cheap raw-count answer."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    def _fake(endpoint: str, **kwargs):
        assert "per_page=1" in endpoint, endpoint
        mod.count_api_call()
        return {"total_count": total_count, "workflow_runs": []}
    return _fake


def test_26739_raw_under_the_threshold_skips_the_live_measurement(monkeypatch) -> None:
    """Brut < seuil : la mesure vivante n'est PAS payee, et le brut est
    publie comme MAJORANT de la profondeur vivante."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    def _must_not_measure(**kwargs):
        raise AssertionError("la mesure vivante ne doit pas etre payee")

    monkeypatch.setattr(mod, "_gh_api_json", _raw_api(326))
    monkeypatch.setattr(mod, "live_depth_report", _must_not_measure)
    report = mod.measure_queue_depth(
        repo="jsboige/CoursIA",
        cutoff=dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc),
        cutoff_date="2026-08-20",
        now=dt.datetime(2026, 11, 15, 13, 40, tzinfo=dt.timezone.utc),
        no_job_events=frozenset({"issue_comment"}),
        no_job_min_age_hours=24.0,
        saturation_threshold=800)
    assert report["depth_kind"] == "raw-upper-bound"
    assert report["depth"] == 326
    assert report["live_depth"] is None
    assert report["saturated"] is False
    # UNE seule appel : la lecture du brut. Les 114 appels de la mesure
    # vivante sont epargnes.
    assert report["api_calls"] == 1


def test_26739_raw_at_the_threshold_measures_the_live_depth(monkeypatch) -> None:
    """Brut >= seuil : la saturation peut encore etre exclue par la
    vivante -- la mesure est donc payee."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    calls = []

    def _fake_report(**kwargs):
        calls.append(kwargs)
        return {"live_depth": 42, "population": 900, "total_count": 900,
                "pages": 9, "duplicate_ids": 0, "ghosts": 858,
                "ghosts_by_class": {}, "parse_failures": 0,
                "no_job_checked": 0, "no_job_unknown": 0,
                "cutoff": "2026-08-20", "measured_at": "2026-11-15T13:40:00+00:00"}

    monkeypatch.setattr(mod, "_gh_api_json", _raw_api(900))
    monkeypatch.setattr(mod, "live_depth_report", _fake_report)
    report = mod.measure_queue_depth(
        repo="jsboige/CoursIA",
        cutoff=dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc),
        cutoff_date="2026-08-20",
        now=dt.datetime(2026, 11, 15, 13, 40, tzinfo=dt.timezone.utc),
        no_job_events=frozenset({"issue_comment"}),
        no_job_min_age_hours=24.0,
        saturation_threshold=800)
    assert len(calls) == 1
    assert report["depth_kind"] == "live"
    assert report["depth"] == 42
    assert report["saturated"] is False


def test_26739_unreadable_raw_count_measures_anyway(monkeypatch) -> None:
    """Un brut ILLISIBLE ne prouve rien : la mesure a lieu (fail-CLOSED
    cote cout, fail-safe cote verdict)."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    calls = []

    def _fake_report(**kwargs):
        calls.append(kwargs)
        return {"live_depth": 11, "population": 12, "total_count": 12,
                "pages": 1, "duplicate_ids": 0, "ghosts": 1,
                "ghosts_by_class": {}, "parse_failures": 0,
                "no_job_checked": 0, "no_job_unknown": 0,
                "cutoff": "2026-08-20", "measured_at": "2026-11-15T13:40:00+00:00"}

    def _broken(endpoint: str, **kwargs):
        raise mod.InstrumentError("gh API muette")

    monkeypatch.setattr(mod, "_gh_api_json", _broken)
    monkeypatch.setattr(mod, "live_depth_report", _fake_report)
    report = mod.measure_queue_depth(
        repo="jsboige/CoursIA",
        cutoff=dt.datetime(2026, 8, 20, tzinfo=dt.timezone.utc),
        cutoff_date="2026-08-20",
        now=dt.datetime(2026, 11, 15, 13, 40, tzinfo=dt.timezone.utc),
        no_job_events=frozenset({"issue_comment"}),
        no_job_min_age_hours=24.0,
        saturation_threshold=800)
    assert len(calls) == 1
    assert report["depth_kind"] == "live"
    assert report["raw_probe_error"]


def test_26739_cli_live_depth_with_a_threshold_prints_the_bound(monkeypatch, capsys) -> None:
    """En mode borne, la sortie porte le NOM de la borne : un entier lu
    sans son stderr serait un majorant pris pour une profondeur."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    def _must_not_measure(**kwargs):
        raise AssertionError("la mesure vivante ne doit pas etre payee")

    monkeypatch.setattr(mod, "_gh_api_json", _raw_api(326))
    monkeypatch.setattr(mod, "live_depth_report", _must_not_measure)
    rc = mod.main(["--repo", "jsboige/CoursIA", "--live-depth",
                   "--saturation-threshold", "800"])
    captured = capsys.readouterr()
    assert rc == 0
    assert captured.out.strip() == "326"
    assert "NON MESUREE" in captured.err
    assert "majoration" in captured.err
    assert "api-quota: 1" in captured.err


def test_26739_depth_measurement_plan_is_pure() -> None:
    """La decision est une fonction pure : elle se teste sans reseau."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    assert mod.depth_measurement_plan(326, 800) == "bound"
    assert mod.depth_measurement_plan(799, 800) == "bound"
    assert mod.depth_measurement_plan(800, 800) == "measure"
    assert mod.depth_measurement_plan(900, 800) == "measure"
    assert mod.depth_measurement_plan(None, 800) == "measure"


# ---------------------------------------------------------------------------
# #29866 -- the transport is rate-limit-aware. A 403 "API rate limit
# exceeded" is a quota condition, not a defect of the instrument: the
# transport raises the specific RateLimitError so the BROKEN payload can
# name its cause, and a plain transport failure keeps the base type.
# ---------------------------------------------------------------------------


def test_29866_gh_api_json_raises_rate_limit_error(monkeypatch) -> None:
    """A 403 rate-limit stderr yields RateLimitError, not a generic InstrumentError."""
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    class _Proc:
        returncode = 1
        stdout = ""
        stderr = ("gh: API rate limit exceeded for installation. If you reach "
                  "out to GitHub Support for help, please include the request "
                  "ID C92F:1002E9 and timestamp 2026-12-01 22:44:50 UTC "
                  "(HTTP 403)")

    def fake_run(cmd, **kwargs):
        return _Proc()

    # Kill the 5-second backoff so the witness is instant (2 attempts).
    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    monkeypatch.setattr(mod.time, "sleep", lambda *_a, **_k: None)

    try:
        mod._gh_api_json("repos/jsboige/CoursIA/actions/runs?per_page=1")
    except mod.RateLimitError as exc:
        # (asserts live in the block: Python deletes `exc` when it exits)
        assert "rate limit" in str(exc)
        # RateLimitError IS an InstrumentError: every existing BROKEN path
        # keeps working unchanged.
        assert isinstance(exc, mod.InstrumentError)
    else:
        raise AssertionError("expected RateLimitError on a rate-limit 403")


def test_29866_gh_api_json_plain_instrument_error_on_other_failure(monkeypatch) -> None:
    """Control: a non-rate-limit transport failure keeps the base type.

    The rate-limit signature is a DISCRIMINATOR, not a blanket re-label: a
    generic `gh api` failure (a 404, a network reset) must not be mislabelled
    as a rate limit.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    class _Proc:
        returncode = 1
        stdout = ""
        stderr = "gh: Not Found (HTTP 404)"

    def fake_run(cmd, **kwargs):
        return _Proc()

    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    monkeypatch.setattr(mod.time, "sleep", lambda *_a, **_k: None)

    try:
        mod._gh_api_json("repos/jsboige/CoursIA/actions/runs?per_page=1")
    except mod.InstrumentError as exc:
        assert not isinstance(exc, mod.RateLimitError)
    else:
        raise AssertionError("expected InstrumentError on a 404")


def test_29866_broken_payload_carries_broken_cause_rate_limit(
    tmp_path: Path, monkeypatch,
) -> None:
    """The BROKEN payload names its cause: a rate limit labels `rate-limit`.

    End-to-end on the `--watch --repo` path: the live fetch is refused by the
    quota, and the payload written for the workflow's BROKEN step carries
    `broken_cause: rate-limit` -- the daily alarm now self-diagnoses.
    """
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433

    class _Proc:
        returncode = 1
        stdout = ""
        stderr = "gh: API rate limit exceeded for installation (HTTP 403)"

    def fake_run(cmd, **kwargs):
        return _Proc()

    monkeypatch.setattr(mod.subprocess, "run", fake_run)
    monkeypatch.setattr(mod.time, "sleep", lambda *_a, **_k: None)

    out = tmp_path / "broken.json"
    rc = mod.main(["--repo", "jsboige/CoursIA", "--watch", "--output", str(out)])
    assert rc == mod.EXIT_BROKEN
    payload = json.loads(out.read_text(encoding="utf-8"))
    assert payload["verdict_watch"] == "BROKEN"
    assert payload["broken_cause"] == "rate-limit"
