#!/usr/bin/env python3
"""#17262 -- a transient API error must not cost the merge gate its budget.

The defect, measured on 2026-09-21. `wait_and_decide` is built entirely around
NOT concluding too early: 90 polls of 30 s, a delivery canary, and even a
re-read at the deadline added by #11751 precisely because a timeout falling
between two polls fabricated a false FAIL. Yet a SINGLE transient API error
abandoned all 90 polls, because `fetch_checks` calls `_gh_api` once per page
plus once for `/status`, neither retries, and the loop's fetch carried no
`try`. Four PRs (#17224, #17228, #17246, #17260) carried the resulting red with
no content defect, all with the same signature:

    [pr-gate] FAIL -- cannot establish check state: gh api
      repos/jsboige/CoursIA/commits/<sha>/check-runs?per_page=100&page=1
      failed (exit 1): gh: API rate limit exceeded ...

The asymmetry in one sentence: the gate grants 90 polls to a workflow that has
not started yet, and zero to an instant of network noise.

This file pins the four acceptance criteria of the issue, plus the two
invariants the fix must not break.

**Criterion 2 is the one that matters.** Rule 1 -- "an unreadable state is a
failure, never a pass" -- is not relaxed here: when the state stays unreadable,
the gate still ends in FAIL with the cause named. The control that distinguishes
this fix from a loosening of the gate is
``test_acceptance_2_*``: without it, a change that simply swallowed the error
would pass every other test in this file.

The final FAIL rendering is exercised by ``test_pr_gate.py`` (it monkeypatches
``wait_and_decide`` to raise ``GateError`` and asserts ``code == 1``); this file
therefore asserts at the ``wait_and_decide`` boundary and names the cause, and
does not duplicate that composition -- except once, for #17681, where the
exhausted-quota FAIL is pinned at the ``main`` boundary as well.

#17681 extends this file without reopening #17262: `rate limit exceeded for
installation` is a FAMILY of its own inside the transient set -- the GitHub App
installation quota, exhausted server-side, shared, hourly reset -- so its retry
SPACING escalates (30/120/300/600/900 s) instead of the hiccup cadence,
clamped to the same absolute deadline. The verdict direction is untouched:
exhaustion still raises, never a pass, and the family is named in the message
so an infrastructure outage is never hunted as a content defect. Since #26542
the quota bound renders INCONCLUSIVE (exit 3, replayable) instead of FAIL;
since #26739 a reset announced farther than 300 s renders that same
INCONCLUSIVE immediately, without sleeping -- pinned next to the other
reset-header tests in test_pr_gate.py.

Run: python -m pytest scripts/tests/test_pr_gate_transient_retry.py
"""
import itertools
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import pr_gate  # noqa: E402
from pr_gate import GateError  # noqa: E402

# Verbatim shape of the four production failures (see issue #17262). This IS
# the #17681 installation-quota signature: the quota family of the transient
# set, exercised by the #17262 tests through this same fixture.
RATE_LIMIT = (
    "gh api repos/o/r/commits/sha/check-runs?per_page=100&page=1 failed "
    "(exit 1): gh: API rate limit exceeded for installation. (HTTP 403)"
)
# A transient error WITHOUT the quota signature: the generic family, whose
# retry spacing stays the hiccup cadence (poll_sec).
GENERIC_5XX = (
    "gh api repos/o/r/commits/sha/check-runs?per_page=100&page=1 failed "
    "(exit 1): gh: Server Error (HTTP 503)"
)
NOT_FOUND = (
    "gh api repos/o/r/commits/deadbeef/check-runs failed (exit 1): "
    "gh: Not Found (HTTP 404)"
)


def run(name, conclusion, status="completed", rid=1):
    return {
        "name": name,
        "status": status,
        "conclusion": conclusion,
        "started_at": "2026-09-21T00:00:00Z",
        "id": rid,
    }


def _clock(step=10):
    """A monotonic clock that advances on every reading, as the loop reads it."""
    counter = itertools.count(0, step)
    return lambda: next(counter)


def _wait(fetch, timeout_min=45, settle_polls=2, poll_sec=0):
    return pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=timeout_min, poll_sec=poll_sec,
        settle_polls=settle_polls, sleep=lambda _s: None, fetch=fetch, now=_clock(),
    )


# --- classification ---------------------------------------------------------
#
# The direction of the default is the design decision worth pinning: only a
# RECOGNISED transient signature is retried, so an unknown error stays fatal.


@pytest.mark.parametrize(
    "text,expected,why",
    [
        (RATE_LIMIT, True, "the measured production signature"),
        ("gh api /x failed (exit 1): (HTTP 403)", True, "bare 403"),
        ("gh api /x failed (exit 1): (HTTP 429)", True, "throttled"),
        ("gh api /x failed (exit 1): (HTTP 503)", True, "upstream 5xx"),
        ("gh api /x returned non-JSON: Expecting value", True, "truncated body"),
        ("gh api /x failed (exit 1): operation timed out", True, "socket timeout"),
        (NOT_FOUND, False, "a gone SHA cannot be fixed by re-reading"),
        (
            "gh api /x failed (exit 1): rate limit exceeded (HTTP 404)",
            False,
            "permanent wins when both signatures are present",
        ),
        (
            "gh api /x failed (exit 1): something never seen before",
            False,
            "unknown errors keep the historical fatal behaviour",
        ),
    ],
)
def test_classification_is_asymmetric_and_defaults_to_fatal(text, expected, why):
    assert pr_gate._is_transient_api_error(GateError(text)) is expected, why


# --- criterion 1: transient, then success, reaches the TRUE verdict ---------


def test_acceptance_1_a_hickup_still_reaches_the_true_verdict(capsys):
    """Today this case returns `cannot establish check state` instead."""
    calls = []

    def fetch(_repo, _sha):
        calls.append(1)
        if len(calls) == 1:
            raise GateError(RATE_LIMIT)
        return [run("Lean CI", "success")]

    code, msg = _wait(fetch)
    assert code == 0, msg
    assert "cannot establish" not in msg
    # 1 failed read + 2 quiet polls (settle_polls) -- the failed read neither
    # advanced nor reset the quiet streak.
    assert len(calls) == 3
    # A retry must be VISIBLE. Every defect in this family was a silence that
    # read like a verdict; a retry reported only in a green PR's logs is still
    # a retry nobody can audit. RATE_LIMIT is the #17681 quota signature, so
    # the retry line names the quota family, not the generic transient one.
    out = capsys.readouterr().out
    assert "installation-quota 403" in out
    assert "not a check verdict" in out
    assert "rate limit exceeded" in out


# --- criterion 2: the control -- rule 1 is untouched ------------------------


def test_acceptance_2_an_unreadable_state_still_fails_naming_the_cause():
    """THE control test. A fix that swallowed the error would fail here.

    #26739: the bound that fires first is now the 300 s CUMULATIVE no-reset
    cap, not the 6-retry cap -- so the unreadable state ends after the 3rd
    consecutive quota read (30 + 120 s of backoff, then the 3rd step would
    cross 300 s). The direction is unchanged: it still ends in a raise
    (INCONCLUSIVE, replayable), never a pass, and the cause is still named.
    """
    calls = []

    def fetch(_repo, _sha):
        calls.append(1)
        raise GateError(RATE_LIMIT)

    with pytest.raises(GateError) as excinfo:
        _wait(fetch)
    message = str(excinfo.value)
    assert "rate limit exceeded" in message, "the cause must still be named"
    # RATE_LIMIT is the #17681 quota signature: the failure names the quota
    # family so the red is legible as infrastructure, and still says the state
    # stayed unreadable rather than blaming the PR.
    assert "installation-quota read failure" in message, (
        "the verdict must name the quota family, not a generic transient"
    )
    assert "stayed unreadable" in message
    assert len(calls) == 3, (
        "the cumulative 300 s cap now binds at the 3rd read, before the "
        "6-retry cap (#26739)"
    )


# --- criterion 3: bounded in attempts AND in deadline -----------------------


def test_acceptance_3_the_deadline_bounds_the_retry_not_only_the_cap():
    """With no budget left, not even the first retry may be spent.

    `timeout_min=0` puts the deadline at the first clock reading, so the very
    first transient failure is already out of budget.
    """
    calls = []

    def fetch(_repo, _sha):
        calls.append(1)
        raise GateError(RATE_LIMIT)

    with pytest.raises(GateError):
        _wait(fetch, timeout_min=0)
    assert len(calls) == 1, (
        "a retry here would extend --timeout-min, which criterion 3 forbids"
    )


def test_acceptance_3_the_retry_does_not_extend_the_declared_budget():
    """The absolute deadline is read, never recomputed by the retry path."""
    readings = []

    def fetch(_repo, _sha):
        raise GateError(RATE_LIMIT)

    code_clock = _clock()
    seen = []

    def now():
        value = code_clock()
        seen.append(value)
        return value

    with pytest.raises(GateError):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=45, poll_sec=0,
            settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=now,
        )
    readings.extend(seen)
    # deadline = first reading + 45*60; the retry path compares against it and
    # never moves it. Every comparison is `>=`, so the loop stops the moment
    # the clock passes the SAME value it started from.
    deadline = readings[0] + 45 * 60
    assert max(readings) <= deadline + 10, (
        f"the retry path let the clock run past the declared deadline: {readings}"
    )


# --- criterion 4: only transient errors are retried ------------------------


@pytest.mark.parametrize(
    "text,why",
    [
        (NOT_FOUND, "a PR or SHA that disappeared is not a hiccup"),
        (
            "gh api /x failed (exit 1): an error we have never seen",
            "unknown errors stay fatal",
        ),
    ],
)
def test_acceptance_4_permanent_and_unknown_errors_are_not_retried(text, why):
    calls = []

    def fetch(_repo, _sha):
        calls.append(1)
        raise GateError(text)

    with pytest.raises(GateError):
        _wait(fetch)
    assert len(calls) == 1, why


# --- invariants the fix must not break --------------------------------------


def test_a_failed_read_is_not_counted_as_a_quiet_poll():
    """Counting an outage as quiet would let it settle the wait into a PASS.

    Without this invariant the sequence below settles at poll 2 -- a PASS
    produced by a read that never happened, which is the one direction rule 1
    forbids.
    """
    calls = []

    def fetch(_repo, _sha):
        calls.append(1)
        if len(calls) == 2:
            raise GateError(RATE_LIMIT)
        return [run("Lean CI", "success")]

    code, msg = _wait(fetch)
    assert code == 0, msg
    assert len(calls) == 3, (
        "the failed read must neither advance the quiet streak (settling at "
        "poll 2) nor be retried into a different poll count"
    )


def test_the_cap_counts_consecutive_failures_not_a_lifetime_total():
    """A flapping API must not be mistaken for one that spent its budget.

    Six transient failures are injected, more than the cap, but never two in a
    row: a cumulative counter would raise, a consecutive one settles.
    """
    calls = []

    def fetch(_repo, _sha):
        calls.append(1)
        if len(calls) % 2 == 1:
            raise GateError(RATE_LIMIT)
        return [run("Lean CI", "success")]

    code, msg = _wait(fetch, settle_polls=6)
    assert code == 0, msg
    assert calls.count(1) > pr_gate.MAX_CONSECUTIVE_TRANSIENT_RETRIES, (
        "the scenario must actually exceed the cap in total"
    )


# --- #17681 -- the installation-quota family is distinct ---------------------
#
# The quota 403 keeps the #17262 semantics (transient, retried, rule 1 on
# exhaustion); what changes is the SPACING and the NAMING. All sleeps are
# captured, never real: no test in this file blocks.


@pytest.mark.parametrize(
    "text,expected,why",
    [
        (RATE_LIMIT, True, "the measured #17681 burst signature"),
        (
            "gh api /x failed (exit 1): (HTTP 403)",
            False,
            "a bare 403 is generic transient, not the installation quota",
        ),
        (GENERIC_5XX, False, "upstream 5xx is not the installation quota"),
    ],
)
def test_installation_quota_signature_is_recognised_strictly(text, expected, why):
    assert pr_gate._is_installation_quota_error(GateError(text)) is expected, why
    if expected:
        # strict subset: every quota error is transient, never the converse
        assert pr_gate._is_transient_api_error(GateError(text))


def test_quota_no_reset_backoff_is_capped_then_inconclusive():
    """#26739 -- the no-reset fallback is capped at 300 s cumulative.

    The escalating backoff (30/120/300/600/900) used to hold a runner for
    32.5 minutes on a no-reset installation-quota 403 before the retry cap
    rendered INCONCLUSIVE. The cap stops the fallback at the 300 s cumulative
    horizon (the same horizon as the far-reset cap) and renders INCONCLUSIVE
    there, so the runner is released and pr-gate-stale-sweep replays the leg
    cheaply. NEGATIVE WITNESS: on pre-#26739 main the same scenario sleeps
    [30,120,300,600,900] (1950 s) and raises only at the 6th read.
    """
    calls, sleeps = [], []
    elapsed = [0.0]

    def fetch(_repo, _sha):
        calls.append(1)
        raise GateError(RATE_LIMIT)

    def sleep(seconds):
        sleeps.append(seconds)
        elapsed[0] += seconds

    with pytest.raises(pr_gate.QuotaInconclusive) as excinfo:
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=45, poll_sec=30,
            settle_polls=2, sleep=sleep, fetch=fetch, now=lambda: elapsed[0],
        )
    # 30 + 120 = 150 s of no-reset backoff; the 3rd step (300 s) would push
    # the cumulative to 450 s, past the 300 s cap, so the gate stops there.
    assert sleeps == [30.0, 120.0]
    assert elapsed[0] == 150.0
    assert len(calls) == 3
    assert "cumulative" in str(excinfo.value).lower(), (
        "the INCONCLUSIVE message must name the cumulative no-reset cap"
    )


def test_quota_recovery_within_the_cap_window_uses_real_check_state():
    """A quota that clears WITHIN the 300 s cap window still reaches the real
    verdict: the cap only bites when the outage outlasts the window, in which
    case it renders INCONCLUSIVE (replayable) instead of holding the runner."""
    elapsed = [0.0]
    calls = []

    def fetch(_repo, _sha):
        calls.append(elapsed[0])
        if elapsed[0] < 30:
            raise GateError(RATE_LIMIT)
        return [run("Lean CI", "success")]

    def sleep(seconds):
        elapsed[0] += seconds

    code, message = pr_gate.wait_and_decide(
        "o/r", "sha", "PR gate", timeout_min=45, poll_sec=30,
        settle_polls=2, sleep=sleep, fetch=fetch, now=lambda: elapsed[0],
    )
    assert code == 0, message
    # first read at t=0 fails, one 30 s no-reset backoff, then real state from
    # t=30 (inside the cap window); the settle needs a second quiet poll.
    assert calls == [0.0, 30.0, 60.0]


def test_quota_backoff_never_sleeps_past_the_absolute_deadline():
    """A clock advanced by sleep exposes real deadline overruns."""
    calls, sleeps = [], []
    elapsed = [0.0]

    def fetch(_repo, _sha):
        calls.append(1)
        raise GateError(RATE_LIMIT)

    def sleep(seconds):
        sleeps.append(seconds)
        elapsed[0] += seconds

    with pytest.raises(GateError):
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=0.2, poll_sec=30,
            settle_polls=2, sleep=sleep, fetch=fetch, now=lambda: elapsed[0],
        )
    assert sleeps == [12.0], "the first backoff is clamped to the deadline"
    assert elapsed[0] == 12.0
    assert len(calls) == 2, "the deadline permits only one retry"


def test_generic_transient_keeps_the_hiccup_cadence_and_message():
    """Only the quota signature earns the long backoff: a 503 without the
    `for installation` marker keeps the historical spacing and message."""
    calls, sleeps = [], []

    def fetch(_repo, _sha):
        calls.append(1)
        raise GateError(GENERIC_5XX)

    with pytest.raises(GateError) as excinfo:
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=45, poll_sec=30,
            settle_polls=2, sleep=sleeps.append, fetch=fetch, now=_clock(),
        )
    assert "transient read failure" in str(excinfo.value)
    assert sleeps == [30, 30, 30, 30, 30]


def test_exhausted_quota_is_a_failure_never_a_pass(monkeypatch, capsys):
    """THE #17681 control, at the ``main`` boundary.

    The complaint of #17681 is the MECHANISM of the failure (a hiccup-sized
    retry burning out on an hourly quota), not its existence: flipping the
    exhausted-quota verdict to a pass would break rule 1. This pins that an
    exhausted quota still ends in FAIL exit 1, with the quota family named so
    nobody hunts a content defect -- and no green either."""
    def exhausted(*_args, **_kwargs):
        raise pr_gate.GateError(
            f"{RATE_LIMIT} -- 6 installation-quota read failure(s) in a row: "
            "the check state stayed unreadable (rule 1)"
        )

    monkeypatch.setattr(pr_gate, "wait_and_decide", exhausted)
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    captured = capsys.readouterr()
    assert "installation-quota read failure" in captured.err, (
        "the FAIL annotation must name the quota family"
    )
    assert "cannot establish check state" in captured.err


# --- #30383 -- the user-quota bucket, the second family -----------------------
#
# The installation quota belongs to the GitHub App and is shared by every job
# on GITHUB_TOKEN; the USER quota belongs to the token holder and is shared by
# every local lane that posted under the same login. Before #30383 the second
# signature fell on the generic transient path (5 x poll_sec, then a bare
# GateError naming nothing), which is exactly the state #17681 exists to make
# legible. Same posture -- bounded wait, replayable INCONCLUSIVE, never a pass
# -- distinct name.

USER_RATE_LIMIT = (
    "gh api repos/o/r/commits/sha/check-runs?per_page=100&page=1 failed "
    "(exit 1): gh: API rate limit exceeded for user ID 424242. (HTTP 403)"
)


@pytest.mark.parametrize(
    "text,expected,why",
    [
        (USER_RATE_LIMIT, "user", "the token-holder bucket, verbatim signature"),
        (RATE_LIMIT, "installation", "the App bucket keeps its own family"),
        (GENERIC_5XX, None, "a 5xx is a transient, not a quota bucket"),
        (NOT_FOUND, None, "a 404 is permanent, never a quota"),
    ],
)
def test_quota_family_separates_the_two_buckets(text, expected, why):
    assert pr_gate.quota_family(GateError(text)) == expected, why
    # Both quota buckets stay transient; the converse is false (pinned below).
    if expected:
        assert pr_gate._is_transient_api_error(GateError(text))


def test_user_quota_is_not_the_installation_family():
    """The strict-subset invariant still holds: the Installation predicate
    must NOT grow to swallow the user bucket."""
    exc = GateError(USER_RATE_LIMIT)
    assert pr_gate._is_quota_error(exc)
    assert not pr_gate._is_installation_quota_error(exc)


def test_exhausted_user_quota_renders_its_own_inconclusive_message():
    """The bound message names `user-quota`, and the parser reads it back as
    `quota-user` -- the consumer can tell which bucket ran dry."""
    def fetch(_repo, _sha):
        raise GateError(USER_RATE_LIMIT)

    with pytest.raises(pr_gate.QuotaInconclusive) as excinfo:
        pr_gate.wait_and_decide(
            "o/r", "sha", "PR gate", timeout_min=45, poll_sec=0,
            settle_polls=2, sleep=lambda _s: None, fetch=fetch, now=_clock(),
        )
    message = str(excinfo.value)
    assert "user-quota read failure" in message
    parsed = pr_gate.parse_inconclusive_message(f"INCONCLUSIVE -- {message}")
    assert parsed is not None
    assert parsed["kind"] == "quota-user", parsed


def test_installation_message_keeps_its_historical_bytes():
    """NEGATIVE WITNESS for the refactor: adding a second family must not
    change one byte of the installation message the replay chain reads."""
    exc = GateError(RATE_LIMIT)
    assert pr_gate._quota_inconclusive_message(exc, 6) == (
        f"{RATE_LIMIT} -- 6 installation-quota read failure(s) in a row: "
        "the check state stayed unreadable (rule 1)"
    )
    parsed = pr_gate.parse_inconclusive_message(
        "INCONCLUSIVE -- " + pr_gate._quota_inconclusive_message(exc, 6)
    )
    assert parsed["kind"] == "quota-installation"
