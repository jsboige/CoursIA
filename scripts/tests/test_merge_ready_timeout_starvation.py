"""Witnesses for merge_ready timeout starvation (dispatch c0175, #28973).

These tests simulate a bounded pass with expensive timed-out PR evaluations
and verify the acceptance criterion: at least 20 PRs are evaluated.

Since #30525 (dispatch c0259), this file also carries the witnesses of the
DEGRADED MODE's deadline. Measured on 2026-12-04: that deadline was 20 s,
while an evaluation that actually merges costs 117 s (p10) / 186 s (median)
/ 372 s (p90) over 2 118 merges since 2026-11-10 -- so the degraded mode was
a WALL: 38 approved PRs expired one after the other at 20 s each. The
witnesses below prove the wall is gone:

- an evaluation of ORDINARY duration MERGES in degraded mode (the criterion
  the issue asks for in this very file -- not merely "the pass reaches 20
  evaluations");
- the degraded deadline is derived from that MEASUREMENT;
- the number of evaluations per pass follows from that deadline (the
  measured trade-off: fewer evaluations, but ones that complete);
- a PR whose evaluation timed out is re-ordered to the END of the next pass
  (#28973), and the re-ordering is TRANSIENT -- a PR that merged leaves
  the deferred set on its own.
"""

import importlib.util
import json
import sys
from pathlib import Path

import pytest

from scripts.tests.test_merge_ready import ScriptedRunner

MERGE_READY_PATH = Path(__file__).resolve().parents[1] / "coordination" / "merge_ready.py"
_spec = importlib.util.spec_from_file_location("merge_ready_timeout_test", MERGE_READY_PATH)
mr = importlib.util.module_from_spec(_spec)
sys.modules["merge_ready_timeout_test"] = mr
_spec.loader.exec_module(mr)

NORMAL_COST = 5.0
TIMEOUT_COST = 600.0
NORMAL_PR_DEADLINE = 90.0  # default budget consumed by the post-#28966 base
PRS = tuple(range(1, 31))
TIMING_OUT = (1, 4, 7, 10, 13, 16, 19, 22)


class FakeClock:
    """Pass clock advanced by the fake runner."""

    def __init__(self):
        self.now = 1000.0

    def __call__(self):
        return self.now

    def advance(self, seconds):
        self.now += seconds


class TimedRunner:
    """Small runner fake that supplies only the merge_ready inputs under test."""

    def __init__(self, clock, timeouts=(), prs=()):
        self.clock = clock
        self.timeouts = set(timeouts)
        self.prs = tuple(prs)
        self.budget = None
        self.budgets = []
        self.viewed = []

    def set_pr_budget(self, budget_s):
        self.budget = budget_s
        self.budgets.append(budget_s)

    def run(self, cmd, env=None):
        c = list(cmd)
        if c[:2] == ["gh", "api"] and "/commits?sha=main" in c[2]:
            return mr.RunResult(0, "\n".join("a" * 40 for _ in range(50)), "")
        if c[:2] == ["gh", "api"] and "/check-runs?" in c[2]:
            check = {
                "name": "Scripts Tests (CPU)",
                "conclusion": "success",
                "status": "completed",
                "started_at": "2026-11-28T00:00:00Z",
                "output": {"title": "", "summary": ""},
                "details_url": "",
            }
            return mr.RunResult(0, json.dumps(check), "")
        if c[:3] == ["gh", "pr", "list"]:
            rows = [{"number": pr, "latestReviews": []} for pr in self.prs]
            return mr.RunResult(0, json.dumps(rows), "")
        if c[:3] == ["gh", "pr", "view"] and len(c) > 3:
            pr = int(c[3])
            self.viewed.append(pr)
            if pr in self.timeouts:
                self.clock.advance(min(TIMEOUT_COST, self.budget or TIMEOUT_COST))
                return mr.RunResult(mr.TIMEOUT_RC, "", "simulated timeout")
            self.clock.advance(min(NORMAL_COST, self.budget or NORMAL_COST))
            return mr.RunResult(0, json.dumps(_view(pr)), "")
        if c[:2] == ["gh", "auth"]:
            return mr.RunResult(0, "token", "")
        if c[:2] == ["gh", "api"]:
            return mr.RunResult(0, "[]", "")
        return mr.RunResult(0, "", "")


def _view(pr):
    return {
        "number": pr,
        "title": f"Test PR {pr}",
        "state": "OPEN",
        "isDraft": False,
        "baseRefName": "main",
        "headRefOid": "0123456789abcdef0123456789abcdef01234567",
        "mergeable": "MERGEABLE",
        "reviewDecision": "APPROVED",
        "files": [],
        "labels": [],
        "reviews": [],
    }


def _empty_stack_index():
    return {}


@pytest.fixture
def clock(monkeypatch):
    value = FakeClock()
    monkeypatch.setattr(mr, "_clock", value)
    monkeypatch.setattr(mr.gate, "default_stack_index", _empty_stack_index)
    return value


def _run(tmp_path, runner, extra=()):
    journal = tmp_path / "journal.jsonl"
    hold_file = tmp_path / "hold.txt"
    hold_file.write_text("", encoding="utf-8")
    rc = mr.run(
        ["--journal", str(journal), "--hold-file", str(hold_file), "--max", "1000", *extra],
        runner=runner,
    )
    lines = []
    if journal.is_file():
        lines = [
            json.loads(row)
            for row in journal.read_text(encoding="utf-8").splitlines()
            if row.strip()
        ]
    return rc, lines


def test_a_pass_with_timeouts_evaluates_at_least_twenty_prs(tmp_path, clock):
    runner = TimedRunner(clock=clock, timeouts=TIMING_OUT, prs=PRS)
    rc, _lines = _run(tmp_path, runner)
    assert rc == 0
    assert len(runner.viewed) >= 20, f"evaluated {len(runner.viewed)} PRs"


def test_timeout_budget_switches_to_degraded_pr_deadline(tmp_path, clock):
    runner = TimedRunner(clock=clock, timeouts=TIMING_OUT, prs=PRS)
    rc, _lines = _run(tmp_path, runner)
    assert rc == 0
    deadlines = [budget for budget in runner.budgets if budget is not None]
    assert NORMAL_PR_DEADLINE in deadlines
    assert mr.PR_EVALUATION_FLOOR_S in deadlines
    assert max(deadlines) > min(deadlines)


def test_disabling_timeout_budget_falsifies_the_acceptance_criterion(tmp_path, clock):
    runner = TimedRunner(clock=clock, timeouts=TIMING_OUT, prs=PRS)
    rc, _lines = _run(tmp_path, runner, extra=("--timeout-budget-s", "1000000"))
    assert rc == 0
    assert len(runner.viewed) < 20, f"falsification invalid: {len(runner.viewed)}"


def test_timeout_budget_handles_timeouts_without_prior_journal_entries(tmp_path, clock):
    runner = TimedRunner(clock=clock, timeouts=TIMING_OUT, prs=PRS)
    rc, _lines = _run(tmp_path, runner)
    assert rc == 0
    assert len(runner.viewed) >= 20, f"evaluated {len(runner.viewed)} PRs"


def test_human_report_names_timeout_budget_and_degraded_mode(tmp_path, capsys, clock):
    runner = TimedRunner(clock=clock, timeouts=TIMING_OUT, prs=PRS)
    rc, _lines = _run(tmp_path, runner)
    assert rc == 0
    output = capsys.readouterr().out
    assert "timeouts :" in output
    assert "MODE DEGRADE" in output


# --- #30525 : the degraded deadline, measured ------------------------------
#
# The degraded mode used to hand every following PR a 20 s deadline -- BELOW
# the cost of every evaluation that had ever merged (186 s median). The mode
# degraded into a wall: 38 approved PRs expired one after the other.
#
# DURATION MODEL
# --------------
# The runner below is the scripted one of `test_merge_ready.py` (the whole
# merge path) plus a DURATION model. The cost of an evaluation is charged on
# its FIRST call (`gh pr view`):
#
# - cost <= deadline: the evaluation completes;
# - cost >  deadline: the call is killed with TIMEOUT_RC (124), exactly as
#   the real runner kills a subprocess past the deadline -- the PR is then
#   SEIZED (never red).
#
# That is a deliberate simplification: the real runner may kill a LATER
# command. The MEASURABLE effect is identical (a `timeout:` verdict, a
# seized PR, a timeout counted in the cumulative budget), and that effect is
# what these witnesses assert.


#: Median duration of an evaluation that ends in a merge (measured on
#: 2026-12-05 over 2 118 merges since 2026-11-10).
DURATION_MEDIANE_EVALUATION_S = 186.0


class RunnerDuree(ScriptedRunner):
    """The scripted runner, plus a duration model for an evaluation.

    ``vuees`` carries the ``(PR, deadline it was evaluated under)`` pairs:
    the deadline is MEASURED where it applies, not re-read from a constant.
    """

    def __init__(self, durees, prs, **kwargs):
        super().__init__(prs=prs, **kwargs)
        self.durees = dict(durees)
        self.budget = None
        self.vuees: list[tuple[int, float | None]] = []
        self.clock = FakeClock()

    def set_pr_budget(self, budget_s):
        self.budget = budget_s

    def run(self, cmd, env=None):
        c = list(cmd)
        if c[:3] == ["gh", "pr", "view"] and len(c) > 3 and c[3].isdigit():
            pr = int(c[3])
            deadline = self.budget
            self.vuees.append((pr, deadline))
            cost = self.durees.get(pr, 5.0)
            if deadline is not None and cost > deadline:
                # The deadline kills the evaluation: it does not complete.
                self.clock.advance(deadline)
                return mr.RunResult(mr.TIMEOUT_RC, "", "delai depasse")
            self.clock.advance(cost)
        return super().run(cmd, env)

    def deadline_of(self, pr: int):
        for number, deadline in self.vuees:
            if number == pr:
                return deadline
        return None


def _run_apply(tmp_path, runner, extra=()):
    """A pass that really merges (the verdict `merged` requires --apply)."""
    journal = tmp_path / "journal.jsonl"
    hold_file = tmp_path / "hold.txt"
    hold_file.write_text("", encoding="utf-8")
    rc = mr.run(
        ["--journal", str(journal), "--hold-file", str(hold_file),
         "--max", "1000", "--apply", *extra],
        runner=runner,
    )
    lines = []
    if journal.is_file():
        lines = [
            json.loads(row)
            for row in journal.read_text(encoding="utf-8").splitlines()
            if row.strip()
        ]
    return rc, lines, journal


def test_an_ordinary_evaluation_merges_in_degraded_mode(tmp_path, clock):
    """A PR evaluated in degraded mode MERGES.

    Scenario measured on 2026-12-04: PR 501 exhausts the cumulative timeout
    budget (`PASS_TIMEOUT_BUDGET_S`), so the following PRs are evaluated in
    degraded mode. PR 502 costs 186 s -- the measured median of an
    evaluation that ends in a merge: it must complete.

    Under the old code (a 20 s degraded deadline), PR 502 expired instead of
    completing -- the measured wall (38 approved PRs expired in a row).
    """
    runner = RunnerDuree(
        durees={501: 1500.0, 502: DURATION_MEDIANE_EVALUATION_S},
        prs=(501, 502),
    )
    runner.clock = clock
    rc, lines, _journal = _run_apply(tmp_path, runner)

    assert rc == 0
    par_pr = {row["pr"]: row for row in lines}
    assert par_pr[501]["reason"].startswith("timeout:"), par_pr[501]
    assert 502 in [pr for pr, _ in runner.vuees], runner.vuees
    # It COMPLETES: the verdict is neither a timeout nor a refusal.
    assert par_pr[502]["verdict"] == "merged", par_pr[502]


def test_the_degraded_deadline_lets_the_measured_median_through(tmp_path, clock):
    """The degraded deadline is checked AGAINST THE MEASUREMENT.

    It must let a median-duration evaluation (186 s) through: otherwise the
    degraded mode makes every merge impossible, which is the measured
    defect. It equals the measured threshold (the p75 of the durations of
    the evaluations that complete), and it applies only AFTER the degraded
    mode is reached -- the first PR is evaluated under the ordinary
    deadline.
    """
    runner = RunnerDuree(
        durees={601: 1500.0, 602: DURATION_MEDIANE_EVALUATION_S},
        prs=(601, 602),
    )
    runner.clock = clock
    rc, _lines, _journal = _run_apply(tmp_path, runner)

    assert rc == 0
    echeance_normale = runner.deadline_of(601)
    echeance_degradee = runner.deadline_of(602)
    assert echeance_normale == mr.PR_DEADLINE_S, echeance_normale
    assert echeance_degradee is not None, "PR 602 was never evaluated"
    assert echeance_degradee >= DURATION_MEDIANE_EVALUATION_S, (
        f"degraded deadline {echeance_degradee} s: below the measured median "
        f"({DURATION_MEDIANE_EVALUATION_S} s), no merge can complete"
    )
    # The deadline comes from the MEASUREMENT, not from a convention.
    assert echeance_degradee == mr.PR_EVALUATION_FLOOR_S, echeance_degradee


def test_the_number_of_evaluations_per_pass_follows_the_deadline(tmp_path, clock):
    """Fewer evaluations per pass: the measured trade-off of the defect.

    A longer deadline means fewer evaluations inside the same pass budget.
    That is the trade-off the dispatch asked for: an evaluation that
    COMPLETES is worth more than an evaluation that expires.
    """
    runner = RunnerDuree(durees={701: 1500.0}, prs=(701,))
    runner.clock = clock
    rc, _lines, _journal = _run_apply(tmp_path, runner)

    assert rc == 0
    # The pass budget (2 700 s) divided by the measured deadline (275 s)
    # gives the target number of evaluations -- and it is LOWER than 20.
    visees = int(mr.PASS_BUDGET_S // mr.PR_EVALUATION_FLOOR_S)
    assert visees < mr.MIN_EVALUATIONS_PER_PASS, visees
    assert visees * mr.PR_EVALUATION_FLOOR_S <= mr.PASS_BUDGET_S


def test_a_timed_out_pr_is_reordered_to_the_end_of_the_next_pass(tmp_path, clock):
    """A PR that expired must not consume the budget before the others.

    Second pass: PR 801 (which expired) is evaluated AFTER PR 802, which
    did not. That is the track asked for by #28973.
    """
    journal = tmp_path / "journal.jsonl"
    # Journal of the previous pass: PR 801 expired.
    journal.write_text(
        json.dumps(
            {
                "ts": "2026-12-05T00:00:00Z",
                "pr": 801,
                "head": "abc",
                "verdict": "skipped",
                "reason": "timeout:delai depasse",
                "merged": False,
                "review": "approved",
                "stack": "measured",
            }
        )
        + "\n",
        encoding="utf-8",
    )

    runner = RunnerDuree(durees={801: 5.0, 802: 5.0}, prs=(801, 802))
    runner.clock = clock
    rc, _lines, _journal = _run_apply(tmp_path, runner)

    assert rc == 0
    assert runner.vuees, "no PR was evaluated"
    ordre = [pr for pr, _ in runner.vuees]
    assert ordre[-1] == 801, (
        f"PR 801 (expired) must be evaluated last, order: {ordre}"
    )


def test_a_merged_pr_is_not_deferred_anymore(tmp_path, clock):
    """The re-ordering is TRANSIENT: a PR that merged leaves the deferred set.

    The deferred set is read from the journal. A PR that merged carries no
    timeout line any more, so it is no longer deferred on the next pass.
    Without that, a successful PR would stay punished by an old timeout.
    """
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        json.dumps(
            {
                "ts": "2026-12-05T00:00:00Z",
                "pr": 901,
                "head": "abc",
                "verdict": "merged",
                "reason": None,
                "merged": True,
                "review": "approved",
                "stack": "measured",
            }
        )
        + "\n",
        encoding="utf-8",
    )

    runner = RunnerDuree(durees={901: 5.0, 902: 5.0}, prs=(901, 902))
    runner.clock = clock
    rc, _lines, _journal = _run_apply(tmp_path, runner)

    assert rc == 0
    ordre = [pr for pr, _ in runner.vuees]
    assert ordre[0] == 901, (
        f"PR 901 (which merged) must not be deferred, order: {ordre}"
    )
