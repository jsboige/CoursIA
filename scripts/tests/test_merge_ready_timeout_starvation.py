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

import datetime as dt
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


# --- #30525 (review du 05/12) : le report voit la PAUSE REELLE -----------
#
# La premiere version du report lisait les "50 dernieres lignes" du journal.
# Sur le journal de production (187 Mo, 05/12), une passe ecrit UNE LIGNE
# PAR PR du pool : d'abord les PRs qu'elle EVALUE (dont celles qui
# expirent), puis le bloc des PRs qu'elle n'a pas evaluees. Les 50 dernieres
# lignes ne contenaient donc AUCUNE expiration -- le report etait
# structurellement AVEUGLE, et la lecture coutait 3,0 s et 1,6 Gio de pic
# par passe (read_text des 187 Mo).
#
# Les temoins ci-dessous sont construits sur un journal REALISTE : une passe
# complete, bloc "non evaluees" compris.


def _ligne_journal(ts, pr, reason, verdict="skipped", merged=False):
    """Une ligne de journal, dans la forme reelle du 05/12."""
    return json.dumps(
        {
            "ts": ts,
            "pr": pr,
            "head": "abc",
            "verdict": verdict,
            "reason": reason,
            "merged": merged,
            "review": "approved",
            "stack": "measured",
        }
    )


def _journal_de_passe_reelle(path, n_expirations=30, n_non_evaluees=80):
    """Une PAUSE REELLE : les expirations, puis le bloc des PRs non evaluees.

    Forme mesuree sur le journal de production le 05/12 : la passe ecrit
    d'abord les PRs qu'elle EVALUE (dont celles qui expirent), puis une
    ligne par PR qu'elle n'a pas evaluee. Le bloc final compte plus de 50
    lignes `pass-budget-exceeded` -- c'est exactement ce qui rendait la
    lecture par nombre de lignes aveugle.

    Rend le jeu des PRs expirees.
    """
    ts = dt.datetime(2026, 12, 5, 1, 36, 27, tzinfo=dt.timezone.utc)
    lignes = []
    expirations = set()
    for i in range(n_expirations):
        pr = 30000 + i
        motif = ("combined-tree-timeout", "slot-collision-timeout", "b0-timeout")[i % 3]
        lignes.append(_ligne_journal(ts.strftime("%Y-%m-%dT%H:%M:%SZ"), pr, motif))
        expirations.add(pr)
        ts += dt.timedelta(seconds=20)
    for i in range(n_non_evaluees):
        pr = 31000 + i
        # Le bloc des PRs NON EVALUEES : d'abord celles que la passe n'a pas
        # atteint (budget epuise), puis celles qu'elle a ecartees d'emblee.
        motif = (
            "unevaluated / pass-budget-exceeded"
            if i < n_non_evaluees - 20
            else "no-coordinator-approval"
        )
        lignes.append(_ligne_journal(ts.strftime("%Y-%m-%dT%H:%M:%SZ"), pr, motif))
        ts += dt.timedelta(seconds=1)
    path.write_text("\n".join(lignes) + "\n", encoding="utf-8")
    return expirations


def test_le_report_voit_les_expirations_d_une_passe_reelle(tmp_path):
    """Le report doit voir les expirations d'une passe REELLE.

    Sur le journal de production, les 50 dernieres lignes ne contenaient
    aucune expiration (le bloc des PRs non evaluees les precedait de plus de
    50 lignes) : le report etait structurellement aveugle.
    """
    journal = tmp_path / "journal.jsonl"
    attendus = _journal_de_passe_reelle(journal)
    differees = mr.read_pass_deferred(journal)
    assert differees == attendus, (
        f"{len(differees)} expiration(s) vue(s), {len(attendus)} attendues : "
        "le report doit lire une FENETRE DE TEMPS, pas les N dernieres lignes"
    )


def test_le_journal_n_est_pas_lu_entierement(tmp_path, monkeypatch):
    """Le journal de production fait 187 Mo : il ne doit pas etre lu en bloc.

    La lecture par `read_text` coutait 3,0 s et 1,6 Gio de pic par passe
    (#30525, review du 05/12). Le temoin interdit la lecture integrale.
    """
    journal = tmp_path / "journal.jsonl"
    _journal_de_passe_reelle(journal)

    def _interdit(*args, **kwargs):
        raise AssertionError(
            "le journal ne doit pas etre lu entierement (187 Mo en production)"
        )

    monkeypatch.setattr(Path, "read_text", _interdit)
    differees = mr.read_pass_deferred(journal)
    assert len(differees) == 30, len(differees)


def test_une_expiration_hors_fenetre_est_oubliee(tmp_path):
    """Le report porte sur les PASSES RECENTES, pas sur toute l'histoire.

    Une expiration vieille de trois heures ne vaut plus report : la passe
    qui suit n'a pas a en tenir compte (la PR sera de nouveau evaluee, et
    si elle expire a nouveau, elle sera reportee a ce moment-la).
    """
    journal = tmp_path / "journal.jsonl"
    base = dt.datetime(2026, 12, 5, 1, 36, 27, tzinfo=dt.timezone.utc)
    vieille = (base - dt.timedelta(hours=3)).strftime("%Y-%m-%dT%H:%M:%SZ")
    recente = base.strftime("%Y-%m-%dT%H:%M:%SZ")
    journal.write_text(
        "\n".join(
            [
                _ligne_journal(vieille, 40001, "combined-tree-timeout"),
                _ligne_journal(recente, 40002, "combined-tree-timeout"),
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    differees = mr.read_pass_deferred(journal)
    assert 40002 in differees, differees
    assert 40001 not in differees, (
        "une expiration hors de la fenetre des passes recentes ne vaut plus "
        "report : le report est un report de PASSES, pas une sanction"
    )


def test_une_pr_qui_aboutit_apres_son_expiration_n_est_plus_differee(tmp_path):
    """Le report est PASSAGER : une PR qui aboutit n'est plus differee."""
    journal = tmp_path / "journal.jsonl"
    base = dt.datetime(2026, 12, 5, 1, 36, 27, tzinfo=dt.timezone.utc)
    ts1 = base.strftime("%Y-%m-%dT%H:%M:%SZ")
    ts2 = (base + dt.timedelta(minutes=5)).strftime("%Y-%m-%dT%H:%M:%SZ")
    journal.write_text(
        "\n".join(
            [
                _ligne_journal(ts1, 50001, "combined-tree-timeout"),
                _ligne_journal(ts2, 50001, None, verdict="merged", merged=True),
            ]
        )
        + "\n",
        encoding="utf-8",
    )
    assert mr.read_pass_deferred(journal) == set()


def test_le_report_remet_en_fin_une_pr_expiree_d_une_passe_reelle(tmp_path, clock):
    """Bout-en-bout sur un journal REALISTE : l'expiree passe en fin d'ordre."""
    journal = tmp_path / "journal.jsonl"
    expirations = _journal_de_passe_reelle(journal)
    expiree = min(expirations)
    autre = 32000

    runner = RunnerDuree(durees={expiree: 5.0, autre: 5.0}, prs=(expiree, autre))
    runner.clock = clock
    rc, _lines, _journal = _run_apply(tmp_path, runner)

    assert rc == 0
    ordre = [pr for pr, _ in runner.vuees]
    assert ordre[-1] == expiree, (
        f"PR {expiree} (expiree dans la passe precedente) doit etre evaluee "
        f"en dernier, ordre: {ordre}"
    )
