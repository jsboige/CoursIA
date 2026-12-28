"""Ordered claims and reuse of the open-PR inventory in batch mode (#26364)."""

import inspect
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_lane_claim as clc
from coordination import lane_claim_state


def claim(lane, **fields):
    return clc.ClaimEvent(lane=lane, action="open", marker="CLAIMED", **fields)


def delivery(lane, ref):
    return clc.ClaimEvent(lane=lane, action="close", marker="DELIVERED", pr_ref=ref)


def test_scoped_override_reduces_declared_paths_in_order_without_mutating_inputs():
    keep = claim("keep", paths=["b.py"], live_paths=["a.py"])
    override = clc.ClaimEvent(lane="winner", action="override", paths=["a*"])
    unknown = delivery(None, 1)
    events = [keep, claim("hit", paths=["a.py"]), claim("wide"),
              claim("dead", paths=["gone"], empty_scope=["gone"]),
              unknown, override]
    before = [dict(ev) for ev in events]
    active, unattributed = lane_claim_state.compute_active_claims(
        ((ev, None) for ev in events),
        claim_scope_effectively_epic_wide=clc._claim_scope_effectively_epic_wide,
        scopes_intersect=clc._scopes_intersect,
    )
    assert list(active) == ["keep", "winner"]
    assert active["keep"] is keep and active["winner"] is override
    assert unattributed == [unknown]
    assert events == before


def test_delivery_annotations_survive_later_replacement(monkeypatch):
    seen = []

    def fetch(number):
        seen.append(number)
        return {1: "MERGED", 2: "OPEN", 3: "CLOSED"}[number], None

    monkeypatch.setattr(clc, "_fetch_pr_state", fetch)
    first, other, last = delivery("a", 1), delivery("b", 2), delivery("b", 3)
    unknown, replacement = delivery(None, 4), claim("a")
    active, skipped = clc.compute_active_claims([first, other, unknown, last, replacement])
    assert seen == [1, 2, 3]
    assert first["locked"] is True and first["pr_state"] == "MERGED"
    assert other["pr_state"] == "OPEN" and last["pr_state"] == "CLOSED"
    assert skipped == [unknown] and "pr_state" not in unknown
    assert list(active) == ["a"] and active["a"] is replacement


def test_missing_injected_state_and_permanent_lookup_failure(monkeypatch):
    def fetch(number):
        return None, "schema error"

    monkeypatch.setattr(clc, "_fetch_pr_state", fetch)
    missing = delivery("a", 1)
    assert clc.compute_active_claims([claim("a"), missing], pr_states={}) == ({}, [])
    assert missing["pr_state"] is None and "pr_state_error" not in missing
    failed = delivery("a", 1)
    active, _ = clc.compute_active_claims([failed])
    assert active["a"] is failed and failed["pr_state_error"] == "schema error"


def test_run_check_stays_an_orchestrator():
    assert len(inspect.getsourcelines(clc._run_check)[0]) < 200


@pytest.fixture
def batch(monkeypatch):
    marker = "[DELIVERED] lane other:CoursIA -- PR #42 -- paths: new.py"
    issues = {"1": {"number": 1, "comments": [{"body": marker}]},
              "2": {"number": 2, "comments": []}}
    monkeypatch.setattr(clc, "_SNAPSHOT", {"issues": issues, "prs": {"42": "OPEN"}})
    monkeypatch.setattr(clc, "_PREFETCHED_PR_REFS", {})
    monkeypatch.setattr(clc, "_OPEN_PRS_CACHE_PATH", None)
    monkeypatch.setattr(clc, "_PR_STATE_CACHE", {42: ("OPEN", None)})
    monkeypatch.setattr(clc, "_PR_FILES_CACHE", {})
    inventory = {"number": 42, "baseRefName": "main", "headRefOid": "abc",
                 "files": [{"path": "new.py"}, {"path": "old.py"}],
                 "renames": ["old.py"]}
    monkeypatch.setattr(clc, "_OPEN_PRS_MEMO", [inventory])
    calls, observed = [], []

    def run(command, **kwargs):
        calls.append(command)
        data = {"files": [{"path": "actual.py"}]}
        return subprocess.CompletedProcess(command, 0, json.dumps(data), "")

    def check(payload, lane, **kwargs):
        observed.append(kwargs["pr_files"])
        return 0

    monkeypatch.setattr(clc.subprocess, "run", run)
    monkeypatch.setattr(clc, "_run_check", check)
    return inventory, calls, observed


def test_warm_states_use_new_names_only_and_leave_occupation_intact(batch):
    inventory, calls, observed = batch
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert calls == []
    assert observed == [{42: ["new.py"]}, {}]
    assert inventory["files"] == [{"path": "new.py"}, {"path": "old.py"}]


@pytest.mark.parametrize("patch", [
    {"baseRefName": "feature"}, {"files": []}, {"files": [{"path": "a"}, {}]},
    {"renames": None}, {"headRefOid": None}, {"renames": ["missing.py"]},
    {"files": [{"path": f"f{n}"} for n in range(101)], "renames": []},
])
def test_stacked_or_incomplete_inventory_keeps_direct_reader(batch, patch):
    inventory, calls, observed = batch
    inventory.update(patch)
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert calls == [["gh", "pr", "view", "42", "--json", "files"]]
    assert observed == [{42: ["actual.py"]}, {}]


@pytest.mark.parametrize("cached", [None, ["fresh.py"]])
def test_existing_file_cache_takes_precedence(batch, cached):
    _, calls, observed = batch
    clc._PR_FILES_CACHE[42] = cached
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert calls == []
    assert observed == [({42: cached} if cached else {}), {}]


def test_merged_delivery_gets_no_in_flight_files(batch):
    _, calls, observed = batch
    clc._PR_STATE_CACHE[42] = ("MERGED", None)
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert calls == [] and observed == [{}, {}]
    assert 42 not in clc._PR_FILES_CACHE


@pytest.mark.parametrize("head,base,expected", [
    ("abc", "main", "new.py"), ("def", "main", "actual.py"),
    ("abc", "feature", "actual.py"),
])
def test_grouped_state_must_confirm_inventory_revision(batch, monkeypatch, head, base, expected):
    inventory, calls, observed = batch
    clc._SNAPSHOT.pop("prs")
    monkeypatch.setattr(clc, "_OPEN_PRS_MEMO", None)
    monkeypatch.setattr(clc, "_read_open_prs_cache", lambda: [inventory])
    monkeypatch.setattr(clc, "_repo_slug", lambda: "org/repo")

    def graphql(query, variables):
        assert "headRefOid" in query and "baseRefName" in query
        pr = {"number": 42, "state": "OPEN", "headRefOid": head, "baseRefName": base}
        return {"data": {"repository": {"p0": pr}}}

    monkeypatch.setattr(clc, "_gh_graphql", graphql)
    assert clc._prefetch_pr_states([42, 43]) == {42: "OPEN"}
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert observed == [{42: [expected]}, {}]
    assert len(calls) == int(expected == "actual.py")


def test_disk_inventory_alone_does_not_replace_direct_reader(batch, monkeypatch):
    inventory, calls, observed = batch
    monkeypatch.setattr(clc, "_OPEN_PRS_MEMO", None)
    monkeypatch.setattr(clc, "_read_open_prs_cache", lambda: [inventory])
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert len(calls) == 1 and observed == [{42: ["actual.py"]}, {}]


def test_cold_states_keep_grouped_file_reader(batch, monkeypatch):
    _, calls, observed = batch
    clc._PR_STATE_CACHE.clear()
    monkeypatch.setattr(clc, "_prefetch_pr_states", lambda refs: {42: "OPEN"})
    monkeypatch.setattr(clc, "_prefetch_pr_files", lambda refs: {42: ["grouped.py"]})
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert calls == [] and observed == [{42: ["grouped.py"]}, {}]


def test_unverified_memo_from_session_file_keeps_direct_reader(batch, monkeypatch):
    _, calls, observed = batch
    monkeypatch.setattr(clc, "_OPEN_PRS_CACHE_PATH", "session.json")
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert len(calls) == 1 and observed == [{42: ["actual.py"]}, {}]


def _second_delivery():
    comments = clc._SNAPSHOT["issues"]["1"]["comments"]
    comments.append({"body": "[DELIVERED] lane b:CoursIA -- PR #43 -- paths: f100"})
    clc._SNAPSHOT["prs"]["43"] = "OPEN"


def test_no_partial_reuse_when_a_large_pr_shares_the_issue(batch, monkeypatch):
    inventory, calls, observed = batch
    _second_delivery()
    clc._PR_STATE_CACHE[43] = ("OPEN", None)
    paths = [f"f{n}" for n in range(101)]
    clc._OPEN_PRS_MEMO.append(dict(inventory, number=43, renames=[],
                                   files=[{"path": p} for p in paths]))

    def grouped(refs):
        assert refs == [42, 43]
        return {42: ["new.py"], 43: paths[:100]}

    monkeypatch.setattr(clc, "_prefetch_pr_files", grouped)
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert calls == []
    assert observed == [{42: ["new.py"], 43: paths[:100]}, {}]


def test_mixed_state_batch_prefetches_cold_refs_despite_bad_file_cache(batch, monkeypatch):
    _, _, observed = batch
    _second_delivery()
    monkeypatch.setattr(clc, "_OPEN_PRS_MEMO", None)
    monkeypatch.setattr(clc, "_read_open_prs_cache",
                        lambda: pytest.fail("inventory read before cold prefetch"))
    prefetched = []

    def states(refs):
        prefetched.extend(refs)
        return {43: "OPEN"}

    monkeypatch.setattr(clc, "_prefetch_pr_states", states)
    monkeypatch.setattr(clc, "_prefetch_pr_files", lambda refs: {43: ["grouped.py"]})
    clc.check_issues_batch(["1", "2"], "caller:CoursIA")
    assert prefetched == [43]
    assert observed == [{42: ["actual.py"], 43: ["grouped.py"]}, {}]


def test_partial_snapshot_cannot_prime_a_live_issues_grouped_read(batch, monkeypatch):
    _, calls, observed = batch
    clc._SNAPSHOT["issues"].pop("2")
    clc._PR_STATE_CACHE[43] = ("OPEN", None)
    comments = clc._SNAPSHOT["issues"]["1"]["comments"] + [
        {"body": "[DELIVERED] lane b:CoursIA -- PR #43 -- paths: f100"}
    ]
    monkeypatch.setattr(clc, "_gh_issue_comments", lambda n: {"number": 2, "comments": comments})
    paths = [f"f{n}" for n in range(100)]
    monkeypatch.setattr(clc, "_prefetch_pr_files", lambda refs: {42: ["new.py"], 43: paths})
    clc.check_issues_batch(["2", "1"], "caller:CoursIA")
    assert calls == []
    assert observed == [{42: ["new.py"], 43: paths}, {42: ["new.py"]}]
