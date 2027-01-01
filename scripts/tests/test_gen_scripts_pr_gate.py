"""Unit tests of `scripts/pr_gate.py`, written by a local model, kept by execution.

A test is here because it passes on the code of commit 0102d12fc562 (the `main` of 01/01) and fails on at
least one modified version of the function it covers. The figure next to each
function is the share of its modified versions that these tests detect.
A failure means the behaviour changed: if that is what you wanted, update or
delete the test. Generator: jsboige/jsboige-mcp-servers, servers/sk-agent/harness/unit_tests.
"""

import copy
import importlib.util
import pytest
import sys
from pathlib import Path
from typing import Any
from unittest.mock import patch

SOURCE = (Path(__file__).resolve().parent / "../pr_gate.py").resolve()


def _load():
    if str(SOURCE.parent) not in sys.path:
        sys.path.insert(0, str(SOURCE.parent))
    spec = importlib.util.spec_from_file_location("gen_pr_gate", SOURCE)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


mod = _load()


@pytest.fixture(autouse=True)
def _module_as_loaded():
    """What a test replaces in the module does not outlive the test."""
    before = dict(vars(mod))
    # The caches are dicts: restoring the REFERENCES is not enough, their
    # CONTENTS would survive the test and make the order of the tests matter.
    caches = {
        name: dict(getattr(mod, name))
        for name in ("_JOBS_BY_RUN", "_GITHUB_READ_CACHE")
        if isinstance(getattr(mod, name, None), dict)
    }
    yield
    vars(mod).clear()
    vars(mod).update(before)
    for name, content in caches.items():
        getattr(mod, name).clear()
        getattr(mod, name).update(content)


# _canary_verdict: 12 of 12 modified versions detected
def test_canary_verdict_lists_roster_sorted_truncated_at_three():
    checks = [{"name": "Some Other Job", "conclusion": "failure"}]
    roster = frozenset({"Other", "Code Quality", "Scripts Tests", "Yet Another"})
    with patch.object(mod.pr_gate_skip_token, "verdict_note", return_value="") as skip_note:
        result = mod._canary_verdict(checks, roster)
    assert result == (
        1,
        "FAIL -- platform did not deliver: no always-on check observed "
        "(expected one of: Code Quality, Other, Scripts Tests ...). A settled "
        "set with none of the always-on workflows means CI was never created "
        "for this PR (#9858).",
    )
    skip_note.assert_called_once_with("")


def test_canary_verdict_lists_every_roster_item_when_no_truncation():
    checks = [{"name": "Some Other Job", "conclusion": "failure"}]
    roster = frozenset({"Other", "Code Quality", "Scripts Tests"})
    with patch.object(mod.pr_gate_skip_token, "verdict_note", return_value="") as skip_note:
        result = mod._canary_verdict(checks, roster)
    assert result == (
        1,
        "FAIL -- platform did not deliver: no always-on check observed "
        "(expected one of: Code Quality, Other, Scripts Tests). A settled "
        "set with none of the always-on workflows means CI was never created "
        "for this PR (#9858).",
    )
    skip_note.assert_called_once_with("")


# _foreign_suite_detail: 12 of 12 modified versions detected
@pytest.fixture
def response():
    return {
        "check_suite": {"id": 42},
        "details_url": "https://github.com/o/r/actions/runs/77/jobs/1",
    }


def test_foreign_suite_detail_actions_workflow_has_no_warning(response):
    response["details_url"] = "https://github.com/o/r/actions/runs/77"
    assert mod._foreign_suite_detail(response, "PR gate") is None


def test_foreign_suite_detail_foreign_suite_boundary_substring_warns():
    response = {
        "details_url": "https://example.invalid/actions/runs",
        "check_suite": {"id": 10},
    }
    expected = (
        "[pr-gate] WARN -- check-run `PR gate` poste dans une suite ETRANGERE "
        "(details_url hors /actions/runs/) : suite id=10 ; une suite "
        "`dynamic`/etrangere n'est pas relancable, le rouge ne sera pas "
        "remplace par le sweep (#21505)."
    )
    assert mod._foreign_suite_detail(response, "PR gate") == expected


# _gh_etag: 6 of 6 modified versions detected
@pytest.mark.parametrize(
    ("header_block", "expected"),
    [
        ("ETag: abc123", "abc123"),
        ("etag: abc123", "abc123"),
        ("ETAG: abc123", "abc123"),
        ("etag:  abc123  ", "abc123"),
        (
            "X-RateLimit-Remaining: 5\n"
            "ETag: abc123\n"
            "X-Id: 7",
            "abc123",
        ),
        (
            "ETag: abc123:with:colons\n"
            "ETag: def456",
            "abc123:with:colons",
        ),
        ("", None),
        ("X-Id: 7\nETag:\nX-Id: 8", ""),
        (
            "X-Id: 7\n"
            "X-RateLimit-Remaining: 5\n"
            "ETag: abc123\n"
            "X-Id: 8",
            "abc123",
        ),
    ],
)
def test_gh_etag(header_block: str, expected: str | None) -> None:
    assert mod._gh_etag(header_block) == expected


def test_gh_etag_with_crlf() -> None:
    assert mod._gh_etag("ETag: abc123\r\nX-Id: 7\r\n") == "abc123"


# _gh_http_status: 7 of 7 modified versions detected
def test_gh_http_status_falls_back_without_status_code():
    assert mod._gh_http_status("HTTP/2.0") == 0


def test_gh_http_status_handles_two_token_input():
    assert mod._gh_http_status("HTTP 201") == 201


# _head_commit_message: 9 of 9 modified versions detected
def test_head_commit_message_returns_full_message_when_payload_is_dict():
    calls = []
    payload = {"commit": {"message": "subject\n\nbody"}}

    def _gh_api(path):
        calls.append(path)
        return copy.deepcopy(payload)

    mod._gh_api = _gh_api
    assert mod._head_commit_message("acme/repo", "abc123") == "subject\n\nbody"
    assert calls == ["repos/acme/repo/commits/abc123"]


def test_head_commit_message_returns_empty_when_payload_is_not_a_dict():
    for payload in (None, [], "subject", 7, True):
        def _gh_api(path, payload=payload):
            return copy.deepcopy(payload)

        mod._gh_api = _gh_api
        assert mod._head_commit_message("acme/repo", "abc123") == ""


@pytest.mark.parametrize(
    ("payload", "message"),
    [
        ({"commit": "subject"}, ""),
        ({"commit": {"message": 7}}, ""),
        ({"commit": {"message": None}}, ""),
        ({"commit": {"message": ["subject"]}}, ""),
        ({"commit": {"message": True}}, ""),
        ({"commit": {}}, ""),
        ({"message": "subject"}, ""),
        ({}, ""),
    ],
)
def test_head_commit_message_returns_empty_for_non_dict_or_bad_message(payload, message):
    def _gh_api(path, payload=payload):
        return copy.deepcopy(payload)

    mod._gh_api = _gh_api
    assert mod._head_commit_message("acme/repo", "abc123") == message


@pytest.mark.parametrize(
    "exc",
    [
        mod.GateError("boom"),
        OSError("gh exploded"),
        ValueError("bad"),
        TypeError("bad"),
        KeyError("commit"),
    ],
)
def test_head_commit_message_returns_empty_when_read_raises(exc):
    def _gh_api(path, exc=exc):
        raise exc

    mod._gh_api = _gh_api
    assert mod._head_commit_message("acme/repo", "abc123") == ""


# _job_of_red: 10 of 10 modified versions detected
def _payload(job_id: str, run_id: str = "123", **extra: Any) -> dict:
    job = {"id": job_id, "run_id": run_id, **extra}
    return {"jobs": [job], "total_count": 1}


def test_job_of_red_does_not_fill_the_run_cache_when_a_fetcher_is_injected() -> None:
    """Un `fetch` injecte Court le cache du run : `_JOBS_BY_RUN` reste vide."""
    calls: list[str] = []

    def fetch(path: str) -> dict:
        calls.append(path)
        return _payload("7", run_id="123")

    mod._JOBS_BY_RUN.clear()
    mod._GITHUB_READ_CACHE.clear()

    first = mod._job_of_red("owner/repo", "https://.../actions/runs/123/job/7", "7", fetch=fetch)
    second = mod._job_of_red("owner/repo", "https://.../actions/runs/123/job/7", "7", fetch=fetch)

    assert first == second
    assert calls == [
        "repos/owner/repo/actions/runs/123/jobs?per_page=100&page=1",
        "repos/owner/repo/actions/runs/123/jobs?per_page=100&page=1",
    ]
    assert "123" not in mod._JOBS_BY_RUN


def test_job_of_red_falls_back_when_run_id_is_missing() -> None:
    seen: list[str] = []

    def fetch(path: str) -> dict:
        seen.append(path)
        return {"id": "7", "run_id": "999"}

    job = mod._job_of_red(
        "owner/repo",
        "https://example.invalid/commit/abc",
        "7",
        fetch=fetch,
    )

    assert job == {"id": "7", "run_id": "999"}
    assert seen == ["repos/owner/repo/actions/jobs/7"]


def test_job_of_red_matches_job_id_as_string() -> None:
    fetch = lambda path: _payload("7", run_id="123")
    cache: dict[str, list[dict]] = {}

    job = mod._job_of_red("owner/repo", "https://.../actions/runs/123/job/7", "7", fetch=fetch, cache=cache)

    assert job["id"] == "7"
    assert cache["123"][0]["id"] == "7"


# _quota_family_of: 7 of 7 modified versions detected
def test_quota_family_of_empty_detail_falls_back_to_installation() -> None:
    """Sans detail, le parseur ne rend rien : la famille retombe sur l'installation."""
    assert mod.parse_inconclusive_message("INCONCLUSIVE -- ") is None
    assert mod._quota_family_of("INCONCLUSIVE -- ") == "installation"


def test_quota_family_of_names_the_bucket_from_the_detail() -> None:
    """Le detail nomme le seau : « user-quota read failure(s) » -> famille « user »."""
    assert mod._quota_family_of("INCONCLUSIVE -- user-quota read failure(s): 5") == "user"
    assert (
        mod._quota_family_of("INCONCLUSIVE -- installation-quota read failure(s): 5")
        == "installation"
    )


def test_quota_family_of_strips_trailing_newline() -> None:
    assert mod._quota_family_of("INCONCLUSIVE -- user-quota read failure(s): 5\n") == "user"


def test_parse_inconclusive_message_keeps_the_historical_kind_without_a_named_bucket() -> None:
    """Un detail qui ne nomme aucun seau garde le kind historique."""
    assert mod.parse_inconclusive_message("INCONCLUSIVE -- read failure(s): 5") == {
        "kind": "quota-installation",
        "detail": "read failure(s): 5",
    }


def test_parse_inconclusive_message_ignores_a_message_that_is_not_a_string() -> None:
    assert mod.parse_inconclusive_message(123) is None


# _repo_id: 4 of 4 modified versions detected
def test_repo_id_returns_int_from_repository_mapping() -> None:
    assert mod._repo_id({"repository": {"id": 42}}) == 42


def test_repo_id_accepts_negative_and_zero_as_real_ids() -> None:
    assert mod._repo_id({"repository": {"id": -1}}) == -1
    assert mod._repo_id({"repository": {"id": 0}}) == 0


# _run_id_of: 5 of 5 modified versions detected
@pytest.mark.parametrize(
    ("details_url", "expected"),
    [
        ("", None),
        ("   ", None),
        ("actions/runs/xyz", None),
        ("actions/runs/12abc", None),
        ("actions/runs/12abc/job/9", None),
        ("actions/runs/12/job/", None),
        ("actions/runs/12/job/abc", None),
        ("actions/runs/123/job/abc", None),
    ],
)
def test_run_id_of_returns_none_for_non_matching_details_url(details_url, expected):
    assert mod._run_id_of({"details_url": details_url}) == expected


@pytest.mark.parametrize(
    ("details_url", "expected"),
    [
        (None, None),
        ("", None),
        ("https://github.com/actions/runs/12345/job/1", "12345"),
    ],
)
def test_run_id_of_handles_falsy_details_url(details_url, expected):
    assert mod._run_id_of({"details_url": details_url}) == expected


# _skipped_workflow_counts: 20 of 20 modified versions detected
def raise_gate_error(repo, sha):
    raise mod.GateError("gh api failed")


def make_run(conclusion, head_repo=None, repo_id=None):
    return {
        "conclusion": conclusion,
        "head_repository": {"id": head_repo} if head_repo is not None else None,
        "repository": {"id": repo_id} if repo_id is not None else None,
    }


@pytest.fixture
def runs_2_2(monkeypatch):
    """Mutable run list; the fixture itself returns a plain list."""
    runs = []
    monkeypatch.setattr(mod, "_fetch_workflow_runs", lambda repo, sha: runs)
    return runs


def test_fetch_failure_yields_no_number(monkeypatch):
    monkeypatch.setattr(mod, "_fetch_workflow_runs", raise_gate_error)
    assert mod._skipped_workflow_counts("owner", "sha") == (None, None, "")


def test_no_concluded_run_yields_no_number(runs_2_2):
    """Aucun run conclu : rien n'est compte, et le triplet reste vide."""
    runs_2_2.append(make_run("", head_repo=1, repo_id=1))
    assert mod._skipped_workflow_counts("owner", "sha") == (None, None, "")


def test_fork_skipped_runs_are_counted_with_fork_scope(runs_2_2):
    runs_2_2.extend([
        make_run("skipped", head_repo=2, repo_id=1),
        make_run("skipped", head_repo=2, repo_id=1),
        make_run("completed", head_repo=2, repo_id=1),
        make_run("skipped", head_repo=2, repo_id=2),
        make_run("skipped", head_repo=None, repo_id=1),
    ])
    assert mod._skipped_workflow_counts("owner", "sha") == (2, 3, "of this fork")


def test_non_fork_runs_fall_back_to_head_scope(runs_2_2):
    runs_2_2.extend([
        make_run("skipped", head_repo=1, repo_id=1),
        make_run("failed", head_repo=1, repo_id=1),
        make_run("skipped", head_repo=1, repo_id=None),
    ])
    assert mod._skipped_workflow_counts("owner", "sha") == (2, 3, "on this head")
