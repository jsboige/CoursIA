"""Tests de scripts/ci/gh_seat_config.py (parties pures, sans reseau)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "ci"))
_spec = importlib.util.spec_from_file_location("gh_seat_config", ROOT / "scripts" / "ci" / "gh_seat_config.py")
m = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m)

SOURCE = {
    "github.com": {
        "git_protocol": "https",
        "users": {"jsboige": None, "myia-ai-01": None, "MyIA-Web1": None},
        "user": "jsboige",
    }
}


def test_build_hosts_switches_active_user_and_keeps_all_accounts():
    out = m.build_hosts(SOURCE, "myia-ai-01")
    block = out["github.com"]
    assert block["user"] == "myia-ai-01"
    assert set(block["users"]) == {"jsboige", "myia-ai-01", "MyIA-Web1"}
    assert block["git_protocol"] == "https"
    # la source n'est pas mutee
    assert SOURCE["github.com"]["user"] == "jsboige"


def test_build_hosts_keeps_the_login_case_of_the_source():
    assert m.build_hosts(SOURCE, "myia-web1")["github.com"]["user"] == "MyIA-Web1"


def test_build_hosts_refuses_an_account_the_seat_never_logged_in():
    with pytest.raises(m.SeatConfigError, match="pas authentifie"):
        m.build_hosts(SOURCE, "myia-po-2024")


@pytest.mark.parametrize(
    "source",
    [
        {"github.com": {"oauth_token": "x", "users": {"a": None}, "user": "a"}},
        {"github.com": {"users": {"a": {"oauth_token": "x"}}, "user": "a"}},
    ],
)
def test_build_hosts_refuses_a_plaintext_token(source):
    with pytest.raises(m.SeatConfigError, match="clair"):
        m.build_hosts(source, "a")


def test_build_hosts_refuses_a_source_without_github():
    with pytest.raises(m.SeatConfigError):
        m.build_hosts({}, "a")


def test_merge_settings_adds_env_without_touching_the_rest():
    current = {"permissions": {"allow": ["Bash"]}, "env": {"FOO": "1"}}
    out = m.merge_settings(current, "C:/x")
    assert out["env"] == {"FOO": "1", "GH_CONFIG_DIR": "C:/x"}
    assert out["permissions"] == {"allow": ["Bash"]}
    assert "GH_CONFIG_DIR" not in current["env"]


def test_seat_account_refuses_a_seat_without_account():
    with pytest.raises(m.SeatConfigError, match="App de siege"):
        m.seat_account("myia-po-2028")
    assert m.seat_account("MYIA-AI-01") == "myia-ai-01"


def test_verdict_names_each_measured_defect():
    ok = {"login": "myia-ai-01", "graphql_limit": 5000, "push": True}
    assert m.verdict(ok, "myia-ai-01") == []
    bad = {"login": "jsboige", "graphql_limit": 60, "push": False}
    problems = m.verdict(bad, "myia-ai-01")
    assert len(problems) == 3
    assert m.verdict({"error": "boom"}, "x") == ["appel gh en echec : boom"]
