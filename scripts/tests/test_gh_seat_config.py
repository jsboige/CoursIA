"""Tests de scripts/ci/gh_seat_config.py (parties pures, sans reseau)."""

from __future__ import annotations

import importlib.util
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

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


# --- defaut fail-closed des sieges a App (#32062) -----------------------------


def _source_dir(tmp_path: Path, hosts: dict) -> Path:
    source = tmp_path / "source"
    source.mkdir()
    (source / "hosts.yml").write_text(yaml.safe_dump(hosts, sort_keys=False), encoding="utf-8")
    return source


def test_resolve_seat_plan_is_app_when_the_machine_has_no_account():
    mode, account = m.resolve_seat_plan("myia-po-2028", SOURCE)
    assert (mode, account) == ("app", None)


def test_resolve_seat_plan_is_app_when_the_account_was_never_authenticated():
    mode, account = m.resolve_seat_plan("myia-po-2024", SOURCE)
    assert (mode, account) == ("app", None)


def test_resolve_seat_plan_keeps_the_account_when_it_is_authenticated():
    mode, account = m.resolve_seat_plan("myia-ai-01", SOURCE)
    assert (mode, account) == ("account", "myia-ai-01")


def test_resolve_seat_plan_refuses_a_plaintext_token():
    source = {"github.com": {"oauth_token": "x", "users": {"a": None}, "user": "a"}}
    with pytest.raises(m.PlaintextTokenError):
        m.resolve_seat_plan("myia-ai-01", source)


def test_fail_closed_state_removes_a_stale_hosts_file(tmp_path):
    seat = tmp_path / "seat"
    seat.mkdir()
    (seat / "hosts.yml").write_text(
        yaml.safe_dump({"github.com": {"users": {"jsboige": None}, "user": "jsboige"}}),
        encoding="utf-8",
    )
    m.fail_closed_state(seat)
    assert not (seat / "hosts.yml").exists()


def test_setup_arms_the_fail_closed_default_on_an_app_seat(tmp_path):
    source = _source_dir(tmp_path, SOURCE)
    seat = tmp_path / "seat"
    settings = tmp_path / "settings.local.json"
    rc = m.main([
        "setup", "--machine", "myia-po-2027", "--source-dir", str(source),
        "--config-dir", str(seat), "--workspace-settings", str(settings), "--apply",
    ])
    assert rc == 0
    # aucun hote declare : c'est la SEULE forme qui fait echouer `gh` bruyamment
    assert not (seat / "hosts.yml").exists()
    descriptor = json.loads((seat / m.SEAT_DESCRIPTOR).read_text(encoding="utf-8"))
    assert descriptor["mode"] == "app"
    assert descriptor["machine"] == "myia-po-2027"
    assert descriptor["app_slug"] == "coursia-lane-po-2027"
    written = json.loads(settings.read_text(encoding="utf-8"))
    assert written["env"]["GH_CONFIG_DIR"] == str(seat)


def test_setup_writes_the_descriptor_on_an_account_seat(tmp_path, monkeypatch):
    source = _source_dir(tmp_path, SOURCE)
    seat = tmp_path / "seat"
    monkeypatch.setattr(
        m, "measure", lambda config_dir: {"login": "myia-ai-01", "graphql_limit": 5000,
                                          "graphql_remaining": 5000, "push": True},
    )
    rc = m.main([
        "setup", "--machine", "myia-ai-01", "--source-dir", str(source),
        "--config-dir", str(seat), "--apply",
    ])
    assert rc == 0
    descriptor = json.loads((seat / m.SEAT_DESCRIPTOR).read_text(encoding="utf-8"))
    assert descriptor["mode"] == "account"
    assert descriptor["account"] == "myia-ai-01"


def test_check_verdict_flags_a_leak_under_the_shared_login():
    rc, lines = m.check_verdict({"mode": "account", "account": "myia-po-2024"},
                                 {"login": "jsboige"}, "C:/seat")
    assert rc == 1
    assert "FUITE" in lines[0]


def test_check_verdict_flags_a_leak_even_on_an_app_seat():
    rc, lines = m.check_verdict({"mode": "app", "account": None},
                                 {"login": "jsboige"}, "C:/seat")
    assert rc == 1
    assert "FUITE" in lines[0]


def test_check_verdict_accepts_the_fail_closed_app_seat():
    rc, lines = m.check_verdict({"mode": "app", "account": None},
                                 {"error": "not logged into any GitHub hosts"}, "C:/seat")
    assert rc == 0
    assert "fail-closed" in lines[0]


def test_check_verdict_rejects_an_account_that_is_not_the_seat_one():
    rc, lines = m.check_verdict({"mode": "account", "account": "myia-po-2024"},
                                 {"login": "someone-else"}, "C:/seat")
    assert rc == 1
    assert "myia-po-2024" in lines[0]


def test_check_verdict_requires_a_pinned_session():
    rc, lines = m.check_verdict({"mode": "account", "account": "myia-ai-01"},
                                 {"login": "myia-ai-01"}, None)
    assert rc == 1
    assert "GH_CONFIG_DIR" in lines[0]


def test_check_verdict_accepts_the_seat_account():
    rc, _ = m.check_verdict({"mode": "account", "account": "myia-ai-01"},
                             {"login": "myia-ai-01"}, "C:/seat")
    assert rc == 0


def test_run_as_account_reads_the_named_account(monkeypatch):
    """Le chemin nomme vers un compte de la machine : jeton pose chez l'enfant."""
    captures = {}

    def fake_run(command, env=None, **kwargs):
        captures["env"] = env
        return subprocess.CompletedProcess(command, 0, "", "")

    monkeypatch.setattr(m, "read_account_token", lambda account: f"jeton-{account}")
    monkeypatch.setattr(m.subprocess, "run", fake_run)
    rc = m.main(["run", "--as-account", "jsboige", "--", "gh", "api", "user"])
    assert rc == 0
    assert captures["env"]["GH_TOKEN"] == "jeton-jsboige"
    assert "GITHUB_TOKEN" not in captures["env"]


def test_run_without_account_forges_the_app_token(monkeypatch):
    captures = {}

    def fake_run(command, env=None, **kwargs):
        captures["env"] = env
        return subprocess.CompletedProcess(command, 0, "", "")

    monkeypatch.setattr(m.gh_identity, "lecture_token", lambda slug=None, **kw: "jeton-app")
    monkeypatch.setattr(m.subprocess, "run", fake_run)
    rc = m.main(["run", "--", "gh", "api", "user"])
    assert rc == 0
    assert captures["env"]["GH_TOKEN"] == "jeton-app"


@pytest.mark.skipif(shutil.which("gh") is None, reason="gh CLI absent")
def test_a_plain_gh_is_refused_under_the_fail_closed_seat(tmp_path):
    """Le temoin du defaut : un ``gh`` simple ne sort pas sous un compte."""
    source = _source_dir(tmp_path, SOURCE)
    seat = tmp_path / "seat"
    assert m.main([
        "setup", "--machine", "myia-po-2027", "--source-dir", str(source),
        "--config-dir", str(seat), "--apply",
    ]) == 0
    env = os.environ.copy()
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    env["GH_CONFIG_DIR"] = str(seat)
    proc = subprocess.run(["gh", "api", "user"], capture_output=True, text=True,
                          encoding="utf-8", env=env, timeout=60)
    assert proc.returncode != 0
    assert "jsboige" not in (proc.stdout or "")


@pytest.mark.skipif(shutil.which("gh") is None, reason="gh CLI absent")
def test_check_accepts_the_fail_closed_seat_and_flags_the_leak(tmp_path, monkeypatch):
    """`check` : rc 0 sur le siege fail-closed, rc 1 des qu'un `gh` sort sous
    le login partage."""
    source = _source_dir(tmp_path, SOURCE)
    seat = tmp_path / "seat"
    assert m.main([
        "setup", "--machine", "myia-po-2027", "--source-dir", str(source),
        "--config-dir", str(seat), "--apply",
    ]) == 0
    monkeypatch.setenv("GH_CONFIG_DIR", str(seat))
    monkeypatch.delenv("GH_TOKEN", raising=False)
    monkeypatch.delenv("GITHUB_TOKEN", raising=False)
    assert m.main(["check"]) == 0
    # fuite mesuree : le `gh` de la session sort sous le compte partage
    monkeypatch.setattr(m, "measure", lambda config_dir: {"login": "jsboige"})
    assert m.main(["check"]) == 1
