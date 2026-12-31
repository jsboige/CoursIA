"""Contrat de la mesure de série DIAG extraite du gate B.0."""

import re
from datetime import datetime, timedelta, timezone

from scripts.ci.nit_diag_loop import measure


NOW = datetime(2026, 12, 31, tzinfo=timezone.utc)
TAG = re.compile(r"^\[(DIAG|ACTION|ASK)\]")


def comment(author, body, when=NOW):
    return {"author": author, "body": body, "createdAt": when}


def run(comments):
    return measure(
        {"comments": comments}, NOW, author_login=lambda c: c["author"],
        ts=lambda value: value, bot_logins={"bot"}, comment_tag_re=TAG,
    )


def test_ask_and_untagged_are_transparent_but_action_resets():
    result = run([
        comment("alice", "[DIAG] first"),
        comment("alice", "[ASK] question"),
        comment("bob", "plain text"),
        comment("bob", "[DIAG] second"),
        comment("bob", "[ACTION] fix"),
        comment("alice", "[DIAG] third"),
    ])
    assert result == {
        "max_run": 2, "authors": "alice, bob", "at": NOW.isoformat(),
        "line": "[DIAG] second", "diag_count": 3, "action_count": 1,
    }


def test_excludes_bots_future_missing_time_and_nonleading_tags():
    result = run([
        comment("bot", "[ACTION] excluded"),
        comment("alice", "[DIAG] future", NOW + timedelta(seconds=1)),
        comment("alice", "[DIAG] missing", None),
        comment("alice", "prose\n[DIAG] not first"),
        comment("alice", "\n [DIAG] included"),
    ])
    assert result["max_run"] == result["diag_count"] == 1
    assert result["action_count"] == 0
    assert result["line"] == "[DIAG] included"


def test_equal_runs_keep_first_and_empty_input_has_no_timestamp():
    assert run([]) == {"max_run": 0, "authors": "", "at": None,
                       "line": "", "diag_count": 0, "action_count": 0}
    result = run([comment("a", "[DIAG] first"), comment("a", "[ACTION] x"),
                  comment("b", "[DIAG] second")])
    assert result["line"] == "[DIAG] first"
    assert result["authors"] == "a"
