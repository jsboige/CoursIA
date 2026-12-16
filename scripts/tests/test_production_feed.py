"""Tests offline du flux de production (fixtures, aucun appel GitHub)."""
from __future__ import annotations

import json
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "coordination"))
sys.path.insert(0, str(ROOT))

import production_feed as feed  # noqa: E402

NOW = datetime(2026, 12, 13, 18, 30, tzinfo=timezone.utc)
LANE = "myia-po-2026:CoursIA-2"


def hub_snapshot(now: datetime, lanes: dict) -> dict:
    return {"generated_at": now.isoformat().replace("+00:00", "Z"), "lanes": lanes}


def lane_hub(requests_2h: int, requests_6h: int, requests_24h: int) -> dict:
    return {"windows": {
        "2h": {"requests": requests_2h, "output_tokens": 30, "providers": ["test"], "errors": 0,
                "last_request": "2026-12-13T18:00:00Z"},
        "6h": {"requests": requests_6h, "output_tokens": 60, "providers": ["test"], "errors": 0,
                "last_request": "2026-12-13T18:00:00Z"},
        "24h": {"requests": requests_24h, "output_tokens": 90, "providers": ["test"], "errors": 0,
                 "last_request": "2026-12-13T18:00:00Z"},
    }}


def pr(lane: str, created_hours_ago: int, state: str = "OPEN", merged_hours_ago: int | None = None) -> dict:
    created = NOW - timedelta(hours=created_hours_ago)
    merged = NOW - timedelta(hours=merged_hours_ago) if merged_hours_ago is not None else None
    return {
        "number": 1,
        "body": f"Grain: MED/tooling — lane {lane}",
        "state": state,
        "createdAt": created.isoformat().replace("+00:00", "Z"),
        "mergedAt": merged.isoformat().replace("+00:00", "Z") if merged else None,
        "headRefName": "feature/test",
        "author": {"login": "jsboige"},
    }


def test_fresh_hub_classifies_produced_empty_and_silent_lanes():
    hub = hub_snapshot(NOW, {
        LANE: lane_hub(1, 3, 5),
        "myia-po-2027:CoursIA-2": lane_hub(0, 4, 9),
        "myia-po-2028:CoursIA-2": lane_hub(0, 0, 0),
        "myia-po-2025:CoursIA-2": lane_hub(0, 0, 0),
    })
    prs = [pr(LANE, 1), pr("myia-po-2025:CoursIA-2", 8, state="MERGED", merged_hours_ago=3)]
    result = feed.build_feed(NOW, prs, {"status": "FRAIS", "lanes": hub["lanes"]},
                             explicit_lanes="", activity_threshold=0, hub_cutovers=())

    assert result["lanes"][LANE]["status"] == "PRODUIT"
    assert result["lanes"][LANE]["prs"]["2h"]["opened"] == 1
    assert result["lanes"]["myia-po-2027:CoursIA-2"]["status"] == "A VIDE"
    assert result["lanes"]["myia-po-2028:CoursIA-2"]["status"] == "SILENCIEUX"
    # Une fusion compte comme activite de production, meme si la PR a ete creee hors fenetre.
    assert result["lanes"]["myia-po-2025:CoursIA-2"]["prs"]["6h"]["merged"] == 1
    assert result["lanes"]["myia-po-2025:CoursIA-2"]["status"] == "PRODUIT"


def test_feed_exposes_latest_observed_pr_and_six_hour_hub_output_tokens():
    hub = {"status": "FRAIS", "lanes": {LANE: lane_hub(1, 3, 5)}}
    prs = [pr(LANE, 4), pr(LANE, 1)]

    result = feed.build_feed(NOW, prs, hub, hub_cutovers=())
    row = result["lanes"][LANE]
    markdown = feed.render_markdown(result)

    assert row["last_pr_observed_at"] == "2026-12-13T17:30:00Z"
    assert row["hub_output_tokens_6h"] == 60
    assert "Dernière PR observée (UTC)" in markdown
    assert "Tokens sortants 6 h" in markdown
    assert "| 60 | 2026-12-13T17:30:00Z |" in markdown


def test_cutover_window_suppresses_silent_verdict_and_is_reported():
    hub = {"status": "FRAIS", "lanes": {LANE: lane_hub(0, 0, 0)}}
    result = feed.build_feed(NOW, [], hub)
    row = result["lanes"][LANE]

    assert row["status"] == "INCONNU"
    assert row["status_reason"] == "hub_cutover_window"
    assert row["hub_cutover_windows"] == ["2h", "6h", "24h"]
    assert result["measurement_warnings"] == [{
        "type": "hub_cutover",
        "at": "2026-12-13T18:04:00Z",
        "affected_windows": ["2h", "6h", "24h"],
    }]
    assert "Fenêtre de bascule hub" in feed.render_markdown(result)

    after_six_hours = feed.HUB_CUTOVERS[0] + timedelta(hours=7)
    later = feed.build_feed(after_six_hours, [], hub)
    assert later["lanes"][LANE]["status"] == "SILENCIEUX"
    assert later["lanes"][LANE]["hub_cutover_windows"] == ["24h"]


def test_missing_or_stale_hub_is_unknown_not_zero():
    missing = feed.read_hub(Path("not-present.json"), NOW)
    assert missing["status"] == "INCONNU"
    assert missing["reason"] == "absent"

    tmp = Path(__file__).with_name("hub-stale-fixture.json")
    try:
        tmp.write_text(json.dumps(hub_snapshot(NOW - timedelta(minutes=61), {LANE: lane_hub(0, 0, 0)})),
                       encoding="utf-8")
        stale = feed.read_hub(tmp, NOW)
        assert stale["status"] == "INCONNU"
        assert stale["reason"] == "perime"
    finally:
        tmp.unlink(missing_ok=True)

    active = feed.build_feed(NOW, [pr(LANE, 1)], missing)
    assert active["lanes"][LANE]["status"] == "ACTIF (GitHub seul)"
    assert active["lanes"][LANE]["hub_requests"]["6h"] is None
    assert active["lanes"][LANE]["hub_output_tokens_6h"] is None
    assert active["lanes"][LANE]["last_pr_observed_at"] == "2026-12-13T17:30:00Z"
    assert active["lane_roster_complete"] is False

    silent = feed.build_feed(NOW, [], missing, explicit_lanes=LANE)
    assert silent["lanes"][LANE]["status"] == "SILENCIEUX (GitHub seul)"

    merged_only = feed.build_feed(
        NOW, [pr(LANE, 8, state="MERGED", merged_hours_ago=3)], missing
    )
    assert merged_only["lanes"][LANE]["status"] == "ACTIF (GitHub seul)"


def test_hub_future_timestamp_and_invalid_counts_fail_closed():
    tmp = Path(__file__).with_name("hub-invalid-fixture.json")
    try:
        tmp.write_text(json.dumps(hub_snapshot(NOW + timedelta(minutes=1), {LANE: lane_hub(0, 0, 0)})),
                       encoding="utf-8")
        future = feed.read_hub(tmp, NOW)
        assert future["status"] == "INCONNU"
        assert future["reason"] == "perime"
    finally:
        tmp.unlink(missing_ok=True)

    malformed = {"status": "FRAIS", "lanes": {LANE: {"windows": {"6h": {"requests": "0"}}}}}
    result = feed.build_feed(NOW, [], malformed)
    assert result["lanes"][LANE]["status"] == "SILENCIEUX (GitHub seul)"
    assert result["lanes"][LANE]["hub_requests"]["6h"] is None


def test_malformed_hub_json_shapes_fail_closed():
    tmp = Path(__file__).with_name("hub-shape-fixture.json")
    invalid_payloads = [
        [],
        {"generated_at": 17, "lanes": {}},
        {"generated_at": NOW.isoformat(), "lanes": {LANE: None}},
    ]
    try:
        for payload in invalid_payloads:
            tmp.write_text(json.dumps(payload), encoding="utf-8")
            assert feed.read_hub(tmp, NOW)["status"] == "INCONNU"
    finally:
        tmp.unlink(missing_ok=True)


def test_three_windows_use_timestamp_boundaries_and_lane_tag():
    prs = [pr(LANE, 1), pr(LANE, 3), pr(LANE, 7), pr(LANE, 25)]
    counts = feed._window_counts(prs, NOW)
    assert counts["2"][LANE]["created"] == 1
    assert counts["6"][LANE]["created"] == 2
    assert counts["24"][LANE]["created"] == 3
    assert counts["2"][LANE]["opened"] == 1
    assert counts["6"][LANE]["opened"] == 2
    assert counts["24"][LANE]["opened"] == 3


def test_created_counts_include_closed_prs_and_cluster_uses_created_and_merged_times():
    lane = "myia-po-2025:CoursIA"
    prs = [
        pr(lane, 1, state="OPEN"),
        pr(lane, 4, state="CLOSED"),
        pr(lane, 8, state="MERGED", merged_hours_ago=3),
        pr(lane, 2, state="MERGED", merged_hours_ago=1),
    ]
    result = feed.build_feed(NOW, prs, {"status": "INCONNU", "lanes": {}})
    row = result["lanes"][lane]["prs"]

    assert row["2h"] == {"created": 2, "opened": 1, "merged": 1}
    assert row["6h"] == {"created": 3, "opened": 1, "merged": 2}
    assert row["24h"] == {"created": 4, "opened": 1, "merged": 2}
    assert result["cluster"]["windows"]["2h"]["created"] == 2
    assert result["cluster"]["windows"]["6h"]["created"] == 3
    assert result["cluster"]["windows"]["24h"]["created"] == 4
    assert result["cluster"]["windows"]["24h"]["merged"] == 2
    assert result["cluster"]["merged_4h"] == 2
    assert result["cluster"]["merge_floor_4h"] == 20


def test_cloud_families_are_grouped_in_markdown_but_json_keeps_each_lane():
    cloud_lanes = {
        f"mcode-cloud-{number}:CoursIA": lane_hub(1, 2, 3)
        for number in range(33)
    }
    cloud_lanes.update({
        f"cloud:{provider}": lane_hub(1, 2, 3)
        for provider in ("openai", "claude")
    })
    result = feed.build_feed(
        NOW, [], {"status": "FRAIS", "lanes": cloud_lanes}, hub_cutovers=()
    )
    markdown = feed.render_markdown(result)

    assert "sessions cloud (mcode-cloud-*) — 33 sièges" in markdown
    assert "sessions cloud (cloud:*) — 2 sièges" in markdown
    assert "mcode-cloud-0:CoursIA" not in markdown
    assert "mcode-cloud-0:CoursIA" in result["lanes"]
    assert "myia-po-2025:CoursIA" in markdown
    assert "myia-po-2025:CoursIA" in result["lanes"]
    assert "PR créées 2/6/24 h 0/0/0" in markdown
    assert "| 1980 |" in markdown
    assert "| 120 |" in markdown


def test_graphql_pagination_is_bounded_to_three_calls():
    pages = [
        {"data": {"search": {"pageInfo": {"hasNextPage": True, "endCursor": "c1"}, "nodes": [{"number": 1}]} }},
        {"data": {"search": {"pageInfo": {"hasNextPage": True, "endCursor": "c2"}, "nodes": [{"number": 2}]} }},
        {"data": {"search": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": [{"number": 3}]} }},
    ]
    commands = []

    class Result:
        returncode = 0
        stderr = ""

        def __init__(self, value):
            self.stdout = json.dumps(value)

    def runner(command, **kwargs):
        commands.append(command)
        return Result(pages[len(commands) - 1])

    prs, calls = feed.fetch_recent_prs(NOW, runner=runner)
    assert len(prs) == 3
    assert calls == len(commands) == 3
    assert all(command[:3] == ["gh", "api", "graphql"] for command in commands)
    assert "-F" in commands[1] and "after=c1" in commands[1]


def test_graphql_overflow_fails_closed_at_three_calls():
    page = {"data": {"search": {"pageInfo": {"hasNextPage": True, "endCursor": "next"}, "nodes": []}}}

    class Result:
        returncode = 0
        stderr = ""
        stdout = json.dumps(page)

    calls = []

    def runner(command, **kwargs):
        calls.append(command)
        return Result()

    try:
        feed.fetch_recent_prs(NOW, runner=runner)
    except RuntimeError as exc:
        assert "plafond de 3 appels" in str(exc)
    else:
        raise AssertionError("la pagination tronquee doit echouer sans publier")
    assert len(calls) == 3


def test_markdown_is_below_sixty_lines_even_with_many_lanes():
    lanes = {f"myia-po-{number}:CoursIA-2": lane_hub(0, 0, 0) for number in range(1000, 1100)}
    result = feed.build_feed(NOW, [], {"status": "FRAIS", "lanes": lanes})
    markdown = feed.render_markdown(result)
    assert len(markdown.splitlines()) < 60
    assert "lignes de sièges supplémentaires" in markdown
    assert "Cluster : PR créées 2/6/24 h" in markdown


def test_expected_lane_roster_combines_explicit_pr_hub_and_known_seats():
    hub = {"status": "FRAIS", "lanes": {"hub-only:workspace": lane_hub(0, 0, 0)}}
    lanes = feed.expected_lanes("configured:workspace", [pr(LANE, 1)], hub)
    assert LANE in lanes
    assert "hub-only:workspace" in lanes
    assert "configured:workspace" in lanes
    assert "myia-ai-01:CoursIA" in lanes


def test_graphql_child_runs_without_a_console_window():
    """Le flux est tire par `pythonw.exe` : sans drapeau, `gh.exe` ouvre sa fenetre."""
    page = {"data": {"search": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": []}}}

    class Result:
        returncode = 0
        stderr = ""
        stdout = json.dumps(page)

    captured = {}

    def runner(command, **kwargs):
        captured.update(kwargs)
        return Result()

    feed.fetch_recent_prs(NOW, runner=runner)
    assert captured.get("creationflags") == feed.CREATE_NO_WINDOW
    assert captured.get("creationflags") == getattr(subprocess, "CREATE_NO_WINDOW", 0)
