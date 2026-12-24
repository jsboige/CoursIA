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


def test_graphql_pagination_follows_pages_up_to_the_api_ceiling():
    # 5 pages : au-dela des 3 appels du plafond anterieur, qui rendait
    # l'organe aveugle des que la journee depasse 300 PRs mises a jour.
    pages = [
        {"data": {"search": {"pageInfo": {"hasNextPage": True, "endCursor": f"c{index}"}, "nodes": [{"number": index}]} }}
        for index in range(1, 5)
    ]
    pages.append({"data": {"search": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": [{"number": 5}]} }})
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
    assert len(prs) == 5
    assert calls == len(commands) == 5
    assert all(command[:3] == ["gh", "api", "graphql"] for command in commands)
    assert "-F" in commands[1] and "after=c1" in commands[1]
    assert "-F" in commands[4] and "after=c4" in commands[4]
    # la page demandee suit la taille de page du plafond, et non une autre
    assert f"first: {feed.GRAPHQL_PAGE_SIZE}" in commands[0][4]


def test_graphql_deduplicates_a_pr_returned_on_two_pages():
    # L'API search classe par pertinence : le classement bouge entre deux
    # pages et une PR peut revenir. Elle ne doit etre comptee qu'une fois.
    pages = [
        {"data": {"search": {"pageInfo": {"hasNextPage": True, "endCursor": "c1"},
                             "nodes": [{"number": 1}, {"number": 2}]} }},
        {"data": {"search": {"pageInfo": {"hasNextPage": False, "endCursor": None},
                             "nodes": [{"number": 2}, {"number": 3}]} }},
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
    assert calls == 2
    assert [pr["number"] for pr in prs] == [1, 2, 3]


def test_graphql_ceiling_is_the_real_api_limit():
    assert feed.GRAPHQL_PAGE_SIZE == 100
    assert feed.MAX_GRAPHQL_CALLS == 10
    assert feed.GITHUB_SEARCH_RESULT_CEILING == 1000


def test_graphql_window_is_frozen_on_the_run_instant_and_sorted():
    # La fenetre lue est un instantane : elle porte les deux bornes (coupe
    # basse a 24 h, borne haute a l'instant du flux) et le tri est explicite.
    # Une PR mise a jour PENDANT la pagination sort de l'instantane au lieu
    # de remonter entre deux pages et d'echapper a la lecture.
    page = {"data": {"search": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": []}}}

    class Result:
        returncode = 0
        stderr = ""
        stdout = json.dumps(page)

    commands = []

    def runner(command, **kwargs):
        commands.append(command)
        return Result()

    feed.fetch_recent_prs(NOW, runner=runner)
    requete = commands[0][-1]
    assert "updated:2026-12-12T18:30:00Z..2026-12-13T18:30:00Z" in requete
    assert "sort:updated-desc" in requete
    # Une borne seule (`updated:>=X` suivi de `updated:<=Y`) n'est pas un ET :
    # mesure du 19/12, l'API rendait 25 574 resultats au lieu de 348.
    assert requete.count("updated:") == 1


def test_graphql_overflow_fails_closed_at_the_api_ceiling():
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
        assert f"plafond de {feed.MAX_GRAPHQL_CALLS} appels" in str(exc)
        assert str(feed.GITHUB_SEARCH_RESULT_CEILING) in str(exc)
    else:
        raise AssertionError("la pagination tronquee doit echouer sans publier")
    assert len(calls) == feed.MAX_GRAPHQL_CALLS


def test_markdown_is_below_sixty_lines_even_with_many_lanes():
    """Des sieges de scratch en nombre : ils se replient, ils n'occupent plus la page."""
    lanes = {f"myia-po-{number}:CoursIA-2": lane_hub(0, 0, 0) for number in range(1000, 1100)}
    result = feed.build_feed(NOW, [], {"status": "FRAIS", "lanes": lanes})
    markdown = feed.render_markdown(result)
    assert len(markdown.splitlines()) < 60
    assert "sièges hors roster — 100 sièges" in markdown
    assert "myia-po-1000:CoursIA-2" not in markdown
    assert "Cluster : PR créées 2/6/24 h" in markdown


def test_roster_larger_than_the_cap_keeps_the_roster_first_and_folds_the_rest():
    """Un roster plus grand que le plafond : le roster passe avant, le reste se replie."""
    roster = [f"myia-po-{number}:CoursIA" for number in range(2000, 2000 + feed.MAX_MARKDOWN_LANES + 12)]
    lanes = {lane: lane_hub(1, 2, 3) for lane in roster}
    lanes.update({f"scratch-{number}:x": lane_hub(1, 2, 3) for number in range(5)})
    prs = [pr(lane, 1) for lane in roster]
    result = feed.build_feed(NOW, prs, {"status": "FRAIS", "lanes": lanes}, hub_cutovers=())
    markdown = feed.render_markdown(result)
    lines = markdown.splitlines()

    assert len(lines) < 60
    # Le roster garde la page : les sieges de scratch ne sont pas listes un par un.
    assert "| myia-po-2000:CoursIA |" in markdown
    assert "| scratch-0:x |" not in markdown
    assert "sièges hors roster — 5 sièges" in markdown
    # L'excedent du roster est annonce, pas perdu.
    assert "lignes de sièges supplémentaires" in markdown
    assert markdown.index("myia-po-2000:CoursIA") < markdown.index("sièges hors roster")


def test_declared_and_observed_lanes_form_the_roster():
    """Le roster reunit les sieges declares, les lanes explicites et les PR observees."""
    roster = feed.roster_lanes("configured:workspace", [pr(LANE, 1)])
    assert LANE in roster
    assert "configured:workspace" in roster
    assert "myia-ai-01:CoursIA" in roster
    assert "myia-po-2026:CoursIA" in roster
    assert "scratch:workspace" not in roster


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


# --- hub-traffic/1 tel que publie par l'exporteur claudish (#32472) ---------

V1_SINCE = {2: "2026-12-13T16", 6: "2026-12-13T12", 24: "2026-12-12T18"}
V1_UNTIL = "2026-12-13T18"


def v1_window(requests: int, hours: int) -> dict:
    """Une fenetre au format de `_empty_window` de hub-traffic-export.py."""
    return {"requests": requests,
            "input_tokens": None if requests == 0 else 10 * requests,
            "output_tokens": None if requests == 0 else 3 * requests,
            "by_provider": {}, "by_model": {}, "errors": 0, "last_request_utc": None,
            "since": V1_SINCE[hours], "until": V1_UNTIL}


def v1_lane(requests_2h: int, requests_6h: int, requests_24h: int) -> dict:
    """Une lane : noms #1731 (w2h/w6h/w24h) et alias `windows` du consommateur."""
    lane: dict = {"windows": {}}
    for hours, requests in ((2, requests_2h), (6, requests_6h), (24, requests_24h)):
        item = v1_window(requests, hours)
        lane[f"w{hours}h"] = item
        lane["windows"][f"{hours}h"] = item
    return lane


def v1_coverage(lines: int = 1200, parse_errors: int = 0, fleet: list | None = None,
                blind: list | None = None) -> dict:
    return {f"w{hours}h": {
        "since": V1_SINCE[hours], "until": V1_UNTIL, "lines": lines, "parse_errors": parse_errors,
        "first_ts": f"{V1_SINCE[hours]}:00:01.000Z", "last_ts": "2026-12-13T17:59:58.000Z",
        "gap_max_s": 30.0, "fleet": fleet,
        "sources": [{"source": "ledger", "root": "C:\\ledger", "lines": lines}],
        "no_hour": [], "blind": [] if blind is None else blind,
    } for hours in (2, 6, 24)}


def hub_traffic_v1(lanes: dict, **coverage) -> dict:
    return {"generated_at": NOW.isoformat().replace("+00:00", "Z"), "schema": "hub-traffic/1",
            "coverage": v1_coverage(**coverage),
            "known_biases": ["A machine whose ledger root is not ingested is BLIND, not idle."],
            "lanes": lanes}


def read_v1(tmp_path: Path, lanes: dict, **coverage) -> dict:
    path = tmp_path / "hub-traffic-latest.json"
    path.write_text(json.dumps(hub_traffic_v1(lanes, **coverage)), encoding="utf-8")
    hub = feed.read_hub(path, NOW)
    assert hub["status"] == "FRAIS"
    return hub


def test_hub_traffic_v1_unattributed_buckets_are_not_lanes(tmp_path):
    """Un compartiment `machine:(unknown)` n'est pas une lane : jamais `A VIDE`."""
    hub = read_v1(tmp_path, {
        "myia-po-2025:(unknown)": v1_lane(700, 2307, 9000),
        "(none):(unknown)": v1_lane(500, 1702, 6000),
        "myia-po-2024:claudish": v1_lane(100, 353, 1200),
    })
    result = feed.build_feed(NOW, [], hub, hub_cutovers=())

    assert "myia-po-2025:(unknown)" not in result["lanes"]
    assert "(none):(unknown)" not in result["lanes"]
    assert result["lanes"]["myia-po-2024:claudish"]["status"] == "A VIDE"
    unattributed = result["hub_unattributed"]
    assert unattributed["buckets"] == ["(none):(unknown)", "myia-po-2025:(unknown)"]
    assert unattributed["requests"]["6h"] == 2307 + 1702
    assert unattributed["hub_total_requests"]["6h"] == 2307 + 1702 + 353
    assert unattributed["share_6h"] == round(4009 / 4362, 3)
    assert unattributed["by_machine_6h"] == {"myia-po-2025": 2307, "(none)": 1702}


def test_hub_traffic_v1_schema_coverage_and_biases_are_carried(tmp_path):
    hub = read_v1(tmp_path, {"myia-po-2025:(unknown)": v1_lane(1, 2, 3)})
    result = feed.build_feed(NOW, [], hub, hub_cutovers=())
    source = result["sources"]["hub"]
    markdown = feed.render_markdown(result)

    assert source["schema"] == "hub-traffic/1"
    assert source["coverage"]["6h"]["lines"] == 1200
    # Le nouveau contrat reserve null a une couverture non mesuree.
    assert source["coverage"]["6h"]["blind"] == []
    assert "root" not in json.dumps(source["coverage"])
    assert source["known_biases"] == ["A machine whose ledger root is not ingested is BLIND, not idle."]
    assert "hub FRAIS (hub-traffic/1 ; 6 h : 1200 lignes lues, machines aveugles : aucune)" in markdown
    assert "Trafic hub non attribué 6 h : 2 req. sur 2 (100,0 %) — myia-po-2025 2" in markdown
    assert "myia-po-2025:(unknown)" not in markdown


def test_empty_blind_list_is_measured_with_or_without_fleet(tmp_path):
    lanes = {"myia-po-2026:CoursIA": v1_lane(1, 2, 3)}
    declared = feed.build_feed(NOW, [], read_v1(tmp_path, lanes, fleet=["myia-po-2026"]), hub_cutovers=())
    undeclared = feed.build_feed(NOW, [], read_v1(tmp_path, lanes), hub_cutovers=())

    assert declared["sources"]["hub"]["coverage"]["6h"]["blind"] == []
    assert "machines aveugles : aucune)" in feed.render_markdown(declared)
    assert undeclared["sources"]["hub"]["coverage"]["6h"]["blind"] == []
    assert "machines aveugles : aucune)" in feed.render_markdown(undeclared)


def test_absent_lane_is_unknown_when_its_machine_has_unattributed_traffic(tmp_path):
    """La lane CoursIA de po-2025 peut etre dans `myia-po-2025:(unknown)` : inconnu, pas zero."""
    hub = read_v1(tmp_path, {"myia-po-2025:(unknown)": v1_lane(0, 12, 40)})
    row = feed.build_feed(NOW, [], hub, hub_cutovers=())["lanes"]["myia-po-2025:CoursIA"]

    assert row["hub_presence"] == "absent"
    assert row["hub_requests"]["6h"] is None
    assert row["status"] == "SILENCIEUX (GitHub seul)"
    assert row["status_reason"] == "hub_traffic_unattributable"
    # Fenetre 2 h lue a zero pour ce compartiment : la lane y est mesurable.
    assert row["hub_absent_reasons"]["2h"] == "hub_machine_not_observed"


def test_machine_less_bucket_blocks_every_absent_lane(tmp_path):
    hub = read_v1(tmp_path, {"(none):(unknown)": v1_lane(1, 1, 1),
                             "myia-po-2026:claudish": v1_lane(5, 5, 5)})
    row = feed.build_feed(NOW, [], hub, hub_cutovers=())["lanes"]["myia-po-2026:CoursIA"]
    assert row["hub_requests"]["6h"] is None
    assert row["status_reason"] == "hub_traffic_unattributable"


def test_absent_lane_counts_zero_only_on_a_covered_observed_machine(tmp_path):
    lanes = {"myia-po-2026:claudish": v1_lane(5, 9, 20)}
    result = feed.build_feed(NOW, [], read_v1(tmp_path, lanes), hub_cutovers=())

    observed = result["lanes"]["myia-po-2026:CoursIA"]
    assert observed["hub_requests"] == {"2h": 0, "6h": 0, "24h": 0}
    assert observed["status"] == "SILENCIEUX"
    assert observed["status_reason"] == "absent_from_covered_hub"
    # Machine sans aucune ligne et flotte non declaree : aveugle ou au repos, on ne sait pas.
    unseen = result["lanes"]["myia-po-2023:CoursIA"]
    assert unseen["hub_requests"]["6h"] is None
    assert unseen["status_reason"] == "hub_machine_not_observed"


def test_absent_lane_on_blind_machine_or_unread_window_stays_unknown(tmp_path):
    blind = [{"machine": "myia-po-2027", "reason": "ledger root not ingested"}]
    hub = read_v1(tmp_path, {"myia-po-2026:claudish": v1_lane(5, 9, 20)},
                  fleet=["myia-po-2026", "myia-po-2027"], blind=blind)
    result = feed.build_feed(NOW, [], hub, hub_cutovers=())
    assert result["lanes"]["myia-po-2027:CoursIA"]["status_reason"] == "hub_machine_blind"
    assert result["sources"]["hub"]["coverage"]["6h"]["blind"] == ["myia-po-2027"]

    errors = feed.build_feed(NOW, [], read_v1(tmp_path, {"myia-po-2026:claudish": v1_lane(5, 9, 20)},
                                              parse_errors=2), hub_cutovers=())
    assert errors["lanes"]["myia-po-2026:CoursIA"]["hub_requests"]["6h"] is None
    assert errors["lanes"]["myia-po-2026:CoursIA"]["status_reason"] == "hub_window_not_covered"


def test_markdown_stays_below_sixty_lines_with_the_unattributed_line(tmp_path):
    lanes = {f"myia-po-{number}:CoursIA-2": v1_lane(0, 0, 0) for number in range(1000, 1100)}
    lanes["myia-po-2025:(unknown)"] = v1_lane(1, 2, 3)
    markdown = feed.render_markdown(feed.build_feed(NOW, [], read_v1(tmp_path, lanes), hub_cutovers=()))
    assert len(markdown.splitlines()) < 60
    assert "Trafic hub non attribué 6 h" in markdown


def test_coverage_null_empty_and_nonempty_without_fleet():
    summary = feed._coverage_summary({
        "w2h": {"blind": None, "blind_reason": "fleet_not_configured"},
        "w6h": {"blind": []},
        "w24h": {"blind": [{"machine": "MYIA-PO-2027"}]},
    })
    assert summary["2h"]["blind"] is None
    assert summary["2h"]["blind_reason"] == "fleet_not_configured"
    assert summary["6h"]["blind"] == []
    assert summary["24h"]["blind"] == ["MYIA-PO-2027"]


def test_absent_lane_does_not_infer_fleet_without_blind_measurement():
    hub = {"coverage": {"6h": {"lines": 1200, "parse_errors": 0,
                               "fleet": ["MYIA-PO-2026"], "blind": None}}}
    assert feed._absent_lane_requests("myia-po-2026:CoursIA", 6, hub, {}, {}) == (
        None, "hub_machine_not_observed")
    hub["coverage"]["6h"]["blind"] = []
    assert feed._absent_lane_requests("myia-po-2026:CoursIA", 6, hub, {}, {}) == (
        0, "absent_from_covered_hub")
    hub["coverage"]["6h"]["blind"] = ["MYIA-PO-2026"]
    assert feed._absent_lane_requests("myia-po-2026:CoursIA", 6, hub, {}, {}) == (
        None, "hub_machine_blind")


def test_unattributed_machine_case_and_partial_summary(tmp_path):
    bad = v1_lane(0, 0, 0)
    bad["windows"]["6h"]["requests"] = None
    hub = read_v1(tmp_path, {"MYIA-PO-2026:(unknown)": v1_lane(1, 12, 12),
                             "myia-po-2025:(unknown)": bad},
                  fleet=["myia-po-2026"])
    result = feed.build_feed(NOW, [], hub, hub_cutovers=())
    assert result["lanes"]["myia-po-2026:CoursIA"]["hub_requests"]["6h"] is None
    assert result["lanes"]["myia-po-2026:CoursIA"]["status_reason"] == "hub_traffic_unattributable"
    assert result["hub_unattributed"]["by_machine_6h_partial"] is True
    assert "ventilation partielle" in feed.render_markdown(result)
