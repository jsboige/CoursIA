#!/usr/bin/env python3
"""Unit tests for variation_light_cap.py (G-VAR-2 cap detection, #8964).

Acceptance replay over a live `gh pr list` wave is pasted in the PR body; these
tests pin the PARSING and CAP LOGIC with synthetic cases so the organ does not
silently rot. Run: `python -m pytest scripts/tests/test_variation_light_cap.py`.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import variation_light_cap as vlc  # noqa: E402

# The three body shapes observed in the wild (separator/case-agnostic, #8938).
BODY_EMDASH = "Grain: LIGHT/guard -- lane myia-po-2023:CoursIA\n\nbody"
BODY_HYPHEN_BOLD = "**Grain:** LIGHT/guard - lane myia-ai-01:CoursIA"
BODY_MIDDOT_BOLD_LANE = (
    "**Grain:** LIGHT/refs . **Lane:** myia-po-2024:CoursIA-2 . **See** #1206"
)


def test_parse_emdash_lowercase_lane():
    g = vlc.parse_grain(BODY_EMDASH)
    assert g == {"tier": "LIGHT", "lane": "myia-po-2023:CoursIA"}


def test_parse_hyphen_bold():
    g = vlc.parse_grain(BODY_HYPHEN_BOLD)
    assert g == {"tier": "LIGHT", "lane": "myia-ai-01:CoursIA"}


def test_parse_middot_bold_capital_lane():
    # bold + middot + capital **Lane:** + workspace with a hyphen (CoursIA-2)
    g = vlc.parse_grain(BODY_MIDDOT_BOLD_LANE)
    assert g == {"tier": "LIGHT", "lane": "myia-po-2024:CoursIA-2"}


def test_parse_no_grain_returns_none():
    assert vlc.parse_grain("no tag here") is None


def test_parse_empty_body():
    assert vlc.parse_grain("") is None
    assert vlc.parse_grain(None) is None  # type: ignore[arg-type]


def test_parse_non_light_tier():
    g = vlc.parse_grain("Grain: DEEP/lean -- lane myia-po-2023:CoursIA")
    assert g["tier"] == "DEEP"


def test_parse_grain_without_lane():
    # Tag present but lane missing -> tier read, lane None.
    g = vlc.parse_grain("Grain: LIGHT/guard -- no lane here")
    assert g == {"tier": "LIGHT", "lane": None}


def test_second_light_same_lane_is_cap_reached():
    # CI semantics: the current PR is NOT in the merged set. If the lane
    # already has one merged LIGHT, the current (2nd) is cap-reached.
    prs = [
        {"number": 1, "body": BODY_EMDASH, "mergedAt": "2026-07-30T03:00:00Z"},
    ]
    status = vlc.light_cap_status(prs, "myia-po-2023:CoursIA")
    assert status["cap_reached"] is True
    assert status["consumed_by"]["number"] == 1


def test_no_merged_light_not_cap_reached():
    # No prior merged LIGHT of this lane -> the current PR is the 1st -> OK.
    status = vlc.light_cap_status([], "myia-po-2023:CoursIA")
    assert status["cap_reached"] is False
    assert status["consumed_by"] is None


def test_other_lane_merged_does_not_reach_this_lane():
    # A LIGHT of a DIFFERENT lane already merged does not spend THIS lane's
    # budget (G-VAR-2 is per-lane).
    prs = [
        {"number": 1, "body": BODY_HYPHEN_BOLD, "mergedAt": "2026-07-30T03:00:00Z"},
    ]
    status_ai = vlc.light_cap_status(prs, "myia-ai-01:CoursIA")
    assert status_ai["cap_reached"] is True  # #1 ai-01 merged -> 2nd ai-01 reached
    status_po = vlc.light_cap_status(prs, "myia-po-2023:CoursIA")
    assert status_po["cap_reached"] is False  # 0 po-2023 merged -> 1st OK


def test_non_light_does_not_spend_budget():
    # A DEEP PR of the same lane must not consume the LIGHT budget.
    prs = [
        {"number": 1, "body": "Grain: DEEP/lean -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-07-30T03:00:00Z"},
    ]
    status = vlc.light_cap_status(prs, "myia-po-2023:CoursIA")
    assert status["cap_reached"] is False


def test_replay_flags_only_second_light_per_lane():
    prs = [
        {"number": 10, "body": BODY_HYPHEN_BOLD, "mergedAt": "2026-07-30T02:54:00Z"},
        {"number": 9, "body": BODY_EMDASH, "mergedAt": "2026-07-30T03:28:00Z"},
        {"number": 13, "body": BODY_MIDDOT_BOLD_LANE, "mergedAt": "2026-07-30T03:47:00Z"},
        {"number": 51, "body": BODY_EMDASH, "mergedAt": "2026-07-30T13:32:00Z"},
    ]
    rows = vlc.replay(prs)
    # #51 is the 2nd po-2023 LIGHT -> the only cap-reached entry.
    flagged = [r for r in rows if r["cap_reached"]]
    assert [r["number"] for r in flagged] == [51]
    assert flagged[0]["consumed_by"] == 9
    ok = {r["number"] for r in rows if not r["cap_reached"]}
    assert ok == {10, 9, 13}


def test_replay_empty():
    assert vlc.replay([]) == []


# --- requalification (#8970): coordinator override of the declared tag -----

# GitHub `--json labels` returns objects {name,...}; label_names must flatten
# BOTH that shape and a bare [str].
def test_label_names_flattens_objects_and_strings():
    assert vlc.label_names({"labels": [{"name": "a", "color": "fff"}, {"name": "b"}]}) == ["a", "b"]
    assert vlc.label_names({"labels": ["a", "b"]}) == ["a", "b"]
    assert vlc.label_names({}) == []
    assert vlc.label_names({"labels": None}) == []


def test_effective_tier_declared_when_no_requal_label():
    # No requalification label -> the declared tier stands.
    assert vlc.effective_tier(BODY_EMDASH, []) == "LIGHT"
    assert vlc.effective_tier("Grain: DEEP/lean -- lane x:y", ["bug"]) == "DEEP"


def test_effective_tier_requal_label_overrides_up():
    # Declared LIGHT, re-qualified MED -> effective MED (spares the budget).
    assert vlc.effective_tier(BODY_EMDASH, ["grain-requalified:MED"]) == "MED"


def test_effective_tier_requal_label_overrides_down():
    # Declared DEEP, re-qualified LIGHT -> effective LIGHT (consumes the budget).
    # This is the symmetric case #8970 requires a test for.
    assert vlc.effective_tier(
        "Grain: DEEP/lean -- lane x:y", ["grain-requalified:LIGHT"]
    ) == "LIGHT"


def test_effective_tier_requal_label_case_insensitive():
    assert vlc.effective_tier(BODY_EMDASH, ["Grain-Requalified:med"]) == "MED"


def test_up_qualification_spare_light_budget():
    # A declared LIGHT re-qualified up to MED does NOT spend the budget ->
    # a NEW LIGHT of the same lane is the 1st -> not cap-reached. (#8930 case.)
    prs_po2023 = [
        {"number": 30, "body": BODY_EMDASH,  # po-2023, declared LIGHT
         "labels": ["grain-requalified:MED"],
         "mergedAt": "2026-07-30T03:00:00Z"},
    ]
    status = vlc.light_cap_status(prs_po2023, "myia-po-2023:CoursIA")
    assert status["cap_reached"] is False  # the only LIGHT was re-qualified up


def test_up_qualification_unflags_in_replay():
    # #8930 acceptance case: declared LIGHT/tooling (po-2024), re-qualified MED,
    # must NOT be flagged in the replay. #8951 (no requal) stays flagged.
    prs = [
        {"number": 9, "body": BODY_EMDASH, "mergedAt": "2026-07-30T03:28:00Z"},
        {"number": 13, "body": BODY_MIDDOT_BOLD_LANE, "mergedAt": "2026-07-30T03:47:00Z"},
        {"number": 51, "body": BODY_EMDASH, "mergedAt": "2026-07-30T13:32:00Z"},
        {"number": 30, "body": BODY_MIDDOT_BOLD_LANE,  # po-2024, declared LIGHT
         "labels": ["grain-requalified:MED"],
         "mergedAt": "2026-07-30T16:03:00Z"},
    ]
    rows = vlc.replay(prs)
    flagged = {r["number"] for r in rows if r["cap_reached"]}
    assert 51 in flagged      # 2nd po-2023 LIGHT, no requal -> flagged
    assert 30 not in flagged  # re-qualified up to MED -> NOT a LIGHT -> unflagged
    assert 30 not in {r["number"] for r in rows}  # not even counted as a LIGHT


def test_down_qualification_feeds_counter_in():
    # Symmetric: a declared DEEP re-qualified DOWN to LIGHT DOES spend the
    # budget -> a later declared LIGHT of the same lane becomes the 2nd.
    prs = [
        {"number": 1, "body": "Grain: DEEP/lean -- lane myia-po-2023:CoursIA",
         "labels": ["grain-requalified:LIGHT"],
         "mergedAt": "2026-07-30T02:00:00Z"},
        {"number": 2, "body": BODY_EMDASH,  # declared LIGHT, same lane
         "mergedAt": "2026-07-30T10:00:00Z"},
    ]
    # #1 is now an effective LIGHT -> a NEW po-2023 LIGHT is cap-reached.
    status = vlc.light_cap_status(prs, "myia-po-2023:CoursIA")
    assert status["cap_reached"] is True
    assert status["consumed_by"]["number"] == 1  # the re-qualified-down PR


def test_replay_down_qualification_makes_later_light_cap_reached():
    prs = [
        {"number": 1, "body": "Grain: DEEP/lean -- lane myia-po-2023:CoursIA",
         "labels": ["grain-requalified:LIGHT"],
         "mergedAt": "2026-07-30T02:00:00Z"},
        {"number": 2, "body": BODY_EMDASH, "mergedAt": "2026-07-30T10:00:00Z"},
    ]
    rows = vlc.replay(prs)
    # both are now effective LIGHT of the same lane -> #2 is the 2nd -> flagged
    flagged = [r for r in rows if r["cap_reached"]]
    assert [r["number"] for r in flagged] == [2]
    assert flagged[0]["consumed_by"] == 1



# --- ratio budget (G-VAR-2 2026-07-31): 1 LIGHT per 3 merged grains ---------

def _pr(n, lane, tier, at, labels=None):
    d = {"number": n, "body": f"Grain: {tier}/x -- lane {lane}", "mergedAt": at}
    if labels is not None:
        d["labels"] = labels
    return d


def test_light_budget_floor_is_one():
    # A low-output lane keeps EXACTLY the old ceiling -- the floor is what
    # makes the ratio a strict relaxation: no lane is worse off than before.
    assert vlc.light_budget(0) == 1
    assert vlc.light_budget(1) == 1
    assert vlc.light_budget(5) == 1


def test_light_budget_grows_per_slice_of_three():
    assert vlc.light_budget(6) == 2
    assert vlc.light_budget(9) == 3
    assert vlc.light_budget(20) == 6  # the 19-merge day + the open candidate


def test_high_output_lane_is_not_capped_at_one():
    # The motivating case: 9 grains merged (7 DEEP + 2 LIGHT). Under the old
    # absolute cap the 2nd LIGHT was flagged; the lane is the OPPOSITE of
    # monoculture, so it must not be.
    lane = "myia-po-2024:CoursIA-2"
    prs = [_pr(i, lane, "DEEP", f"2026-07-31T0{i}:00:00Z") for i in range(1, 8)]
    prs += [_pr(8, lane, "LIGHT", "2026-07-31T08:00:00Z"),
            _pr(9, lane, "LIGHT", "2026-07-31T09:00:00Z")]
    rows = vlc.replay(prs)
    assert {r["number"] for r in rows if r["cap_reached"]} == set()
    assert all(r["budget"] == 3 for r in rows)  # 9 grains // 3


def test_high_output_lane_still_capped_past_budget():
    # The ratio relaxes, it does not disarm: a 4th LIGHT on a 9-grain lane
    # (budget 3) IS flagged. A lane still cannot be majority-LIGHT.
    lane = "myia-po-2024:CoursIA-2"
    prs = [_pr(i, lane, "DEEP", f"2026-07-31T0{i}:00:00Z") for i in range(1, 6)]
    prs += [_pr(6, lane, "LIGHT", "2026-07-31T06:00:00Z"),
            _pr(7, lane, "LIGHT", "2026-07-31T07:00:00Z"),
            _pr(8, lane, "LIGHT", "2026-07-31T08:00:00Z"),
            _pr(9, lane, "LIGHT", "2026-07-31T09:00:00Z")]
    rows = vlc.replay(prs)
    assert {r["number"] for r in rows if r["cap_reached"]} == {9}


# --- labels-file loading (#9971): gh pr view object form vs bare arrays -----

def test_load_labels_file_object_form_gh_pr_view(tmp_path):
    # `gh pr view --json labels` returns the OBJECT {"labels":[{name,...}]}.
    # This is the shape the CI workflow actually writes; the double-wrap bug
    # silently dropped every label, so a requalification was invisible.
    p = tmp_path / "labels.json"
    p.write_text(
        '{"labels": [{"name": "grain-requalified:LIGHT", "color": "fff"}]}',
        encoding="utf-8",
    )
    assert vlc.load_labels_file(p) == ["grain-requalified:LIGHT"]


def test_load_labels_file_bare_array_of_objects(tmp_path):
    # A bare [{name,...}] array -- the shape the old false comment assumed.
    p = tmp_path / "labels.json"
    p.write_text('[{"name": "a"}, {"name": "b"}]', encoding="utf-8")
    assert vlc.load_labels_file(p) == ["a", "b"]


def test_load_labels_file_bare_strings(tmp_path):
    # A bare ["str"] array (a hand-written file).
    p = tmp_path / "labels.json"
    p.write_text('["a", "b"]', encoding="utf-8")
    assert vlc.load_labels_file(p) == ["a", "b"]


def test_load_labels_file_missing_empty_invalid(tmp_path):
    # Missing / empty / invalid-JSON file -> no labels, no crash. The CI
    # workflow always writes valid JSON, but a manual invocation must not fail.
    assert vlc.load_labels_file(tmp_path / "absent.json") == []
    empty = tmp_path / "empty.json"
    empty.write_text("", encoding="utf-8")
    assert vlc.load_labels_file(empty) == []
    bad = tmp_path / "bad.json"
    bad.write_text("{not json", encoding="utf-8")
    assert vlc.load_labels_file(bad) == []


def test_check_pr_labels_file_object_downqualifies_to_light(tmp_path, capsys):
    # Regression for #9971: body declares MED, the CI labels-file is in the
    # OBJECT form `gh pr view` produces and carries grain-requalified:LIGHT.
    # The effective tier must be LIGHT, so the verdict carries lane/budget/spent
    # -- NOT the "reason: not LIGHT (effective MED)" verdict the double-wrap bug
    # produced. Fails on the pre-fix code: the output had no "lane" key.
    lpath = tmp_path / "pr_labels.json"
    lpath.write_text(
        json.dumps({"labels": [{"name": "grain-requalified:LIGHT"}]}),
        encoding="utf-8",
    )
    bpath = tmp_path / "pr_body.txt"
    bpath.write_text(
        "Grain: MED/tooling -- lane myia-po-2023:CoursIA-2\n\nbody",
        encoding="utf-8",
    )
    rpath = tmp_path / "merged.json"
    rpath.write_text("[]", encoding="utf-8")  # no prior merged LIGHT in this lane
    rc = vlc.main([
        "--replay", str(rpath), "--check-pr", "1234",
        "--body-file", str(bpath), "--labels-file", str(lpath),
    ])
    out = json.loads(capsys.readouterr().out)
    assert rc == 0
    # Pre-fix verdict was {"cap_reached": false, "reason": "not LIGHT ..."} with
    # NO "lane" key -> this assertion is what fails before the fix.
    assert out["lane"] == "myia-po-2023:CoursIA-2"
    assert out["cap_reached"] is False  # 1st LIGHT of the lane, within budget


def test_check_pr_requal_deep_exits_light_cap(tmp_path, capsys):
    # Symmetry (#8970): a grain-requalified:DEEP on a body declaring LIGHT
    # lifts it OUT of the LIGHT cap -- the override works both ways. The
    # object-form labels-file must carry that label (would be invisible pre-fix).
    lpath = tmp_path / "pr_labels.json"
    lpath.write_text(
        json.dumps({"labels": [{"name": "grain-requalified:DEEP"}]}),
        encoding="utf-8",
    )
    bpath = tmp_path / "pr_body.txt"
    bpath.write_text(
        "Grain: LIGHT/tooling -- lane myia-po-2023:CoursIA-2",
        encoding="utf-8",
    )
    rpath = tmp_path / "merged.json"
    rpath.write_text("[]", encoding="utf-8")
    rc = vlc.main([
        "--replay", str(rpath), "--check-pr", "1235",
        "--body-file", str(bpath), "--labels-file", str(lpath),
    ])
    out = json.loads(capsys.readouterr().out)
    assert rc == 0
    # Effective DEEP -> never spends the LIGHT budget.
    assert out["reason"].startswith("not LIGHT")
    assert "DEEP" in out["reason"]


def test_denominator_counts_all_tiers_not_just_lights():
    # DEEP/MED grains are what EARN the budget; counting only LIGHTs would
    # make the ratio self-referential (1 LIGHT always allows the next one).
    lane = "myia-po-2023:CoursIA"
    prs = [_pr(i, lane, "DEEP", f"2026-07-31T0{i}:00:00Z") for i in range(1, 7)]
    assert len(vlc.lane_grains(prs, lane)) == 6
    assert len(vlc.lane_lights(prs, lane)) == 0
    # 6 merged + 1 open candidate = 7 -> budget 2, nothing spent -> allowed
    st = vlc.light_cap_status(prs, lane)
    assert st["cap_reached"] is False and st["budget"] == 2 and st["spent"] == 0


def test_status_counts_the_open_candidate_in_denominator():
    # Conservative on purpose: the candidate is itself a grain of the day, so
    # a lane cannot front-load LIGHTs at 02:00 against unproduced throughput.
    lane = "myia-po-2023:CoursIA"
    prs = [_pr(1, lane, "LIGHT", "2026-07-31T02:00:00Z")]
    st = vlc.light_cap_status(prs, lane)
    assert st["lane_grains"] == 2       # 1 merged + the candidate
    assert st["budget"] == 1 and st["spent"] == 1
    assert st["cap_reached"] is True


# --- unassessable vs assessed (#9465): the organ must not report a
# --- measurement it could not take as a passing measurement.

def _check_pr(tmp_path, merged, body, labels=None, capsys=None):
    """Drive main() in --check-pr mode and return its parsed JSON line."""
    import json as _json
    mpath = tmp_path / "merged.json"
    mpath.write_text(_json.dumps(merged), encoding="utf-8")
    bpath = tmp_path / "body.txt"
    bpath.write_text(body, encoding="utf-8")
    argv = ["--replay", str(mpath), "--check-pr", "1", "--body-file", str(bpath)]
    if labels is not None:
        lpath = tmp_path / "labels.json"
        lpath.write_text(_json.dumps(labels), encoding="utf-8")
        argv += ["--labels-file", str(lpath)]
    rc = vlc.main(argv)
    out = capsys.readouterr().out.strip().splitlines()[-1]
    return rc, _json.loads(out)


def test_untagged_body_is_unassessable_not_false(tmp_path, capsys):
    # The defect that made the gate green while blind: an untagged body was
    # reported `cap_reached: false`, i.e. indistinguishable from "assessed and
    # within budget". It must be the third state.
    rc, res = _check_pr(tmp_path, [], "no tag anywhere in this body", capsys=capsys)
    assert rc == 0                       # advisory posture preserved
    assert res["cap_reached"] is None    # NOT False
    assert "unassessable" in res["reason"]


def test_prose_lowercase_token_cap_reached_null_not_false(tmp_path, capsys):
    # #13633 -- the exact #13550 defect: a body carrying NO `Grain:` key but a
    # lowercase noun phrase "le grain MED/tooling suivant" plus a Lane signature
    # line used to arm parse_grain into {'tier': 'MED', 'lane': ...}, and the
    # gate returned `cap_reached: false` ("not LIGHT (effective MED)") -- the
    # green that #9465's `null` exists to prevent. It must be the third state.
    body = (
        "#13544 (renderer hard gate before rerender) est le grain MED/tooling "
        "suivant, priorite P1.\n"
        "Lane myia-po-2027:CoursIA-2 -- c.1331p250"
    )
    rc, res = _check_pr(tmp_path, [], body, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is None    # NOT False -- nothing was evaluated
    assert "unassessable" in res["reason"]
    assert "MED" not in res.get("reason", "")  # tier must not be read from prose


def test_light_without_lane_is_unassessable(tmp_path, capsys):
    # Tier known, but the budget is per-lane: no lane -> no denominator.
    rc, res = _check_pr(tmp_path, [], "Grain: LIGHT/guard -- no lane here", capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is None
    assert "no lane" in res["reason"]


def test_known_non_light_without_lane_is_assessed_false(tmp_path, capsys):
    # Symmetric guard against over-broadening: a KNOWN MED/DEEP never spends
    # the LIGHT budget, so it is a genuine `false` even with no lane. Only the
    # lane's denominator suffers, which is `unattributed`'s business.
    rc, res = _check_pr(tmp_path, [], "Grain: DEEP/lean -- no lane here", capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is False
    assert res["reason"] == "not LIGHT (effective DEEP)"


def test_tagged_light_still_assessed_normally(tmp_path, capsys):
    # Non-regression: a fully tagged LIGHT is still assessed, not deflected
    # into the new unassessable branch.
    merged = [{"number": 1, "body": BODY_EMDASH, "mergedAt": "2026-08-05T03:00:00Z"}]
    rc, res = _check_pr(tmp_path, merged, BODY_EMDASH, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is True
    assert res["lane"] == "myia-po-2023:CoursIA"


def test_unattributed_lists_untagged_prs():
    prs = [
        {"number": 1, "body": BODY_EMDASH, "mergedAt": "2026-08-05T01:00:00Z"},
        {"number": 2, "body": "ledger stamp, no tag", "mergedAt": "2026-08-05T02:00:00Z"},
        {"number": 3, "body": "", "mergedAt": "2026-08-05T03:00:00Z"},
    ]
    assert [pr["number"] for pr in vlc.unattributed(prs)] == [2, 3]


def test_untagged_day_replays_empty_but_is_not_clean():
    # The c.85 measurement, pinned: 5 ledger stamps merged, zero tags. `replay`
    # is legitimately empty -- the arithmetic is right -- but `unattributed`
    # is what stops that emptiness reading as a clean day.
    prs = [{"number": n, "body": "metadata.cost stamp", "mergedAt": f"2026-08-05T0{n}:00:00Z"}
           for n in range(1, 6)]
    assert vlc.replay(prs) == []
    assert len(vlc.unattributed(prs)) == 5


def test_budget_is_per_lane_not_global():
    # A busy lane's budget must not bleed into a quiet lane's.
    busy, quiet = "myia-po-2024:CoursIA-2", "myia-po-2025:CoursIA"
    prs = [_pr(i, busy, "DEEP", f"2026-07-31T0{i}:00:00Z") for i in range(1, 7)]
    prs += [_pr(7, quiet, "LIGHT", "2026-07-31T07:00:00Z"),
            _pr(8, quiet, "LIGHT", "2026-07-31T08:00:00Z")]
    rows = vlc.replay(prs)
    assert {r["number"] for r in rows if r["cap_reached"]} == {8}  # quiet lane: budget 1


# --- G-VAR-2/3 by GENRE (#10020) --------------------------------------------
#
# The tier is an auto-declaration; the genre is the corroborable axis. Issue
# #10020 §Acceptance requires:
#   1. Replay the 16-grain po-2025:CoursIA-2 day set and signal GENRE-RUN on
#      the 5 readme consecutive (the cap is silent because 0 LIGHT declared).
#   2. >= 2 falsification tests: a lane with varied DEEP/MED genres raises no
#      signal, and a lane with a single LIGHT does not raise CAP-EXCEEDED.
#   3. The four signals are independent (a TIER-INFLATION can trip without
#      GENRE-RUN, and vice versa).
#   4. GENRE-MISMATCH corroboration from diff paths is opt-in via --files;
#      a missing input is not a false positive.
#   5. Aliases normalise (translation -> docs, lean-ci -> guard, etc.).

# Reference day set: po-2025:CoursIA-2 2026-08-08 (16 grains, 0 LIGHT declared,
# 5 readme consecutive, 2 docs, 1 guard via alias). The fixture mirrors the
# dataset verified firsthand via `gh pr list --search 'merged:2026-08-08'`
# on the issue acceptance lane.
_P_2025_C2 = "myia-po-2025:CoursIA-2"


def _tag_pr(n, tier, genre, lane=_P_2025_C2, at=None, labels=None):
    """Helper for #10020 fixtures: build a PR with a fuller Grain tag."""
    if at is None:
        at = f"2026-08-08T{n % 24:02d}:00:00Z"
    body = f"Grain: {tier}/{genre} -- lane {lane} -- prev: MED/x #{n - 1}"
    d = {"number": n, "body": body, "mergedAt": at}
    if labels is not None:
        d["labels"] = labels
    return d


# The 16-grain po-2025:CoursIA-2 2026-08-08 day set. Mirrors the actual
# merged PRs (see acceptance: issue #10020 §Le defaut, mesure). 5 readme
# consecutive (#9960, #9965, #9966, #9969, #9977) all declared MED; the
# TIER-axis is silent, the GENRE-axis must scream.
_PO2025_DAY = [
    _tag_pr(9960, "MED", "readme", at="2026-08-08T07:00:00Z"),
    _tag_pr(9965, "MED", "readme", at="2026-08-08T08:00:00Z"),
    _tag_pr(9966, "MED", "readme", at="2026-08-08T09:00:00Z"),
    _tag_pr(9969, "MED", "readme", at="2026-08-08T10:00:00Z"),
    _tag_pr(9977, "MED", "readme", at="2026-08-08T11:00:00Z"),
    _tag_pr(9985, "DEEP", "notebook-python", at="2026-08-08T12:00:00Z"),
    _tag_pr(9986, "MED", "docs", at="2026-08-08T13:00:00Z"),
    _tag_pr(9987, "MED", "translation", at="2026-08-08T14:00:00Z"),  # alias -> docs
    _tag_pr(9989, "MED", "refactor", at="2026-08-08T15:00:00Z"),
    _tag_pr(9993, "MED", "tooling", at="2026-08-08T16:00:00Z"),
    _tag_pr(9996, "MED", "tooling", at="2026-08-08T17:00:00Z"),
    _tag_pr(9999, "MED", "notebook-python", at="2026-08-08T18:00:00Z"),
    _tag_pr(10004, "MED", "secrets", at="2026-08-08T19:00:00Z"),
    _tag_pr(10008, "MED", "tooling", at="2026-08-08T20:00:00Z"),
    _tag_pr(10010, "MED", "lean-ci", at="2026-08-08T21:00:00Z"),  # alias -> guard
    _tag_pr(10016, "MED", "tooling", at="2026-08-08T22:00:00Z"),
]


def test_canonicalize_genre_aliases():
    # The exact aliases issue #10020 §1 names (and the observed po-2025 ones).
    assert vlc.canonicalize_genre("translation") == "docs"
    assert vlc.canonicalize_genre("docs-translation") == "docs"
    assert vlc.canonicalize_genre("lean-ci") == "guard"
    assert vlc.canonicalize_genre("cjk-ci") == "guard"
    assert vlc.canonicalize_genre("audit-tooling") == "tooling"
    assert vlc.canonicalize_genre("test-coverage") == "test"
    assert vlc.canonicalize_genre("data") == "ledger"
    assert vlc.canonicalize_genre("slidev") == "slides"
    # #15897 -- les deux abregees etaient couvertes, pas la forme longue.
    assert vlc.canonicalize_genre("infra") == "tooling"
    assert vlc.canonicalize_genre("infra-docker") == "tooling"
    assert vlc.canonicalize_genre("infrastructure") == "tooling"
    # No alias -> identity.
    assert vlc.canonicalize_genre("readme") == "readme"
    assert vlc.canonicalize_genre("DOCS") == "DOCS".lower()  # case-insensitive
    # Empty/None -> None.
    assert vlc.canonicalize_genre(None) is None
    assert vlc.canonicalize_genre("") is None
    # Compound form not in the map -> the head is preserved (this is the
    # edge case where the family is genuinely informative; the alias map
    # covers the observed ones, anything else is left alone to be flagged
    # by the broader genre-offlist guard).
    assert vlc.canonicalize_genre("lean-tooling") == "tooling"


# --- #15897 : fermer la CLASSE des variantes, pas l'instance -----------------
#
# Lacune fondee : `infra` et `infra-docker` etaient dans la table,
# `infrastructure` -- la forme longue, celle qu'un humain ecrit spontanement --
# ne l'etait pas. Le garde hors-liste etant deliberement NON bloquant, le genre
# a traverse le pipeline (#15839 a merge en portant `infrastructure`) puis s'est
# propage par le champ `prev:` (#15842 : `prev: DEEP/infrastructure #15839`).
#
# Deux tests ferment la classe :
#   1. `_VARIANT_FAMILIES` declare chaque famille d'ecritures d'une MEME tete ;
#      tout membre doit canonicaliser vers la MEME cible, et tout membre non
#      canonique doit etre une cle EXPLICITE de la table (donc pas resolu par
#      accident).
#   2. le test de prefixes force la DECLARATION : des qu'une cle de la table est
#      un prefixe strict d'une autre, les deux doivent partager une famille
#      declaree. Ajouter `infra-cloud` a cote de `infra` sans rejoindre la
#      famille echoue -- c'est l'invariant qui manquait.
#
# Portee honnete : une famille ENTIEREMENT nouvelle (`foo` / `foobar`, ou `foo`
# n'existe pas encore) ne se decouvre pas mecaniquement sans dictionnaire -- elle
# se declare. Ces tests garantissent qu'une fois une famille ouverte, aucun
# membre ne peut manquer ni diverger en silence.
_VARIANT_FAMILIES = (
    # `infra` abrege, `infrastructure` en toutes lettres, et le compose
    # `infra-docker` qui porte la meme tete (le tail `docker` est opaque,
    # cf #13585 : la forme reste table-driven).
    ("infra", "infra-docker", "infrastructure"),
    # `docs` est canonique (donc absent de la table d'alias) ; `documentation`
    # est l'alias que le texte de la regle nomme lui-meme (#13475).
    ("docs", "documentation"),
)


def _variant_family_of(member):
    for family in _VARIANT_FAMILIES:
        if member in family:
            return family
    return None


def test_genre_alias_variant_families_share_one_target():
    # Chaque famille = les ecritures d'une meme tete. Toutes doivent
    # canonicaliser identiquement, sinon `MED/infrastructure` et `MED/infra` ne
    # compteraient pas de la meme facon dans G-VAR-2/3 -- exactement la
    # consequence mesuree sur #15839/#15842.
    for family in _VARIANT_FAMILIES:
        targets = {vlc.canonicalize_genre(m) for m in family}
        assert len(targets) == 1, (family, targets)
        assert None not in targets, family
        for member in family:
            if member in vlc.GENRES:
                continue
            assert member in vlc._GENRE_ALIASES, (
                f"'{member}' n'est ni canonique ni dans _GENRE_ALIASES : "
                f"la famille {family} resout par accident"
            )


def test_genre_alias_prefix_pairs_are_declared_as_one_family():
    # Invariant mecanique : si une cle est un prefixe strict d'une autre, les
    # deux sont des ecritures liees -> meme famille declaree. `infra` est le
    # seul prefixe de la table (`infra-docker`, `infrastructure`) ; le jour ou
    # une variante s'ajoute a cote sans sa forme longue, ou dans une autre
    # famille, ce test echoue et force la decision explicite (#15897).
    keys = set(vlc._GENRE_ALIASES)
    for short in sorted(keys):
        for long in sorted(keys):
            if short == long or not long.startswith(short):
                continue
            family = _variant_family_of(short)
            assert family is not None, (
                f"'{short}' est un prefixe de '{long}' : declare la famille "
                f"de variantes (cf #15897)"
            )
            assert _variant_family_of(long) is family, (
                f"'{short}' et '{long}' partagent un prefixe : meme famille "
                f"requise (cf #15897)"
            )


def test_light_genres_set_is_locked():
    # The G-VAR-3 lockout genres. Adding a genre here is a deliberate,
    # auditable change to the protocol, not a tunable.
    assert vlc.LIGHT_GENRES == frozenset({"docs", "readme", "guard", "ledger", "test"})


def test_effective_genre_aliases_via_body():
    # The full Pipeline: declared genre -> canonical via parse_grain_tag then
    # canonicalize_genre. Same extraction as the CI guard (shared via #9485).
    body = "Grain: MED/translation -- lane myia-po-2025:CoursIA-2"
    assert vlc.effective_genre(body, []) == "docs"
    body = "Grain: MED/lean-ci -- lane myia-po-2025:CoursIA-2"
    assert vlc.effective_genre(body, []) == "guard"
    # No tag -> None (the smoke test for the unassessable case).
    assert vlc.effective_genre("", []) is None
    assert vlc.effective_genre("no tag", []) is None


def test_lane_genre_tally_po2025_day():
    # 16 grains, 5 readme + 2 docs (9986 + 9987 alias) + 4 tooling +
    # 2 notebook-python + 1 refactor + 1 secrets + 1 guard (10010 alias).
    # light_genre = 5 + 2 + 1 = 8 : `secrets` (MED declare) est hors
    # enumeration mais ne consomme PLUS le budget depuis la reserve ai-01
    # sur #13585 (demande 2 : le tier MED declare se lit sans ambiguite,
    # le mot hors-table va au ledger sans requalifier le grain en LIGHT).
    # C'etait 9 au premier tour de #13475 (fail-CLOSED inconditionnel).
    # light_declared = 0, cap = max(1, 16//3) = 5.
    tally = vlc.lane_genre_tally(_PO2025_DAY, _P_2025_C2)
    assert tally["lane_grains"] == 16
    assert tally["light_declared"] == 0
    assert tally["light_genre"] == 8
    assert tally["cap"] == 5
    # The by_genre histogram: readme=5, tooling=4, notebook-python=2,
    # docs=2 (canonical, including 9987 translation), refactor=1,
    # guard=1 (canonical, from 10010 lean-ci). `secrets` left the
    # histogram for the separate GENRE-UNKNOWN ledger (#13475).
    assert tally["by_genre"]["readme"] == 5
    assert tally["by_genre"]["tooling"] == 4
    assert tally["by_genre"]["docs"] == 2
    assert tally["by_genre"]["guard"] == 1
    assert tally["by_genre"]["notebook-python"] == 2
    assert "secrets" not in tally["by_genre"]
    # The distinct GENRE-UNKNOWN signal: counted apart, word named.
    assert tally["genre_unknown"] == 1
    assert tally["unknown_genres"] == {"secrets": 1}


def test_genre_runs_po2025_signals_genre_run():
    # The acceptance case: 5 readme consecutive (#9960 -> #9977) AND
    # 2 docs consecutive (#9986, #9987 -- the second via the
    # `translation` -> `docs` alias). The alias normalisation is what
    # made the second run INVISIBLE to the human eye on the day
    # (the alert only mentioned the readme streak); the detector finds
    # BOTH, which is the whole point of the organ -- the human missed
    # the alias-normalised adjacency, the detector cannot.
    runs = vlc.genre_runs(_PO2025_DAY, _P_2025_C2)
    long_runs = [r for r in runs if r["count"] >= 2]
    by_genre = {r["genre"]: r for r in long_runs}
    assert "readme" in by_genre
    assert by_genre["readme"]["count"] == 5
    assert by_genre["readme"]["numbers"] == [9960, 9965, 9966, 9969, 9977]
    assert "docs" in by_genre
    assert by_genre["docs"]["count"] == 2
    assert by_genre["docs"]["numbers"] == [9986, 9987]
    # Total runs (incl. singles): readme (5) + docs (1: 9986) + docs (1: 9987)
    # + refactor skipped + guard (1: 10010). The detector counts a stretch
    # as a single run; the 9986 -> 9987 pair is a single run of length 2.
    assert len(long_runs) == 2


def test_compute_signals_po2025_inflation_and_cap_exceeded():
    # The full panel of signals for the issue's reference case.
    sig = vlc.compute_signals(_PO2025_DAY, _P_2025_C2)
    # light_genre=8 (the MED-declared `secrets` no longer counts since the
    # ai-01 reserve on #13585, demande 2) > light_declared=0 + 1 = 1
    # -> TIER-INFLATION
    assert sig["signals"]["TIER-INFLATION"] is True
    # 5 readme consecutive -> GENRE-RUN
    assert sig["signals"]["GENRE-RUN"] is True
    # light_genre=8 > cap=5 -> CAP-EXCEEDED-BY-GENRE
    assert sig["signals"]["CAP-EXCEEDED-BY-GENRE"] is True
    # No candidate files provided -> GENRE-MISMATCH inactive.
    assert sig["signals"]["GENRE-MISMATCH"] is False
    assert sig["inferred_genre_from_paths"] is None


# --- #10341 : aggregate signals are lane-day, the label target is the candidate -
#
# The three aggregate signals (TIER-INFLATION, GENRE-RUN, CAP-EXCEEDED-BY-GENRE)
# trip on the lane's MERGED set of the day. The label, however, is posed on the
# OPEN candidate -- which may be CONTENT (genai/lean/qc/notebook-.../) and thus
# NOT contribute to the pattern. compute_signals must keep the lane-day signals
# TRUE (the comment surfaces the real pattern to the coordinator) AND expose
# `candidate_is_light_genre` so the workflow can suppress the aggregate LABEL on
# an innocent CONTENT candidate (#10341 -- the merge-gate reads the LABEL, not
# the check state; posing it would HOLD the grain that REMEDIES the motif
# instead of the META grains that caused it). GENRE-MISMATCH is the one signal
# whose subject IS the candidate by construction, so it labels regardless.

def test_compute_signals_candidate_is_light_genre_content_vs_meta():
    # The OPEN candidate's contribution flag (#10341): CONTENT genres do not
    # contribute to the LIGHT-genre pattern, META LIGHT genres do, and aliases
    # canonicalise before the membership test. No candidate_genre -> False.
    lane = _P_2025_C2
    prs = [_tag_pr(1, "MED", "guard", lane=lane, at="2026-08-08T01:00:00Z")]
    assert vlc.compute_signals(prs, lane, candidate_genre="genai")["candidate_is_light_genre"] is False
    assert vlc.compute_signals(prs, lane, candidate_genre="qc")["candidate_is_light_genre"] is False
    assert vlc.compute_signals(prs, lane, candidate_genre="readme")["candidate_is_light_genre"] is True
    assert vlc.compute_signals(prs, lane, candidate_genre="docs")["candidate_is_light_genre"] is True
    # Alias canonicalisation: lean-ci -> guard -> LIGHT-genre (#10020 alias table).
    assert vlc.compute_signals(prs, lane, candidate_genre="lean-ci")["candidate_is_light_genre"] is True
    # No candidate_genre at all (untagged open PR, or the lane-only call path):
    # cannot contribute -> False.
    assert vlc.compute_signals(prs, lane)["candidate_is_light_genre"] is False


def test_aggregate_signals_real_but_candidate_innocent_10341():
    # #10312 / #10341 founding case: the lane-day trips CAP-EXCEEDED-BY-GENRE,
    # TIER-INFLATION and GENRE-RUN on META grains (6 guard + 3 docs), but the
    # OPEN candidate is CONTENT (genai) -- it contributes to none of them.
    lane = "myia-po-2023:CoursIA-2"
    prs = [
        _tag_pr(1, "MED", "guard", lane=lane, at="2026-08-10T01:00:00Z"),
        _tag_pr(2, "MED", "guard", lane=lane, at="2026-08-10T02:00:00Z"),
        _tag_pr(3, "MED", "guard", lane=lane, at="2026-08-10T03:00:00Z"),
        _tag_pr(4, "MED", "guard", lane=lane, at="2026-08-10T04:00:00Z"),
        _tag_pr(5, "MED", "guard", lane=lane, at="2026-08-10T05:00:00Z"),
        _tag_pr(6, "MED", "guard", lane=lane, at="2026-08-10T06:00:00Z"),
        _tag_pr(7, "MED", "docs", lane=lane, at="2026-08-10T07:00:00Z"),
        _tag_pr(8, "MED", "docs", lane=lane, at="2026-08-10T08:00:00Z"),
        _tag_pr(9, "MED", "docs", lane=lane, at="2026-08-10T09:00:00Z"),
        # 10 grains total; light_genre = 9 (guard 6 + docs 3); the 10th is lean
        # (CONTENT, META-silenced) so the cap arithmetic is explicit.
        _tag_pr(10, "DEEP", "lean", lane=lane, at="2026-08-10T10:00:00Z"),
    ]
    # cap = max(1, 10 // 3) = 3; light_declared = 0 (all MED); light_genre = 9.
    sig = vlc.compute_signals(prs, lane, candidate_genre="genai")
    # Lane-day signals are REAL -- the lane truly exceeds, and the diagnostic
    # comment must surface the pattern to the coordinator.
    assert sig["signals"]["CAP-EXCEEDED-BY-GENRE"] is True    # 9 > 3
    assert sig["signals"]["TIER-INFLATION"] is True           # 9 > 0 + 1
    assert sig["signals"]["GENRE-RUN"] is True                # 6-guard run >= 2
    # ...but the OPEN candidate is CONTENT and does not carry the motif.
    assert sig["candidate_is_light_genre"] is False
    # The workflow's suppression gate keys off this flag (see the
    # MAY_LABEL_INNOCENT branch in the GENRE-signals organe -- porte depuis
    # #13384 dans always-on-guards.yml depuis variation-light-genre.yml,
    # #10341): the aggregate LABEL is NOT posed on this PR even though the
    # signal is True.


def test_candidate_light_genre_true_for_guilty_meta_candidate():
    # Non-regression: when the OPEN candidate IS itself a LIGHT-genre grain
    # (e.g. MED/readme), candidate_is_light_genre=True -- the #10341
    # suppression gate must NOT silence the label on a contributor. The
    # aggregate signal is both real AND carried by this candidate.
    lane = _P_2025_C2
    prs = [_tag_pr(1, "MED", "guard", lane=lane, at="2026-08-10T01:00:00Z")]
    sig = vlc.compute_signals(prs, lane, candidate_genre="readme")
    assert sig["candidate_is_light_genre"] is True


# --- FALSIFICATION TESTS (issue #10020 §Acceptance, #10016 model) ---------
#
# The detector must stay SILENT in non-monoculture cases. Two cases are
# pinned: (a) varied DEEP/MED genres, (b) a single LIGHT grain (within the
# floor budget).

def test_signal_silence_on_varied_deep_med_lane():
    # 9 grains of varied tiers/genres -- the OPPOSITE of monoculture. No
    # signal should fire. This is the far-from-the-bound case the detector
    # could over-shoot (always emitting TIER-INFLATION whenever any
    # discrepancy exists); it must not.
    lane = "myia-po-2024:CoursIA-2"
    prs = [
        _tag_pr(1, "DEEP", "lean", lane=lane, at="2026-08-08T01:00:00Z"),
        _tag_pr(2, "DEEP", "qc", lane=lane, at="2026-08-08T02:00:00Z"),
        _tag_pr(3, "MED", "notebook-python", lane=lane, at="2026-08-08T03:00:00Z"),
        _tag_pr(4, "MED", "refactor", lane=lane, at="2026-08-08T04:00:00Z"),
        _tag_pr(5, "DEEP", "training", lane=lane, at="2026-08-08T05:00:00Z"),
        _tag_pr(6, "MED", "tooling", lane=lane, at="2026-08-08T06:00:00Z"),
        _tag_pr(7, "DEEP", "genai", lane=lane, at="2026-08-08T07:00:00Z"),
        _tag_pr(8, "MED", "tooling", lane=lane, at="2026-08-08T08:00:00Z"),
        _tag_pr(9, "DEEP", "notebook-dotnet", lane=lane, at="2026-08-08T09:00:00Z"),
    ]
    sig = vlc.compute_signals(prs, lane)
    assert sig["signals"]["TIER-INFLATION"] is False
    assert sig["signals"]["GENRE-RUN"] is False
    assert sig["signals"]["CAP-EXCEEDED-BY-GENRE"] is False
    assert sig["tally"]["light_genre"] == 0  # no LIGHT-genre grains
    assert sig["tally"]["light_declared"] == 0


def test_signal_silence_on_single_light_lane():
    # 1 LIGHT grain (the floor budget): the cap is exactly 1, the budget is
    # NOT exceeded. GENRE-RUN needs >= 2 consecutive. TIER-INFLATION needs
    # > declared + 1 = at least 2 LIGHT-genre with 0 LIGHT-declared. The
    # detector is silent here -- the budget is permissive on purpose, the
    # single-grain case was never the problem.
    lane = "myia-po-2023:CoursIA"
    prs = [_tag_pr(1, "LIGHT", "guard", lane=lane, at="2026-08-08T01:00:00Z")]
    sig = vlc.compute_signals(prs, lane)
    assert sig["signals"]["TIER-INFLATION"] is False  # 1 == 0 + 1 (borderline)
    assert sig["signals"]["GENRE-RUN"] is False
    assert sig["signals"]["CAP-EXCEEDED-BY-GENRE"] is False
    assert sig["tally"]["light_genre"] == 1
    assert sig["tally"]["light_declared"] == 1
    assert sig["tally"]["cap"] == 1


def test_signal_tier_inflation_two_genre_light_no_light_declared():
    # The boundary case: 2 LIGHT-genre grains, 0 LIGHT-declared. The +1
    # tolerance absorbs a single mismatch (the 1 LIGHT-genre from a MED
    # declaration would not be inflation; this is the everyday case).
    # The 2nd mismatch is the line: TIER-INFLATION fires.
    lane = "myia-po-2023:CoursIA"
    prs = [
        _tag_pr(1, "MED", "readme", lane=lane, at="2026-08-08T01:00:00Z"),
        _tag_pr(2, "MED", "docs", lane=lane, at="2026-08-08T02:00:00Z"),
    ]
    sig = vlc.compute_signals(prs, lane)
    assert sig["signals"]["TIER-INFLATION"] is True
    # GENRE-RUN needs >= 2 consecutive SAME genre; readme+docs is not same.
    assert sig["signals"]["GENRE-RUN"] is False
    # 2 LIGHT-genre vs cap=1 -> CAP-EXCEEDED.
    assert sig["signals"]["CAP-EXCEEDED-BY-GENRE"] is True


def test_signal_genre_run_ignores_declared_tier():
    # Two readme consecutive, all DEEP declared. The G-VAR-3 ban by GENRE
    # must fire even though the lane never declared LIGHT (the exact
    # scenario the issue's defect described).
    lane = "myia-po-2023:CoursIA"
    prs = [
        _tag_pr(1, "DEEP", "readme", lane=lane, at="2026-08-08T01:00:00Z"),
        _tag_pr(2, "DEEP", "readme", lane=lane, at="2026-08-08T02:00:00Z"),
    ]
    sig = vlc.compute_signals(prs, lane)
    assert sig["signals"]["GENRE-RUN"] is True
    assert sig["signals"]["TIER-INFLATION"] is True  # 2 LIGHT-genre, 0 LIGHT-declared
    # The runs panel names the actual numbers.
    assert sig["long_runs"][0]["count"] == 2
    assert sig["long_runs"][0]["numbers"] == [1, 2]


def test_signal_genre_mismatch_from_paths(tmp_path, capsys):
    # A PR declared `tooling` whose diff is two README.md files (and
    # nothing else). GENRE-MISMATCH must fire: the inferred genre is
    # `readme`, the declared canonical genre is `tooling`.
    merged_obj = [
        {"number": 1, "body": "Grain: MED/tooling -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T01:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged_obj), encoding="utf-8")
    bpath = tmp_path / "body.txt"
    bpath.write_text(
        "Grain: MED/tooling -- lane myia-po-2023:CoursIA", encoding="utf-8"
    )
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", "myia-po-2023:CoursIA",
        "--body-file", str(bpath),
        "--files", "README.md,ML/README.md",
    ])
    out = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc == 0
    # Pure-readme diff (both README*, neither under docs/ nor .claude/) ->
    # inferred `readme`; declared `tooling` -> MISMATCH.
    assert out["signals"]["GENRE-MISMATCH"] is True
    assert out["inferred_genre_from_paths"] == "readme"
    assert out["candidate_genre_canonical"] == "tooling"


def test_signal_genre_mismatch_inactive_without_files(tmp_path, capsys):
    # GENRE-MISMATCH is OPT-IN: a --files argument is the only signal
    # provenance. A missing --files is INACTIVE (no claim), not a false
    # positive.
    merged_obj = [
        {"number": 1, "body": "Grain: MED/tooling -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T01:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged_obj), encoding="utf-8")
    bpath = tmp_path / "body.txt"
    bpath.write_text(
        "Grain: MED/tooling -- lane myia-po-2023:CoursIA", encoding="utf-8"
    )
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", "myia-po-2023:CoursIA",
        "--body-file", str(bpath),
    ])
    out = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc == 0
    assert out["signals"]["GENRE-MISMATCH"] is False
    assert out["inferred_genre_from_paths"] is None


def test_signal_genre_mismatch_active_for_docs_paths(tmp_path, capsys):
    # Files under docs/ -> inferred `docs` (not `readme`). When the
    # declared canonical genre is also `docs`, no MISMATCH; `tooling`
    # declared against a docs-only diff MISMATCHES.
    merged_obj = [
        {"number": 1, "body": "Grain: MED/tooling -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T01:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged_obj), encoding="utf-8")
    bpath = tmp_path / "body.txt"
    bpath.write_text(
        "Grain: MED/tooling -- lane myia-po-2023:CoursIA", encoding="utf-8"
    )
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", "myia-po-2023:CoursIA",
        "--body-file", str(bpath),
        "--files", "docs/reference/x.md,docs/reference/y.md",
    ])
    out = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc == 0
    assert out["signals"]["GENRE-MISMATCH"] is True
    assert out["inferred_genre_from_paths"] == "docs"


def test_genre_from_paths_non_md_abstains_and_md_classification():
    # #10102: a diff that touches a non-md file is a CODE PR. The heuristic
    # cannot distinguish code genres (lean/notebook-python/qc/...), so it
    # ABSTAINS (None) -- the old `tooling` inference MISMATCHED 12 of 14
    # honest code declarations. A code PR sees no GENRE-MISMATCH signal.
    assert vlc._genre_from_paths(["README.md", "scripts/foo.py"]) is None
    assert vlc._genre_from_paths(["scripts/foo.py"]) is None
    assert vlc._genre_from_paths([]) is None
    assert vlc._genre_from_paths(None) is None
    # md-only classification branches (#10102 acceptance 2-3):
    # docs/ AND .claude/ prose/rule work -> `docs`.
    assert vlc._genre_from_paths(["docs/reference/x.md"]) == "docs"
    assert vlc._genre_from_paths([".claude/rules/git-workflow.md"]) == "docs"
    # a .claude/ rule mixed with another md still reads as `docs`.
    assert vlc._genre_from_paths([".claude/rules/foo.md", "ML/README.md"]) == "docs"
    # README* files -> `readme`.
    assert vlc._genre_from_paths(["README.md"]) == "readme"
    # md-only elsewhere, non-readme -> abstain (cannot classify confidently).
    assert vlc._genre_from_paths(["MyIA.AI.Notebooks/ML/notes.md"]) is None


def test_genre_from_paths_ledger_canonique_abstains_13965():
    """#13965: un ledger canonique md-only sous docs/ledgers/ ne doit PAS
    inferer `docs` -- sinon le GENRE-MISMATCH frappe systematiquement les
    declarations `ledger` honnete (le ledger genus vit SOUS docs/ par
    convention, le declarant ne peut pas l'eviter). L'abstention est le
    seul signal qui ne cree pas de faux positif neuf.

    Controle positif : un .md sous `docs/` qui n'est PAS un ledger
    (ex. `docs/reference/x.md`) continue d'inferer `docs` -- le fix est
    strictement cantonne a `docs/ledgers/`.
    """
    # Le ledger canonique : md-only sous docs/ledgers/ -> abstention.
    assert vlc._genre_from_paths(["docs/ledgers/12204-ict-chantier-1-a2.md"]) is None
    # Mixe de plusieurs ledgers (cas reel tranche MED/ledger) -> abstention.
    assert vlc._genre_from_paths([
        "docs/ledgers/12204-ict-chantier-1-a2.md",
        "docs/ledgers/12204-ict-chantier-1-a3.md",
    ]) is None
    # Controle positif : un .md sous docs/ hors ledgers continue d'inferer `docs`.
    assert vlc._genre_from_paths(["docs/reference/x.md"]) == "docs"
    # Controle positif : un .claude/ rule md-only -> `docs` (la branche
    # docs/.claude/ est preservee hors du chemin `docs/ledgers/` ; on teste
    # ici SANS ledger pour ne pas declencher l'abstention ajoutee par #13965).
    assert vlc._genre_from_paths([".claude/rules/git-workflow.md"]) == "docs"


def test_signal_genre_mismatch_no_mismatch_10090_harness_rules(tmp_path, capsys):
    # #10090 non-regression: a diff of 3 *.md files, 2 under .claude/ (rule
    # prose) + 1 other, declared `docs`. Per #10102 acceptance, .claude/
    # rule prose classifies as `docs`, so inferred == declared == `docs` ->
    # NO MISMATCH (the old code returned `readme` -> spurious mismatch).
    merged_obj = [
        {"number": 1, "body": "Grain: MED/docs -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T01:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged_obj), encoding="utf-8")
    bpath = tmp_path / "body.txt"
    bpath.write_text(
        "Grain: MED/docs -- lane myia-po-2023:CoursIA", encoding="utf-8"
    )
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", "myia-po-2023:CoursIA",
        "--body-file", str(bpath),
        "--files", ".claude/rules/foo.md,.claude/rules/bar.md,ML/notes.md",
    ])
    out = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc == 0
    assert out["inferred_genre_from_paths"] == "docs"
    assert out["candidate_genre_canonical"] == "docs"
    assert out["signals"]["GENRE-MISMATCH"] is False


def test_signal_genre_mismatch_inactive_when_no_body(tmp_path, capsys):
    # --genre-signals without a body can still emit TIER-INFLATION /
    # GENRE-RUN / CAP-EXCEEDED-BY-GENRE (those work on the merged set
    # alone), but GENRE-MISMATCH needs a candidate genre -> INACTIVE.
    merged_obj = [
        {"number": 1, "body": "Grain: MED/readme -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T01:00:00Z"},
        {"number": 2, "body": "Grain: MED/readme -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T02:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged_obj), encoding="utf-8")
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", "myia-po-2023:CoursIA",
        "--files", "README.md",
        "--no-fetch-files",
    ])
    out = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc == 0
    assert out["signals"]["GENRE-RUN"] is True
    assert out["signals"]["GENRE-MISMATCH"] is False  # no candidate body
    assert out["candidate_genre_canonical"] is None


def test_genre_signals_requires_lane(tmp_path):
    # --genre-signals without --lane is a usage error -- the lane is the
    # denominator of every tally; without it the panel is undefined.
    import pytest as _pytest
    mpath = tmp_path / "merged.json"
    mpath.write_text("[]", encoding="utf-8")
    with _pytest.raises(SystemExit):
        vlc.main(["--replay", str(mpath), "--genre-signals"])


def test_genre_signals_exit_zero_always(tmp_path, capsys):
    # The advisory posture: exit 0 for ANY signal combination. The
    # coordinator reads the JSON; the consumer is merge-time, not
    # workflow-time. `tee | grep` would have eaten this; the JSON stays
    # intact.
    merged_obj = [
        {"number": 1, "body": "Grain: MED/readme -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T01:00:00Z"},
        {"number": 2, "body": "Grain: MED/readme -- lane myia-po-2023:CoursIA",
         "mergedAt": "2026-08-08T02:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged_obj), encoding="utf-8")
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", "myia-po-2023:CoursIA",
    ])
    assert rc == 0


def test_po2025_replay_signals_genre_run_via_cli(tmp_path, capsys):
    # End-to-end acceptance against the CLI: the 16-grain day set
    # produces the four signals via the new --genre-signals mode. The
    # json output is parseable, exit 0, GENRE-RUN True.
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(_PO2025_DAY), encoding="utf-8")
    rc = vlc.main([
        "--replay", str(mpath), "--genre-signals",
        "--lane", _P_2025_C2,
        "--no-fetch-files",
    ])
    out = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc == 0
    assert out["signals"]["GENRE-RUN"] is True
    assert out["signals"]["TIER-INFLATION"] is True
    assert out["signals"]["CAP-EXCEEDED-BY-GENRE"] is True
    # The long_run carries the 5 readme numbers from the issue acceptance.
    assert out["long_runs"][0]["count"] == 5
    assert out["long_runs"][0]["numbers"] == [9960, 9965, 9966, 9969, 9977]


# --- troncature du dataset (#10328, 2026-08-10) ----------------------------
# `gh pr list` pagine a 30 sans le dire. La troncature attaque le DENOMINATEUR
# du ratio G-VAR-2 : le cap retombe a son plancher de 1 et l'organe accuse de
# CAP-EXCEEDED la lane la plus productive. Les deux tests ci-dessous encadrent
# le tell : il tire a exactement 30 (page par defaut) et se tait sinon.

def _grain(n: int, tier: str, genre: str, lane: str) -> dict:
    return {"number": n, "mergedAt": f"2026-08-10T{n % 24:02d}:00:00Z",
            "body": f"Grain: {tier}/{genre} - lane {lane} - prev: MED/guard #1\n",
            "labels": []}


def test_load_warns_when_dataset_is_exactly_the_gh_default_page(tmp_path, capsys):
    lane = "myia-po-2024:CoursIA"
    data = [_grain(9000 + i, "MED", "notebook-python", lane) for i in range(30)]
    p = tmp_path / "merged.json"
    p.write_text(json.dumps(data), encoding="utf-8")
    assert len(vlc._load(str(p))) == 30
    err = capsys.readouterr().err
    assert "TRONQUE" in err and "30" in err


def test_load_silent_when_dataset_is_not_a_full_default_page(tmp_path, capsys):
    lane = "myia-po-2024:CoursIA"
    for n in (29, 31, 60):
        p = tmp_path / f"m{n}.json"
        p.write_text(json.dumps([_grain(9000 + i, "MED", "notebook-python", lane)
                                 for i in range(n)]), encoding="utf-8")
        vlc._load(str(p))
        assert "TRONQUE" not in capsys.readouterr().err, n


# --- #27012 (R1) : le compte BRUT decide l'alerte -------------------------
# La recette du jeu replay et le workflow filtrent les PRs empilees AVANT de
# lancer l'organe (jq --base main). L'alerte decidee sur le set FILTRE se
# taisait donc des qu'une page pleine de 30 contenait une PR empilee : 28
# entrees filtrees, plus de tell, troncature silencieuse. L'organe decide
# desormais sur le compte BRUT -- le sien (avant son propre filtre) ou celui
# que le producteur declare avec --raw-count.


def test_load_warns_on_declared_raw_count_even_when_the_file_is_filtered(tmp_path, capsys):
    lane = "myia-po-2024:CoursIA"
    # Le fichier lu ne porte plus que 28 entrees : le producteur a deja filtre.
    p = tmp_path / "merged.json"
    p.write_text(json.dumps([_grain(9000 + i, "MED", "notebook-python", lane)
                             for i in range(28)]), encoding="utf-8")
    assert len(vlc._load(str(p), raw_count=30)) == 28
    err = capsys.readouterr().err
    assert "TRONQUE" in err and "30" in err
    assert "28 entrees apres le filtre" in err


def test_load_silent_when_declared_raw_count_is_not_a_full_page(tmp_path, capsys):
    lane = "myia-po-2024:CoursIA"
    p = tmp_path / "merged.json"
    p.write_text(json.dumps([_grain(9000 + i, "MED", "notebook-python", lane)
                             for i in range(28)]), encoding="utf-8")
    vlc._load(str(p), raw_count=29)
    assert "TRONQUE" not in capsys.readouterr().err


def test_load_warns_on_the_organ_side_filter(tmp_path, capsys, monkeypatch):
    # Meme angle mort, cote organe : quand _filter_base_main est importable,
    # il retire les PRs empilees APRES la lecture. Le tell doit rester decide
    # sur les 30 entrees lues.
    lane = "myia-po-2024:CoursIA"
    data = [_grain(9000 + i, "MED", "notebook-python", lane) for i in range(30)]
    p = tmp_path / "merged.json"
    p.write_text(json.dumps(data), encoding="utf-8")
    monkeypatch.setattr(vlc, "_filter_base_main",
                        lambda prs, warn=None: list(prs)[:28])
    assert len(vlc._load(str(p))) == 28
    err = capsys.readouterr().err
    assert "TRONQUE" in err and "30" in err


def test_cli_raw_count_drives_the_warning(tmp_path, capsys):
    lane = "myia-po-2024:CoursIA"
    p = tmp_path / "merged.json"
    p.write_text(json.dumps([_grain(9000 + i, "MED", "notebook-python", lane)
                             for i in range(28)]), encoding="utf-8")
    vlc.main(["--replay", str(p), "--genre-signals", "--lane", lane,
              "--raw-count", "30"])
    assert "TRONQUE" in capsys.readouterr().err


def test_truncation_flips_cap_verdict_on_the_10328_shape(tmp_path, capsys):
    # Forme reelle du 2026-08-10 : la lane po-2024:CoursIA a merge 11 grains
    # dont 2 LIGHT. Cap correct = max(1, 11 // 3) = 3 -> les 2 LIGHT passent.
    # Vue tronquee ou seuls les 2 LIGHT survivent : cap = max(1, 2 // 3) = 1
    # -> le 2e LIGHT est declare cap-reached. C'est le faux positif observe.
    lane = "myia-po-2024:CoursIA"
    lights = [_grain(10291, "LIGHT", "guard", lane), _grain(10279, "LIGHT", "docs", lane)]
    full = lights + [_grain(10250 + i, "MED", "notebook-python", lane) for i in range(9)]

    def cap_of(dataset):
        p = tmp_path / f"d{len(dataset)}.json"
        p.write_text(json.dumps(dataset), encoding="utf-8")
        vlc.main(["--replay", str(p), "--genre-signals", "--lane", lane])
        return json.loads(capsys.readouterr().out.strip().splitlines()[-1])["tally"]

    assert cap_of(full)["cap"] == 3
    assert cap_of(lights)["cap"] == 1


# --- #10480 : --check-pr consumes the GENRE cap as a single source -----------
#
# The defect (issue #10480, measured by ai-01 while merging #10468): on the
# same lane-day, `--check-pr` returned `cap_reached: false` (the TIER axis was
# empty -- 0 LIGHT declared) while `--genre-signals` returned
# `CAP-EXCEEDED-BY-GENRE: true` (the GENRE axis was saturated by MED/readme
# grains). The merge-gate reads `--check-pr`, so it let the bypass through: a
# lane could declare MED on readme grains and never trip the cap. The fix makes
# `--check-pr` consume BOTH axes (single source), discloses it via
# `counts: "tier+genre"`, aligns the genre denominator on the tier CI window
# (+1 open candidate), and #10341-guards the union so an innocent CONTENT
# candidate is not held for a lane-day aggregate it does not carry.


def test_check_pr_med_readme_on_saturated_lane_is_cap_reached(tmp_path, capsys):
    # The #10480 defect, pinned. A lane with one MED/readme already merged;
    # the OPEN candidate is also MED/readme. The TIER axis is empty (0 LIGHT
    # declared) so the pre-fix --check-pr short-circuited `eff != "LIGHT"` to
    # `cap_reached: false`. But the GENRE axis is saturated (light_genre=2 >
    # cap=1) -- exactly what --genre-signals reported. The single-source fix
    # makes --check-pr consume the genre axis: the MED/readme candidate IS a
    # LIGHT-genre grain, so cap_reached must be True (the bypass is closed).
    lane = "myia-ai-01:CoursIA"
    merged = [
        {"number": 1, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T03:00:00Z"},
    ]
    body = f"Grain: MED/readme -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is True               # the bypass is closed
    assert res["tier_cap_reached"] is False         # 0 LIGHT declared
    assert res["cap_exceeded_by_genre"] is True     # light_genre=2 > cap=1
    assert res["counts"] == "tier+genre+vein"
    assert res["light_genre"] == 2                  # 1 merged + the candidate
    assert res["genre_cap"] == 1


def test_check_pr_counts_field_discloses_both_axes(tmp_path, capsys):
    # Acceptance #1: the verdict discloses which axes were tallied via
    # `counts`, so the workflow never mistakes a single-source verdict for a
    # declared-only one (the defect's blind spot).
    lane = "myia-po-2023:CoursIA"
    merged = [{"number": 1, "body": BODY_EMDASH, "mergedAt": "2026-08-11T03:00:00Z"}]
    rc, res = _check_pr(tmp_path, merged, BODY_EMDASH, capsys=capsys)
    assert rc == 0
    assert res["counts"] == "tier+genre+vein"


def test_check_pr_lane_grains_window_aligned_tier_genre(tmp_path, capsys):
    # Acceptance #2: the TIER and GENRE axes share the SAME CI window
    # (lane_grains + 1 -- the open candidate). Pre-fix, --check-pr's tier
    # denominator was `len(merged) + 1` while --genre-signals' genre
    # denominator was `len(merged)` (merged-only) -- two different windows
    # for the same lane-day. The fix aligns the genre denominator on the
    # tier window INSIDE --check-pr (CI semantics); --genre-signals keeps
    # the merged-only window by design (audit path, day over).
    lane = "myia-po-2023:CoursIA"
    # 3 merged DEEP grains + the open LIGHT/guard candidate.
    merged = [
        {"number": i, "body": f"Grain: DEEP/lean -- lane {lane}",
         "mergedAt": f"2026-08-11T0{i}:00:00Z"}
        for i in range(1, 4)
    ]
    body = f"Grain: LIGHT/guard -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    assert res["lane_grains"] == 4          # 3 merged + candidate (shared window)
    # budget (tier) and genre_cap both derive from light_budget(lane_grains+1).
    assert res["budget"] == 1
    assert res["genre_cap"] == 1
    assert res["budget"] == res["genre_cap"]


def test_check_pr_med_tooling_innocent_on_saturated_lane_not_flipped(tmp_path, capsys):
    # #10341 non-regression inside the #10480 fix. The lane's genre-cap is
    # saturated (2 MED/readme merged), but the OPEN candidate is MED/tooling
    # -- a CONTENT genre that does NOT carry the LIGHT-genre motif. The
    # aggregate pattern is real (surfaced via lane_genre_saturated) but the
    # candidate is innocent: cap_reached stays False. Holding it would block
    # the grain that REMEDIES the monoculture instead of the META grains
    # that caused it.
    lane = "myia-po-2023:CoursIA"
    merged = [
        {"number": 1, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T01:00:00Z"},
        {"number": 2, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T02:00:00Z"},
    ]
    body = f"Grain: MED/tooling -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is False                # innocent candidate
    assert res["reason"].startswith("not LIGHT")      # historical verdict preserved
    assert res.get("lane_genre_saturated") is True     # lane-day pattern surfaced


def test_check_pr_light_non_light_genre_on_saturated_lane_not_genre_flipped(tmp_path, capsys):
    # The #10341 guard in the OTHER direction: a LIGHT/tooling (tier LIGHT,
    # genre NOT light-genre) on a readme-saturated lane. The tier axis
    # assesses it normally (it IS a declared LIGHT); the genre axis reports
    # the lane saturated (cap_exceeded_by_genre=True) but the UNION does not
    # flip cap_reached -- the candidate does not carry the readme motif.
    lane = "myia-po-2023:CoursIA"
    merged = [
        {"number": 1, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T01:00:00Z"},
        {"number": 2, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T02:00:00Z"},
    ]
    body = f"Grain: LIGHT/tooling -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    assert res["tier_cap_reached"] is False           # 0 merged LIGHT, budget 1
    assert res["cap_exceeded_by_genre"] is True       # the LANE is saturated
    assert res["cap_reached"] is False                # but THIS candidate is innocent


def test_check_pr_med_readme_first_of_lane_not_cap_reached(tmp_path, capsys):
    # Falsification: a SINGLE MED/readme on an empty lane is within the floor
    # budget (light_genre=1 == cap=1). The genre axis does not over-fire on
    # the first grain -- the budget is permissive on purpose, only a
    # SUSTAINED pattern is the defect.
    lane = "myia-po-2023:CoursIA"
    body = f"Grain: MED/readme -- lane {lane}"
    rc, res = _check_pr(tmp_path, [], body, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is False
    assert res["cap_exceeded_by_genre"] is False      # light_genre=1 == cap=1
    assert res["light_genre"] == 1
    assert res["genre_cap"] == 1


def test_check_pr_coherent_with_genre_signals_on_defect(tmp_path, capsys):
    # Acceptance #3 (the pinning test): on a saturated lane-day, --check-pr
    # and --genre-signals must NOT contradict each other. Pre-fix,
    # --check-pr returned `cap_reached: false` while --genre-signals returned
    # `CAP-EXCEEDED-BY-GENRE: true` -- the merge-gate let the bypass through.
    # The single-source fix aligns them: when the candidate is a LIGHT-genre
    # grain and the lane's genre count exceeds the cap, --check-pr's
    # `cap_reached` agrees with the genre signal.
    lane = "myia-ai-01:CoursIA"
    merged = [
        {"number": 1, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T03:00:00Z"},
        {"number": 2, "body": f"Grain: MED/readme -- lane {lane}",
         "mergedAt": "2026-08-11T04:00:00Z"},
    ]
    mpath = tmp_path / "merged.json"
    mpath.write_text(json.dumps(merged), encoding="utf-8")
    bpath = tmp_path / "body.txt"
    bpath.write_text(f"Grain: MED/readme -- lane {lane}", encoding="utf-8")
    # --genre-signals: the audit verdict over the merged set (+candidate genre).
    rc_g = vlc.main([
        "--replay", str(mpath), "--genre-signals", "--lane", lane,
        "--body-file", str(bpath),
    ])
    sig = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    # --check-pr: the CI verdict over the same lane-day.
    rc_c = vlc.main([
        "--replay", str(mpath), "--check-pr", "3", "--body-file", str(bpath),
    ])
    chk = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert rc_g == 0 and rc_c == 0
    # Coherence: the genre axis is exceeded in BOTH verdicts, and because the
    # candidate carries the motif (readme), --check-pr's union agrees.
    assert sig["signals"]["CAP-EXCEEDED-BY-GENRE"] is True
    assert chk["cap_exceeded_by_genre"] is True
    assert chk["cap_reached"] is True


# --- #11343: VEINE runs (lane, cited_issue#) ---------------------------------

def test_extract_vein_key_first_citation_excludes_pr_number():
    body = "Grain: MED/guard -- lane myia-po-2024:CoursIA\n\nVoir #11343."
    pr = {"number": 12345, "body": body}
    assert vlc.extract_vein_key(pr) == 11343


def test_extract_vein_key_returns_none_when_no_citation():
    assert vlc.extract_vein_key({"number": 1, "body": "Grain: MED/guard -- lane x"}) is None
    assert vlc.extract_vein_key({"number": 2, "body": ""}) is None
    assert vlc.extract_vein_key({"number": 3, "body": None}) is None


def test_extract_vein_key_skips_self_reference():
    """A PR body that opens with its own number (Closes #N) must look further."""
    body = (
        "Grain: MED/guard -- lane myia-po-2024:CoursIA\n\n"
        "Closes #7777. See #11343 for the umbrella."
    )
    pr = {"number": 7777, "body": body}
    assert vlc.extract_vein_key(pr) == 11343


def test_extract_vein_key_self_when_no_other_citation():
    body = "Grain: MED/guard -- lane myia-po-2024:CoursIA\n\nCloses #7777."
    pr = {"number": 7777, "body": body}
    assert vlc.extract_vein_key(pr) is None


def test_extract_vein_key_skips_prev_clause_to_target_issue():
    """The `prev:` clause carries adjacency (previous grain of the lane), NOT the
    vein. The detector must skip it and find the next #N -- which is the real
    issue the PR is working on. Bug observed c.1331p236: the original detector
    always returned the prev: PR number, defeating the entire VEIN-RUN signal.
    """
    body = (
        "Grain: MED/notebook-python — lane myia-po-2024:CoursIA-2 "
        "— prev: MED/tooling #11479\n\n"
        "feat(genai,#11271): Audio Audio-04-11-Generation-TTS-Python densite 988->1311"
    )
    pr = {"number": 11498, "body": body}
    assert vlc.extract_vein_key(pr) == 11271


def test_extract_vein_key_skips_prev_emdash_separator():
    """The `prev:` clause can be separated by em-dash (real PR bodies)."""
    body = (
        "Grain: MED/notebook-python — lane myia-po-2024:CoursIA-2 — "
        "prev: MED/notebook-python #11498\n\n"
        "feat(genai,#11271): Audio 04-12 tranche 2"
    )
    pr = {"number": 11499, "body": body}
    assert vlc.extract_vein_key(pr) == 11271


def test_extract_vein_key_returns_none_when_only_prev_clause():
    """When the body has only a `prev:` reference and nothing else,
    the detector returns None (no vein signal)."""
    body = (
        "Grain: MED/guard — lane myia-po-2024:CoursIA-2 — "
        "prev: MED/tooling #11479\n\n"
        "Pas d'issue cible dans ce body."
    )
    pr = {"number": 11500, "body": body}
    assert vlc.extract_vein_key(pr) is None


def test_extract_vein_key_realistic_pr_with_self_and_prev_and_target():
    """A body with self-reference + prev: + target -- the detector must
    skip the first two and return the third."""
    body = (
        "Grain: DEEP/lean — lane myia-po-2025:CoursIA-2 — prev: DEEP/lean #11396\n\n"
        "EPIC **#2159 Phase 5** — Partie 53 du hommage Grothendieck\n\n"
        "Refs #2159 (EPIC #1646, Phase 5 — forme flèche)."
    )
    pr = {"number": 11402, "body": body}
    assert vlc.extract_vein_key(pr) == 2159


def test_vein_runs_aggregates_two_prs_citing_same_issue():
    """A lane with 2 PRs citing #11224 trips VEINE-RUN at vein_cap=2."""
    lane = "myia-po-2024:CoursIA-2"
    body_a = f"Grain: MED/notebook-python -- lane {lane}\n\nIssue #11224, tranche 1."
    body_b = f"Grain: MED/notebook-dotnet -- lane {lane}\n\nIssue #11224, tranche 2."
    merged = [
        {"number": 100, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 101, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    out = vlc.vein_runs(merged, lane)
    assert len(out) == 1
    assert out[0]["vein_key"] == 11224
    assert out[0]["count"] == 2
    assert sorted(out[0]["numbers"]) == [100, 101]


def test_vein_runs_below_threshold_is_empty():
    """1 PR citing #N is not a vein (count=1 < vein_cap=2)."""
    lane = "myia-po-2024:CoursIA-2"
    body = f"Grain: MED/notebook-python -- lane {lane}\n\nIssue #11224, tranche 1."
    merged = [{"number": 200, "body": body, "mergedAt": "2026-08-17T08:00:00Z"}]
    assert vlc.vein_runs(merged, lane) == []


def test_vein_runs_distinct_issues_kept_separate():
    """Two PRs citing TWO different issues does NOT form a vein."""
    lane = "myia-po-2024:CoursIA-2"
    body_a = f"Grain: MED/notebook-python -- lane {lane}\n\nIssue #11224."
    body_b = f"Grain: MED/notebook-dotnet -- lane {lane}\n\nIssue #11271."
    merged = [
        {"number": 300, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 301, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    out = vlc.vein_runs(merged, lane)
    assert out == []


def test_vein_runs_skips_prs_without_citation():
    """A PR without a #N reference is not in any vein."""
    lane = "myia-po-2024:CoursIA-2"
    merged = [
        {"number": 400, "body": f"Grain: MED/guard -- lane {lane}\n\nFix build.",
         "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 401, "body": f"Grain: MED/guard -- lane {lane}",
         "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    assert vlc.vein_runs(merged, lane) == []


def test_vein_runs_only_target_lane_counted():
    """PRs of OTHER lanes citing the same issue do NOT form a vein for this lane."""
    body_a = "Grain: MED/guard -- lane myia-po-2023:CoursIA\n\nIssue #11224."
    body_b = f"Grain: MED/guard -- lane myia-po-2024:CoursIA-2\n\nIssue #11224."
    merged = [
        {"number": 500, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 501, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    out = vlc.vein_runs(merged, "myia-po-2024:CoursIA-2")
    assert out == []


def test_compute_signals_vein_run_above_threshold():
    """VEIN-RUN fires when 2 PRs of the lane cite the same issue."""
    lane = "myia-po-2024:CoursIA-2"
    body_a = f"Grain: MED/notebook-python -- lane {lane}\n\nIssue #11224, tranche 1."
    body_b = f"Grain: MED/notebook-dotnet -- lane {lane}\n\nIssue #11224, tranche 2."
    merged = [
        {"number": 600, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 601, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    sig = vlc.compute_signals(merged, lane)
    assert sig["signals"]["VEIN-RUN"] is True
    assert len(sig["vein_runs"]) == 1
    assert sig["vein_runs"][0]["vein_key"] == 11224


def test_compute_signals_vein_run_silent_on_singular_citation():
    """VEIN-RUN is False when no citation pattern is exceeded."""
    lane = "myia-po-2024:CoursIA-2"
    body_a = f"Grain: MED/notebook-python -- lane {lane}\n\nIssue #11224."
    body_b = f"Grain: MED/lean -- lane {lane}\n\nIssue #11256."
    merged = [
        {"number": 700, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 701, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    sig = vlc.compute_signals(merged, lane)
    assert sig["signals"]["VEIN-RUN"] is False
    assert sig["vein_runs"] == []


def test_vein_runs_handles_open_pr_with_none_mergedat():
    """OPEN PRs have `mergedAt=None`; the sort must not crash on None."""
    lane = "myia-po-2024:CoursIA-2"
    body_a = f"Grain: MED/notebook-python -- lane {lane}\n\nIssue #11224, tranche 1."
    body_b = f"Grain: MED/notebook-dotnet -- lane {lane}\n\nIssue #11224, tranche 2."
    merged = [
        {"number": 800, "body": body_a, "mergedAt": None},
        {"number": 801, "body": body_b, "mergedAt": None},
    ]
    out = vlc.vein_runs(merged, lane)
    assert len(out) == 1
    assert out[0]["vein_key"] == 11224
    assert sorted(out[0]["numbers"]) == [800, 801]


# --- #11343 tranche 2 : picker-command surface ------------------------------

def test_picker_command_for_vein_below_cap_returns_none():
    """A vein with count < vein_cap must NOT carry a picker command."""
    from variation_light_cap import picker_command_for_vein
    vein = {"vein_key": 11224, "count": 1, "numbers": [800]}
    cmd = picker_command_for_vein(vein, "myia-po-2024:CoursIA-2")
    assert cmd is None


def test_picker_command_for_vein_at_cap_returns_command():
    """A tripped vein (count >= vein_cap=2) returns the picker shell command."""
    from variation_light_cap import picker_command_for_vein
    vein = {"vein_key": 11224, "count": 2, "numbers": [800, 801]}
    cmd = picker_command_for_vein(vein, "myia-po-2024:CoursIA-2")
    assert cmd is not None
    assert "scripts/pick_idle_grain.py" in cmd
    assert "--lane" in cmd
    assert "myia-po-2024:CoursIA-2" in cmd
    assert "--prev-genre" in cmd
    assert "tooling" in cmd


def test_check_pr_emits_picker_command_when_vein_tripped():
    """--check-pr N: when the lane-day trips a vein (count >= 2), the JSON
    output must carry picker_command populated with the picker shell
    command. The flag does NOT flip cap_reached -- the tranche in
    flight still merges, only the NEXT grain is pointed at the picker
    (amendement ai-01 2026-08-16T22:53Z verbatim)."""
    import subprocess
    import tempfile
    import os

    lane = "myia-po-2024:CoursIA-2"
    body_a = (
        f"Grain: LIGHT/guard -- lane {lane}\n\n"
        f"Tranche 1, issue #11224."
    )
    body_b = (
        f"Grain: LIGHT/guard -- lane {lane}\n\n"
        f"Tranche 2, issue #11224."
    )
    merged_payload = [
        {"number": 900, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 901, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", delete=False, encoding="utf-8",
    ) as f:
        json.dump(merged_payload, f)
        merged_path = f.name

    # The OPEN candidate is also a LIGHT/guard on the same vein -- it
    # falls into the STRUCTURED branch (eff=LIGHT, candidate_is_light_genre=True),
    # where the full `counts: tier+genre+vein` disclosure lives.
    body_now = (
        f"Grain: LIGHT/guard -- lane {lane}\n\n"
        f"Tranche 3, issue #11224."
    )
    with tempfile.NamedTemporaryFile(
        "w", suffix=".md", delete=False, encoding="utf-8",
    ) as f:
        f.write(body_now)
        body_path = f.name

    try:
        proc = subprocess.run(
            [
                sys.executable, str(Path(__file__).resolve().parents[1] / "variation_light_cap.py"),
                "--check-pr", "999",
                "--body-file", body_path,
                "--replay", merged_path,
            ],
            capture_output=True, text=True, cwd=str(
                Path(__file__).resolve().parents[1]
            ),
            timeout=15,
            encoding="utf-8", errors="replace",
        )
    finally:
        os.unlink(merged_path)
        os.unlink(body_path)

    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out["vein_exceeded"] is True
    assert out["vein_key"] == 11224
    assert out["vein_count"] >= 2
    assert out["picker_command"] is not None
    assert "pick_idle_grain.py" in out["picker_command"]
    assert lane in out["picker_command"]
    assert out["counts"] == "tier+genre+vein"


def test_check_pr_picker_command_absent_when_no_vein():
    """--check-pr N: when NO vein is tripped (count < 2), picker_command
    is None -- no false picker-call on a clean day."""
    import subprocess
    import tempfile
    import os

    lane = "myia-po-2024:CoursIA-2"
    body_a = (
        f"Grain: LIGHT/guard -- lane {lane}\n\n"
        f"Issue #11224, tranche 1."
    )
    body_b = (
        f"Grain: LIGHT/guard -- lane {lane}\n\n"
        f"Issue #11256, tranche distincte."
    )
    merged_payload = [
        {"number": 950, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 951, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", delete=False, encoding="utf-8",
    ) as f:
        json.dump(merged_payload, f)
        merged_path = f.name

    # OPEN candidate LIGHT/guard with no shared issue# in the day --
    # vein count stays at 1, picker_command must be None.
    body_now = (
        f"Grain: LIGHT/guard -- lane {lane}\n\n"
        f"Issue #11224, tranche candidate."
    )
    with tempfile.NamedTemporaryFile(
        "w", suffix=".md", delete=False, encoding="utf-8",
    ) as f:
        f.write(body_now)
        body_path = f.name

    try:
        proc = subprocess.run(
            [
                sys.executable, str(Path(__file__).resolve().parents[1] / "variation_light_cap.py"),
                "--check-pr", "999",
                "--body-file", body_path,
                "--replay", merged_path,
            ],
            capture_output=True, text=True, cwd=str(
                Path(__file__).resolve().parents[1]
            ),
            timeout=15,
            encoding="utf-8", errors="replace",
        )
    finally:
        os.unlink(merged_path)
        os.unlink(body_path)

    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out["vein_exceeded"] is False
    assert out["vein_key"] is None
    assert out["vein_count"] == 0
    assert out["picker_command"] is None


def test_genre_signals_emits_picker_command_when_vein_tripped():
    """--genre-signals mode: when the lane's day trips a vein, the JSON
    output carries picker_command at the top level (alongside
    signals and vein_runs)."""
    import subprocess
    import tempfile
    import os

    lane = "myia-po-2024:CoursIA-2"
    body_a = (
        f"Grain: MED/notebook-python -- lane {lane}\n\n"
        f"Tranche 1, issue #11224."
    )
    body_b = (
        f"Grain: MED/notebook-dotnet -- lane {lane}\n\n"
        f"Tranche 2, issue #11224."
    )
    merged_payload = [
        {"number": 960, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
        {"number": 961, "body": body_b, "mergedAt": "2026-08-17T09:00:00Z"},
    ]
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", delete=False, encoding="utf-8",
    ) as f:
        json.dump(merged_payload, f)
        merged_path = f.name

    try:
        proc = subprocess.run(
            [
                sys.executable, str(Path(__file__).resolve().parents[1] / "variation_light_cap.py"),
                "--genre-signals",
                "--lane", lane,
                "--replay", merged_path,
            ],
            capture_output=True, text=True, cwd=str(
                Path(__file__).resolve().parents[1]
            ),
            timeout=15,
            encoding="utf-8", errors="replace",
        )
    finally:
        os.unlink(merged_path)

    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert "picker_command" in out
    assert out["picker_command"] is not None
    assert "pick_idle_grain.py" in out["picker_command"]
    assert lane in out["picker_command"]
    assert out["signals"]["VEIN-RUN"] is True


def test_genre_signals_picker_command_absent_when_clean():
    """--genre-signals mode: when the lane's day has no vein, the JSON
    output carries picker_command: null -- no false picker-call."""
    import subprocess
    import tempfile
    import os

    lane = "myia-po-2024:CoursIA-2"
    body_a = (
        f"Grain: MED/notebook-python -- lane {lane}\n\n"
        f"Issue #11224."
    )
    merged_payload = [
        {"number": 970, "body": body_a, "mergedAt": "2026-08-17T08:00:00Z"},
    ]
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", delete=False, encoding="utf-8",
    ) as f:
        json.dump(merged_payload, f)
        merged_path = f.name

    try:
        proc = subprocess.run(
            [
                sys.executable, str(Path(__file__).resolve().parents[1] / "variation_light_cap.py"),
                "--genre-signals",
                "--lane", lane,
                "--replay", merged_path,
            ],
            capture_output=True, text=True, cwd=str(
                Path(__file__).resolve().parents[1]
            ),
            timeout=15,
            encoding="utf-8", errors="replace",
        )
    finally:
        os.unlink(merged_path)

    assert proc.returncode == 0, proc.stderr
    out = json.loads(proc.stdout)
    assert out["picker_command"] is None
    assert out["signals"]["VEIN-RUN"] is False


# --- #12158 : GENRE-UNKNOWN --------------------------------------------------
#
# L'enumeration des genres est close pour proteger G-VAR-3 : un mot hors
# table ne peut JAMAIS egaler le genre precedent, donc l'adjacence est
# inatteignable par simple choix de mot. Le defaut : canonicalize_genre()
# rendait le mot tel quel, en silence. Le remede n'est PAS d'elargir la
# table au coup par coup (whack-a-mole) mais de SIGNALER (GENRE-UNKNOWN),
# avec seulement les synonymes mesures a cible evidente ajoutes.

def test_genre_unknown_positive_control_invented_genre():
    # Controle positif OBLIGATOIRE (#12158 remede 3) : un genre invente DOIT
    # lever GENRE-UNKNOWN. Sans lui, un signal qui ne se declenche jamais est
    # indiscernable d'un signal debranche.
    sig = vlc.compute_signals([], "myia-po-2023:CoursIA",
                              candidate_genre="zzz-nonexistent")
    assert sig["signals"]["GENRE-UNKNOWN"] is True
    # Le mot signale est le CANONISE (la regle composet reduit `zzz-nonexistent`
    # a sa queue `nonexistent`, qui reste hors table) -- c'est la preuve du
    # hors-table, pas le body d'origine.
    assert sig["candidate_genre_unknown_word"] == "nonexistent"
    # Un simple mot sans tiret reste lui-meme.
    sig2 = vlc.compute_signals([], "myia-po-2023:CoursIA",
                               candidate_genre="zzznoexist")
    assert sig2["signals"]["GENRE-UNKNOWN"] is True
    assert sig2["candidate_genre_unknown_word"] == "zzznoexist"


def test_genre_unknown_silent_on_canonical_and_aliased():
    # Un genre canonique OU un alias qui reduit vers un canonique ne leve
    # PAS le signal -- sinon le signal serait un bruit de fond permanent.
    for genre in ("tooling", "genai", "translation", "scripts", "infra",
                  "csp", "infra-tooling"):
        sig = vlc.compute_signals([], "myia-po-2023:CoursIA",
                                  candidate_genre=genre)
        assert sig["signals"]["GENRE-UNKNOWN"] is False, genre
        assert sig["candidate_genre_unknown_word"] is None, genre


def test_genre_unknown_on_measured_fallthrough_words():
    # Les cas mesures du body de l'issue : chacun doit soit reduire vers un
    # canonique (scripts/infra -> tooling, csp -> research-code), soit lever
    # le signal (genai-reexec : compose dont la queue `reexec` n'est ni
    # canonique ni aliassee -- laisser au signal, decision explicite #12158).
    assert vlc.canonicalize_genre("scripts") == "tooling"
    assert vlc.canonicalize_genre("infra") == "tooling"
    assert vlc.canonicalize_genre("csp") == "research-code"
    sig = vlc.compute_signals([], "myia-po-2023:CoursIA",
                              candidate_genre="genai-reexec")
    assert sig["signals"]["GENRE-UNKNOWN"] is True
    assert sig["candidate_genre_unknown_word"] == "reexec"


def test_genre_unknown_absent_when_no_genre_claimed():
    # Pas de genre declare -> pas de signal (symetrie avec GENRE-MISMATCH).
    sig = vlc.compute_signals([], "myia-po-2023:CoursIA",
                              candidate_genre=None)
    assert sig["signals"]["GENRE-UNKNOWN"] is False
    assert sig["candidate_genre_unknown_word"] is None


# --- #13475 : le vocabulaire GENRE echoue fail-OPEN, cap + adjacence ---------
#
# #12158 avait ajoute le SIGNAL GENRE-UNKNOWN (cote candidate) et bouche les
# alias au cas par cas. Le defaut restant, mesure sur la journee po-2023:CoursIA-2
# du 2026-08-29 : `canonicalize_genre()` rend le mot inconnu VERBATIM, donc il
# (a) gonfle le denominateur du budget LIGHT, (b) echappe au numerateur, et
# (c) rend G-VAR-3 inatteignable par simple choix de mot. Le remede de #13475 :
# fail-CLOSED -- un genre non resolu COMPTE LIGHT et leve un signal distinct
# compte a part ; la table s'aligne sur le texte de la regle pour les deux mots
# nommes (`documentation`, `prose` -> docs) ; `notebook` nu reste inconnu
# (ambigu entre notebook-python/dotnet/lean -- deviner blanchirait un mis-tag).

_LANE_13475 = "myia-po-2023:CoursIA-2"


def test_prose_and_documentation_alias_to_docs():
    # Le texte de la regle (variation-protocol §1) nomme `documentation -> docs`
    # parmi les synonymes qui se normalisent ; `prose` est le temoin LIGHT mesure
    # du 2026-08-29 (declare LIGHT, canonise hors table, budget non consomme).
    # Controle positif : avant #13475 ces mots rencontraient leur forme verbatim
    # et le test GENRE-UNKNOWN du dessous les aurait signales -- apres, ils
    # resolvent silencieusement vers un canonique LIGHT.
    assert vlc.canonicalize_genre("prose") == "docs"
    assert vlc.canonicalize_genre("documentation") == "docs"
    for genre in ("prose", "documentation"):
        sig = vlc.compute_signals([], _LANE_13475, candidate_genre=genre)
        assert sig["signals"]["GENRE-UNKNOWN"] is False, genre


def test_bare_notebook_is_not_guessed():
    # `notebook` nu est ambigu (python/dotnet/lean existent tous) : l'issue
    # tranche -- GENRE-UNKNOWN plutot qu'un alias devine.
    assert vlc.genre_resolves("notebook") is False
    sig = vlc.compute_signals([], _LANE_13475, candidate_genre="notebook")
    assert sig["signals"]["GENRE-UNKNOWN"] is True


def test_unknown_genre_counts_light_fail_closed():
    # LE controle positif de l'issue : un genre invente doit compter LIGHT.
    # Avant #13475, ce jour-lane rendait light_genre=0 (le mot echappait au
    # numerateur) TOUT EN grossissant le denominateur (cap passe de 1 a 2) --
    # exactement a l'envers. Le test echoue sans le correctif.
    day = [
        _tag_pr(13401, "LIGHT", "zzz-inexistant", lane=_LANE_13475,
                at="2026-08-29T09:00:00Z"),
        _tag_pr(13402, "MED", "notebook-dotnet", lane=_LANE_13475,
                at="2026-08-29T10:00:00Z"),
        _tag_pr(13403, "MED", "tooling", lane=_LANE_13475,
                at="2026-08-29T11:00:00Z"),
    ]
    tally = vlc.lane_genre_tally(day, _LANE_13475)
    assert tally["lane_grains"] == 3
    assert tally["light_genre"] == 1  # zzz-inexistant compte LIGHT
    assert tally["genre_unknown"] == 1
    # Le compose reduit a sa queue avant le verdict hors-table : le mot
    # signale est le canonise (`inexistant`), preuve du hors-table.
    assert tally["unknown_genres"] == {"inexistant": 1}
    assert "inexistant" not in tally["by_genre"]


def test_witness_day_prose_consumes_the_light_budget():
    # Le temoin mesure du body : une PR declaree LIGHT dont le genre `prose`
    # ne consommait PAS le budget light_genre. Apres #13475, prose -> docs ->
    # LIGHT : le compte la voit.
    day = [
        _tag_pr(13429, "LIGHT", "prose", lane=_LANE_13475,
                at="2026-08-29T08:00:00Z"),
        _tag_pr(13430, "MED", "notebook", lane=_LANE_13475,
                at="2026-08-29T12:00:00Z"),
        _tag_pr(13431, "MED", "tooling", lane=_LANE_13475,
                at="2026-08-29T16:00:00Z"),
    ]
    tally = vlc.lane_genre_tally(day, _LANE_13475)
    # light_genre = 1 : la LIGHT/prose EST vue (alias -> docs). Le
    # MED/notebook nu ne consomme PLUS le budget depuis la reserve ai-01
    # sur #13585 (demande 2) : un tier MED declare se lit sans ambiguite,
    # le mot de genre hors-table va au ledger sans requalifier le grain
    # en LIGHT. C'etait light_genre=2 au premier tour de #13475.
    assert tally["light_genre"] == 1
    assert tally["genre_unknown"] == 1  # notebook nu, ledger seulement
    assert tally["unknown_genres"] == {"notebook": 1}


def test_composites_reduce_before_unknown():
    # Reserve ai-01 sur #13585 (demande 1) : les composes reduisibles ne
    # sont PAS des GENRE-UNKNOWN. Les six formes mesurees (100 dernieres
    # PR) font la suite de tests naturelle -- chaque fleche est prescrite
    # par la table de la reserve.
    for composite, reduced in [
        ("notebook-genai-python", "notebook-python"),    # famille au milieu
        ("research-notebook-python", "notebook-python"), # prefixe famille
        ("docs-translation", "docs"),                    # alias plein (existant)
        ("docs-lean", "docs"),                           # deux genres valides -> table
        ("pedagogy-prose", "docs"),                      # suffixe -> alias prose
        ("infra-docker", "tooling"),                     # tete aliassee -> table
    ]:
        assert vlc.canonicalize_genre(composite) == reduced, composite
        assert vlc.genre_resolves(composite) is True, composite
    # Les reductions NON-light ne consomment pas le budget meme en DEEP ;
    # les reductions docs restent light (c'est l'axe GENRE, independant du
    # tier declare -- un DEEP/docs compte, par design #10020).
    assert vlc.genre_counts_light("notebook-genai-python", "DEEP") is False
    assert vlc.genre_counts_light("infra-docker", "DEEP") is False
    assert vlc.genre_counts_light("docs-lean", "DEEP") is True
    # La queue est PRESERVEE : sauver une tete valide en sacrifiant une
    # queue inconnue laverait un mis-tag (decision #12158, garde du ladder).
    assert vlc.canonicalize_genre("genai-reexec") == "reexec"
    assert vlc.genre_resolves("genai-reexec") is False


def test_deep_reducible_composite_neither_counts_light_nor_runs():
    # LE controle negatif demande par la reserve (demande 3) : un grain
    # DEEP declare avec un compose reducible ne consomme PAS le budget
    # LIGHT et ne forme PAS de course.
    day = [
        _tag_pr(13531, "DEEP", "notebook-genai-python", lane=_LANE_13475,
                at="2026-08-29T09:00:00Z"),
        _tag_pr(13532, "DEEP", "research-notebook-python", lane=_LANE_13475,
                at="2026-08-29T10:00:00Z"),
    ]
    tally = vlc.lane_genre_tally(day, _LANE_13475)
    assert tally["light_genre"] == 0
    assert tally["genre_unknown"] == 0
    # Les deux reduisent au meme genre canonique notebook-python (non-LIGHT)
    assert tally["by_genre"] == {"notebook-python": 2}
    assert vlc.genre_runs(day, _LANE_13475) == []


def test_med_unknown_genre_ledgered_not_light():
    # Reserve ai-01 demande 2 : le scenario « MED/secrets » -- le tier MED
    # est declare et lisible, le mot de genre est hors-table. Fail-CLOSED
    # du SIGNAL (ledger + retag demande), PAS du budget : le grain ne
    # consomme pas light_genre et ne forme pas de course GENRE-UNKNOWN.
    day = [
        _tag_pr(13541, "MED", "secrets", lane=_LANE_13475,
                at="2026-08-29T09:00:00Z"),
        _tag_pr(13542, "MED", "notebook-dotnet", lane=_LANE_13475,
                at="2026-08-29T10:00:00Z"),
        _tag_pr(13543, "MED", "tooling", lane=_LANE_13475,
                at="2026-08-29T11:00:00Z"),
    ]
    tally = vlc.lane_genre_tally(day, _LANE_13475)
    assert tally["light_genre"] == 0  # secrets n'est pas compte
    assert tally["genre_unknown"] == 1  # mais le ledger le nomme
    assert tally["unknown_genres"] == {"secrets": 1}
    assert vlc.genre_runs(day, _LANE_13475) == []


def test_two_different_unknown_words_form_one_genre_unknown_run():
    # Deux mis-tags consecutifs de mots DIFFERENTS (`layout` puis `ict`,
    # tous deux temoins mesures du 2026-08-29) : avant, chacun pulvaisait sa
    # propre clee verbatim dans genre_runs et aucune course n'atteignait le
    # seuil count >= 2. Apres, ils groupent sous le sentinel GENRE-UNKNOWN.
    day = [
        _tag_pr(12945, "LIGHT", "layout", lane=_LANE_13475,
                at="2026-08-29T09:00:00Z"),
        _tag_pr(13009, "LIGHT", "ict", lane=_LANE_13475,
                at="2026-08-29T10:00:00Z"),
    ]
    runs = vlc.genre_runs(day, _LANE_13475)
    assert runs == [{
        "genre": vlc.GENRE_UNKNOWN_KEY,
        "count": 2,
        "numbers": [12945, 13009],
        # #14357 : la cle additive `members` porte le tier par grain --
        # l'entree de l'exception mecanique (paire adjacente, second MED/DEEP).
        "members": [
            {"number": 12945, "tier": "LIGHT"},
            {"number": 13009, "tier": "LIGHT"},
        ],
    }]


def test_canonical_genres_do_not_regress_into_light():
    # Controle NEGATIF obligatoire (le `KeyError: 'notebook-python'` du
    # 2026-08-08 documente dans la docstring de canonicalize_genre) : les
    # formes canoniques composees ne doivent pas basculer en light par
    # effondrement de la regle compose.
    for genre in ("notebook-python", "notebook-dotnet", "notebook-lean",
                  "notebook-rust", "research-code", "tooling", "lean",
                  "genai", "qc", "training", "refactor", "slides"):
        assert vlc.genre_counts_light(genre) is False, genre
        assert vlc.genre_resolves(genre) is True, genre
    for genre in ("docs", "readme", "guard", "ledger", "test"):
        assert vlc.genre_counts_light(genre) is True, genre


def test_genre_counts_light_none_is_false():
    # Pas de genre lisible -> pas d'enregistrement en amont ; la reponse
    # defensive du predicat est False, pas une exception.
    assert vlc.genre_counts_light(None) is False
    assert vlc.genre_counts_light("") is False


def _run_check_pr(body_now: str, merged_payload: list[dict]) -> dict:
    """Sous-processus --check-pr sur une journee synthetique (--replay)."""
    import subprocess
    import tempfile
    import os

    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", delete=False, encoding="utf-8",
    ) as f:
        json.dump(merged_payload, f)
        merged_path = f.name
    with tempfile.NamedTemporaryFile(
        "w", suffix=".md", delete=False, encoding="utf-8",
    ) as f:
        f.write(body_now)
        body_path = f.name
    try:
        proc = subprocess.run(
            [
                sys.executable, str(Path(__file__).resolve().parents[1] / "variation_light_cap.py"),
                "--check-pr", "999",
                "--body-file", body_path,
                "--replay", merged_path,
            ],
            capture_output=True, text=True, cwd=str(
                Path(__file__).resolve().parents[1]
            ),
            timeout=15,
            encoding="utf-8", errors="replace",
        )
    finally:
        os.unlink(merged_path)
        os.unlink(body_path)
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout)


def _issue_13632_day() -> tuple[list[dict], str]:
    """La journee synthetique du body de l'issue #13632, verbatim.

    3 grains merges sur la lane : un seul LIGHT et dans un genre de
    CONTENU (LIGHT/qc) -- budget tier epuise (max(1, 3//3) = 1, spent 1),
    axe genre a zero (qc n'est pas un LIGHT genre).
    """
    lane = "myia-zz-test:CoursIA"
    merged = [
        {"number": 900, "mergedAt": "2026-08-30T08:00:00Z",
         "body": f"Grain: LIGHT/qc -- lane {lane}\n\nTranche 1."},
        {"number": 901, "mergedAt": "2026-08-30T09:00:00Z",
         "body": f"Grain: DEEP/lean -- lane {lane}\n\nFond."},
        {"number": 902, "mergedAt": "2026-08-30T10:00:00Z",
         "body": f"Grain: MED/notebook-python -- lane {lane}\n\nSubstance."},
    ]
    return merged, lane


def test_deep_guard_does_not_inherit_light_tier_budget_13632():
    """Candidat A de l'issue : DEEP/guard ne herite pas du budget LIGHT.

    Avant le fix, `tier_cap_reached` (fait de lane-jour, aveugle au tier
    du candidat) bloquait le DEEP/guard alors que l'axe genre -- le seul
    que ce candidat porte -- disait false. Les deux verdicts DEEP/LIGHT
    etaient indiscernables : le tier declare etait inerte.
    """
    merged, lane = _issue_13632_day()
    out = _run_check_pr(
        f"Grain: DEEP/guard -- lane {lane}\n\nGarde de fond.",
        merged,
    )
    # L'axe genre reste a zero : le candidat ne porte que ce motif-là.
    assert out["cap_exceeded_by_genre"] is False
    # Le budget tier est bien epuise (le fait de lane-jour reste expose)...
    assert out["tier_cap_reached"] is True
    # ...mais il ne s'applique qu'a un EFFECTIVE LIGHT (commentaire L1022).
    assert out["cap_reached"] is False


def test_light_guard_on_spent_tier_budget_still_caps_13632():
    """Controle negatif obligatoire (body de l'issue) : candidat B.

    Un LIGHT/guard sur budget tier epuise doit rester cap_reached: true --
    un correctif qui ne verifierait que la direction A serait aveugle a
    la regression qui compte (le garde desarme sur les vrais LIGHT).
    """
    merged, lane = _issue_13632_day()
    out = _run_check_pr(
        f"Grain: LIGHT/guard -- lane {lane}\n\nGarde leger.",
        merged,
    )
    assert out["tier_cap_reached"] is True
    assert out["cap_reached"] is True


# --- #14849 : verrou 3 etats, never a permissive False -------------------
#
# Controles POSITIFS du detecteur : un detecteur se valide par ses faux
# negatifs. Pre-fix, un replay absent/vide/garbage faisait crasher _load
# (ou sys.exit) AVANT toute sortie JSON ; le reader workflow
# `|| echo "False"` transformait le crash en "cap non atteint" et
# re-autorisait silencieusement une LIGHT over budget. Chaque test
# ci-dessous echoue sur le code pre-fix (crash au lieu d'un verdict).


_LIGHT_CANDIDATE_BODY = "Grain: LIGHT/readme -- lane myia-po-2026:CoursIA"


def test_replay_absent_yields_unknown_not_false(tmp_path, capsys):
    # Le cas mesure par l'issue : gh pr list echoue, merged.json n'existe pas.
    rc = vlc.main([
        "--replay", str(tmp_path / "merged.json"), "--check-pr", "4242",
        "--body", _LIGHT_CANDIDATE_BODY,
    ])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["cap_reached"] is None  # pas False : on ne sait PAS
    assert out["verdict"] == "unknown"
    assert "reason" in out


def test_replay_empty_file_yields_unknown_not_false(tmp_path, capsys):
    # Fichier present mais vide (ex: redirection > avant echec d'ecriture).
    (tmp_path / "merged.json").write_text("", encoding="utf-8")
    rc = vlc.main([
        "--replay", str(tmp_path / "merged.json"), "--check-pr", "4243",
        "--body", _LIGHT_CANDIDATE_BODY,
    ])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["cap_reached"] is None
    assert out["verdict"] == "unknown"


def test_replay_garbage_yields_unknown_not_false(tmp_path, capsys):
    # JSON invalide (download tronque, page d'erreur HTML du hub, ...).
    (tmp_path / "merged.json").write_text("{not json", encoding="utf-8")
    rc = vlc.main([
        "--replay", str(tmp_path / "merged.json"), "--check-pr", "4244",
        "--body", _LIGHT_CANDIDATE_BODY,
    ])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["cap_reached"] is None
    assert out["verdict"] == "unknown"


def test_replay_non_array_yields_unknown_not_false(tmp_path, capsys):
    # JSON valide mais pas un tableau : pre-fix c'etait sys.exit(1) sans
    # sortie JSON -> meme fabrique permissive "False" cote workflow.
    (tmp_path / "merged.json").write_text('{"items": []}', encoding="utf-8")
    rc = vlc.main([
        "--replay", str(tmp_path / "merged.json"), "--check-pr", "4245",
        "--body", _LIGHT_CANDIDATE_BODY,
    ])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["cap_reached"] is None
    assert out["verdict"] == "unknown"


def test_replay_valid_empty_array_still_computes_legitimate_false(tmp_path, capsys):
    # Controle du controle : un [] VALIDE n'est pas un unknown. C'est une
    # vraie journee a zero mergees -> cap = max(1, 0//3) = 1, budget intact,
    # premiere LIGHT de la lane legitime. Confondre ce cas avec unknown
    # serait la regression inverse (paralysie du garde).
    (tmp_path / "merged.json").write_text("[]", encoding="utf-8")
    rc = vlc.main([
        "--replay", str(tmp_path / "merged.json"), "--check-pr", "4246",
        "--body", _LIGHT_CANDIDATE_BODY,
    ])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["cap_reached"] is False  # calcule, pas fabrique
    assert out.get("verdict", "assessed") == "assessed"


# --- #14899 : the cap message NAMES the grain that spent the budget ---------
#
# Incident (2026-09-06, lane myia-ai-01:CoursIA): the guard labeled #14898
# (LIGHT/readme) with "(une LIGHT anterieure de cette lane)" -- naming
# nothing. The manual forensics that followed concluded that a dependabot
# bump (#14848, untagged) had been attributed to the merger's lane and had
# consumed the budget. The replay of the exact dataset refuted that premise:
# the TIER axis had counted ZERO merged LIGHTs (spent=0; #14848 is invisible
# -- untagged PRs are dropped from numerator AND denominator), and the label
# had fired on the GENRE axis (#10480): #14727 (MED/guard) + the candidate's
# own readme = light_genre 2 > cap 1. The REAL defect the incident exposes is
# the anonymous fallback: a cap message that names nothing forces forensics,
# and forensics without data invent mechanisms. These tests pin BOTH facts:
# the bot-PR invisibility (issue acceptance 1-2, satisfied by existing
# behavior -- this is the positive control the issue asked for, in its honest
# form) and budget_spent_by citing the counted PR(s) (acceptance 3, delivered).


def test_check_pr_untagged_bot_pr_is_invisible_to_both_axes(tmp_path, capsys):
    # The 2026-09-06 replay, pinned. A dependabot-shaped PR (no Grain tag)
    # sits in the merged set beside two tagged MEDs of the lane; the open
    # candidate is LIGHT/readme. The untagged PR must count NOWHERE.
    lane = "myia-ai-01:CoursIA"
    merged = [
        {"number": 14727, "body": f"Grain: MED/guard -- lane {lane}",
         "mergedAt": "2026-09-06T04:12:56Z"},
        {"number": 14877, "body": f"Grain: MED/notebook-python -- lane {lane}",
         "mergedAt": "2026-09-06T12:12:23Z"},
        {"number": 14848, "body": "Bumps js-yaml from 3.15.0 to 3.15.2.",
         "mergedAt": "2026-09-06T11:17:29Z"},  # dependabot, no tag
    ]
    body = f"Grain: LIGHT/readme -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    # Denominator = 2 tagged MEDs + the candidate. The bot PR is absent.
    assert res["lane_grains"] == 3
    assert res["spent"] == 0                    # ZERO merged LIGHT counted
    assert res["tier_cap_reached"] is False     # the tier axis consumed nothing
    # The GENRE axis is what fires (#10480): #14727 MED/guard + candidate.
    assert res["cap_exceeded_by_genre"] is True
    assert res["cap_reached"] is True


def test_check_pr_budget_spent_by_names_the_genre_grain(tmp_path, capsys):
    # Same day, one grain merged: the message must NAME #14727 with its
    # tier and genre. Pre-fix, the genre-axis firing left consumed_by null
    # and the workflow printed the anonymous "une LIGHT anterieure".
    lane = "myia-ai-01:CoursIA"
    merged = [
        {"number": 14727, "body": f"Grain: MED/guard -- lane {lane}",
         "mergedAt": "2026-09-06T04:12:56Z"},
    ]
    body = f"Grain: LIGHT/readme -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is True
    assert res["consumed_by"] is None           # tier axis empty -- genre fired
    named = res["budget_spent_by"]
    assert named is not None
    assert "#14727" in named
    assert "MED/guard" in named
    assert "2026-09-06T04:12:56Z" in named


def test_check_pr_budget_spent_by_names_tier_light_when_present(tmp_path, capsys):
    # TIER-axis firing keeps the historical naming: the earliest merged
    # LIGHT, same citation the workflow message always built from consumed_by.
    lane = "myia-po-2023:CoursIA"
    merged = [
        {"number": 7, "body": f"Grain: LIGHT/tooling -- lane {lane}",
         "mergedAt": "2026-09-06T05:00:00Z"},
    ]
    body = f"Grain: LIGHT/tooling -- lane {lane}"
    rc, res = _check_pr(tmp_path, merged, body, capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is True
    assert res["consumed_by"]["number"] == 7
    assert "#7" in res["budget_spent_by"]
    assert "2026-09-06T05:00:00Z" in res["budget_spent_by"]


def test_check_pr_budget_spent_by_none_when_nothing_merged(tmp_path, capsys):
    # Nothing merged, candidate is the lane's first grain: no consumption to
    # cite on either axis -> budget_spent_by is None (and cap_reached False;
    # the workflow's fallback text remains its own business).
    lane = "myia-po-2023:CoursIA"
    rc, res = _check_pr(tmp_path, [], f"Grain: LIGHT/readme -- lane {lane}",
                        capsys=capsys)
    assert rc == 0
    assert res["cap_reached"] is False
    assert res["budget_spent_by"] is None


# --- #14357 : the G-VAR-3 mechanical exception --------------------------------
# Resolution 2 of the issue: two consecutive grains of the same LIGHT genre
# are allowed IFF the second is MED/DEEP AND the two share NO file. The
# detection layer (genre_runs) is unchanged; this is the VERDICT layer.

_P_2026 = "myia-po-2026:CoursIA"

# The REAL couple of the #14357 measure (tags and files read firsthand from
# the merged PRs, 2026-09-02/03): a LIGHT/guard fix of grain_tag.py followed
# by a MED/guard fix of check_unaddressed_nits.py -- same LIGHT genre, zero
# shared file, second grain MED. Pre-#14357 the organ flagged the run (ban
# regardless of tier) and the coordinator had to hand-override on #14330.
_GVAR3_13869 = {
    "number": 13869,
    "body": "Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- prev: LIGHT/tooling #13831.",
    "files": ["scripts/grain_tag.py", "scripts/tests/test_grain_tag.py"],
    "mergedAt": "2026-09-02T14:53:45Z",
}
_GVAR3_14330 = {
    "number": 14330,
    "body": "Grain: MED/guard -- lane myia-po-2026:CoursIA -- prev: MED/guard #14199.",
    "files": ["scripts/check_unaddressed_nits.py",
              "scripts/tests/test_check_unaddressed_nits.py"],
    "mergedAt": "2026-09-03T03:55:47Z",
}


def test_gvar3_exception_replay_13869_14330_lifts_the_run():
    # The acceptance replay: the couple that triggered the incident must now
    # be EXEMPT, organ-side -- the manual override becomes a computed verdict.
    day = [_GVAR3_13869, _GVAR3_14330]
    sig = vlc.compute_signals(day, _P_2026)
    assert sig["signals"]["GENRE-RUN"] is False
    assert sig["long_runs"] == []
    assert len(sig["exempt_runs"]) == 1
    ex = sig["exempt_runs"][0]
    assert ex["genre"] == "guard"
    assert ex["numbers"] == [13869, 14330]
    assert ex["pairs"][0]["second_tier"] == "MED"
    assert ex["pairs"][0]["files_overlap"] == []
    assert ex["pairs"][0]["qualifies"] is True


def test_gvar3_shared_file_still_blocks():
    # Same couple, but the second guard touches the FIRST guard's file:
    # "distinct substance" without disjoint files is exactly the overlap the
    # intersection proxy exists to catch -- the run stays a violation.
    second = dict(_GVAR3_14330)
    second["files"] = ["scripts/grain_tag.py", "scripts/tests/test_nits.py"]
    sig = vlc.compute_signals([_GVAR3_13869, second], _P_2026)
    assert sig["signals"]["GENRE-RUN"] is True
    assert sig["exempt_runs"] == []
    assert sig["long_runs"][0]["numbers"] == [13869, 14330]
    assert sig["long_runs"][0]["exception"]["pairs"][0]["files_overlap"] == [
        "scripts/grain_tag.py",
    ]
    assert sig["long_runs"][0]["exception"]["pairs"][0]["qualifies"] is False


def test_gvar3_unreadable_files_never_exempt():
    # Fail-CLOSED (#13475 posture on the exception): records without a
    # `files` key (a pre-#14357 producer, or a failed gh backfill) cannot be
    # READ as disjoint, so they must NOT be exempt. Unreadable != exempt.
    a = {k: v for k, v in _GVAR3_13869.items() if k != "files"}
    b = {k: v for k, v in _GVAR3_14330.items() if k != "files"}
    sig = vlc.compute_signals([a, b], _P_2026)
    assert sig["signals"]["GENRE-RUN"] is True
    assert sig["exempt_runs"] == []
    pair = sig["long_runs"][0]["exception"]["pairs"][0]
    assert pair["files_known"] is False
    assert pair["qualifies"] is False


def test_gvar3_second_light_tier_never_exempt():
    # Clause (i): only the SECOND grain's tier opens the exception. A
    # LIGHT/guard after a LIGHT/guard stays banned however disjoint the
    # files -- the tier axis of G-VAR-2 is untouched by #14357.
    second = dict(_GVAR3_14330)
    second["body"] = ("Grain: LIGHT/guard -- lane myia-po-2026:CoursIA"
                      " -- prev: MED/guard #14199.")
    sig = vlc.compute_signals([_GVAR3_13869, second], _P_2026)
    assert sig["signals"]["GENRE-RUN"] is True
    pair = sig["long_runs"][0]["exception"]["pairs"][0]
    assert pair["second_tier"] == "LIGHT"
    assert pair["files_known"] is True
    assert pair["qualifies"] is False


def test_gvar3_run_of_three_needs_every_pair_to_qualify():
    # A run of >=3 lifts only if EVERY ADJACENT pair qualifies: here
    # 13869 -> 14330 qualifies but 14330 -> 9999 does not (the third guard
    # re-touches the SECOND guard's file), so the whole run stays flagged.
    # Note the semantics: the third grain touching the FIRST guard's file
    # would NOT break the exemption -- the pairs are adjacent, not global.
    third = {
        "number": 9999,
        "body": "Grain: MED/guard -- lane myia-po-2026:CoursIA -- prev: MED/guard #14330.",
        "files": ["scripts/check_unaddressed_nits.py"],
        "mergedAt": "2026-09-03T10:00:00Z",
    }
    sig = vlc.compute_signals([_GVAR3_13869, _GVAR3_14330, third], _P_2026)
    assert sig["signals"]["GENRE-RUN"] is True
    assert sig["exempt_runs"] == []
    pairs = sig["long_runs"][0]["exception"]["pairs"]
    assert [p["qualifies"] for p in pairs] == [True, False]
