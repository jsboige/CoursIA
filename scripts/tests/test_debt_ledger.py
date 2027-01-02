#!/usr/bin/env python3
"""Tests for ``scripts/coordination/ledger/debt_ledger.py`` -- the shared debt ledger.

The ledger is an append-only journal carried by a DEDICATED RooSync workspace
dashboard; the reducer is the only place where the journal is folded into state,
and it must be trustworthy on five properties that are each a real fleet failure
mode:

  * two lanes observing the same entity at the same instant never clobber each
    other (distinct observations survive, the merge is deterministic);
  * a re-append of the same observation is a no-op, and a re-fold of the same
    journal yields the same state (idempotency, not "mostly idempotent");
  * a malformed observation is REJECTED with its reason rather than silently
    merged into a phantom field;
  * an export whose adjacency the dashboard has condensed away still folds from
    the checkpoint without re-deriving or losing state;
  * the summary carries the EAT (issue debt) metrics the cycle decides on, and
    follow-ups are tracked as named issues or explicit waivers.

Run: python -m pytest scripts/tests/test_debt_ledger.py
"""
from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import threading
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger as dl  # noqa: E402

NOW = datetime(2026, 9, 17, 20, 0, 0, tzinfo=timezone.utc)
FROZEN = "--now=2026-09-17T20:00:00Z"


# --- helpers -----------------------------------------------------------------


def issue_obs(
    issue: int = 15545,
    *,
    actor: str = "myia-po-2025:CoursIA-2",
    observed_at: str = "2026-09-17T19:00:00Z",
    confidence: str = "high",
    evidence: str = "gh issue view 15545",
    **fields,
) -> dict:
    return {
        "schema": dl.OBSERVATION_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "actor": actor,
        "observed_at": observed_at,
        "confidence": confidence,
        "evidence": evidence,
        "entity": {"repo": "jsboige/CoursIA", "issue": issue},
        "fields": dict(fields),
    }


def journal(ledger: str, observations, *, kind: str = "full", archives=None) -> dict:
    messages = []
    for index, obs in enumerate(observations):
        normalized = dl.parse_observation(obs, ledger)
        messages.append(
            {
                "messageId": f"msg-{index}",
                "author": normalized["actor"],
                "createdAt": normalized["observed_at"],
                "content": dl.envelope_line(normalized),
            }
        )
    return {
        "schema": dl.EXPORT_SCHEMA,
        "ledger": ledger,
        "window": {"kind": kind, "archives": list(archives or [])},
        "messages": messages,
    }


def authorless_envelope(*, drop=("actor",), **fields) -> str:
    """An envelope WITHOUT ``actor``: the transport author is the only source.

    That is the real producer shape -- the message carries the author, the
    envelope carries the observation -- so the author adapter is what decides.
    Dropping ``observed_at`` too leaves the message timestamp as the only clock.
    """
    raw = {key: value for key, value in issue_obs(**fields).items() if key not in drop}
    return f"{dl.ENVELOPE_PREFIX} {dl.canonical_json(raw)}"


def reduce_it(ledger: str, observations, **kwargs):
    return dl.reduce_ledger(ledger=ledger, export=journal(ledger, observations), now=NOW, **kwargs)


def row_of(snapshot, key: str) -> dict:
    snapshot = getattr(snapshot, "snapshot", snapshot)
    return next(row for row in snapshot["rows"] if row["key"] == key)


def state_of(snapshot) -> dict:
    """The state that must survive a re-fold: per row, its values and verdict."""
    snapshot = getattr(snapshot, "snapshot", snapshot)
    return {
        row["key"]: (row["fields"], row["historical"])
        for row in snapshot["rows"]
    }


# --- observation identity ----------------------------------------------------


def test_observation_id_is_content_derived_and_stable():
    first = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    again = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    other = dl.parse_observation(issue_obs(state_class="closed"), dl.ISSUE_DEBT)
    assert first["observation_id"] == again["observation_id"]
    assert first["observation_id"] != other["observation_id"]
    assert first["observation_id"].startswith("obs-")


def test_envelope_round_trips_and_tolerates_missing_prefix():
    observation = dl.parse_observation(issue_obs(state_class="open-actionable"), dl.ISSUE_DEBT)
    line = dl.envelope_line(observation)
    assert line.startswith(dl.ENVELOPE_PREFIX)
    assert dl.parse_envelope(line) == observation
    assert dl.parse_envelope(line[len(dl.ENVELOPE_PREFIX) :]) == observation


def test_observation_id_mismatch_is_refused():
    observation = dl.parse_observation(issue_obs(state_class="open-actionable"), dl.ISSUE_DEBT)
    tampered = dict(observation, observation_id="obs-0000000000000000")
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(tampered, dl.ISSUE_DEBT)
    assert excinfo.value.reason == "observation_id_mismatch"


# --- the ledger stays an ISSUE ledger (#17956 point 6) ------------------------


def test_observation_whose_entity_is_a_pr_is_refused():
    """The colonized form: entity.issue carries a PR number, evidence cites it.

    Issues and PRs share one number space, so a ``/pull/<N>`` URL for the
    entity's own N proves the entity is a PR -- its state belongs to its
    exact-head dossier, not to issue-debt (the ledger was colonized by
    #17921/#17939/#17835/#17940 before this guard).
    """
    colonized = issue_obs(
        issue=17921,
        evidence="https://github.com/jsboige/CoursIA/pull/17921#issuecomment-5847000000",
        state_class="open-actionable",
    )
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(colonized, dl.ISSUE_DEBT)
    assert excinfo.value.reason == "entity_is_pr"


def test_pull_url_for_another_number_does_not_refuse_the_issue():
    """A PR cited as EVIDENCE for an issue is legitimate; only the entity's own
    number being a pull request refuses the observation."""
    legitimate = issue_obs(
        issue=17956,
        evidence="gh issue view 17956 ; delivery PR https://github.com/jsboige/CoursIA/pull/17985",
        state_class="open-blocked",
    )
    assert dl.parse_observation(legitimate, dl.ISSUE_DEBT)["entity"]["issue"] == 17956


def test_issue_url_evidence_still_passes():
    plain = issue_obs(
        issue=15545,
        evidence="https://github.com/jsboige/CoursIA/issues/15545",
        state_class="open-actionable",
    )
    assert dl.parse_observation(plain, dl.ISSUE_DEBT)["entity"]["issue"] == 15545


# --- concurrency -------------------------------------------------------------


def test_concurrent_distinct_observations_both_survive(tmp_path):
    """Two lanes, same entity, same instant, different reads: no clobbering."""
    first = dl.parse_observation(
        issue_obs(actor="myia-po-2025:CoursIA-2", eat_hours=4.0, state_class="open-blocked"),
        dl.ISSUE_DEBT,
    )
    second = dl.parse_observation(
        issue_obs(actor="myia-po-2026:CoursIA", eat_hours=1.5, state_class="open-actionable"),
        dl.ISSUE_DEBT,
    )
    assert first["observation_id"] != second["observation_id"]

    path_a, created_a = dl.spool_observation(tmp_path, first)
    path_b, created_b = dl.spool_observation(tmp_path, second)
    assert created_a and created_b
    assert path_a != path_b
    assert len(list(tmp_path.glob("*.json"))) == 2

    snapshot = reduce_it(dl.ISSUE_DEBT, [
        issue_obs(actor="myia-po-2025:CoursIA-2", eat_hours=4.0, state_class="open-blocked"),
        issue_obs(actor="myia-po-2026:CoursIA", eat_hours=1.5, state_class="open-actionable"),
    ])
    row = row_of(snapshot, "jsboige/CoursIA#15545")
    # Same observed_at: the tie-break is declared (actor ascending), not left to
    # filesystem enumeration order.
    assert row["provenance"]["eat_hours"]["actor"] == "myia-po-2026:CoursIA"
    assert row["provenance"]["eat_hours"]["value"] == 1.5
    assert sorted(entry["actor"] for entry in row["history"]["eat_hours"]) == [
        "myia-po-2025:CoursIA-2",
        "myia-po-2026:CoursIA",
    ]
    assert [entry["applied"] for entry in row["history"]["eat_hours"]] == [False, True]


def test_merge_order_is_actor_then_digest_and_never_filesystem_order():
    observations = [
        issue_obs(actor="myia-po-2025:CoursIA-2", eat_hours=4.0),
        issue_obs(actor="myia-po-2026:CoursIA", eat_hours=1.5),
    ]
    forward = reduce_it(dl.ISSUE_DEBT, observations)
    backward = reduce_it(dl.ISSUE_DEBT, list(reversed(observations)))
    assert state_of(forward) == state_of(backward)


# --- idempotency -------------------------------------------------------------


def test_reappending_the_same_observation_is_a_no_op(tmp_path):
    observation = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    path, created = dl.spool_observation(tmp_path, observation)
    again_path, again_created = dl.spool_observation(tmp_path, observation)
    assert created is True and again_created is False
    assert path == again_path
    assert len(list(tmp_path.glob("*.json"))) == 1


def test_refolding_the_same_journal_is_byte_identical():
    observations = [
        issue_obs(issue=1, state_class="open-blocked", eat_hours=4.0),
        issue_obs(issue=2, state_class="open-actionable", eat_hours=1.0,
                  actor="myia-po-2026:CoursIA"),
    ]
    first = reduce_it(dl.ISSUE_DEBT, observations)
    second = reduce_it(dl.ISSUE_DEBT, observations)
    assert dl.canonical_json(first.snapshot) == dl.canonical_json(second.snapshot)


def test_incremental_refold_of_the_same_events_preserves_rows_exactly():
    """Archive-aware: the checkpoint fold must not inflate or drift the rows."""
    observations = [
        issue_obs(issue=1, observed_at="2026-09-17T18:00:00Z",
                  state_class="open-blocked", eat_hours=4.0),
        issue_obs(issue=2, observed_at="2026-09-17T18:30:00Z",
                  state_class="open-actionable", remaining_atomic_prs=2,
                  closeability="closeable-now"),
    ]
    full = reduce_it(dl.ISSUE_DEBT, observations)
    incremental = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(dl.ISSUE_DEBT, observations, kind="incremental", archives=["arch-1"]),
        prior_snapshot=full.snapshot,
        now=NOW,
    )
    assert incremental.snapshot["rows"] == full.snapshot["rows"]
    assert incremental.summary["state_class"] == full.summary["state_class"]


# --- archive-aware checkpoint contract ---------------------------------------


def test_incremental_window_without_checkpoint_fails_closed():
    export = journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")], kind="incremental")
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert excinfo.value.reason == "MISSING_CHECKPOINT"


def test_undeclared_window_is_treated_as_incremental():
    export = journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")])
    del export["window"]
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert excinfo.value.reason == "MISSING_CHECKPOINT"


def test_archive_fold_carries_state_when_the_journal_is_condensed_away():
    """The whole point of the checkpoint: a condensed journal loses nothing."""
    full = reduce_it(
        dl.ISSUE_DEBT,
        [
            issue_obs(issue=1, state_class="open-blocked", eat_hours=4.0,
                      followup={"kind": "issue", "repo": "jsboige/CoursIA", "number": 16100}),
            issue_obs(issue=2, state_class="closed", closeability="unknown"),
        ],
    )
    # Next cycle the dashboard has archived both messages: the tail is empty.
    tail = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(dl.ISSUE_DEBT, [], kind="incremental", archives=["arch-2026-09-01"]),
        prior_snapshot=full.snapshot,
        now=NOW,
    )
    assert state_of(tail.snapshot) == state_of(full.snapshot)
    assert tail.snapshot["checkpoint"]["window"]["archives"] == ["arch-2026-09-01"]


def test_an_older_export_cannot_regress_state():
    observations = [issue_obs(state_class="open-actionable", eat_hours=2.0,
                              observed_at="2026-09-17T19:00:00Z")]
    newer = reduce_it(dl.ISSUE_DEBT, observations)
    stale = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(
            dl.ISSUE_DEBT,
            [issue_obs(state_class="open-blocked", eat_hours=9.0,
                       observed_at="2026-09-17T08:00:00Z")],
            kind="incremental",
        ),
        prior_snapshot=newer.snapshot,
        now=NOW,
    )
    row = row_of(stale.snapshot, "jsboige/CoursIA#15545")
    assert row["fields"]["state_class"] == "open-actionable"
    assert row["fields"]["eat_hours"] == 2.0
    assert any("export_older_than_checkpoint" in warning for warning in stale.warnings)


def test_checkpoint_ledger_mismatch_is_fatal():
    issue_snapshot = reduce_it(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")]).snapshot
    foreign = dict(issue_snapshot, ledger="another-ledger")
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(
            ledger=dl.ISSUE_DEBT,
            export=journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")],
                           kind="incremental"),
            prior_snapshot=foreign,
            now=NOW,
        )
    assert excinfo.value.reason == "CHECKPOINT_LEDGER_MISMATCH"


def test_replayed_observation_is_counted():
    observation = issue_obs(state_class="open-blocked")
    first = reduce_it(dl.ISSUE_DEBT, [observation])
    second = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(dl.ISSUE_DEBT, [observation], kind="incremental"),
        prior_snapshot=first.snapshot,
        now=NOW,
    )
    assert second.summary["replayed_observations"] == 1
    assert second.snapshot["checkpoint"]["events"]["replayed"] == 1


# --- invalid entries ---------------------------------------------------------


@pytest.mark.parametrize(
    ("observation", "reason"),
    [
        (dict(issue_obs(state_class="open-blocked"), schema="debt-ledger-observation/v9"),
         "unsupported_schema_version"),
        (dict(issue_obs(state_class="open-blocked"), ledger="release-notes"), "ledger_mismatch"),
        (dict(issue_obs(state_class="open-blocked"), verdict="nope"), "unknown_key"),
        (dict(issue_obs(state_class="open-blocked"), fields={"state": "open-blocked"}),
         "unknown_field"),
        (dict(issue_obs(state_class="open-blocked"), fields={"state_class": "closedish"}),
         "invalid_field_value"),
        (dict(issue_obs(state_class="open-blocked"), confidence="certain"), "invalid_confidence"),
        (dict(issue_obs(state_class="open-blocked"), actor="po 2025"), "missing_actor"),
        (dict(issue_obs(state_class="open-blocked"), evidence=""), "missing_evidence"),
        (dict(issue_obs(state_class="open-blocked"), observed_at="2026-09-17T19:00:00"),
         "naive_timestamp"),
        (dict(issue_obs(state_class="open-blocked"), observed_at="2026-09-17T21:00:00+02:00"),
         "non_utc_timestamp"),
        (dict(issue_obs(state_class="open-blocked"), observed_at="yesterday"), "invalid_timestamp"),
        (dict(issue_obs(state_class="open-blocked"),
              entity={"repo": "jsboige/CoursIA", "issue": 15545, "pr": 1}), "entity_mismatch"),
        (dict(issue_obs(state_class="open-blocked"), fields={"eat_hours": -1}),
         "invalid_field_value"),
        (dict(issue_obs(state_class="open-blocked"), fields={"followup": {"kind": "waiver"}}),
         "invalid_field_value"),
        (dict(issue_obs(state_class="open-blocked"),
              fields={"dependencies": [{"kind": "banana", "number": 1}]}),
         "invalid_field_value"),
    ],
)
def test_invalid_observations_are_rejected_with_a_reason(observation, reason):
    result = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export={"schema": dl.EXPORT_SCHEMA, "ledger": dl.ISSUE_DEBT,
                "window": {"kind": "full"},
                "messages": [{"messageId": "m", "author": "ai-01",
                              "createdAt": "2026-09-17T19:00:00Z",
                              "content": dl.canonical_json(observation)}]},
        now=NOW,
    )
    assert result.snapshot["rows"] == []
    assert [item["reason"] for item in result.snapshot["rejections"]] == [reason]
    assert result.summary["rejections"]["by_reason"] == {reason: 1}


def test_an_unparsable_message_body_is_rejected_without_killing_the_export():
    export = {
        "schema": dl.EXPORT_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "window": {"kind": "full"},
        "messages": [
            {"messageId": "bad", "content": "[OBS] not json at all"},
            {"messageId": "good", "author": "ai-01", "createdAt": "2026-09-17T19:00:00Z",
             "content": dl.envelope_line(dl.parse_observation(
                 issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT))},
        ],
    }
    result = dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert len(result.snapshot["rows"]) == 1
    assert [item["reason"] for item in result.snapshot["rejections"]] == ["unparsable_envelope"]


def test_export_ledger_mismatch_is_fatal_not_silent():
    export = journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")])
    export["ledger"] = "release-notes"
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert excinfo.value.reason == "EXPORT_LEDGER_MISMATCH"


def test_a_corrupt_config_degrades_to_the_compiled_in_workspace():
    """The dashboard a ledger lives on is a fact of the code, not of the file."""
    result = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")]),
        now=NOW,
        config={"ledgers": {"issue-debt": "not-an-object"}},
    )
    assert result.snapshot["workspace"] == "CoursIA-issue-debt-ledger"
    assert result.summary["workspace"] == "CoursIA-issue-debt-ledger"


def test_a_producer_shaped_export_is_adapted_not_refused():
    """The real `roosync_dashboard read` envelope, with the REAL field names.

    Field names matter here: the transport writes ``{id, timestamp, author:
    {machineId, workspace}, content}``, not ``messageId``/``createdAt``/``machine``.
    A producer-shape test written with invented keys passes on a parser that
    would refuse every observation the fleet actually posts.
    """
    observation = authorless_envelope(
        drop=("actor", "observed_at"), issue=42, state_class="open-blocked", eat_hours=2.0
    )
    export = {
        "success": True,
        "data": {
            "intercom": {
                "section": "status",
                "messages": [
                    {"id": "msg-77",
                     "timestamp": "2026-09-17T19:00:00Z",
                     "author": {"machineId": "myia-ai-01", "workspace": "CoursIA"},
                     "content": observation},
                    {"id": "msg-78",
                     "timestamp": "2026-09-17T19:05:00Z",
                     "author": {"machineId": "myia-ai-01", "workspace": "CoursIA"},
                     "content": "[LEDGER] issue-debt @ 2026-09-17T19:05:00Z | rows 3 live"},
                ],
            }
        },
    }
    result = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=dict(export, window={"kind": "full", "archives": []}),
        now=NOW,
    )
    row = row_of(result, "jsboige/CoursIA#42")
    assert row["fields"]["state_class"] == "open-blocked"
    assert row["provenance"]["eat_hours"]["actor"] == "myia-ai-01:CoursIA"
    assert row["provenance"]["eat_hours"]["observed_at"] == "2026-09-17T19:00:00Z"
    assert row["provenance"]["eat_hours"]["message_id"] == "msg-77"
    assert result.snapshot["checkpoint"]["window"]["messages"] == 2
    # Dashboard prose is not a malformed observation: it is ignored, not red.
    assert result.snapshot["rejections"] == []
    assert result.summary["window"]["ignored"] == 1


def test_producer_shape_still_fails_closed_on_an_undeclared_window():
    """The adapter finds the journal; it never guesses the coverage."""
    observation = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    export = {
        "data": {"intercom": {"messages": [
            {"messageId": "m1", "author": {"machine": "a", "workspace": "b"},
             "createdAt": "2026-09-17T19:00:00Z", "content": dl.envelope_line(observation)},
        ]}},
    }
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert excinfo.value.reason == "MISSING_CHECKPOINT"
    window, records, rejections = dl.parse_journal_export(
        dict(export, window={"kind": "incremental", "archives": ["arch-a"]}), dl.ISSUE_DEBT
    )
    assert window["path"] == "data.intercom.messages"
    assert window["kind"] == "incremental"
    assert window["archives"] == ["arch-a"]
    assert len(records) == 1 and rejections == []


def test_a_message_that_declares_itself_an_observation_still_rejects():
    """Chatter is forgiven; a producer lying about its own format is not."""
    export = {
        "window": {"kind": "full"},
        "messages": [
            {"messageId": "prose", "content": "just a human note"},
            {"messageId": "liar", "content": "[OBS] not json at all"},
        ],
    }
    result = dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert result.snapshot["rows"] == []
    assert [item["reason"] for item in result.snapshot["rejections"]] == ["unparsable_envelope"]
    assert result.summary["window"]["ignored"] == 1


@pytest.mark.parametrize(
    "author",
    [
        {"machineId": "po-1", "workspace": "CoursIA-2"},  # the real transport shape
        {"machine_id": "po-1", "workspace": "CoursIA-2"},
        {"machine": "po-1", "workspace": "CoursIA-2"},
        {"machineId": "po-1", "lane": "CoursIA-2"},
        {"lane": "po-1:CoursIA-2"},
        "po-1:CoursIA-2",
    ],
)
def test_author_shapes_normalise_to_a_lane(author):
    export = {
        "window": {"kind": "full"},
        "messages": [{"messageId": "m", "author": author,
                      "createdAt": "2026-09-17T19:00:00Z",
                      "content": authorless_envelope(issue=42, state_class="open-blocked")}],
    }
    result = dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert result.snapshot["rows"][0]["provenance"]["state_class"]["actor"] == "po-1:CoursIA-2"


def test_an_unrecognised_author_shape_is_a_rejection_not_a_crash():
    export = {
        "window": {"kind": "full"},
        "messages": [{"messageId": "m", "author": {"unknown": "shape"},
                      "createdAt": "2026-09-17T19:00:00Z",
                      "content": authorless_envelope(issue=42, state_class="open-blocked")}],
    }
    result = dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert [item["reason"] for item in result.snapshot["rejections"]] == ["missing_actor"]


def test_an_export_declaring_another_format_is_refused():
    """A future encoding must not be silently misread as this one."""
    export = dict(journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")]),
                  format="yaml")
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert excinfo.value.reason == "UNSUPPORTED_EXPORT_FORMAT"


def test_unknown_ledger_is_refused():
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger="release-notes", export=[], now=NOW)
    assert excinfo.value.reason == "UNKNOWN_LEDGER"


# --- terminal rows stay historical -------------------------------------------


def test_closed_rows_remain_historical():
    issue_snapshot = reduce_it(
        dl.ISSUE_DEBT,
        [
            issue_obs(issue=1, state_class="closed"),
            issue_obs(issue=2, state_class="open-blocked"),
        ],
    )
    rows = {row["key"]: row for row in issue_snapshot.snapshot["rows"]}
    assert rows["jsboige/CoursIA#1"]["historical"] is True
    assert rows["jsboige/CoursIA#2"]["historical"] is False
    assert issue_snapshot.snapshot["counts"]["historical"] == 1
    assert issue_snapshot.summary["state_class"] == {"open-blocked": 1}


# --- baseline ----------------------------------------------------------------


def test_baseline_rows_are_superseded_by_a_newer_observation():
    baseline = {
        "schema": dl.BASELINE_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "generated_at": "2026-09-01T00:00:00Z",
        "actor": "ai-01",
        "rows": [issue_obs(issue=7, state_class="open-stale", eat_hours=9.0,
                           observed_at="2026-09-01T00:00:00Z")],
    }
    snapshot = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(dl.ISSUE_DEBT, [issue_obs(issue=7, state_class="open-actionable",
                                                 eat_hours=2.0)]),
        baseline=baseline,
        now=NOW,
    )
    row = row_of(snapshot, "jsboige/CoursIA#7")
    assert row["fields"]["state_class"] == "open-actionable"
    assert row["fields"]["eat_hours"] == 2.0
    assert row["history"]["eat_hours"][0]["source"] == "baseline"
    assert row["history"]["eat_hours"][1]["applied"] is True


def test_a_baseline_for_another_ledger_is_fatal():
    baseline = {
        "schema": dl.BASELINE_SCHEMA,
        "ledger": "release-notes",
        "generated_at": "2026-09-01T00:00:00Z",
        "rows": [],
    }
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=[], baseline=baseline, now=NOW)
    assert excinfo.value.reason == "BASELINE_LEDGER_MISMATCH"


def test_a_malformed_baseline_is_a_loud_configuration_error():
    """A dropped seed is a state nobody would think to look for: refuse it."""
    base = {
        "schema": dl.BASELINE_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "generated_at": "2026-09-01T00:00:00Z",
        "rows": [],
    }
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(
            ledger=dl.ISSUE_DEBT,
            export=[],
            baseline=dict(base, generated_at="2026-09-01 00:00:00"),
            now=NOW,
        )
    assert excinfo.value.reason == "INVALID_BASELINE"

    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(
            ledger=dl.ISSUE_DEBT,
            export=[],
            baseline=dict(base, rows=[issue_obs(issue=1, state_class="nope")]),
            now=NOW,
        )
    assert excinfo.value.reason == "INVALID_BASELINE"
    assert "baseline.rows[0]" in excinfo.value.detail


def test_a_corrupt_prior_snapshot_never_crashes_the_fold():
    """An unreadable checkpoint row is dropped, not propagated as a traceback."""
    corrupt = {
        "schema": dl.SNAPSHOT_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "rows": [
            {"key": "jsboige/CoursIA#1", "entity": {"repo": "jsboige/CoursIA", "issue": 1},
             "fields": {"state_class": "open-blocked"},
             "history": {"state_class": [
                 {"value": "open-blocked", "observed_at": "not a timestamp", "actor": "ai-01"},
                 {"value": "open-blocked", "observed_at": "2026-09-17T18:00:00Z", "actor": "ai-01"},
             ]}},
            {"entity": "not an entity", "history": {}},
        ],
        "checkpoint": {"events": {"newest_observed_at": "yesterday", "observation_ids_recent": []}},
    }
    result = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=journal(dl.ISSUE_DEBT, [issue_obs(issue=1, state_class="closed")], kind="incremental"),
        prior_snapshot=corrupt,
        now=NOW,
    )
    row = row_of(result, "jsboige/CoursIA#1")
    assert row["fields"]["state_class"] == "closed"
    assert any("checkpoint_newest_unreadable" in warning for warning in result.warnings)


# --- summary: EAT metrics ----------------------------------------------------


def test_summary_carries_eat_metrics():
    snapshot = reduce_it(
        dl.ISSUE_DEBT,
        [
            issue_obs(issue=1, state_class="open-blocked", eat_hours=4.0,
                      remaining_atomic_prs=3, closeability="not-closeable",
                      dependencies=[16000, {"kind": "external", "note": "provider"}]),
            issue_obs(issue=2, state_class="open-blocked", eat_hours=2.5,
                      remaining_atomic_prs=1, closeability="closeable-after-followup",
                      followup={"kind": "issue", "repo": "jsboige/CoursIA", "number": 16100}),
            issue_obs(issue=3, state_class="open-actionable", eat_hours=6.0,
                      remaining_atomic_prs=2, closeability="closeable-now",
                      followup={"kind": "none"}),
            issue_obs(issue=4, state_class="closed", eat_hours=99.0),
        ],
    )
    summary = snapshot.summary
    assert summary["eat_hours"]["total"] == 12.5
    assert summary["eat_hours"]["by_state_class"] == {"open-actionable": 6.0, "open-blocked": 6.5}
    assert summary["eat_hours"]["max_row"] == {"key": "jsboige/CoursIA#3", "eat_hours": 6.0}
    assert summary["remaining_atomic_prs"] == {
        "total": 6,
        "by_state_class": {"open-actionable": 2, "open-blocked": 4},
    }
    assert summary["closeable_now"] == ["jsboige/CoursIA#3"]
    assert summary["dependencies"] == {
        "rows_with_dependencies": 1,
        "edges": 2,
        "external_edges": 1,
    }
    assert summary["rows"] == {
        "total": 4,
        "live": 3,
        "historical": 1,
        # Each live row observed only part of the contract: partial updates are
        # legal, and incompleteness is a metric rather than an error.
        "incomplete": 3,
        "stale": 0,
    }
    assert "eat_hours 12.50" in snapshot.status_text


def test_summary_counts_missing_fields_as_incomplete():
    snapshot = reduce_it(dl.ISSUE_DEBT, [issue_obs(issue=9, state_class="open-blocked")])
    row = row_of(snapshot, "jsboige/CoursIA#9")
    assert "eat_hours" in row["missing_fields"]
    assert snapshot.summary["rows"]["incomplete"] == 1


def test_status_text_is_bounded_by_status_max_rows():
    observations = [
        issue_obs(issue=100 + index, state_class="open-blocked", eat_hours=float(index))
        for index in range(30)
    ]
    snapshot = reduce_it(dl.ISSUE_DEBT, observations, config={"status_max_rows": 5})
    body = [line for line in snapshot.status_text.splitlines() if line.startswith("  ")]
    assert len([line for line in body if "more live rows" not in line]) == 5
    assert any("more live rows" in line for line in body)


# --- summary: follow-ups -----------------------------------------------------


def test_followup_tracking_issue_waiver_and_none():
    snapshot = reduce_it(
        dl.ISSUE_DEBT,
        [
            issue_obs(issue=1, state_class="open-blocked",
                      closeability="closeable-after-followup",
                      followup={"kind": "issue", "repo": "jsboige/CoursIA", "number": 16100}),
            issue_obs(issue=2, state_class="open-stale", closeability="not-closeable",
                      followup={"kind": "waiver", "reason": "superseded by #16100"}),
            issue_obs(issue=3, state_class="open-actionable", followup={"kind": "none"}),
            issue_obs(issue=4, state_class="open-actionable"),
        ],
    )
    assert snapshot.summary["followups"] == {"issue": 1, "waiver": 1, "none": 1, "missing": 1}
    waived = row_of(snapshot, "jsboige/CoursIA#2")
    assert waived["fields"]["followup"] == {"kind": "waiver", "reason": "superseded by #16100"}
    named = row_of(snapshot, "jsboige/CoursIA#1")
    assert named["fields"]["followup"] == {
        "kind": "issue",
        "repo": "jsboige/CoursIA",
        "number": 16100,
    }
    # The names have to be in the compact status: a follow-up nobody reads is a
    # residue nobody inherits.
    assert "followups: issue 1, waiver 1, none 1, missing 1" in snapshot.status_text


# --- local state tree, atomicity, lock ---------------------------------------


def test_init_dry_run_creates_nothing_then_apply_writes_the_contract(tmp_path, capsys):
    assert dl.main(["init", "--state-dir", str(tmp_path), FROZEN]) == 0
    assert list(tmp_path.iterdir()) == []
    assert "DRY-RUN" in capsys.readouterr().out

    assert dl.main(["init", "--state-dir", str(tmp_path), "--apply", FROZEN]) == 0
    config = json.loads((tmp_path / "config.json").read_text(encoding="utf-8"))
    assert config["schema"] == dl.CONFIG_SCHEMA
    assert config["ledgers"][dl.ISSUE_DEBT]["workspace"] == "CoursIA-issue-debt-ledger"

    doc = json.loads((tmp_path / dl.ISSUE_DEBT / "schema.json").read_text(encoding="utf-8"))
    assert doc["schema"] == dl.SCHEMA_DOC_VERSION
    assert doc["transport"]["envelope_prefix"] == dl.ENVELOPE_PREFIX
    names = [entry["name"] for entry in doc["ledgers"][dl.ISSUE_DEBT]["fields"]]
    assert names == ["state_class", "closeability", "remaining_atomic_prs", "eat_hours",
                     "dependencies", "followup"]
    assert doc["dashboard_calls"]["append_observation"].startswith("roosync_dashboard(action:\"append\"")
    baseline = json.loads((tmp_path / dl.ISSUE_DEBT / "baseline.json").read_text(encoding="utf-8"))
    assert baseline["schema"] == dl.BASELINE_SCHEMA


def test_state_dir_inside_roosync_shared_path_is_refused(tmp_path, monkeypatch):
    shared = tmp_path / "shared"
    monkeypatch.setenv("ROOSYNC_SHARED_PATH", str(shared))
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.assert_local_output(shared / "coordinator" / "debt-ledgers", what="state directory")
    assert excinfo.value.reason == "SHARED_PATH_REFUSED"
    # ... and the refusal is what a CLI call hits, not a warning it can ignore.
    assert dl.main(["init", "--state-dir", str(shared / "debt"), "--apply"]) == 1
    assert not (shared / "debt").exists()


def test_state_dir_inside_the_repo_is_refused(tmp_path):
    """Ledger state is not repo content -- the documented rule, enforced."""
    repo_root = Path(__file__).resolve().parents[2]
    assert (repo_root / ".git").exists()
    target = repo_root / "ledger-state-should-not-exist"
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.assert_local_output(target, what="state directory")
    assert excinfo.value.reason == "REPO_PATH_REFUSED"
    assert dl.main(["init", "--state-dir", str(target), "--apply"]) == 1
    assert not target.exists()


@pytest.mark.parametrize("flag", ["--out", "--out-dir"])
def test_append_output_flags_are_guarded_too(tmp_path, monkeypatch, flag):
    """Guarding only the state dir left four explicit flags as a side door."""
    shared = tmp_path / "shared"
    monkeypatch.setenv("ROOSYNC_SHARED_PATH", str(shared))
    exit_code = dl.main([
        "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#1",
        "--actor", "ai-01", "--evidence", "e", "--fields-json", '{"state_class": "open-blocked"}',
        "--state-dir", str(tmp_path / "state"), flag, str(shared / "spool"),
    ])
    assert exit_code == 1
    assert not shared.exists()


@pytest.mark.parametrize("flag", ["--out", "--summary-out", "--status-out"])
def test_reduce_output_flags_are_guarded_too(tmp_path, monkeypatch, flag, capsys):
    shared = tmp_path / "shared"
    monkeypatch.setenv("ROOSYNC_SHARED_PATH", str(shared))
    events = tmp_path / "events.json"
    events.write_text(json.dumps(journal(dl.ISSUE_DEBT, [issue_obs(state_class="closed")])),
                      encoding="utf-8")
    exit_code = dl.main([
        "reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
        "--state-dir", str(tmp_path / "state"), flag, str(shared / "out"), FROZEN,
    ])
    assert exit_code == 1
    assert "SHARED_PATH_REFUSED" in capsys.readouterr().err
    assert not shared.exists()


def test_atomic_text_write_leaves_no_temp_behind(tmp_path):
    target = tmp_path / "nested" / "snapshot.json"
    dl.write_json_atomic(target, {"a": 1})
    assert json.loads(target.read_text(encoding="utf-8")) == {"a": 1}
    assert list(target.parent.glob(".*tmp")) == []
    assert list(target.parent.iterdir()) == [target]


def test_lock_refuses_a_second_reducer_and_recovers_after_release(tmp_path):
    lock_path = tmp_path / ".reduce.lock"
    with dl.LedgerLock(lock_path, timeout=0.05, poll=0.01):
        assert lock_path.exists()
        # Le verrou est cree avec un mtime reel ; sous gel d'horloge,
        # l'age calcule depuis time.time() gelee depasserait stale_after
        # et le second reducteur volerait le verrou (#36374).
        os.utime(lock_path, (time.time(), time.time()))
        with pytest.raises(dl.LedgerError) as excinfo:
            with dl.LedgerLock(lock_path, timeout=0.05, poll=0.01, stale_after=600):
                pass  # pragma: no cover - the lock must not be granted
        assert excinfo.value.reason == "LOCK_TIMEOUT"
    assert not lock_path.exists()
    with dl.LedgerLock(lock_path, timeout=0.5, poll=0.01):
        pass


def test_a_stale_lock_is_reclaimed(tmp_path):
    lock_path = tmp_path / ".reduce.lock"
    lock_path.write_text("{}", encoding="utf-8")
    old = datetime(2026, 9, 1, tzinfo=timezone.utc).timestamp()
    import os

    os.utime(lock_path, (old, old))
    with dl.LedgerLock(lock_path, timeout=1.0, poll=0.01, stale_after=60):
        pass
    assert not lock_path.exists()


# --- CLI ---------------------------------------------------------------------


def test_cli_append_prints_the_mcp_call_and_writes_nothing_by_default(tmp_path, capsys):
    """Without ``--state-dir`` initialised, ``append`` now refuses -- the spool is the
    documented local outbox, and a missing spool is what an uninitialised state-dir
    means (a state-dir the agent has never built). The agent has to either run
    ``init --apply`` first or pass ``--dry-run`` / ``--out`` / ``--out-dir`` to
    bypass the spool. See #17927."""
    exit_code = dl.main([
        "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#15545",
        "--actor", "myia-po-2025:CoursIA-2", "--observed-at", "2026-09-17T19:00:00Z",
        "--evidence", "gh issue view 15545", "--confidence", "high",
        "--fields-json", json.dumps({"state_class": "open-blocked", "eat_hours": 4.0}),
        "--state-dir", str(tmp_path),
    ])
    captured = capsys.readouterr()
    assert exit_code == 1
    assert "UNINITIALISED_STATE_DIR" in captured.err
    assert list(tmp_path.iterdir()) == []


def test_cli_append_writes_to_state_dir_spool_after_init(tmp_path, capsys):
    """When ``init --apply`` has run on the state-dir, ``append`` without explicit
    output flags writes the envelope into the local spool. The spool is the
    documented local recovery path (#17927)."""
    state_dir = tmp_path / "state"
    assert dl.main(["init", "--state-dir", str(state_dir), "--ledger", dl.ISSUE_DEBT,
                    "--apply"]) == 0
    exit_code = dl.main([
        "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#15545",
        "--actor", "myia-po-2025:CoursIA-2", "--observed-at", "2026-09-17T19:00:00Z",
        "--evidence", "gh issue view 15545", "--confidence", "high",
        "--fields-json", json.dumps({"state_class": "open-blocked", "eat_hours": 4.0}),
        "--state-dir", str(state_dir),
    ])
    captured = capsys.readouterr()
    assert exit_code == 0
    assert "spooled" in captured.err
    spool = state_dir / dl.ISSUE_DEBT / "spool"
    spool_files = list(spool.iterdir())
    assert len(spool_files) == 1
    payload = spool_files[0].read_text(encoding="utf-8").strip()
    assert payload.startswith("[OBS] ")
    envelope = json.loads(payload[len("[OBS] "):])
    assert envelope["ledger"] == dl.ISSUE_DEBT
    assert envelope["fields"] == {"state_class": "open-blocked", "eat_hours": 4.0}


def test_cli_append_dry_run_remains_a_noop_after_init(tmp_path, capsys):
    """``--dry-run`` stays a no-op even when the state-dir has been initialised:
    the agent must be able to inspect the envelope without committing it."""
    state_dir = tmp_path / "state"
    assert dl.main(["init", "--state-dir", str(state_dir), "--ledger", dl.ISSUE_DEBT,
                    "--apply"]) == 0
    exit_code = dl.main([
        "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#15545",
        "--actor", "myia-po-2025:CoursIA-2", "--observed-at", "2026-09-17T19:00:00Z",
        "--evidence", "gh issue view 15545", "--confidence", "high",
        "--fields-json", json.dumps({"state_class": "open-blocked", "eat_hours": 4.0}),
        "--state-dir", str(state_dir),
        "--dry-run",
    ])
    captured = capsys.readouterr()
    assert exit_code == 0
    spool = state_dir / dl.ISSUE_DEBT / "spool"
    assert list(spool.iterdir()) == []


def test_cli_window_full_wraps_a_list_export(tmp_path):
    """A bare list is the natural hand-made export; the flag must cover it."""
    observation = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    events = tmp_path / "events.json"
    events.write_text(json.dumps([
        {"messageId": "m1", "author": "ai-01", "createdAt": "2026-09-17T19:00:00Z",
         "content": dl.envelope_line(observation)},
    ]), encoding="utf-8")
    state_dir = tmp_path / "state"
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), FROZEN]) == 1
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), "--window-full", FROZEN]) == 0
    snapshot = json.loads(
        (state_dir / dl.ISSUE_DEBT / "snapshots" / "snapshot.json").read_text(encoding="utf-8")
    )
    assert snapshot["checkpoint"]["window"]["kind"] == "full"
    assert snapshot["rows"][0]["fields"]["state_class"] == "open-blocked"


def test_cli_window_full_does_not_override_an_explicit_declaration(tmp_path):
    events = tmp_path / "events.json"
    events.write_text(json.dumps(journal(dl.ISSUE_DEBT, [issue_obs(state_class="closed")],
                                         kind="incremental")), encoding="utf-8")
    state_dir = tmp_path / "state"
    # An export that SAYS it is a tail is still a tail: the flag is for the
    # exports that say nothing, never a way to talk the reducer out of a fact.
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), "--window-full", FROZEN]) == 1


def test_cli_window_full_does_not_shadow_a_nested_incremental_window(tmp_path):
    """The producer may wrap coverage under data; the override must see it."""
    observation = dl.parse_observation(issue_obs(state_class="closed"), dl.ISSUE_DEBT)
    events = tmp_path / "events.json"
    events.write_text(json.dumps({
        "success": True,
        "data": {
            "window": {"kind": "incremental", "archives": ["archive-1"]},
            "intercom": {"messages": [{
                "id": "m1",
                "timestamp": "2026-09-17T19:00:00Z",
                "author": {"machineId": "myia-ai-01", "workspace": "CoursIA"},
                "content": dl.envelope_line(observation),
            }]},
        },
    }), encoding="utf-8")
    state_dir = tmp_path / "state"
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), "--window-full", FROZEN]) == 1
    assert not (state_dir / dl.ISSUE_DEBT / "snapshots" / "snapshot.json").exists()


def test_parser_refuses_unknown_window_kind_and_invalid_archives():
    base = journal(dl.ISSUE_DEBT, [issue_obs(state_class="closed")])
    base["window"] = {"kind": "mystery", "archives": []}
    with pytest.raises(dl.LedgerError, match="UNSUPPORTED_WINDOW_KIND"):
        dl.parse_journal_export(base, dl.ISSUE_DEBT)
    base["window"] = {"kind": "full", "archives": "not-a-list"}
    with pytest.raises(dl.LedgerError, match="UNSUPPORTED_WINDOW_KIND"):
        dl.parse_journal_export(base, dl.ISSUE_DEBT)


def test_stray_deep_window_is_not_a_coverage_declaration():
    """A stray ``window`` nested past ``data`` (e.g. UI pagination state) is not
    the producer's coverage declaration. Reading it (key-by-key walk) would
    treat a condensed tail as a FULL export and rebuild state from a fragment;
    the documented paths are the root and ``data`` only."""
    observation = dl.parse_observation(issue_obs(state_class="closed"), dl.ISSUE_DEBT)
    stray = journal(dl.ISSUE_DEBT, [observation])
    del stray["window"]
    stray["data"] = {
        "intercom": {
            "messages": [],
            # deep stray: pagination metadata that merely shares the key name
            "window": {"kind": "full", "archives": []},
        },
    }
    window, records, rejections = dl.parse_journal_export(stray, dl.ISSUE_DEBT)
    assert window["kind"] == "incremental"  # no declaration read: fail-closed tail
    assert window["archives"] == []
    assert len(records) == 1 and rejections == []  # root journal still parsed


def test_stray_deep_format_is_ignored_but_a_declared_format_is_enforced():
    observation = dl.parse_observation(issue_obs(state_class="closed"), dl.ISSUE_DEBT)
    base = journal(dl.ISSUE_DEBT, [observation])
    base["data"] = {"intercom": {"messages": [], "format": "yaml"}}
    window, _, _ = dl.parse_journal_export(base, dl.ISSUE_DEBT)  # stray ignored
    assert window["kind"] == base["window"]["kind"]
    declared = journal(dl.ISSUE_DEBT, [observation])
    declared["data"] = {"format": "yaml"}  # DOCUMENTED path: enforced
    with pytest.raises(dl.LedgerError, match="UNSUPPORTED_EXPORT_FORMAT"):
        dl.parse_journal_export(declared, dl.ISSUE_DEBT)


def test_cli_malformed_fields_json_is_a_controlled_error(tmp_path, capsys):
    for bad in ("{not json", "[1, 2]", '"a string"'):
        exit_code = dl.main([
            "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#1",
            "--actor", "ai-01", "--evidence", "e", "--fields-json", bad,
            "--state-dir", str(tmp_path),
        ])
        assert exit_code == 1
        assert "INVALID_JSON" in capsys.readouterr().err


def test_cli_append_json_descriptor_and_spool_out_dir(tmp_path, capsys):
    exit_code = dl.main([
        "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#15545",
        "--actor", "myia-po-2025:CoursIA-2",
        "--observed-at", "2026-09-17T19:00:00Z", "--evidence", "gh issue view 15545",
        "--fields-json", json.dumps({"state_class": "open-blocked", "eat_hours": 4.0}),
        "--json", "--out-dir", str(tmp_path / "spool"),
    ])
    captured = capsys.readouterr()
    assert exit_code == 0
    descriptor = json.loads(captured.out)
    assert descriptor["workspace"] == "CoursIA-issue-debt-ledger"
    assert descriptor["mcp_call"].startswith('roosync_dashboard(action:"append"')
    spooled = list((tmp_path / "spool").glob("*.json"))
    assert len(spooled) == 1
    assert json.loads(spooled[0].read_text(encoding="utf-8").removeprefix(dl.ENVELOPE_PREFIX))[
        "observation_id"
    ] == descriptor["observation_id"]


def test_cli_spool_status_counts_append_and_ignores_superseded(tmp_path, capsys):
    spool = tmp_path / "spool"
    for ledger, entity, fields, stamp in (
        (dl.ISSUE_DEBT, "jsboige/CoursIA#15545", '{"state_class":"open-blocked"}', "2026-09-17T19:00:00Z"),
        (dl.ISSUE_DEBT, "jsboige/CoursIA#15546", '{"state_class":"closed"}', "2026-09-17T18:00:00Z"),
        (dl.GPU_RESERVATION, "myia-po-2023#gpu1", '{"state":"released"}', "2026-09-17T17:00:00Z"),
    ):
        assert dl.main([
            "append", "--ledger", ledger, "--entity", entity,
            "--observed-at", stamp, "--evidence", "test", "--fields-json", fields,
            "--out-dir", str(spool),
        ]) == 0
    capsys.readouterr()
    observations = list(spool.glob("*.json"))
    assert len(observations) == 3
    (spool / ".superseded-old.json").write_text(observations[0].read_text(encoding="utf-8"), encoding="utf-8")
    observations[0].rename(spool / "arbitrary-filename.json")
    assert dl.main(["spool", "--status", "--out-dir", str(spool)]) == 0
    output = capsys.readouterr().out
    assert "issue-debt: pending=2 oldest_observed_at=2026-09-17T18:00:00Z" in output
    assert "gpu-reservation: pending=1 oldest_observed_at=2026-09-17T17:00:00Z" in output


def test_cli_spool_status_empty_and_mtime_fallback(tmp_path, capsys):
    spool = tmp_path / "empty-spool"
    assert dl.main(["spool", "--status", "--out-dir", str(spool)]) == 0
    assert capsys.readouterr().out.count("pending=0 oldest_observed_at=-") == len(dl.LEDGERS)
    spool.mkdir()
    observation = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    observation.pop("observed_at")
    path = spool / "independent-name.json"
    path.write_text(dl.envelope_line(observation), encoding="utf-8")
    assert dl.main(["spool", "--status", "--out-dir", str(spool)]) == 0
    assert "issue-debt: pending=1 oldest_observed_at=" in capsys.readouterr().out


def test_cli_spool_status_reads_default_init_tree(tmp_path, capsys):
    state_dir = tmp_path / "state"
    assert dl.main(["init", "--state-dir", str(state_dir), "--apply", FROZEN]) == 0
    capsys.readouterr()
    assert dl.main([
        "append", "--ledger", dl.ISSUE_DEBT, "--entity", "jsboige/CoursIA#15545",
        "--observed-at", "2026-09-17T19:00:00Z", "--evidence", "test",
        "--fields-json", '{"state_class":"open-blocked"}',
        "--state-dir", str(state_dir),
        "--out-dir", str(state_dir / dl.ISSUE_DEBT / "spool"),
    ]) == 0
    capsys.readouterr()
    assert dl.main(["spool", "--status", "--state-dir", str(state_dir)]) == 0
    output = capsys.readouterr().out
    assert "issue-debt: pending=1 oldest_observed_at=2026-09-17T19:00:00Z" in output

def test_cli_spool_status_refuses_uninitialised_state_dir(tmp_path, capsys):
    """Mirror of ``_cli_append``: a state-dir that has not been ``init``-ed has
    no per-ledger spool, and ``spool --status`` must refuse rather than silently
    report ``pending=0``. Otherwise a typo'd ``--state-dir`` (or any directory the
    agent has never built) yields a false-empty and a real, full spool elsewhere
    is declared empty. See #18006, suite de #17940."""
    state_dir = tmp_path / "fresh"
    state_dir.mkdir()
    assert state_dir.is_dir() and not any(state_dir.iterdir())
    exit_code = dl.main(["spool", "--status", "--state-dir", str(state_dir)])
    captured = capsys.readouterr()
    assert exit_code == 1
    assert "UNINITIALISED_STATE_DIR" in captured.err
    assert "init --apply" in captured.err
    assert "pending=0" not in captured.out


def test_cli_spool_status_refuses_missing_state_dir(tmp_path, capsys):
    """A typo'd ``--state-dir`` that does not even exist on disk must also be
    refused rather than silently report ``pending=0``. This is the most
    concrete repro of the #18006 trap."""
    state_dir = tmp_path / "does-not-exist"
    assert not state_dir.exists()
    exit_code = dl.main(["spool", "--status", "--state-dir", str(state_dir)])
    captured = capsys.readouterr()
    assert exit_code == 1
    assert "UNINITIALISED_STATE_DIR" in captured.err
    assert "pending=0" not in captured.out


def test_cli_spool_status_out_dir_still_tolerates_missing_dir(tmp_path, capsys):
    """``--out-dir`` is an explicit, caller-named spool dir -- a missing dir
    means ``nothing pending here``, and that still returns 0 (acceptance #2 of
    #18006). The refuse path is reserved for the default state-dir flow."""
    spool = tmp_path / "empty-spool"
    assert not spool.exists()
    assert dl.main(["spool", "--status", "--out-dir", str(spool)]) == 0
    output = capsys.readouterr().out
    assert output.count("pending=0 oldest_observed_at=-") == len(dl.LEDGERS)

    assert "gpu-reservation: pending=0 oldest_observed_at=-" in output


def test_cli_spool_status_refuses_malformed_envelope(tmp_path, capsys):
    """Attente changée volontairement : le mauvais fichier n'abandonne plus le lot.

    Le refus global ``INVALID_SPOOL`` était le défaut #22456. Le CLI affiche
    maintenant les comptes des enveloppes saines, nomme le fichier illisible et
    continue de refuser (exit 1) pour ne jamais certifier un spool propre.
    """
    spool = tmp_path / "spool"
    spool.mkdir()
    good = dl.parse_observation(issue_obs(state_class="open-blocked"), dl.ISSUE_DEBT)
    dl.spool_observation(spool, good)
    bad = spool / "bad.json"
    bad.write_text("[OBS] []", encoding="utf-8")

    assert dl.main(["spool", "--status", "--out-dir", str(spool)]) == 1
    captured = capsys.readouterr()
    assert "issue-debt: pending=1 oldest_observed_at=2026-09-17T19:00:00Z" in captured.out
    assert "gpu-reservation: pending=0 oldest_observed_at=-" in captured.out
    assert "UNREADABLE_SPOOL" in captured.err
    assert str(bad) in captured.err
    assert "content JSON is not an object" in captured.err


def test_cli_reduce_writes_snapshot_summary_and_status(tmp_path, capsys):
    events = tmp_path / "events.json"
    events.write_text(
        json.dumps(journal(dl.ISSUE_DEBT, [
            issue_obs(issue=1, state_class="open-blocked", eat_hours=4.0,
                      closeability="closeable-after-followup",
                      followup={"kind": "issue", "repo": "jsboige/CoursIA", "number": 16100}),
            issue_obs(issue=2, state_class="closed"),
        ])),
        encoding="utf-8",
    )
    state_dir = tmp_path / "state"
    assert dl.main(["init", "--state-dir", str(state_dir), "--apply", FROZEN]) == 0
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), FROZEN]) == 0
    snapshots = state_dir / dl.ISSUE_DEBT / "snapshots"
    snapshot = json.loads((snapshots / "snapshot.json").read_text(encoding="utf-8"))
    summary = json.loads((snapshots / "summary.json").read_text(encoding="utf-8"))
    status = (snapshots / "status.md").read_text(encoding="utf-8")
    assert snapshot["schema"] == dl.SNAPSHOT_SCHEMA
    assert snapshot["workspace"] == "CoursIA-issue-debt-ledger"
    assert snapshot["checkpoint"]["events"]["consumed_total"] == 2
    assert summary["eat_hours"]["total"] == 4.0
    assert summary["followups"]["issue"] == 1
    assert status.startswith("[LEDGER] issue-debt")
    assert "WROTE 2 row(s)" in capsys.readouterr().out

    # A second cycle re-reads the snapshot as its checkpoint (auto-detected).
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), FROZEN]) == 0
    again = json.loads((snapshots / "snapshot.json").read_text(encoding="utf-8"))
    assert again["rows"] == snapshot["rows"]
    assert again["checkpoint"]["events"]["replayed"] == 2


def test_cli_reduce_dry_run_writes_nothing(tmp_path):
    events = tmp_path / "events.json"
    events.write_text(json.dumps(journal(dl.ISSUE_DEBT, [issue_obs(state_class="closed")])),
                      encoding="utf-8")
    state_dir = tmp_path / "state"
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), "--dry-run", FROZEN]) == 0
    assert not state_dir.exists()


def test_cli_reduce_fail_on_rejections(tmp_path):
    # Built by hand, not through `journal()`: the helper validates, and the whole
    # point of this case is an observation the reducer must REFUSE.
    bad = dict(issue_obs(state_class="not-a-state"))
    events = tmp_path / "events.json"
    events.write_text(
        json.dumps({
            "schema": dl.EXPORT_SCHEMA,
            "ledger": dl.ISSUE_DEBT,
            "window": {"kind": "full"},
            "messages": [{"messageId": "m", "author": "ai-01",
                          "createdAt": "2026-09-17T19:00:00Z",
                          "content": dl.canonical_json(bad)}],
        }),
        encoding="utf-8",
    )
    state_dir = tmp_path / "state"
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), "--fail-on-rejections", FROZEN]) == 1
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(state_dir), FROZEN]) == 0


def test_cli_reduce_without_events_on_an_incremental_journal_is_a_fatal_error(tmp_path, capsys):
    exit_code = dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--state-dir", str(tmp_path)])
    assert exit_code == 1
    assert "MISSING_INPUT" in capsys.readouterr().err


def test_cli_window_full_allows_a_cold_start(tmp_path):
    """Bootstrap: the very first reduce declares the export complete on purpose."""
    export = journal(dl.ISSUE_DEBT, [issue_obs(state_class="open-blocked")])
    del export["window"]
    events = tmp_path / "events.json"
    events.write_text(json.dumps(export), encoding="utf-8")
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(tmp_path / "state"), FROZEN]) == 1
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(tmp_path / "state"), "--window-full", FROZEN]) == 0
    snapshot = json.loads(
        (tmp_path / "state" / dl.ISSUE_DEBT / "snapshots" / "snapshot.json").read_text(
            encoding="utf-8"
        )
    )
    assert snapshot["checkpoint"]["window"]["kind"] == "full"


def test_cli_reduce_stdout_writes_nothing(tmp_path, capsys):
    events = tmp_path / "events.json"
    events.write_text(json.dumps(journal(dl.ISSUE_DEBT, [issue_obs(state_class="closed")])),
                      encoding="utf-8")
    assert dl.main(["reduce", "--ledger", dl.ISSUE_DEBT, "--events", str(events),
                    "--state-dir", str(tmp_path / "state"), "--stdout", FROZEN]) == 0
    captured = capsys.readouterr()
    assert json.loads(captured.out.split("[LEDGER]")[0])["ledger"] == dl.ISSUE_DEBT
    assert not (tmp_path / "state").exists()


def test_cli_append_from_observation_file(tmp_path, capsys):
    """``--observation-file`` round-trips a prebuilt observation through the CLI
    and writes it to the state-dir spool (after init). Without init the CLI
    refuses with UNINITIALISED_STATE_DIR (see #17927)."""
    state_dir = tmp_path / "state"
    assert dl.main(["init", "--state-dir", str(state_dir), "--ledger", dl.ISSUE_DEBT,
                    "--apply"]) == 0
    observation = dl.parse_observation(
        issue_obs(state_class="open-actionable", eat_hours=1.0), dl.ISSUE_DEBT
    )
    path = tmp_path / "obs.json"
    path.write_text(json.dumps(observation), encoding="utf-8")
    capsys.readouterr()  # discard init's stdout/stderr so we read the append alone
    assert dl.main(["append", "--ledger", dl.ISSUE_DEBT, "--observation-file", str(path),
                    "--state-dir", str(state_dir)]) == 0
    line = capsys.readouterr().out.splitlines()[0]
    assert json.loads(line.removeprefix(dl.ENVELOPE_PREFIX))["observation_id"] == (
        observation["observation_id"]
    )
# --- gpu-reservation: the second kind, keyed on the device -------------------
#
# The device ledger shares the reducer, so what is pinned here is what the
# DECLARATION buys: its own entity shape (a hold is not an issue), its own field
# kinds (a lane is not free text, a deadline is on the same clock as
# ``observed_at``), its own terminal value, and a summary that answers the only
# question a CPU lane has -- which devices are held, and by whom.


def gpu_obs(
    machine: str = "myia-po-2023",
    gpu_index: int = 1,
    *,
    actor: str = "myia-po-2023:CoursIA",
    observed_at: str = "2026-09-17T19:00:00Z",
    confidence: str = "high",
    evidence: str = "nvidia-smi + run 35834006364",
    **fields,
) -> dict:
    return {
        "schema": dl.OBSERVATION_SCHEMA,
        "ledger": dl.GPU_RESERVATION,
        "actor": actor,
        "observed_at": observed_at,
        "confidence": confidence,
        "evidence": evidence,
        "entity": {"machine": machine, "gpu_index": gpu_index},
        "fields": dict(fields),
    }


def held(**overrides) -> dict:
    fields = {
        "state": "held",
        "holder": "myia-po-2023:CoursIA",
        "workload": "PPO walk-forward",
        "started_at": "2026-09-17T18:00:00+00:00",
        "expected_end": "2026-09-17T22:00:00Z",
        "issue": "jsboige/CoursIA#16737",
    }
    fields.update(overrides)
    return gpu_obs(**fields)


def test_gpu_row_key_is_the_device_not_a_repo():
    """The row identity is ``<machine>#gpu<n>``: sharing issue-debt's key would
    merge two machines' holds on the same index into one row."""
    observation = dl.parse_observation(held(), dl.GPU_RESERVATION)
    assert observation["entity"] == {"machine": "myia-po-2023", "gpu_index": 1}
    assert dl.entity_key(observation["entity"]) == "myia-po-2023#gpu1"
    other = dl.parse_observation(held(machine="myia-ai-01"), dl.GPU_RESERVATION)
    assert dl.entity_key(other["entity"]) == "myia-ai-01#gpu1"


def test_gpu_index_zero_is_valid_and_negative_is_refused():
    """Device indices are 0-based: refusing 0 would refuse the first card."""
    zero = dl.parse_observation(held(gpu_index=0), dl.GPU_RESERVATION)
    assert dl.entity_key(zero["entity"]) == "myia-po-2023#gpu0"
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(held(gpu_index=-1), dl.GPU_RESERVATION)
    assert excinfo.value.reason == "entity_mismatch"


def test_gpu_entity_refuses_an_issue_shaped_key():
    """An issue entity on the device ledger is a producer wiring the wrong kind:
    it must be rejected, never silently reduced to a phantom hold."""
    raw = held()
    raw["entity"] = {"repo": "jsboige/CoursIA", "issue": 16737}
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(raw, dl.GPU_RESERVATION)
    assert excinfo.value.reason == "entity_mismatch"
    assert "repo" in excinfo.value.detail and "issue" in excinfo.value.detail


def test_gpu_timestamps_normalise_to_the_ledger_clock():
    """A hold reads on the same clock as ``observed_at``: an offset stamp is
    normalised, a naive one is refused (it would read local time as UTC)."""
    observation = dl.parse_observation(held(), dl.GPU_RESERVATION)
    assert observation["fields"]["started_at"] == "2026-09-17T18:00:00Z"
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(held(expected_end="2026-09-17T22:00:00"), dl.GPU_RESERVATION)
    assert excinfo.value.reason == "naive_timestamp"


def test_gpu_holder_must_be_a_lane_and_issue_a_reference():
    """``holder`` is a lane, ``issue`` is ``owner/repo#N``: free text in either
    would make the occupancy unreadable by the lane that has to claim next."""
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(held(holder="myia po 2023"), dl.GPU_RESERVATION)
    assert excinfo.value.reason == "invalid_field_value"
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(held(issue="16737"), dl.GPU_RESERVATION)
    assert excinfo.value.reason == "invalid_field_value"


def test_gpu_released_is_terminal():
    """``released`` retires the row exactly as ``closed`` does for an issue: what
    the ledger reports is the current holder, not the history of the device."""
    live = reduce_it(dl.GPU_RESERVATION, [held()])
    assert row_of(live, "myia-po-2023#gpu1")["historical"] is False
    released = reduce_it(dl.GPU_RESERVATION, [held(state="released")])
    assert row_of(released, "myia-po-2023#gpu1")["historical"] is True
    assert released.summary["rows"] == {
        "total": 1, "live": 0, "historical": 1, "incomplete": 0, "stale": 0
    }


def test_gpu_summary_answers_occupancy_per_machine():
    """The summary is read by a lane deciding whether to claim: it carries the
    per-machine hold counts, the holders, and the holds whose state is stale."""
    result = reduce_it(
        dl.GPU_RESERVATION,
        [
            held(gpu_index=0, machine="myia-ai-01"),
            held(gpu_index=1, machine="myia-ai-01", holder="myia-ai-01:CoursIA"),
            held(gpu_index=2, machine="myia-po-2027", state="stale"),
        ],
    )
    summary = result.summary
    assert summary["state"] == {"held": 2, "stale": 1}
    assert summary["held_by_machine"] == {"myia-ai-01": 2}
    assert summary["holders"] == ["myia-ai-01:CoursIA", "myia-po-2023:CoursIA"]
    assert summary["stale_holds"] == ["myia-po-2027#gpu2"]


def test_gpu_status_text_names_the_holds():
    result = reduce_it(dl.GPU_RESERVATION, [held()])
    text = result.status_text
    assert "[LEDGER] gpu-reservation" in text
    assert "held_by_machine: myia-po-2023 1" in text
    assert "myia-po-2023#gpu1 held holder myia-po-2023:CoursIA" in text


def test_a_gpu_observation_never_reduces_into_the_issue_journal():
    """The kinds never cross: a journal declaring issue-debt rejects a device
    observation with its reason instead of folding it as a phantom issue."""
    # ``journal`` parses under the target ledger, so the cross-kind envelope is
    # built by hand: the point is what the REDUCER does with it.
    normalized = dl.parse_observation(held(), dl.GPU_RESERVATION)
    # Fenetre declaree "full" : l'export synthetique contient tout le journal,
    # et le contrat archive-aware (absent = incremental fail-closed) ne doit pas
    # court-circuiter le rejet cross-kind que ce test mesure.
    export = {
        "schema": dl.EXPORT_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "window": {"kind": "full"},
        "messages": [
            {
                "messageId": "msg-0",
                "author": normalized["actor"],
                "createdAt": normalized["observed_at"],
                "content": dl.envelope_line(normalized),
            }
        ],
    }
    result = dl.reduce_ledger(ledger=dl.ISSUE_DEBT, export=export, now=NOW)
    assert result.summary["rows"]["total"] == 0
    assert [item["reason"] for item in result.snapshot["rejections"]] == ["ledger_mismatch"]


def test_schema_document_declares_each_kind_with_its_own_shape():
    """The generated contract is what a producer reads: a kind listed with another
    kind's fields (or row key) would document a shape the reducer refuses."""
    doc = dl.schema_document()
    gpu = doc["ledgers"][dl.GPU_RESERVATION]
    assert gpu["entity_keys"] == ["machine", "gpu_index"]
    assert gpu["row_key"] == "<machine>#gpu<n>"
    assert gpu["terminal_values"] == {"state": ["released"]}
    names = {field["name"] for field in gpu["fields"]}
    # 30/12 (PR #36052) : deux champs de MARGE ont ete declares -- la marge
    # VRAM mesuree et le verdict de la porte de RAM, publies par la machine
    # qui porte la carte. Sans eux, l'ecriture est refusee (`unknown_field`)
    # et le plan de dispatch ne peut jamais voir la marge.
    assert names == {
        "state", "holder", "workload", "started_at", "expected_end", "issue",
        "vram_free_gib", "ram_level",
    }
    kinds = {field["name"]: field["kind"] for field in gpu["fields"]}
    assert kinds["vram_free_gib"] == "decimal"
    assert kinds["ram_level"] == "enum"
    assert {field["name"]: field["values"] for field in gpu["fields"]}["ram_level"] == [
        "VERT", "ORANGE", "ROUGE", "NON_MESURE",
    ]
    issue_names = {field["name"] for field in doc["ledgers"][dl.ISSUE_DEBT]["fields"]}
    assert "eat_hours" in issue_names and "eat_hours" not in names


def test_cli_append_parses_the_device_entity(tmp_path, capsys):
    assert dl.main(["append", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
                    "--fields-json", '{"state": "held", "holder": "myia-po-2023:CoursIA"}',
                    "--state-dir", str(tmp_path), "--dry-run"]) == 0
    line = capsys.readouterr().out.splitlines()[0]
    envelope = json.loads(line.removeprefix(dl.ENVELOPE_PREFIX))
    assert envelope["entity"] == {"machine": "myia-po-2023", "gpu_index": 1}
    assert dl.entity_key(envelope["entity"]) == "myia-po-2023#gpu1"


def test_cli_append_refuses_an_issue_entity_on_the_device_ledger(capsys):
    """The CLI reports the refusal (exit 1) instead of tracebacking out of an
    organ the fleet runs on a cron."""
    assert dl.main(["append", "--ledger", dl.GPU_RESERVATION, "--entity", "jsboige/CoursIA#16737",
                    "--fields-json", '{"state": "held"}']) == 1
    assert "INVALID_ENTITY" in capsys.readouterr().err


# --- gpu-reservation check_pending ------------------------------------------------


def _make_gpu_record(machine, gpu_index, observed_at, fields, observation_id="obs-test"):
    return dl.Record(
        entity={"machine": machine, "gpu_index": gpu_index},
        key=f"{machine}#gpu{gpu_index}",
        actor=fields.get("holder", "test-actor"),
        observed_at=dl.parse_utc_timestamp(observed_at),
        confidence="high",
        evidence="manual append",
        observation_id=observation_id,
        message_id=None,
        source="test",
        fields=dict(fields),
    )


def test_evaluate_gpu_pending_no_records_returns_no_obs():
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    verdict, reason = dl.evaluate_gpu_pending([], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "NO_OBS"
    assert "myia-ai-01" in reason and "gpu2" in reason


def test_evaluate_gpu_pending_released_record():
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    rec = _make_gpu_record(
        "myia-ai-01", 2, "2026-10-08T11:00:00Z",
        {"state": "released", "holder": "myia-ai-01:CoursIA-2"},
    )
    verdict, reason = dl.evaluate_gpu_pending([rec], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "RELEASED"
    assert "released" in reason


def test_evaluate_gpu_pending_held_by_other_lane_returns_hold():
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    rec = _make_gpu_record(
        "myia-ai-01", 2, "2026-10-08T11:00:00Z",
        {"state": "held", "holder": "myia-po-2025:CoursIA-2",
         "started_at": "2026-10-08T10:00:00Z",
         "expected_end": "2026-10-08T14:00:00Z"},
    )
    verdict, reason = dl.evaluate_gpu_pending([rec], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "HOLD"
    assert "myia-po-2025:CoursIA-2" in reason


def test_evaluate_gpu_pending_held_by_us_in_window_returns_ok_to_run():
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    rec = _make_gpu_record(
        "myia-ai-01", 2, "2026-10-08T10:00:00Z",
        {"state": "held", "holder": "myia-ai-01:CoursIA-2",
         "started_at": "2026-10-08T10:00:00Z",
         "expected_end": "2026-10-08T14:00:00Z"},
    )
    verdict, reason = dl.evaluate_gpu_pending([rec], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "OK_TO_RUN"
    assert "myia-ai-01:CoursIA-2" in reason


def test_evaluate_gpu_pending_held_past_expected_end_returns_stale():
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    rec = _make_gpu_record(
        "myia-ai-01", 2, "2026-10-08T11:00:00Z",
        {"state": "held", "holder": "myia-ai-01:CoursIA-2",
         "started_at": "2026-10-08T08:00:00Z",
         "expected_end": "2026-10-08T10:00:00Z"},
    )
    verdict, reason = dl.evaluate_gpu_pending([rec], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "STALE"
    assert "expected_end" in reason


def test_evaluate_gpu_pending_without_my_lane_never_ok_to_run():
    """Sans lane appelante, un held DANS sa fenetre est HOLD (contrat de la
    docstring), jamais OK_TO_RUN -- PR #22755, finding Hermes 1.

    L'ancien predicat exigeait `my_lane is not None` pour refuser : avec
    `my_lane=None`, il tombait sur les controles de fenetre et rendait
    OK_TO_RUN au premier venu.
    """
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    rec = _make_gpu_record(
        "myia-ai-01", 2, "2026-10-08T11:00:00Z",
        {"state": "held", "holder": "myia-ai-01:CoursIA",
         "started_at": "2026-10-08T10:00:00Z",
         "expected_end": "2026-10-08T14:00:00Z"},
    )
    verdict, reason = dl.evaluate_gpu_pending([rec], entity, now, None)
    assert verdict == "HOLD", (verdict, reason)
    assert "myia-ai-01:CoursIA" in reason


def test_evaluate_gpu_pending_held_without_holder_is_hold_for_everyone():
    """Un held SANS holder ne prouve la propriete de personne : HOLD, meme
    pour une lane nommee (seul le tenant nomme recoit OK_TO_RUN)."""
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    rec = _make_gpu_record(
        "myia-ai-01", 2, "2026-10-08T11:00:00Z",
        {"state": "held",
         "started_at": "2026-10-08T10:00:00Z",
         "expected_end": "2026-10-08T14:00:00Z"},
    )
    verdict, _ = dl.evaluate_gpu_pending([rec], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "HOLD"


def test_evaluate_gpu_pending_filters_to_matching_entity():
    """Records for a different GPU do not influence the verdict for the asked GPU."""
    entity = {"machine": "myia-ai-01", "gpu_index": 2}
    now = datetime(2026, 10, 8, 12, 0, 0, tzinfo=timezone.utc)
    other = _make_gpu_record(
        "myia-ai-01", 1, "2026-10-08T11:00:00Z",
        {"state": "held", "holder": "myia-po-2025:CoursIA-2"},
        observation_id="obs-other",
    )
    verdict, _ = dl.evaluate_gpu_pending([other], entity, now, "myia-ai-01:CoursIA-2")
    assert verdict == "NO_OBS"


def test_cli_check_pending_no_snapshot(tmp_path, capsys):
    # --source local : le comportement HISTORIQUE pinné ici (no snapshot ->
    # NO_OBS, exit 0) ; le defaut --source auto est, lui, fail-closed (UNREADABLE
    # quand git et le cache manquent tous les deux) et a ses propres tests.
    assert dl.main(["check_pending", "--ledger", dl.GPU_RESERVATION,
                    "--entity", "myia-ai-01#gpu2",
                    "--state-dir", str(tmp_path), "--source", "local"]) == 0
    out = capsys.readouterr().out.strip()
    assert "NO_OBS" in out
    assert "myia-ai-01#gpu2" in out


def test_cli_check_pending_json_output(tmp_path, capsys):
    assert dl.main(["check_pending", "--ledger", dl.GPU_RESERVATION,
                    "--entity", "myia-ai-01#gpu2",
                    "--state-dir", str(tmp_path), "--source", "local", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out.strip())
    assert payload["verdict"] == "NO_OBS"
    assert payload["entity"] == "myia-ai-01#gpu2"


def test_cli_check_pending_refuses_other_ledger():
    assert dl.main(["check_pending", "--ledger", dl.ISSUE_DEBT,
                    "--entity", "jsboige/CoursIA#16737"]) == 2


def _write_gpu_snapshot(state_dir, *, state, holder, started_at, expected_end):
    """Une row de snapshot, avec sa provenance -- la forme que `reduce` ecrit.

    Les tests ci-dessus passent leurs enregistrements a la main a
    `evaluate_gpu_pending` : ils n'exercaient donc JAMAIS le chemin qui part
    d'un snapshot sur disque, et c'est exactement la ou le defaut #20077
    vivait.
    """
    snap = state_dir / dl.GPU_RESERVATION / "snapshots"
    snap.mkdir(parents=True, exist_ok=True)
    fields = {
        "state": state,
        "holder": holder,
        "started_at": started_at,
        "expected_end": expected_end,
    }
    provenance = {
        name: {
            "value": value,
            "observed_at": "2026-10-09T10:05:00Z",
            "actor": holder,
            "confidence": "high",
            "evidence": "manual append",
            "observation_id": "obs-20077",
            "source": "journal",
        }
        for name, value in fields.items()
    }
    (snap / "snapshot.json").write_text(json.dumps({
        "schema": "debt-ledger-snapshot/v1",
        "ledger": dl.GPU_RESERVATION,
        "rows": [{
            "key": "myia-ai-01#gpu2",
            "ledger": dl.GPU_RESERVATION,
            "entity": {"machine": "myia-ai-01", "gpu_index": 2},
            "historical": False,
            "fields": fields,
            "provenance": provenance,
            # `history` est ce que `records_from_snapshot` parcourt : sans lui,
            # ce helper ne reproduirait pas la forme reelle et le controle
            # positif rougirait pour une AUTRE raison (aucun enregistrement)
            # que le defaut mesure (un enregistrement par champ).
            "history": {name: [entry] for name, entry in provenance.items()},
        }],
    }), encoding="utf-8")
    return snap / "snapshot.json"


def test_record_views_from_snapshot_carries_the_whole_row(tmp_path):
    """Un enregistrement par row, avec TOUS les champs -- pas un par champ.

    `records_from_snapshot` emet un enregistrement par (champ, entree) ; un
    verdict en lit plusieurs sur UN enregistrement. Le melange des deux est le
    defaut #20077.
    """
    _write_gpu_snapshot(tmp_path, state="held", holder="myia-po-2025:CoursIA-2",
                        started_at="2026-10-09T06:00:00Z",
                        expected_end="2026-10-09T18:00:00Z")
    snapshot = json.loads(
        (tmp_path / dl.GPU_RESERVATION / "snapshots" / "snapshot.json").read_text(encoding="utf-8"))
    views = dl.record_views_from_snapshot(snapshot, dl.GPU_RESERVATION)
    assert len(views) == 1, "une row -> un enregistrement"
    assert views[0].fields["state"] == "held"
    assert views[0].fields["holder"] == "myia-po-2025:CoursIA-2"
    assert views[0].observed_at == dl.parse_utc_timestamp("2026-10-09T10:05:00Z")


def test_cli_check_pending_hold_for_a_foreign_lane(tmp_path, capsys):
    """Le gate REFUSE une lane qui n'est pas le holder (#20077, controle positif).

    Avant le correctif, cette commande rendait `OK_TO_RUN` : `holder` etait lu
    sur un enregistrement qui ne portait que `state`.
    """
    _write_gpu_snapshot(tmp_path, state="held", holder="myia-po-2025:CoursIA-2",
                        started_at="2026-10-09T06:00:00Z",
                        expected_end="2026-10-09T18:00:00Z")
    # `--source local` : ce controle porte sur le repli depuis le SNAPSHOT
    # (#20077). Sans la source explicite, le defaut `auto` tente git sur le
    # depot qui porte ce script, et le verdict dependrait du clone qui execute
    # la suite (remote joignable ou non, branche publiee ou non).
    rc = dl.main(["check_pending", "--ledger", dl.GPU_RESERVATION,
                  "--entity", "myia-ai-01#gpu2", "--state-dir", str(tmp_path),
                  "--source", "local",
                  "--my-lane", "myia-ai-01:CoursIA-2",
                  "--now", "2026-10-09T12:00:00Z", "--json"])
    assert rc == 1, "une lane etrangere doit etre refusee"
    payload = json.loads(capsys.readouterr().out.strip())
    assert payload["verdict"] == "HOLD"
    assert "myia-po-2025:CoursIA-2" in payload["reason"]


def test_cli_check_pending_ok_for_the_holder(tmp_path, capsys):
    """... et il laisse passer le holder dans sa fenetre (controle negatif).

    Un correctif qui rendrait `HOLD` partout serait pire que le defaut.
    """
    _write_gpu_snapshot(tmp_path, state="held", holder="myia-po-2025:CoursIA-2",
                        started_at="2026-10-09T10:05:00Z",
                        expected_end="2026-10-09T18:00:00Z")
    rc = dl.main(["check_pending", "--ledger", dl.GPU_RESERVATION,
                  "--entity", "myia-ai-01#gpu2", "--state-dir", str(tmp_path),
                  "--source", "local",
                  "--my-lane", "myia-po-2025:CoursIA-2",
                  "--now", "2026-10-09T12:00:00Z", "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out.strip())
    assert payload["verdict"] == "OK_TO_RUN"


def test_cli_check_pending_stale_past_expected_end(tmp_path, capsys):
    """La fenetre est lue sur le MEME enregistrement que le holder (#20077).

    Avec des enregistrements par champ, `expected_end` etait lui aussi `None` :
    ni `HOLD` de propriete ni `STALE` ne pouvaient se declencher.
    """
    _write_gpu_snapshot(tmp_path, state="held", holder="myia-ai-01:CoursIA-2",
                        started_at="2026-10-09T06:00:00Z",
                        expected_end="2026-10-09T10:00:00Z")
    rc = dl.main(["check_pending", "--ledger", dl.GPU_RESERVATION,
                  "--entity", "myia-ai-01#gpu2", "--state-dir", str(tmp_path),
                  "--source", "local",
                  "--my-lane", "myia-ai-01:CoursIA-2",
                  "--now", "2026-10-09T12:00:00Z", "--json"])
    assert rc == 2
    payload = json.loads(capsys.readouterr().out.strip())
    assert payload["verdict"] == "STALE"

# --- #21580: the machine name is canonical, not free text ---------------------
#
# The machine part of a reservation key was free text: "ai-01#gpu2" and
# "myia-ai-01#gpu2" were two rows that never locked against each other, and the
# lock is the whole point of a GPU reservation. Canonicalisation happens at
# PARSING (so every writer gets it), the row identity follows the canonical
# name, and the observations stamped BEFORE the change keep their digest --
# they are re-keyed, not discarded.


def test_gpu_machine_name_is_canonicalised_at_parsing():
    """One spelling of a machine, one row: the alias is resolved when the
    observation is parsed, so the identity never depends on the writer."""
    aliased = dl.parse_observation(held(machine="ai-01", gpu_index=2), dl.GPU_RESERVATION)
    canonical = dl.parse_observation(
        held(machine="myia-ai-01", gpu_index=2), dl.GPU_RESERVATION
    )
    assert aliased["entity"] == {"machine": "myia-ai-01", "gpu_index": 2}
    assert dl.entity_key(aliased["entity"]) == dl.entity_key(canonical["entity"])
    assert dl.entity_key(aliased["entity"]) == "myia-ai-01#gpu2"


def test_gpu_machine_alias_is_case_and_spacing_insensitive():
    """A copy-paste with a trailing space or a capital A is the same machine:
    the spelling is not a key."""
    for spelling in ("AI-01", " ai-01 ", "Ai-01"):
        observation = dl.parse_observation(
            held(machine=spelling, gpu_index=2), dl.GPU_RESERVATION
        )
        assert observation["entity"]["machine"] == "myia-ai-01"


def test_gpu_machine_outside_the_roster_is_refused():
    """A machine that is not in the roster is a typo, not a new row: it must be
    refused explicitly, never accepted as a free-text name."""
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(held(machine="gpu-box-99"), dl.GPU_RESERVATION)
    assert excinfo.value.reason == "entity_mismatch"
    assert "myia-ai-01" in excinfo.value.detail


def test_gpu_observation_stamped_before_canonicalisation_is_kept(monkeypatch):
    """An observation posted before the change carries the digest of its RAW
    entity. It is not a tampered journal: it must be accepted, re-keyed on the
    canonical name, and NOT counted as a rejection."""
    monkeypatch.setattr(dl, "canonical_machine", lambda raw: raw.strip().lower())
    legacy = dl.parse_observation(held(machine="ai-01", gpu_index=2), dl.GPU_RESERVATION)
    monkeypatch.undo()

    stamped = dict(held(machine="ai-01", gpu_index=2))
    stamped["observation_id"] = legacy["observation_id"]
    accepted = dl.parse_observation(stamped, dl.GPU_RESERVATION)

    assert accepted["entity"] == {"machine": "myia-ai-01", "gpu_index": 2}
    assert accepted["observation_id"] != legacy["observation_id"]


def test_gpu_tampered_id_is_still_refused(monkeypatch):
    """The fail-closed check survives the canonicalisation: an id that matches
    neither the canonical nor the legacy digest is still a rejection."""
    monkeypatch.setattr(dl, "canonical_machine", lambda raw: raw.strip().lower())
    legacy = dl.parse_observation(held(machine="ai-01", gpu_index=2), dl.GPU_RESERVATION)
    monkeypatch.undo()

    stamped = dict(held(machine="ai-01", gpu_index=2))
    stamped["observation_id"] = legacy["observation_id"][:-1] + "0"
    with pytest.raises(dl.ObservationError) as excinfo:
        dl.parse_observation(stamped, dl.GPU_RESERVATION)
    assert excinfo.value.reason == "observation_id_mismatch"


def test_gpu_alias_and_canonical_observations_fold_into_one_row(monkeypatch):
    """The migration criterion: the two spellings converge on ONE row, and the
    number of reduced observations is unchanged by the alias."""
    monkeypatch.setattr(dl, "canonical_machine", lambda raw: raw.strip().lower())
    legacy = dl.parse_observation(held(machine="ai-01", gpu_index=2), dl.GPU_RESERVATION)
    monkeypatch.undo()

    aliased = dict(held(machine="ai-01", gpu_index=2))
    aliased["observation_id"] = legacy["observation_id"]
    canonical = held(machine="myia-ai-01", gpu_index=2, observed_at="2026-09-17T19:30:00Z")

    messages = []
    for index, observation in enumerate((aliased, canonical)):
        raw = dict(observation)
        if "observation_id" in raw:
            # the envelope keeps the id it was stamped with
            body = dict(raw)
        else:
            body = raw
        messages.append(
            {
                "messageId": f"msg-{index}",
                "author": body["actor"],
                "createdAt": body["observed_at"],
                "content": dl.ENVELOPE_PREFIX + " " + dl.canonical_json(body),
            }
        )
    export = {
        "schema": dl.EXPORT_SCHEMA,
        "ledger": dl.GPU_RESERVATION,
        "window": {"kind": "full", "archives": []},
        "messages": messages,
    }
    folded = dl.reduce_ledger(ledger=dl.GPU_RESERVATION, export=export, now=NOW)

    keys = [row["key"] for row in folded.snapshot["rows"]]
    assert keys == ["myia-ai-01#gpu2"]
    assert folded.summary["rows"]["total"] == 1


def test_gpu_roster_covers_every_machine_the_keyring_knows():
    """The roster must never be NARROWER than the fleet list carried elsewhere
    in the repo: a machine that exists but is missing here would have its
    observations refused by the fail-closed entity check."""
    from scripts.ci.gh_identity import HOST_ACCOUNTS

    missing = sorted(set(HOST_ACCOUNTS) - set(dl.FLEET_MACHINES))
    assert missing == [], f"machines absentes du roster du ledger : {missing}"


# --- flush : le spool rejoint le dashboard (#22456) ------------------------------


def _gpu_state(tmp_path):
    state_dir = tmp_path / "state"
    assert (
        dl.main(
            ["init", "--state-dir", str(state_dir), "--ledger", dl.GPU_RESERVATION, "--apply"]
        )
        == 0
    )
    return state_dir


def _append_hold(state_dir, *, observed_at="2026-09-17T18:00:00Z", **fields):
    # #32537 : la fenetre d'une observation `held` commence a sa PUBLICATION
    # (une reservation est PRE-RUN). L'instant par defaut est donc aligne sur
    # `started_at`, et l'ecart reste inferieur a la tolerance d'horloge.
    payload = {
        "state": "held",
        "holder": "myia-ai-01:CoursIA-2",
        "workload": "run de test",
        "started_at": "2026-09-17T18:00:00Z",
        "expected_end": "2026-09-17T21:00:00Z",
    }
    payload.update(fields)
    return dl.main(
        [
            "append", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
            "--actor", "myia-ai-01:CoursIA-2", "--observed-at", observed_at,
            "--evidence", "nvidia-smi", "--confidence", "high",
            "--fields-json", json.dumps(payload), "--state-dir", str(state_dir), "--quiet",
        ]
    )


def _spool_pending_count(state_dir):
    return dl.spool_status(state_dir / dl.GPU_RESERVATION / "spool")[dl.GPU_RESERVATION]["pending"]


def test_flush_dry_run_lists_pending_and_archives_nothing(tmp_path, capsys):
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    assert dl.main(["flush", "--state-dir", str(state_dir)]) == 0
    out = capsys.readouterr().out
    assert "pending=1" in out
    assert "dry-run" in out
    assert _spool_pending_count(state_dir) == 1


def test_flush_manifest_content_is_the_spool_line(tmp_path, capsys):
    """What an agent posts must be byte-identical to what the organ wrote."""
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    spool_file = next((state_dir / dl.GPU_RESERVATION / "spool").glob("*.json"))
    on_disk = spool_file.read_text(encoding="utf-8").strip()
    capsys.readouterr()
    assert dl.main(["flush", "--state-dir", str(state_dir), "--json"]) == 0
    manifest = json.loads(capsys.readouterr().out)
    assert manifest["count"] == 1
    assert manifest["workspace"] == dl.LEDGER_WORKSPACES[dl.GPU_RESERVATION]
    assert manifest["calls"][0]["content"] == on_disk


def test_flush_emit_writes_a_manifest(tmp_path):
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    target = tmp_path / "batch.json"
    assert dl.main(["flush", "--state-dir", str(state_dir), "--emit", str(target)]) == 0
    manifest = json.loads(target.read_text(encoding="utf-8"))
    assert manifest["count"] == 1
    assert manifest["calls"][0]["observation_id"]


def test_flush_mark_posted_drains_the_spool(tmp_path, capsys):
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    assert _spool_pending_count(state_dir) == 1
    capsys.readouterr()
    assert dl.main(["flush", "--state-dir", str(state_dir), "--json"]) == 0
    manifest = json.loads(capsys.readouterr().out)
    observation_id = manifest["calls"][0]["observation_id"]
    assert dl.main(
        ["flush", "--state-dir", str(state_dir), "--mark-posted", observation_id]
    ) == 0
    assert _spool_pending_count(state_dir) == 0
    assert "moved=1" in capsys.readouterr().out


def test_flush_mark_posted_is_idempotent(tmp_path, capsys):
    """Replaying the archive must not duplicate nor fail: the id is the key."""
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    assert dl.main(["flush", "--state-dir", str(state_dir), "--json"]) == 0
    observation_id = json.loads(capsys.readouterr().out)["calls"][0]["observation_id"]
    assert dl.main(
        ["flush", "--state-dir", str(state_dir), "--mark-posted", observation_id]
    ) == 0
    capsys.readouterr()
    assert dl.main(
        ["flush", "--state-dir", str(state_dir), "--mark-posted", observation_id]
    ) == 0
    assert "already=1" in capsys.readouterr().out
    posted = list((state_dir / dl.GPU_RESERVATION / "spool" / "posted").glob("*.json"))
    assert len(posted) == 1


def test_flush_mark_posted_unknown_id_refuses_without_moving(tmp_path, capsys):
    """All-or-nothing: a partial drain is the state that makes the gate lie."""
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    assert dl.main(["flush", "--state-dir", str(state_dir), "--json"]) == 0
    observation_id = json.loads(capsys.readouterr().out)["calls"][0]["observation_id"]
    assert dl.main(
        ["flush", "--state-dir", str(state_dir), "--mark-posted", observation_id,
         "obs-qui-n-existe-pas"]
    ) == 1
    assert "UNKNOWN_OBSERVATION" in capsys.readouterr().err
    assert _spool_pending_count(state_dir) == 1


def _legacy_spool_file(state_dir, *, name, observation_id, observed_at="2026-10-09T12:12:00Z"):
    """Write an envelope the pre-envelope organ named after the WORKLOAD.

    The file name and the envelope id disagree on purpose: that is how
    ``obs-release-15294.json`` came to hold an envelope whose id is
    ``obs-b2d72...`` (measured 2026-10-25, #22456).
    """
    spool = state_dir / dl.GPU_RESERVATION / "spool"
    spool.mkdir(parents=True, exist_ok=True)
    observation = {
        "actor": "myia-ai-01:CoursIA-2",
        "confidence": "high",
        "entity": {"gpu_index": 2, "machine": "myia-ai-01"},
        "evidence": "nvidia-smi : GPU libre",
        "fields": {
            "state": "released",
            "holder": "myia-ai-01:CoursIA-2",
            "issue": "jsboige/CoursIA#15294",
            "started_at": "2026-10-09T06:51:23Z",
            "expected_end": observed_at,
        },
        "ledger": dl.GPU_RESERVATION,
        "observation_id": observation_id,
        "observed_at": observed_at,
    }
    path = spool / name
    path.write_text(dl.envelope_line(observation), encoding="utf-8")
    return path


def test_flush_drains_a_spool_file_whose_name_is_not_its_envelope_id(tmp_path, capsys):
    """The publisher and the archiver must key on the SAME id (#22456).

    `flush_manifest` publishes the envelope id; the archiver used to build
    `<id>.json` from it. A legacy-named file was therefore postable and never
    archivable: the pending count stayed above zero, `check_pending` answered
    UNPOSTED forever, and a real backlog became indistinguishable from a frozen
    gate.
    """
    state_dir = _gpu_state(tmp_path)
    _legacy_spool_file(state_dir, name="obs-release-15294.json", observation_id="obs-b2d72234e3c97250")
    assert _spool_pending_count(state_dir) == 1
    capsys.readouterr()
    assert dl.main(["flush", "--state-dir", str(state_dir), "--json"]) == 0
    manifest = json.loads(capsys.readouterr().out)
    assert manifest["calls"][0]["observation_id"] == "obs-b2d72234e3c97250"
    assert dl.main(
        ["flush", "--state-dir", str(state_dir), "--mark-posted", "obs-b2d72234e3c97250"]
    ) == 0
    assert "moved=1" in capsys.readouterr().out
    assert _spool_pending_count(state_dir) == 0
    posted = state_dir / dl.GPU_RESERVATION / "spool" / "posted"
    assert (posted / "obs-release-15294.json").is_file()


def test_archive_accepts_both_ids_of_a_legacy_file(tmp_path):
    """Both conventions resolve to the same file, and neither deletes it twice."""
    state_dir = _gpu_state(tmp_path)
    path = _legacy_spool_file(
        state_dir, name="obs-release-15294.json", observation_id="obs-b2d72234e3c97250"
    )
    spool = state_dir / dl.GPU_RESERVATION / "spool"
    first = dl.archive_posted(spool, ["obs-b2d72234e3c97250"])
    assert first["moved"] == ["obs-b2d72234e3c97250"]
    assert not path.exists()
    replay = dl.archive_posted(spool, ["obs-b2d72234e3c97250"])
    assert replay["moved"] == [] and replay["already"] == ["obs-b2d72234e3c97250"]
    assert _spool_pending_count(state_dir) == 0


def test_archive_still_refuses_an_unknown_id_alongside_a_known_one(tmp_path):
    """All-or-nothing survives the two-convention lookup."""
    state_dir = _gpu_state(tmp_path)
    path = _legacy_spool_file(
        state_dir, name="obs-release-15294.json", observation_id="obs-b2d72234e3c97250"
    )
    spool = state_dir / dl.GPU_RESERVATION / "spool"
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.archive_posted(spool, ["obs-b2d72234e3c97250", "obs-qui-n-existe-pas"])
    assert excinfo.value.reason == "UNKNOWN_OBSERVATION"
    assert path.exists()
    assert _spool_pending_count(state_dir) == 1


def test_check_pending_reports_unposted_instead_of_released(tmp_path, capsys):
    """A pending outbox is an UNREAD ledger, not a free device (#22456)."""
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    rc = dl.main(
        ["check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
         "--state-dir", str(state_dir)]
    )
    out = capsys.readouterr().out
    assert rc == 1
    assert out.startswith("UNPOSTED")


def test_check_pending_unposted_json_names_the_backlog(tmp_path, capsys):
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    assert dl.main(
        ["check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
         "--state-dir", str(state_dir), "--json"]
    ) == 1
    verdict = json.loads(capsys.readouterr().out)
    assert verdict["verdict"] == "UNPOSTED"
    assert verdict["pending"] == 1
    assert "flush" in verdict["reason"]


def test_resolve_now_sentinels_uses_the_organ_clock():
    """The organ writes the stamp itself, from an aware moment (#22456)."""
    moment = datetime(2026, 10, 25, 5, 4, 3, tzinfo=timezone.utc)
    resolved = dl.resolve_now_sentinels(
        {"started_at": "now", "expected_end": "now+60m", "state": "held"}, moment=moment
    )
    assert resolved["started_at"] == "2026-10-25T05:04:03Z"
    assert resolved["expected_end"] == "2026-10-25T06:04:03Z"
    assert resolved["state"] == "held"


def test_resolve_now_sentinels_accepts_negative_offsets_and_ignores_others():
    moment = datetime(2026, 10, 25, 5, 4, 3, tzinfo=timezone.utc)
    resolved = dl.resolve_now_sentinels(
        {"started_at": "now-2h", "expected_end": "2026-10-25T09:00:00Z"}, moment=moment
    )
    assert resolved["started_at"] == "2026-10-25T03:04:03Z"
    assert resolved["expected_end"] == "2026-10-25T09:00:00Z"
    # Un sentinelle invalide n'est pas devinee : elle reste telle quelle et
    # sera refusee par le parseur de champ, bruyamment.
    assert dl.resolve_now_sentinels({"started_at": "now+3d"}, moment=moment) == {
        "started_at": "now+3d"
    }


def test_append_refuses_a_naive_started_at(tmp_path, capsys):
    """A naive stamp is a local time read as UTC -- refused, never normalised."""
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir, started_at="2026-09-17T18:00:00") == 1
    err = capsys.readouterr().err
    assert "naive" in err.lower()


def test_module_never_reads_a_naive_clock():
    """``datetime.now()`` without a timezone is the exact bug of #22456: the
    value looks like UTC and cannot be distinguished from it downstream."""
    import ast

    source = Path(dl.__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    naive: list[int] = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Attribute):
            continue
        if node.func.attr not in {"now", "utcnow"}:
            continue
        if not isinstance(node.func.value, ast.Name) or node.func.value.id != "datetime":
            continue
        # ``datetime.now(timezone.utc)`` est correct ; ``datetime.now()`` non.
        if not node.args and not node.keywords:
            naive.append(node.lineno)
    assert naive == [], f"datetime.now() sans timezone aux lignes {naive}"


# --- git transport: publish --git et check_pending --source git (#22456) -----
#
# Hermes: ces tests ne touchent QUE des depots git locaux temporaires sous
# tmp_path -- aucun reseau, aucun depot du parc, aucun clone de la machine.
# Un test qui laisserait le vrai git du clone decider rougirait selon la
# fraicheur du clone (lecon c.2380) : proscrit ici.


def _run_git(cmd, *, cwd=None):
    """git en echec explicite : le stderr de git, pas une exception muette."""
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 0, f"{cmd} -> rc={proc.returncode} : {proc.stderr}"
    return proc.stdout


def _git_sandbox(tmp_path):
    """Un bare (le 'remote') + un clone ``work``, identite git locale posee.

    L'identite est LOCALE au depot : le commit du publish ne depend jamais de
    la config globale de la machine qui execute la suite.
    """
    remote = tmp_path / "remote.git"
    _run_git(["git", "init", "-q", "--bare", str(remote)])
    _run_git(["git", "--git-dir", str(remote), "symbolic-ref", "HEAD", "refs/heads/main"])
    work = tmp_path / "work"
    _run_git(["git", "clone", "-q", str(remote), str(work)])
    _run_git(["git", "-C", str(work), "config", "user.email", "ledger@test.invalid"])
    _run_git(["git", "-C", str(work), "config", "user.name", "ledger test"])
    (work / "README.md").write_text("seed", encoding="utf-8")
    _run_git(["git", "-C", str(work), "add", "README.md"])
    _run_git(["git", "-C", str(work), "commit", "-q", "-m", "seed"])
    # Le remote porte le NOM du defaut de publication : le sandbox exerce
    # ainsi le chemin par defaut (le nom compte, l'URL reste locale).
    _run_git([
        "git", "-C", str(work), "remote", "rename", "origin",
        dl.GIT_LEDGER_REMOTE_DEFAULT,
    ])
    _run_git([
        "git", "-C", str(work), "push", "-q", dl.GIT_LEDGER_REMOTE_DEFAULT, "main",
    ])
    return remote, work


def _bare_show(remote, spec):
    return _run_git(["git", "--git-dir", str(remote), "show", spec])


def _bare_ref(remote, ref):
    return _run_git(["git", "--git-dir", str(remote), "rev-parse", ref]).strip()


def _bare_lines(remote, machine):
    content = _bare_show(
        remote,
        f"refs/heads/{dl.GIT_LEDGER_BRANCH}:gpu-reservation/{machine}.jsonl",
    )
    return [line for line in content.splitlines() if line.strip()]


def _seed_ledger_branch(work, machine, observations):
    """Pose les lignes d'une machine sur la branche dediee (cote producteur)."""
    _run_git(["git", "-C", str(work), "checkout", "-q", "-b", dl.GIT_LEDGER_BRANCH])
    target = work / "gpu-reservation" / f"{machine}.jsonl"
    target.parent.mkdir(parents=True, exist_ok=True)
    with open(target, "w", encoding="utf-8", newline="\n") as stream:
        for observation in observations:
            stream.write(dl.envelope_line(observation) + "\n")
    _run_git(["git", "-C", str(work), "add", "--", "gpu-reservation"])
    _run_git(["git", "-C", str(work), "commit", "-q", "-m", "seed ledger branch"])
    _run_git([
        "git", "-C", str(work), "push", "-q", dl.GIT_LEDGER_REMOTE_DEFAULT,
        dl.GIT_LEDGER_BRANCH,
    ])
    _run_git(["git", "-C", str(work), "checkout", "-q", "main"])


def _publish(state_dir, work, machine, *, emit=False):
    argv = [
        "publish", "--git", "--state-dir", str(state_dir),
        "--repo", str(work), "--machine", machine,
    ]
    if emit:
        argv.append("--emit")
    return dl.main(argv)


def _publish_content_lines(text):
    return [line for line in text.splitlines() if line.strip()]


def test_le_defaut_de_publication_designe_le_depot_prive_dedie():
    """Le DEFAUT ne peut plus designer le remote du depot de travail (#22456).

    L'arbitrage du mainteneur du 2026-10-27 fait du depot PRIVE et dedie
    `jsboige/coursia-gpu-ledger` la reference du registre GPU ; `origin`
    (depot de travail, PUBLIC) ne doit plus etre la cible implicite.
    """
    parser = dl.build_parser()
    publish_args = parser.parse_args(["publish", "--git", "--machine", "myia-ai-01"])
    assert publish_args.remote == dl.GIT_LEDGER_REMOTE_DEFAULT
    assert publish_args.remote != "origin"
    assert "coursia-gpu-ledger" in dl.GIT_LEDGER_REPO_URL
    gate_args = parser.parse_args(["check_pending", "--entity", "myia-ai-01#gpu2"])
    assert gate_args.remote == dl.GIT_LEDGER_REMOTE_DEFAULT


def _interdit_local(tmp_path):
    """Un depot LOCAL dont le slug normalise vaut `jsboige/coursia`.

    La garde compare des **slugs** (`owner/repo`), pas des URL litterales.
    Un chemin local dont les deux derniers segments sont `jsboige/coursia`
    produit exactement ce slug -- sans qu'un test puisse pousser vers le
    depot public reel. C'est ce qui rend la suite sure SOUS MUTATION : une
    garde desarmee ecrirait ici, pas sur GitHub.
    """
    target = tmp_path / "jsboige" / "coursia"
    target.parent.mkdir(parents=True, exist_ok=True)
    _run_git(["git", "init", "-q", "--bare", str(target)])
    return str(target).replace("\\", "/")


def test_publication_refusee_vers_le_depot_public(tmp_path, capsys):
    """Un remote qui vise `jsboige/CoursIA` est REFUSE, sans rien pousser.

    L'etat GPU de la flotte ne sort pas d'un depot public : la garde est
    dans le CODE, pas dans une convention de saisie.

    La cible du test est un depot LOCAL au slug `jsboige/coursia` (voir
    `_interdit_local`) : la propriete verifiee est la meme, et une garde
    desarmee ecrirait dans le bac a sable, jamais sur le depot public.
    """
    remote, work = _git_sandbox(tmp_path)
    interdit = _interdit_local(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    _run_git([
        "git", "-C", str(work), "remote", "set-url",
        dl.GIT_LEDGER_REMOTE_DEFAULT, interdit,
    ])
    capsys.readouterr()
    rc = dl.main([
        "publish", "--git", "--emit", "--state-dir", str(state_dir),
        "--repo", str(work), "--machine", "myia-ai-01",
    ])
    err = capsys.readouterr().err
    assert rc == 1
    assert "GIT_LEDGER_FORBIDDEN_TARGET" in err
    # Aucune branche n'a ete creee cote distant.
    proc = subprocess.run(
        ["git", "--git-dir", str(remote), "rev-parse", "--verify", "-q",
         f"refs/heads/{dl.GIT_LEDGER_BRANCH}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    assert proc.returncode != 0
    proc = subprocess.run(
        ["git", "--git-dir", interdit, "rev-parse", "--verify", "-q",
         f"refs/heads/{dl.GIT_LEDGER_BRANCH}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    assert proc.returncode != 0


def test_publication_refusee_vers_une_pushurl_publique(tmp_path, capsys):
    """Une ``pushurl`` interdite est refusee, meme si l'URL de fetch est privee.

    ``git remote get-url`` rend l'URL de **fetch** ; c'est la ``pushurl``
    qui porte la cible reelle d'ecriture. Une garde qui ne regarde que la
    premiere laisse passer un depot interdit, et l'observation atterrit
    alors hors de la governance. La garde refuse des que L'UNE des deux
    URL est interdite.
    """
    remote, work = _git_sandbox(tmp_path)
    interdit = _interdit_local(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    _run_git([
        "git", "-C", str(work), "remote", "set-url", "--push",
        dl.GIT_LEDGER_REMOTE_DEFAULT, interdit,
    ])
    capsys.readouterr()
    rc = dl.main([
        "publish", "--git", "--emit", "--state-dir", str(state_dir),
        "--repo", str(work), "--machine", "myia-ai-01",
    ])
    err = capsys.readouterr().err
    assert rc == 1
    assert "GIT_LEDGER_FORBIDDEN_TARGET" in err
    # Le refus nomme l'URL incrimintee : c'est la pushurl qui porte l'ecriture.
    assert "URL de push" in err
    # Aucune branche n'a ete creee ni cote cible de fetch, ni cote pushurl.
    for depot in (remote, interdit):
        proc = subprocess.run(
            ["git", "--git-dir", str(depot), "rev-parse", "--verify", "-q",
             f"refs/heads/{dl.GIT_LEDGER_BRANCH}"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        assert proc.returncode != 0


def test_remote_de_cible_non_configure_donne_le_geste(tmp_path, capsys):
    """Un siege qui n'a pas configure son remote refuse, et le refus PORTE
    le geste exact (`git remote add ...`) : un refus sans remede est un mur."""
    _remote, work = _git_sandbox(tmp_path)
    _run_git([
        "git", "-C", str(work), "remote", "remove", dl.GIT_LEDGER_REMOTE_DEFAULT,
    ])
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    rc = dl.main([
        "publish", "--git", "--emit", "--state-dir", str(state_dir),
        "--repo", str(work), "--machine", "myia-ai-01",
    ])
    err = capsys.readouterr().err
    assert rc == 1
    assert "GIT_LEDGER_REMOTE_UNKNOWN" in err
    assert f"git remote add {dl.GIT_LEDGER_REMOTE_DEFAULT}" in err


def test_le_gate_rend_unreadable_si_la_cible_est_interdite(tmp_path, capsys):
    """Une cible interdite ne se replie PAS sur le cache local : fail-CLOSED.

    Un device ne se libere pas parce que la cible de reference est mal
    configuree -- le repli "auto" exige de pouvoir affirmer que la branche
    n'a jamais ete publiee, ce qu'une cible interdite interdit.
    """
    _remote, work = _git_sandbox(tmp_path)
    _run_git([
        "git", "-C", str(work), "remote", "set-url",
        dl.GIT_LEDGER_REMOTE_DEFAULT, "https://github.com/jsboige/CoursIA.git",
    ])
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--entity", "myia-ai-01#gpu2", "--repo", str(work),
        "--state-dir", str(_gpu_state(tmp_path)), "--json",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    assert "UNREADABLE" in out
    assert "GIT_LEDGER_FORBIDDEN_TARGET" in out


def test_le_drain_nomme_le_residu_sans_faire_echouer_la_publication(
    tmp_path, monkeypatch, capsys
):
    """Une enveloppe disparue du spool PENDANT la publication ne doit pas
    faire dire "echec" a une publication reussie.

    Mesure du 2026-10-27 (premiere publication reelle de la flotte) : la
    poussee a atterri et la commande a rendu `UNKNOWN_OBSERVATION` au drain
    -- l'operateur ne pouvait pas savoir si l'etat de la flotte etait publie.
    Le residue est desormais NOMME, et la publication reste PUBLISHED.
    """
    _remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    reel = dl._publish_attempt
    vole = {"fait": False}

    def publish_attempt_avec_course(*args, **kwargs):
        sha = reel(*args, **kwargs)
        if not vole["fait"]:
            vole["fait"] = True
            # L'enveloppe du pending disparait (course avec un autre acteur
            # sur le spool) APRES la construction du commit : elle est sur
            # la branche, mais plus dans le spool.
            for path in (state_dir / "gpu-reservation" / "spool").glob("*.json"):
                path.unlink()
        return sha

    monkeypatch.setattr(dl, "_publish_attempt", publish_attempt_avec_course)
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    out = capsys.readouterr().out
    assert rc == 0
    assert "PUBLISHED" in out
    # Le commit porte bien l'observation : la poussee a atterri.
    assert _bare_lines(_remote, "myia-ai-01")


def test_le_drain_best_effort_nomme_ce_qui_ne_se_resout_pas(tmp_path):
    """Le drain archive ce qui se resout et NOMME ce qui ne se resout pas."""
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    spool = state_dir / "gpu-reservation" / "spool"
    pending = sorted(spool.glob("*.json"))
    assert pending, "l'observation appendue doit etre dans le spool pending"
    observation_id = pending[0].stem
    outcome = dl._archive_published_best_effort(
        spool, [observation_id, "obs-introuvable-0000"]
    )
    assert outcome["missing"] == ["obs-introuvable-0000"]
    assert observation_id in outcome["moved"]
    # L'archive porte desormais l'observation ; le spool pending est vide.
    assert not list(spool.glob("*.json"))


def test_publish_git_dry_run_by_default_writes_nothing(tmp_path, capsys):
    """Sans --emit : aucun commit, aucun push, spool intact, cache absent."""
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01")
    out = capsys.readouterr().out
    assert rc == 0
    assert "DRY-RUN" in out
    assert dl.GIT_LEDGER_BRANCH in out
    assert "dry-run" in out
    proc = subprocess.run(
        ["git", "--git-dir", str(remote), "rev-parse", "--verify", "-q",
         f"refs/heads/{dl.GIT_LEDGER_BRANCH}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    assert proc.returncode != 0  # la branche n'existe pas sur le remote
    assert _spool_pending_count(state_dir) == 1
    snapshot = state_dir / dl.GPU_RESERVATION / "snapshots" / "snapshot.json"
    assert not snapshot.exists()


def test_publish_without_git_flag_is_a_usage_error(tmp_path, capsys):
    """Le seul transport est la branche dediee : publish sans --git refuse (rc 2)."""
    _remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    rc = dl.main([
        "publish", "--state-dir", str(state_dir), "--repo", str(work),
        "--machine", "myia-ai-01",
    ])
    captured = capsys.readouterr()
    assert rc == 2
    assert "--git" in captured.err
    assert _spool_pending_count(state_dir) == 1


def test_publish_git_emit_creates_branch_one_line_per_observation(tmp_path, capsys):
    """--emit cree la branche, une ligne [OBS] {json} par observation, draine
    le spool et rafraichit le cache local depuis la branche."""
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    out = capsys.readouterr().out
    assert rc == 0
    assert "PUBLISHED 1 observation(s)" in out
    lines = _bare_lines(remote, "myia-ai-01")
    assert len(lines) == 1
    assert lines[0].startswith(f"{dl.ENVELOPE_PREFIX} ")
    published = json.loads(lines[0][len(dl.ENVELOPE_PREFIX) :])
    assert published["entity"] == {"machine": "myia-ai-01", "gpu_index": 2}
    assert published["fields"]["state"] == "held"
    # drain : les ids publies quittent le spool (plus jamais UNPOSTED)
    assert _spool_pending_count(state_dir) == 0
    posted = state_dir / dl.GPU_RESERVATION / "spool" / "posted"
    assert posted.is_dir() and list(posted.glob("*.json"))
    # cache local recalcule depuis la branche : le chemin local retrouve le held
    snapshot_path = state_dir / dl.GPU_RESERVATION / "snapshots" / "snapshot.json"
    snapshot = json.loads(snapshot_path.read_text(encoding="utf-8"))
    assert snapshot["schema"] == dl.SNAPSHOT_SCHEMA
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
        "--state-dir", str(state_dir), "--source", "local", FROZEN,
        "--my-lane", "myia-po-2025:CoursIA-2",
    ])
    assert rc == 1
    assert capsys.readouterr().out.startswith("HOLD")


def test_premiere_publication_ne_signale_pas_le_fetch_absent_comme_une_erreur(
    tmp_path, capsys
):
    """Le point mineur de la review Hermes (2026-10-28) : a la premiere
    publication d'une machine, la branche dediee n'existe pas ENCORE sur le
    remote -- le fetch « echoue » sans que rien ne soit casse, et la ligne
    `fetch: fatal: couldn't find remote ref ...` sur stderr est du bruit.

    Le cas est distingue par `ls-remote` (remote joignable + liste VIDE),
    jamais par le TEXTE du stderr -- ce texte est localise. Temoin : stderr ne
    porte plus de ligne `fetch:`, et stdout nomme ce qui se passe.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    captured = capsys.readouterr()
    assert rc == 0
    assert "fetch:" not in captured.err
    assert "branche absente sur le remote" in captured.out
    # la publication, elle, a bien eu lieu
    assert len(_bare_lines(remote, "myia-ai-01")) == 1


def test_publish_git_emit_is_idempotent(tmp_path, capsys):
    """Republier ne duplique aucune ligne : l'id fait foi."""
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0
    branch_ref = f"refs/heads/{dl.GIT_LEDGER_BRANCH}"
    sha_before = _bare_ref(remote, branch_ref)
    assert len(_bare_lines(remote, "myia-ai-01")) == 1
    capsys.readouterr()
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0
    out = capsys.readouterr().out
    assert "NOTHING TO PUBLISH" in out
    assert len(_bare_lines(remote, "myia-ai-01")) == 1
    assert _bare_ref(remote, branch_ref) == sha_before  # rien n'a ete pousse


def test_publish_git_two_machines_two_files_no_conflict(tmp_path):
    """Deux machines publient vers la meme branche : deux fichiers, zero conflit."""
    remote, work = _git_sandbox(tmp_path)
    state_a = _gpu_state(tmp_path / "machine-a")
    state_b = _gpu_state(tmp_path / "machine-b")
    assert _append_hold(state_a) == 0
    payload_b = {
        "state": "held",
        "holder": "myia-po-2025:CoursIA-2",
        "workload": "ODM photogrammetrie",
        "started_at": "2026-09-17T19:00:00Z",
        "expected_end": "2026-09-17T23:00:00Z",
        "issue": "jsboige/CoursIA#1454",
    }
    assert dl.main([
        "append", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2025#gpu0",
        "--actor", "myia-po-2025:CoursIA-2", "--observed-at", "2026-09-17T19:00:00Z",
        "--evidence", "nvidia-smi", "--confidence", "high",
        "--fields-json", json.dumps(payload_b),
        "--state-dir", str(state_b), "--quiet",
    ]) == 0
    assert _publish(state_a, work, "myia-ai-01", emit=True) == 0
    assert _publish(state_b, work, "myia-po-2025", emit=True) == 0
    tree = _run_git(
        ["git", "--git-dir", str(remote), "ls-tree", "-r", "--name-only",
         f"refs/heads/{dl.GIT_LEDGER_BRANCH}"]
    )
    files = sorted(line.strip() for line in tree.splitlines() if line.strip())
    assert files == [
        "gpu-reservation/myia-ai-01.jsonl",
        "gpu-reservation/myia-po-2025.jsonl",
    ]
    assert len(_bare_lines(remote, "myia-ai-01")) == 1
    assert len(_bare_lines(remote, "myia-po-2025")) == 1


def test_publish_git_pushes_the_dedicated_branch_never_main(tmp_path):
    """La poussee vise ops/gpu-ledger ; main ne bouge pas d'un octet."""
    remote, work = _git_sandbox(tmp_path)
    main_before = _bare_ref(remote, "refs/heads/main")
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0
    assert _bare_ref(remote, "refs/heads/main") == main_before
    assert _bare_ref(remote, f"refs/heads/{dl.GIT_LEDGER_BRANCH}") != main_before


def test_check_pending_source_git_hold(tmp_path, capsys):
    """Un held seul sur la branche : HOLD pour une autre lane, source=git."""
    _remote, work = _git_sandbox(tmp_path)
    held_obs = dl.parse_observation(held(), dl.GPU_RESERVATION)
    _seed_ledger_branch(work, "myia-po-2023", [held_obs])
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
        "--source", "git", "--repo", str(work), FROZEN,
        "--state-dir", str(tmp_path / "state-vierge"),
        "--my-lane", "myia-ai-01:CoursIA-2",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    assert out.startswith("HOLD")
    assert "source=git" in out


def test_check_pending_source_git_ok_to_run_for_the_holder(tmp_path, capsys):
    """Le tenant lit son propre held dans la fenetre : OK_TO_RUN, exit 0."""
    _remote, work = _git_sandbox(tmp_path)
    held_obs = dl.parse_observation(
        held(observed_at="2026-09-17T18:00:00Z"), dl.GPU_RESERVATION
    )
    _seed_ledger_branch(work, "myia-po-2023", [held_obs])
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
        "--source", "git", "--repo", str(work), FROZEN,
        "--state-dir", str(tmp_path / "state-vierge"),
        "--my-lane", "myia-po-2023:CoursIA",
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert out.startswith("OK_TO_RUN")
    assert "source=git" in out


def test_check_pending_source_git_released_wins_over_the_older_hold(tmp_path, capsys):
    """held puis released : la derniere observation gagne -> RELEASED."""
    _remote, work = _git_sandbox(tmp_path)
    observations = [
        dl.parse_observation(held(), dl.GPU_RESERVATION),
        dl.parse_observation(
            held(state="released", observed_at="2026-09-17T19:40:00Z"),
            dl.GPU_RESERVATION,
        ),
    ]
    _seed_ledger_branch(work, "myia-po-2023", observations)
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
        "--source", "git", "--repo", str(work), FROZEN,
        "--state-dir", str(tmp_path / "state-vierge"),
        "--my-lane", "myia-ai-01:CoursIA-2",
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert out.startswith("RELEASED")


def test_check_pending_source_git_entity_without_observation(tmp_path, capsys):
    """Une entite sans observation sur la branche : NO_OBS, exit 0."""
    _remote, work = _git_sandbox(tmp_path)
    held_obs = dl.parse_observation(held(), dl.GPU_RESERVATION)
    _seed_ledger_branch(work, "myia-po-2023", [held_obs])
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2024#gpu3",
        "--source", "git", "--repo", str(work), FROZEN,
        "--state-dir", str(tmp_path / "state-vierge"),
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert out.startswith("NO_OBS")


def test_check_pending_source_git_missing_branch_is_unreadable_not_free(tmp_path, capsys):
    """Branche absente : le verdict NOMME l'indisponibilite, jamais device libre."""
    _remote, work = _git_sandbox(tmp_path)  # pas de branche ops/gpu-ledger
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
        "--source", "git", "--repo", str(work), FROZEN, "--json",
        "--state-dir", str(tmp_path / "state-vierge"),
    ])
    payload = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert payload["verdict"] == "UNREADABLE"
    assert "indisponible" in payload["reason"]
    assert payload["source"].startswith("git")
    assert payload["verdict"] != "NO_OBS"


def test_check_pending_git_outbox_pending_still_wins(tmp_path, capsys):
    """La garde UNPOSTED passe AVANT la lecture git : un outbox non vide
    invalide tout verdict, quelle que soit la source demandee."""
    _remote, work = _git_sandbox(tmp_path)
    observations = [
        dl.parse_observation(held(), dl.GPU_RESERVATION),
        dl.parse_observation(
            held(state="released", observed_at="2026-09-17T19:40:00Z"),
            dl.GPU_RESERVATION,
        ),
    ]
    _seed_ledger_branch(work, "myia-po-2023", observations)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0  # un held jamais publie attend dans le spool
    capsys.readouterr()
    # `--state-dir` : la garde doit inspecter le spool que ce test vient de
    # remplir. Sans lui, elle lit le spool PAR DEFAUT de la machine, et le
    # verdict dependrait de l'etat de ce spool-la, pas de celui du test.
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
        "--source", "git", "--repo", str(work), FROZEN,
        "--state-dir", str(state_dir),
    ])
    out = capsys.readouterr().out
    assert rc == 1
    assert out.startswith("UNPOSTED")


def test_check_pending_source_local_never_runs_git(tmp_path, capsys, monkeypatch):
    """--source local garde le comportement historique et ne touche jamais git."""
    state_dir = _gpu_state(tmp_path)
    calls: list = []

    def _spy(args, *, cwd):
        calls.append(list(args))
        return 0, "", ""

    monkeypatch.setattr(dl, "_git", _spy)
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
        "--state-dir", str(state_dir), "--source", "local",
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert out.startswith("NO_OBS")  # pas de snapshot : verdict historique, exit 0
    assert "source=local" in out
    assert calls == []


def test_check_pending_source_auto_reads_git_when_available(tmp_path, capsys):
    """auto (defaut) lit git quand la branche est lisible : source=git."""
    _remote, work = _git_sandbox(tmp_path)
    held_obs = dl.parse_observation(held(), dl.GPU_RESERVATION)
    _seed_ledger_branch(work, "myia-po-2023", [held_obs])
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
        "--source", "auto", "--repo", str(work), FROZEN,
        "--state-dir", str(tmp_path / "state-vierge"),
        "--my-lane", "myia-ai-01:CoursIA-2",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    assert out.startswith("HOLD")
    assert "source=git" in out


def test_check_pending_source_auto_names_the_local_fallback(tmp_path, capsys):
    """auto + branche injoignable : repli sur le cache local, NOMME dans la sortie."""
    _remote, work = _git_sandbox(tmp_path)  # pas de branche ops/gpu-ledger
    state_dir = _gpu_state(tmp_path)
    export_path = tmp_path / "events.json"
    export_path.write_text(
        json.dumps(
            journal(
                dl.GPU_RESERVATION,
                [held(state="released", observed_at="2026-09-17T19:40:00Z")],
            )
        ),
        encoding="utf-8",
    )
    assert dl.main([
        "reduce", "--ledger", dl.GPU_RESERVATION, "--events", str(export_path),
        "--state-dir", str(state_dir),
    ]) == 0
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-po-2023#gpu1",
        "--source", "auto", "--repo", str(work), FROZEN,
        "--state-dir", str(state_dir),
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert out.startswith("RELEASED")
    # Le repli se nomme : la source affichee dit d'ou vient le verdict.
    assert out.startswith("RELEASED") and "source=local" in out, out


def test_check_pending_source_auto_without_any_source_is_unreadable(tmp_path, capsys):
    """auto + branche injoignable + pas de cache : UNREADABLE, jamais libre."""
    _remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)  # init, mais jamais reduit : aucun snapshot
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
        "--source", "auto", "--repo", str(work), FROZEN, "--json",
        "--state-dir", str(state_dir),
    ])
    payload = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert payload["verdict"] == "UNREADABLE"
    # Sans cache ET sans branche, aucune source n'est lisible : le verdict
    # le dit, et la source nomme ce qui a ete tente.
    assert payload["source"], payload


# --- invariants de publication (#22456) -------------------------------------
#
# Une machine n'ecrit que dans SON fichier. Ces trois tests sont les temoins
# negatifs de l'invariant : chacun echoue si la propriete cesse d'etre vrai.


def _append_gpu_hold(state_dir, entity, **fields):
    """Un `held` sur l'entite demandee (machine variable, pour T1)."""
    payload = {
        "state": "held",
        "holder": "myia-ai-01:CoursIA-2",
        "workload": "run de test",
        "started_at": "2026-09-17T18:00:00Z",
        "expected_end": "2026-09-17T21:00:00Z",
    }
    payload.update(fields)
    return dl.main(
        [
            "append", "--ledger", dl.GPU_RESERVATION, "--entity", entity,
            "--actor", "myia-ai-01:CoursIA-2", "--observed-at", "2026-09-17T18:00:00Z",
            "--evidence", "nvidia-smi", "--confidence", "high",
            "--fields-json", json.dumps(payload), "--state-dir", str(state_dir), "--quiet",
        ]
    )


def test_publish_refuses_an_observation_of_another_machine(tmp_path, capsys):
    """T1 : une observation de `myia-po-2024` ne peut pas etre ecrite dans le
    fichier de `myia-ai-01`. Le refus vient AVANT tout commit, et rien n'est
    pousse : le voisin n'est jamais ecrase."""
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_gpu_hold(state_dir, "myia-po-2024#gpu1") == 0
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    err = capsys.readouterr().err
    assert rc != 0
    assert "GIT_PUBLISH_FOREIGN_MACHINE" in err
    assert "myia-po-2024" in err
    # rien sur le remote, rien archive : l'observation reste en attente
    proc = subprocess.run(
        ["git", "--git-dir", str(remote), "rev-parse", "--verify", "-q",
         f"refs/heads/{dl.GIT_LEDGER_BRANCH}"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    assert proc.returncode != 0
    assert _spool_pending_count(state_dir) == 1


def test_publish_commit_touches_only_the_machine_file(tmp_path, capsys):
    """T2 : le commit publie ne touche QUE le fichier de la machine ; les
    fichiers des autres machines sont portes tels quels. La branche est nee
    ici : le commit est une racine, son arbre porte donc le fichier unique."""
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    capsys.readouterr()
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0
    tip = _bare_ref(remote, f"refs/heads/{dl.GIT_LEDGER_BRANCH}")
    touched = [
        line.strip()
        for line in _run_git(
            ["git", "--git-dir", str(remote), "diff-tree", "--no-commit-id",
             "--name-only", "-r", "--root", tip]
        ).splitlines()
        if line.strip()
    ]
    assert touched == ["gpu-reservation/myia-ai-01.jsonl"]


def test_publish_refus_fatal_nest_pas_une_concurrence(tmp_path, capsys, monkeypatch):
    """Un refus FATAL de poussee ne doit pas etre annonce comme une concurrence.

    Mesure du 2026-11-28 (lane `myia-ai-01:CoursIA-2`) : la publication du
    registre GPU sur le depot PRIVE a echoue trois fois de suite avec
    `GIT_PUSH_REJECTED ... rejete deux fois (concurrence)`. La cause reelle
    etait une AUTHENTIFICATION refusee : `git push` sortait en rc 128 avec
    « Repository not found » parce que le jeton n'etait pas dans
    l'environnement du processus. Le message annoncait une course et
    prescrivait « relancer publish --git --emit » -- un remede qui ne pouvait
    jamais aboutir, et qui a fait perdre trois cycles de fenetre GPU.

    Le refus se distingue par son CODE DE SORTIE : rc 1 = refus de contenu
    (non-fast-forward, rejouable) ; rc 128 = erreur fatale du transport ou
    des identifiants (irrejouable). Le message doit nommer la cause REELLE
    et ne pas prescrire de rejeu pour une erreur qu'un rejeu ne repare pas.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0

    vrai_git = dl._git
    pushes = {"n": 0}

    def git_push_refus_fatal(args, *, cwd):
        if args and args[0] == "push":
            pushes["n"] += 1
            return 128, "", "remote: Repository not found."
        return vrai_git(args, cwd=cwd)

    monkeypatch.setattr(dl, "_git", git_push_refus_fatal)
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    err = capsys.readouterr().err
    assert rc != 0
    # La cause est nommee : un defaut d'identite, pas une course.
    assert "GIT_PUSH_FATAL" in err
    # Ni l'affirmation fausse (« rejete deux fois (concurrence) ») ni le remede
    # qui ne peut pas aboutir (« relancer publish ») ne doivent apparaitre.
    assert "(concurrence)" not in err
    assert "relancer publish" not in err
    # Un refus fatal ne se REJOUE pas : un second essai ne le reparerait pas.
    assert pushes["n"] == 1
    # Et rien n'est perdu : l'observation reste dans le spool local.
    assert _spool_pending_count(state_dir) == 1


def test_publish_refusal_names_the_retained_observations(tmp_path, capsys, monkeypatch):
    """T3 : un push refuse deux fois ne perd rien : l'echec nomme les
    observations RETENUES (`published=false`) et le spool les conserve.

    Le refus de CONTENU (rc 1, non-fast-forward) reste, lui, une course :
    il se REJOUE une fois, et le message dit pourquoi le rejeu peut
    reussir. C'est le pendant exact du refus fatal (rc 128), qui ne se
    rejoue pas.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0

    vrai_git = dl._git
    pushes = {"n": 0}

    def git_push_refuse(args, *, cwd):
        if args and args[0] == "push":
            pushes["n"] += 1
            return 1, "", "rejected (test)"
        return vrai_git(args, cwd=cwd)

    monkeypatch.setattr(dl, "_git", git_push_refuse)
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    err = capsys.readouterr().err
    assert rc != 0
    assert "GIT_PUSH_REJECTED" in err
    assert "published=false" in err
    assert "obs-" in err
    # Un refus de contenu se rejoue : deux tentatives, puis abandon nomme.
    assert pushes["n"] == 2
    # le fantome est detectable et rien n'est perdu
    assert _spool_pending_count(state_dir) == 1


# --- drains, cache perime, branche et illisibilite (#22456, revue) ----------
#
# Trois defauts trouves par la revue adversariale du diff, chacun reproduit
# ici de bout en bout (sandbox git local, aucun reseau).


def test_publication_atterie_mais_non_verifiee_draine_au_rejeu(tmp_path, capsys, monkeypatch):
    """Un push ATTERRI dont la verification (ls-remote) echoue laisse
    l'observation dans le spool alors qu'elle est sur la branche.

    Le rejeu doit alors la DRAINER : sinon `check_pending` rend UNPOSTED
    indefiniment et le remede documente ("relancer publish --git --emit")
    boucle sur un "deja a jour" qui ne draine rien -- le device devient
    impossible a liberer.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0

    vrai_git = dl._git

    def git_ls_remote_casse(args, *, cwd):
        if args and args[0] == "ls-remote":
            return 1, "", "fatal: unable to access remote (test)"
        return vrai_git(args, cwd=cwd)

    monkeypatch.setattr(dl, "_git", git_ls_remote_casse)
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    err = capsys.readouterr().err
    assert rc != 0, "la verification echouee doit etre un echec nomme"
    assert "GIT_PUBLISH_UNVERIFIED" in err
    # Le push a ATTERRI : la branche porte l'observation...
    assert len(_bare_lines(remote, "myia-ai-01")) == 1
    # ... mais le spool la conserve (elle n'est pas archivee).
    assert _spool_pending_count(state_dir) == 1

    monkeypatch.undo()
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    assert rc == 0, capsys.readouterr().out
    assert _spool_pending_count(state_dir) == 0, (
        "le rejeu doit DRAINER l'observation deja sur la branche ; sinon "
        "UNPOSTED est perpetuel et le remede documente boucle")


def test_fetch_en_echec_ne_laisse_pas_le_cache_autoriser(tmp_path, capsys, monkeypatch):
    """Fetch en echec : l'existence de la branche est INCONNUE.

    Elle peut porter le hold d'une autre machine, que ni la branche (illisible)
    ni le cache local (anterieur) ne montrent -- le cache ne peut donc pas
    repondre a la place de la source primaire : le gate rend UNREADABLE.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)

    # Le remote est INJOIGNABLE : ni le fetch ni ls-remote ne repondent.
    vrai_git = dl._git

    def git_reseau_casse(args, *, cwd):
        if args and args[0] in ("fetch", "ls-remote"):
            return 128, "", "fatal: reseau coupe (test)"
        return vrai_git(args, cwd=cwd)

    monkeypatch.setattr(dl, "_git", git_reseau_casse)
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION,
        "--entity", "myia-ai-01#gpu2", "--state-dir", str(state_dir),
        "--repo", str(work), "--json",
    ])
    out = capsys.readouterr().out
    assert rc == 1, "une source primaire illisible ne rend pas un device libre"
    payload = json.loads(out.strip().splitlines()[-1])
    assert payload["verdict"] == "UNREADABLE", payload
    assert "INCONNUE" in payload["reason"], payload
    assert "git (indisponible" in payload["source"], payload


def test_branche_absente_laisse_le_cache_local_repondre(tmp_path, capsys):
    """Branche jamais publiee (le fetch REUSSIT et la branche n'existe pas) :
    aucun hold n'existe nulle part, le cache local peut repondre NO_OBS.

    C'est ce qui permet a la premiere reservation d'une machine de passer le
    gate : le refus doit porter sur la branche INEXISTANTE, pas sur le cache.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION,
        "--entity", "myia-ai-01#gpu2", "--state-dir", str(state_dir),
        "--repo", str(work), "--json",
    ])
    out = capsys.readouterr().out
    payload = json.loads(out.strip().splitlines()[-1])
    assert payload["verdict"] in {"NO_OBS", "UNREADABLE"}, payload
    if payload["verdict"] == "UNREADABLE":
        # sans snapshot local, aucune source n'est lisible : fail-CLOSED.
        assert rc == 1
    else:
        assert rc == 0, "rien n'est publie : le device est libre"


def test_branche_publiee_lue_du_dernier_ref_local(tmp_path, capsys, monkeypatch):
    """Branche publiee + fetch en echec : le dernier ref local est LU POUR LE
    DIAGNOSTIC (son verdict est nomme), mais le gate rend UNREADABLE.

    Ce test pinnait l'ancien comportement (verdict rendu depuis le ref perime,
    `rc in (0, 1, 2)`) : c'est le finding Hermes 3 de la PR #22755. Le ref
    perime n'autorise plus rien.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0

    monkeypatch.setattr(
        dl, "fetch_git_ledger_branch",
        lambda *a, **k: "fatal: reseau coupe (test)",
    )
    capsys.readouterr()
    rc = dl.main([
        "check_pending", "--ledger", dl.GPU_RESERVATION,
        "--entity", "myia-ai-01#gpu2", "--state-dir", str(state_dir),
        "--repo", str(work), "--json", FROZEN,
        "--my-lane", "myia-ai-01:CoursIA-2",
    ])
    out = capsys.readouterr().out
    payload = json.loads(out.strip().splitlines()[-1])
    assert rc == 1, payload
    assert payload["verdict"] == "UNREADABLE", payload
    assert payload["source"].startswith("git (fetch impossible"), payload
    assert "cache" not in payload["source"], payload
    # Le diagnostic reste disponible : ce que le dernier ref local DIRAIT.
    assert payload["stale_ref"]["verdict"] == "OK_TO_RUN", payload
    assert "PERIMEE" in payload["reason"], payload


# --- revue Hermes de la PR #22755 : temoins d'integration --------------------
#
# Chaque test ci-dessous rejoue un defaut mesure par Hermes sur le vrai
# transport git (bare local + clone, aucun reseau) et rougit si le defaut
# revient. Ils ne remplacent pas un verdict par un faux organe : c'est
# exactement ce qui rendait le finding 1 invisible.


def _load_run_guarded():
    """Le lanceur reel, charge par chemin (ses propres tests sont Windows-only,
    car ils exercent le Job Object ; la garde d'admission, elle, ne l'est pas)."""
    path = Path(__file__).resolve().parents[1] / "ci" / "run_guarded.py"
    spec = importlib.util.spec_from_file_location("run_guarded_ledger_it", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _utc_offset(hours):
    """Un stamp UTC reel decale de ``hours`` : le gate du lanceur lit l'horloge
    (il ne passe pas ``--now``), la fenetre du hold doit donc l'encadrer."""
    moment = datetime.now(timezone.utc) + timedelta(hours=hours)
    return moment.strftime("%Y-%m-%dT%H:%M:%SZ")


def _append_live_gpu(state_dir, *, state, holder, observed_at, started_at,
                     expected_end, entity="myia-ai-01#gpu2"):
    payload = {
        "state": state,
        "holder": holder,
        "workload": "temoin hermes",
        "started_at": started_at,
        "expected_end": expected_end,
    }
    return dl.main([
        "append", "--ledger", dl.GPU_RESERVATION, "--entity", entity,
        "--actor", holder, "--observed-at", observed_at,
        "--evidence", "nvidia-smi", "--confidence", "high",
        "--fields-json", json.dumps(payload), "--state-dir", str(state_dir),
        "--quiet",
    ])


def _admission_by_run_guarded(guarded, monkeypatch, *, work, state_dir, lane,
                              entity="myia-ai-01#gpu2"):
    """La garde d'admission REELLE : `_gpu_gate_check` lance l'organe reel en
    sous-processus, qui lit la branche par le vrai git.

    Deux pointeurs seulement sont injectes, pour que l'organe vise le bac a
    sable et jamais l'etat de la machine : le depot (`--repo`) et le state-dir
    (variable d'environnement, heritee par le sous-processus).
    Rend ``(verdict, detail, admis)`` ; ``admis`` est le predicat de `main`.
    """
    real_organ = guarded._run_ledger_organ

    def organ_on_sandbox(args, timeout=120):
        if args and args[0] in ("check_pending", "publish"):
            args = [*args, "--repo", str(work)]
            # Le sous-processus lit l'horloge reelle, pas celle du
            # processus de test : injecter `--now` (horloge gelee ici)
            # aligne le gate sur les stamps du fixture (#36374).
            args = [*args, "--now", _utc_offset(0)]
        return real_organ(args, timeout=timeout)

    monkeypatch.setattr(guarded, "_run_ledger_organ", organ_on_sandbox)
    monkeypatch.setenv("COURSIA_LEDGER_STATE_DIR", str(state_dir))
    verdict, detail = guarded._gpu_gate_check(
        entity, lane, dl.GIT_LEDGER_REMOTE_DEFAULT
    )
    return verdict, detail, verdict in guarded.GPU_GATE_GREEN_VERDICTS


def test_run_guarded_refuse_le_gpu_tenu_par_une_autre_lane(tmp_path, monkeypatch):
    """Finding Hermes 1 (PR #22755) : un `held` reellement PUBLIE par la lane A
    doit refuser l'admission de la lane B sur le meme device.

    Avant le correctif, `run_guarded` consultait le gate sans `--my-lane` et
    le gate rendait OK_TO_RUN sur le hold d'autrui :
    ``{"verdict":"OK_TO_RUN","reason":"held by myia-ai-01:CoursIA (or matching)"}``.

    Trois temps, sur le meme transport git :
      1. controle : la branche porte un `released` -> B est admis (le refus
         mesure ensuite n'est donc pas un refus generalise) ;
      2. A publie un `held` vivant -> B est REFUSE ;
      3. le tenant A lui-meme reste admis (le correctif ne casse pas le cas
         legitime).
    """
    guarded = _load_run_guarded()
    _remote, work = _git_sandbox(tmp_path)
    state_a = _gpu_state(tmp_path / "lane-a")
    state_b = _gpu_state(tmp_path / "lane-b")
    lane_a, lane_b = "myia-ai-01:CoursIA", "myia-ai-01:CoursIA-2"

    # 1. controle RELEASED, publie par A.
    assert _append_live_gpu(
        state_a, state="released", holder=lane_a, observed_at=_utc_offset(-2),
        started_at=_utc_offset(-3), expected_end=_utc_offset(-2)) == 0
    assert _publish(state_a, work, "myia-ai-01", emit=True) == 0
    verdict, detail, admitted = _admission_by_run_guarded(
        guarded, monkeypatch, work=work, state_dir=state_b, lane=lane_b)
    assert (verdict, admitted) == ("RELEASED", True), detail

    # 2. A publie un hold vivant : B est refuse.
    assert _append_live_gpu(
        state_a, state="held", holder=lane_a, observed_at=_utc_offset(-1),
        started_at=_utc_offset(-1), expected_end=_utc_offset(2)) == 0
    assert _publish(state_a, work, "myia-ai-01", emit=True) == 0
    verdict, detail, admitted = _admission_by_run_guarded(
        guarded, monkeypatch, work=work, state_dir=state_b, lane=lane_b)
    assert verdict != "OK_TO_RUN", (verdict, detail)
    assert admitted is False, (verdict, detail)
    assert verdict == "HOLD", (verdict, detail)
    assert lane_a in detail, detail

    # 3. le tenant est admis sur sa propre fenetre.
    verdict, detail, admitted = _admission_by_run_guarded(
        guarded, monkeypatch, work=work, state_dir=state_b, lane=lane_a)
    assert (verdict, admitted) == ("OK_TO_RUN", True), detail


def _second_clone(remote, path):
    """Un autre siege qui publie sur le meme remote (son propre clone)."""
    _run_git(["git", "clone", "-q", str(remote), str(path)])
    _run_git(["git", "-C", str(path), "config", "user.email", "ledger@test.invalid"])
    _run_git(["git", "-C", str(path), "config", "user.name", "ledger test"])
    # Meme convention de nom de remote que le sandbox (le defaut de
    # publication), pour que ce siege exerce le meme chemin.
    _run_git([
        "git", "-C", str(path), "remote", "rename", "origin",
        dl.GIT_LEDGER_REMOTE_DEFAULT,
    ])
    return path


def test_fetch_en_echec_ref_perime_n_autorise_rien(tmp_path, capsys, monkeypatch):
    """Finding Hermes 3 (PR #22755) : une panne reseau ne doit pas autoriser
    un lancement depuis un ref git PERIME.

    Le remote porte d'abord RELEASED (le client le lit : son ref de suivi
    s'arrete la), puis un `held` plus recent d'une autre lane, publie depuis
    un autre clone. Le remote du client devient injoignable (vraie panne :
    URL vers un chemin inexistant, aucun mock du fetch). Avant le correctif,
    le gate lisait le vieux ref et rendait RELEASED, rc 0, et `run_guarded`
    admettait (`source` commencant par `git`). Il doit rendre UNREADABLE.
    """
    remote, client = _git_sandbox(tmp_path)
    publisher = _second_clone(remote, tmp_path / "publisher")
    state_pub = _gpu_state(tmp_path / "publisher-state")
    state_client = _gpu_state(tmp_path / "client-state")
    lane_a, lane_b = "myia-ai-01:CoursIA", "myia-ai-01:CoursIA-2"

    # 1. RELEASED publie ; le client le lit (controle : lecture fraiche).
    assert _append_live_gpu(
        state_pub, state="released", holder=lane_a, observed_at=_utc_offset(-2),
        started_at=_utc_offset(-3), expected_end=_utc_offset(-2)) == 0
    assert _publish(state_pub, publisher, "myia-ai-01", emit=True) == 0
    capsys.readouterr()
    gate = [
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", "myia-ai-01#gpu2",
        "--repo", str(client), "--state-dir", str(state_client), "--json",
        "--my-lane", lane_b,
    ]
    assert dl.main(gate) == 0
    fresh = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert (fresh["verdict"], fresh["source"]) == ("RELEASED", "git"), fresh

    # 2. Une autre lane reprend le device : held plus recent sur le remote.
    assert _append_live_gpu(
        state_pub, state="held", holder=lane_a, observed_at=_utc_offset(-1),
        started_at=_utc_offset(-1), expected_end=_utc_offset(2)) == 0
    assert _publish(state_pub, publisher, "myia-ai-01", emit=True) == 0

    # 3. Panne reseau cote client SEULEMENT : son ref de suivi reste RELEASED.
    _run_git([
        "git", "-C", str(client), "remote", "set-url", dl.GIT_LEDGER_REMOTE_DEFAULT,
        str(tmp_path / "injoignable.git"),
    ])
    for source in ("auto", "git"):
        capsys.readouterr()
        rc = dl.main([*gate, "--source", source])
        payload = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
        assert payload["verdict"] != "RELEASED", (source, payload)
        assert payload["verdict"] == "UNREADABLE", (source, payload)
        assert rc == 1, (source, rc, payload)
        # Le ref perime est nomme pour le diagnostic, pas tu.
        assert payload["stale_ref"]["verdict"] == "RELEASED", payload

    # 4. La garde de lancement reelle n'admet pas.
    guarded = _load_run_guarded()
    verdict, detail, admitted = _admission_by_run_guarded(
        guarded, monkeypatch, work=client, state_dir=state_client, lane=lane_b)
    assert admitted is False, (verdict, detail)
    assert verdict == "UNREADABLE", (verdict, detail)


def _spool_ids(state_dir, *, posted):
    """Les `observation_id` du spool : en attente, ou deja archives (`posted`)."""
    spool = state_dir / dl.GPU_RESERVATION / "spool"
    if not posted:
        return {
            str(item["observation"]["observation_id"])
            for item in dl.spool_pending(spool, ledger=dl.GPU_RESERVATION)
        }
    ids = set()
    for path in sorted((spool / "posted").glob("*.json")):
        archived = dl.parse_envelope(path.read_text(encoding="utf-8"))
        ids.add(str(archived["observation_id"]))
    return ids


def _remote_ids(remote, machine):
    return {
        str(dl.parse_envelope(line)["observation_id"])
        for line in _bare_lines(remote, machine)
    }


def test_deux_publieurs_meme_fichier_aucune_observation_perdue(tmp_path, monkeypatch):
    """Finding Hermes 2 (PR #22755) : deux lanes de la meme machine publient
    des observations DIFFERENTES dans le MEME fichier, depuis le meme depot.

    Complement du cas `two_machines_two_files_no_conflict` : la course est
    ici sur un seul fichier. L'entrelacement est force, sans sommeil : le
    publieur B lit la branche, puis s'arrete juste avant de fabriquer son
    commit ; A publie de bout en bout (son push deplace la tete distante et
    son `update-ref` le ref de suivi) ; B reprend.

    Avant le correctif, B relisait le ref au moment de `commit-tree` : son
    commit avait pour parent la tete de A mais le fichier d'avant A. La
    poussee etait un fast-forward, acceptee, et la ligne de A disparaissait ;
    le spool de A, deja vide, ne la republiait jamais. `GIT_PUBLISH_SCOPE`
    ne voyait rien (un seul chemin touche).
    """
    remote, work = _git_sandbox(tmp_path)
    state_a = _gpu_state(tmp_path / "lane-a")
    state_b = _gpu_state(tmp_path / "lane-b")
    lane_a, lane_b = "myia-ai-01:CoursIA", "myia-ai-01:CoursIA-2"

    # La branche et le fichier existent deja (le defaut exige une tete a
    # deplacer) : un `released` publie par A.
    assert _append_live_gpu(
        state_a, state="released", holder=lane_a, observed_at="2026-10-26T08:00:00Z",
        started_at="2026-10-26T07:00:00Z", expected_end="2026-10-26T08:00:00Z") == 0
    assert _publish(state_a, work, "myia-ai-01", emit=True) == 0
    seed_ids = _remote_ids(remote, "myia-ai-01")
    assert len(seed_ids) == 1

    # Deux observations differentes, une par lane, sur le meme fichier.
    assert _append_live_gpu(
        state_a, state="held", holder=lane_a, observed_at="2026-10-26T09:00:00Z",
        started_at="2026-10-26T09:00:00Z", expected_end="2026-10-26T11:00:00Z") == 0
    assert _append_live_gpu(
        state_b, state="held", holder=lane_b, observed_at="2026-10-26T09:01:00Z",
        started_at="2026-10-26T09:01:00Z", expected_end="2026-10-26T10:00:00Z") == 0
    (id_a,) = _spool_ids(state_a, posted=False)
    (id_b,) = _spool_ids(state_b, posted=False)
    assert id_a != id_b

    b_before_commit = threading.Event()
    a_done = threading.Event()
    real_git = dl._git
    paused = []
    pushes_b = []

    def interleaved_git(args, *, cwd):
        is_b = threading.current_thread().name == "publieur-B"
        if is_b and args and args[0] == "push":
            pushes_b.append(list(args))
        # B s'arrete UNE fois, sur l'`add` de son fichier : il a deja lu la
        # branche, il n'a pas encore fabrique son commit.
        if is_b and not paused and args and args[0] == "add":
            paused.append(True)
            b_before_commit.set()
            if not a_done.wait(120):
                raise RuntimeError("A n'a jamais termine : entrelacement non joue")
        return real_git(args, cwd=cwd)

    monkeypatch.setattr(dl, "_git", interleaved_git)
    result_b = {}

    def publish_b():
        try:
            result_b["rc"] = _publish(state_b, work, "myia-ai-01", emit=True)
        except BaseException as exc:  # rendu au thread principal, jamais avale
            result_b["exc"] = exc

    thread_b = threading.Thread(target=publish_b, name="publieur-B")
    thread_b.start()
    try:
        assert b_before_commit.wait(120), "B n'a jamais atteint son commit"
        assert _publish(state_a, work, "myia-ai-01", emit=True) == 0
    finally:
        a_done.set()
        thread_b.join(180)
    assert not thread_b.is_alive()
    assert "exc" not in result_b, result_b.get("exc")
    assert paused == [True], "l'entrelacement doit avoir ete joue"

    on_branch = _remote_ids(remote, "myia-ai-01")
    both_survived = id_a in on_branch and id_b in on_branch
    assert both_survived, {
        "BOTH_SURVIVED": both_survived, "id_a": id_a, "id_b": id_b,
        "branche": sorted(on_branch), "rc_b": result_b.get("rc"),
        "poussees_b": len(pushes_b),
    }
    assert seed_ids <= on_branch
    assert result_b.get("rc") == 0, result_b
    # Le mecanisme attendu : la premiere poussee de B, fabriquee sur la tete
    # d'avant A, n'est pas un fast-forward -- rejetee, puis rejouee sur
    # l'arbre relu. Une seule poussee voudrait dire que B a ecrase A.
    assert len(pushes_b) == 2, pushes_b
    # Aucun spool n'a ete vide d'une observation absente de la branche.
    for name, state in (("A", state_a), ("B", state_b)):
        drained = _spool_ids(state, posted=True)
        assert drained <= on_branch, (name, sorted(drained - on_branch))
        assert _spool_ids(state, posted=False) == set(), name
    # L'historique distant est lineaire et en ajout seul : chaque commit de la
    # branche garde toutes les lignes de son parent.
    revs = _run_git(["git", "--git-dir", str(remote), "rev-list", "--reverse",
                     f"refs/heads/{dl.GIT_LEDGER_BRANCH}"]).split()
    previous = set()
    for rev in revs:
        text = _bare_show(remote, f"{rev}:gpu-reservation/myia-ai-01.jsonl")
        ids = {str(dl.parse_envelope(line)["observation_id"])
               for line in text.splitlines() if line.strip()}
        assert previous <= ids, (rev, sorted(previous - ids))
        previous = ids


def test_spool_non_draine_si_l_observation_manque_au_commit_pousse(
        tmp_path, capsys, monkeypatch):
    """Finding Hermes 2, second volet : le spool ne se vide que des
    identifiants RETROUVES dans le commit pousse.

    La lecture du fichier pousse est rendue vide APRES la poussee (le
    commit lui-meme est correct et la verification d'ajout seul, faite
    avant la poussee, passe) : le drain doit refuser, nommer l'observation
    et laisser le spool intact, au lieu de vider sur la foi d'un code de
    retour.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0
    (obs_id,) = _spool_ids(state_dir, posted=False)

    real_git = dl._git
    pushed = []

    def show_empty_after_push(args, *, cwd):
        if args and args[0] == "push":
            pushed.append(True)
        if pushed and args and args[0] == "show":
            return 0, "", ""
        return real_git(args, cwd=cwd)

    monkeypatch.setattr(dl, "_git", show_empty_after_push)
    capsys.readouterr()
    rc = _publish(state_dir, work, "myia-ai-01", emit=True)
    err = capsys.readouterr().err
    assert pushed, "la poussee doit avoir eu lieu"
    assert rc != 0, ("spool draine sans verifier le commit pousse", rc,
                     _spool_ids(state_dir, posted=True))
    assert "GIT_PUBLISH_LOSS" in err, err
    assert obs_id in err, err
    assert _spool_ids(state_dir, posted=False) == {obs_id}
    assert _spool_ids(state_dir, posted=True) == set()
    # Rejeu sans l'anomalie : l'observation est sur la branche, elle draine.
    monkeypatch.undo()
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0
    assert _spool_pending_count(state_dir) == 0
    assert obs_id in _remote_ids(remote, "myia-ai-01")
def test_publish_never_runs_the_host_repository_pre_push_hook(tmp_path, capsys):
    """Le push du registre ne doit PAS declencher le hook ``pre-push`` du depot.

    Sur le depot hote (``jsboige/CoursIA``), le hook installe par git-lfs
    appelle ``git show-ref`` : quand le depot porte ~35 000 refs, ce
    ``show-ref`` prend ~30 s, la publication du registre sortait du budget de
    300 s de la garde ``run_guarded.py``, et la fenetre GPU etait refusee en
    fail-closed -- avec un hold que la flotte lisait encore comme une
    reservation. Un commit de registre ne peut pas porter d'objet LFS : le
    hook n'a rien a y faire, et son cout est le seul effet de bord mesure.
    """
    remote, work = _git_sandbox(tmp_path)
    state_dir = _gpu_state(tmp_path)
    assert _append_hold(state_dir) == 0

    marker = tmp_path / "pre-push-ran"
    hooks = work / ".git" / "hooks"
    hooks.mkdir(parents=True, exist_ok=True)
    hook = hooks / "pre-push"
    hook.write_text(
        "#!/bin/sh" + chr(10) + 'printf ran > "' + marker.as_posix() + '"' + chr(10) + "exit 0" + chr(10),
        encoding="utf-8", newline=chr(10),
    )
    # Le bit executable est ce qui fait du hook un temoin : git IGNORE un
    # `pre-push` en 0o644 (umask 022, le cas de la CI Linux) et le test
    # passerait alors sans le correctif -- mesure du rejeu d'audit du
    # 28/11 sur cette PR (rapport Hermes, revue 08:23Z).
    hook.chmod(0o755)

    capsys.readouterr()
    assert _publish(state_dir, work, "myia-ai-01", emit=True) == 0
    assert not marker.exists(), (
        "le hook pre-push du depot a ete execute par la publication du "
        "registre ; le push doit le contourner (--no-verify)"
    )

