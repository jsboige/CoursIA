from __future__ import annotations

import importlib.util
from pathlib import Path

MODULE = Path(__file__).resolve().parents[1] / "defect_stages.py"
SPEC = importlib.util.spec_from_file_location("defect_stages", MODULE)
assert SPEC and SPEC.loader
subject = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(subject)


def test_reserve_signal_is_counted_at_each_named_review_stage():
    pr = {
        "number": 1,
        "title": "sample",
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": [
            {"author": {"login": "copilot-pull-request-reviewer"}, "state": "COMMENTED",
             "body": "VERDICT: CONCERNS", "submittedAt": "2026-11-30T10:00:00Z"},
            {"author": {"login": "myia-ai-01"}, "state": "CHANGES_REQUESTED",
             "body": "R1", "submittedAt": "2026-11-30T11:00:00Z"},
            {"author": {"login": "human-reviewer"}, "state": "CHANGES_REQUESTED",
             "body": "Change this", "submittedAt": "2026-11-30T12:00:00Z"},
        ]},
        "comments": {"nodes": []},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {"bot": 1, "coordinateur": 1}
    assert result["post_merge_rework_signal"] is False


def test_post_merge_reserve_is_counted_as_rework_signal():
    pr = {
        "number": 2,
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": []},
        "comments": {"nodes": [
            {"author": {"login": "myia-ai-01"}, "body": "[ACTION] Réserve découverte après merge",
             "createdAt": "2026-12-01T11:00:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["post_merge_rework_signal"] is True


def test_post_merge_noise_and_infrastructure_red_are_not_defect_signals():
    pr = {
        "number": 3,
        "mergedAt": "2026-12-01T10:00:00Z",
        "reviews": {"nodes": [
            {"author": {"login": "myia-ai-01"}, "state": "COMMENTED",
             "body": "[DIAG] Runner timeout; réseau indisponible", "submittedAt": "2026-11-30T09:00:00Z"},
        ]},
        "comments": {"nodes": [
            {"author": {"login": "github-actions[bot]"}, "body": "CI failed: timeout", "createdAt": "2026-12-01T10:30:00Z"},
            {"author": {"login": "myia-ai-01"}, "body": "[ACTION] Runner network timeout rerun", "createdAt": "2026-12-01T10:45:00Z"},
        ]},
    }
    result = subject.classify_pr(pr)
    assert result["defect_signals_by_stage"] == {}
    assert result["post_merge_rework_signal"] is False


def test_measure_refuses_invalid_window_before_network_access(tmp_path: Path):
    try:
        subject.measure(0, tmp_path / "missing.jsonl")
    except ValueError as exc:
        assert "entre 1 et 90" in str(exc)
    else:
        raise AssertionError("zero-day measurement must be rejected")
