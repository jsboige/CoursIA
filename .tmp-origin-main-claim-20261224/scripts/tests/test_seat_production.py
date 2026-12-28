"""Tests de scripts/coordination/seat_production.py (attribution et agregation, sans reseau)."""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "coordination"))
sys.path.insert(0, str(ROOT))

import seat_production as sp  # noqa: E402


def test_pr_seat_reads_grain_tag_first():
    pr = {"body": "Grain: MED/readme -- lane myia-po-2024:CoursIA\n\nLane: myia-ai-01:CoursIA",
          "headRefName": "wt/vibe-relay-x", "author": {"login": "jsboige"}}
    assert sp.pr_seat(pr) == "myia-po-2024:CoursIA"


def test_pr_seat_fallbacks_are_named_never_guessed():
    assert sp.pr_seat({"body": "texte\n\nLane: myia-po-2027:CoursIA-2"}) == "myia-po-2027:CoursIA-2"
    assert sp.pr_seat({"body": "", "headRefName": "wt/vibe-relay-g52"}) == "bonus:vibe"
    assert sp.pr_seat({"body": "", "headRefName": "codex/fix"}) == "cloud:openai"
    assert sp.pr_seat({"body": "", "headRefName": "claude/x"}) == "cloud:claude"
    assert sp.pr_seat({"body": "", "headRefName": "copilot/fix-1"}) == "bonus:copilot"
    assert sp.pr_seat({"body": "", "headRefName": "f", "author": {"login": "someone"}}) == \
        "non-attribue:someone"


def test_text_seat_trailer_names_the_poster_not_the_served_lane():
    # Le coordinateur pose un claim au nom d'une autre lane : le siege qui poste est le sien.
    body = "[CLAIMED] lane myia-po-2028:claudish -- essai\n\nLane: myia-ai-01:CoursIA"
    assert sp.text_seat(body, "jsboige") == "myia-ai-01:CoursIA"


def test_text_seat_variants():
    assert sp.text_seat("x\n\nLane myia-po-2025:CoursIA", "jsboige") == "myia-po-2025:CoursIA"
    assert sp.text_seat("x\n[Lane myia-po-2027:CoursIA]", "jsboige") == "myia-po-2027:CoursIA"
    assert sp.text_seat("[Hermes] COMMENT_WITH_CONCERNS ...", "clusterManager-Myia") == "bot:hermes"
    assert sp.text_seat("APPROVE a la tete abc (lane myia-ai-01:CoursIA, cycle c1).",
                        "myia-ai-01") == "myia-ai-01:CoursIA"
    assert sp.text_seat("[CLOSURE PREFLIGHT]\n...", "coursia-lane-po-2025[bot]") == \
        "app:myia-po-2025"
    assert sp.text_seat("rien", "github-actions[bot]") == "bot:github-actions"
    assert sp.text_seat("rien", "jsboige") == "login:jsboige"


def test_comment_kind():
    assert sp.comment_kind("[CLAIMED] lane x") == "claim"
    assert sp.comment_kind("[CLAIMED-AMEND] lane x -- paths: a") == "claim"
    assert sp.comment_kind("[DELIVERED] PR #1") == "claim"
    assert sp.comment_kind("[CLOSURE PREFLIGHT]\n...") == "dossier"
    assert sp.comment_kind("[ADJOINT PREFLIGHT] tete abc") == "dossier"
    assert sp.comment_kind("[OVERRIDE] lane myia-ai-01:CoursIA") == "override"
    assert sp.comment_kind("**[Hermes]** LGTM") == "hermes"
    assert sp.comment_kind("Merci pour la PR") == "autre"


def test_role_of():
    assert sp.role_of("myia-po-2025:CoursIA-2") == "adjoint"
    assert sp.role_of("myia-po-2027:CoursIA") == "worker"
    assert sp.role_of("bot:hermes") == "bot"
    assert sp.role_of("app:myia-po-2025") == "App de machine"
    assert sp.role_of("bonus:vibe") == "bonus"
    assert sp.role_of("login:jsboige") == "autre"


def test_aggregate_counts_each_face_and_keeps_expected_zeros():
    created = [{"body": "Grain: LIGHT/docs -- lane myia-po-2023:CoursIA", "state": "OPEN"},
               {"body": "Grain: LIGHT/docs -- lane myia-po-2023:CoursIA", "state": "MERGED"}]
    merged = [{"body": "Grain: DEEP/lean -- lane myia-po-2026:CoursIA-2"}]
    reviews = [{"login": "myia-ai-01", "state": "APPROVED",
                "body": "APPROVE a la tete x (lane myia-ai-01:CoursIA)."},
               {"login": "myia-ai-01", "state": "CHANGES_REQUESTED",
                "body": "x\n\nLane: myia-ai-01:CoursIA"}]
    comments = [{"login": "jsboige", "body": "[CLOSURE PREFLIGHT]\n\nLane: myia-po-2025:CoursIA-2"}]
    table = sp.aggregate(created, merged, reviews, comments, expect=["myia-po-2027:CoursIA-2"])
    assert table["myia-po-2023:CoursIA"]["pr_ouvertes"] == 2
    assert table["myia-po-2023:CoursIA"]["pr_encore_ouvertes"] == 1
    assert table["myia-po-2026:CoursIA-2"]["pr_fusionnees"] == 1
    coord = table["myia-ai-01:CoursIA"]
    assert (coord["reviews"], coord["approve"], coord["changes"]) == (2, 1, 1)
    assert table["myia-po-2025:CoursIA-2"]["dossier"] == 1
    assert table["myia-po-2027:CoursIA-2"]["pr_ouvertes"] == 0


def test_render_markdown_has_one_row_per_seat():
    table = sp.aggregate([], [], [], [], expect=["myia-po-2027:CoursIA", "bot:hermes"])
    md = sp.render_markdown(table, "2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z")
    assert "| myia-po-2027:CoursIA | worker |" in md
    assert "| bot:hermes | bot |" in md
    # worker avant bot
    assert md.index("myia-po-2027:CoursIA") < md.index("bot:hermes")
