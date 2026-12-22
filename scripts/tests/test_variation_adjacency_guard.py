#!/usr/bin/env python3
"""Unit tests for variation_adjacency_guard.py -- the G-VAR-3 organ (#11170).

G-VAR-3 (variation-protocol.md §2) bans two consecutive grains of the same
LIGHT genre for a lane. The acceptance cases come straight from the issue:
#11136 (`LIGHT/docs -- prev: LIGHT/docs 11134`) was MERGED on the night of
2026-08-15/16 with no gate tripping, #11165 (`LIGHT/docs -- prev:
MED/notebook-python`) is the legitimately-different counter-example, and the
first-grain exemption (`prev: none (premier grain)`) must never be flagged.

Run:
    python -m pytest scripts/tests/test_variation_adjacency_guard.py
"""
import ast
import json
import re
import sys
from pathlib import Path

import yaml

# Insert `scripts/` (for grain_tag + variation_light_cap) and `scripts/ci/`
# (for the script under test).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import check_variation_exemptions as exemptions  # noqa: E402
import variation_adjacency_guard as vag  # noqa: E402
import variation_adjacency_decision as decision  # noqa: E402

# The two night-of-2026-08-15/16 cases, verbatim tags from issue #11170.
CASE_11136 = "Grain: LIGHT/docs -- lane myia-po-2023:CoursIA -- prev: LIGHT/docs 11134"
CASE_11165 = "Grain: LIGHT/docs -- lane myia-po-2023:CoursIA -- prev: MED/notebook-python"


def test_11136_replay_blocks():
    # The merged-without-question case: same LIGHT genre twice -> BLOCK
    # (measured, on the merged sequence -- #15184 keeps the ban on measured data).
    v = vag.check(CASE_11136, merged_prev=("docs", 11134))
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["adjacent"] is True
    assert v["genre"] == "docs"
    assert v["prev_genre"] == "docs"


def test_11165_replay_passes():
    # The legitimately-different case: docs then notebook-python -> PASS.
    v = vag.check(CASE_11165)
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is False


def test_blocking_reason_names_genres_and_lane():
    # The issue demands the error message cite BOTH genres and the lane, so
    # the failure is debuggable from the job log alone.
    v = vag.check(CASE_11136, merged_prev=("docs", 11134))
    assert "docs" in v["reason"]
    assert "myia-po-2023:CoursIA" in v["reason"]
    assert "UN AUTRE genre" in v["reason"]


def test_first_grain_exemption():
    # `prev: none (premier grain)` -> PASS, no predecessor to compare.
    v = vag.check(
        "Grain: LIGHT/docs -- lane myia-po-2023:CoursIA -- prev: none (premier grain)"
    )
    assert v["guard_pass"] is True
    assert v["adjacent"] is False


def test_prev_absent_is_not_reflagged():
    # A missing prev: is covered by the variation-tag-prev-absent label and
    # the tag-required job -- this organ must not double-flag it.
    v = vag.check("Grain: LIGHT/docs -- lane myia-po-2023:CoursIA")
    assert v["guard_pass"] is True
    assert v["adjacent"] is False


def test_no_tag_is_not_reflagged():
    # Missing Grain tag -> covered by check-variation-tag-required.
    v = vag.check("Some body with no Grain tag at all.")
    assert v["guard_pass"] is True
    assert v["adjacent"] is False


def test_different_genres_pass():
    v = vag.check(
        "Grain: MED/genai -- lane myia-po-2023:CoursIA -- prev: MED/guard #11200"
    )
    assert v["guard_pass"] is True
    assert v["adjacent"] is False


def test_deep_med_adjacency_is_advisory():
    # Same DEEP/MED domain-core genre twice: §2 allows it "si chacun est une
    # substance genument distincte" -- label, never block.
    v = vag.check(
        "Grain: DEEP/lean -- lane myia-po-2026:CoursIA -- prev: DEEP/lean #9999"
    )
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is True
    assert "advisory" in v["reason"]


def test_every_light_genre_blocks():
    # The full LIGHT set {guard, ledger, docs, readme, test} bans adjacency.
    for genre in ("guard", "ledger", "docs", "readme", "test"):
        v = vag.check(
            f"Grain: LIGHT/{genre} -- lane x:y -- prev: LIGHT/{genre} #1",
            merged_prev=(genre, 1))
        assert v["guard_pass"] is False, f"{genre} adjacency must block"
        assert v["blocking"] is True


def test_aliases_normalised_before_comparison():
    # `docs-translation` folds to `docs` via the alias table: two grains of
    # the same work under invented labels must still trip the ban (§1).
    v = vag.check(
        "Grain: LIGHT/docs -- lane myia-po-2025:CoursIA-2 -- prev: LIGHT/docs-translation #100",
        merged_prev=("docs", 100),
    )
    assert v["guard_pass"] is False
    assert v["prev_genre"] == "docs"


def test_tier_of_prev_does_not_matter():
    # The ban compares GENRES, not tiers: LIGHT/docs after MED/docs is the
    # same violation (the MED/readme defect case of #10020). Measured via the
    # merged-sequence so the ban rests on data the lane produced, not the
    # frozen `prev:` field (#15184).
    v = vag.check(
        "Grain: LIGHT/docs -- lane myia-po-2023:CoursIA -- prev: MED/docs #200",
        merged_prev=("docs", 200),
    )
    assert v["guard_pass"] is False
    assert v["blocking"] is True


def test_empty_inputs_pass():
    assert vag.check(None)["guard_pass"] is True
    assert vag.check("")["guard_pass"] is True


# --- G-VAR-3 override, clause 24h (#11708) --------------------------------
#
# variation-protocol section 3 grants the coordinator a decision -- "Passe
# 24 h : merger, ou fermer en nommant le remplacant" -- that the gate could
# not hear, so a correctly-blocked PR aged forever. These cases pin BOTH
# directions: the override must work, and it must not become a silent waiver.

_BLOCKED = ("Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- "
            "prev: LIGHT/guard #11675")


def _ov(author, body):
    return vag.parse_override([{"author": author, "body": body}])


def test_override_absent_still_blocks():
    # POSITIVE CONTROL. A gate whose whole lot passes is indistinguishable
    # from a gate that is unplugged: without a marker, the real adjacency
    # must still fail. This is the case that proves the other six mean
    # something.
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=None)
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    # and the message must name the way out, not just the ban
    assert "G-VAR-3 OVERRIDE" in v["reason"]


def test_override_by_coordinator_lifts_with_named_replacement():
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01",
        "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: lean"))
    assert v["guard_pass"] is True
    assert v["overridden"] is True
    assert v["override_next"] == "lean"
    assert v["adjacent"] is True  # the adjacency was REAL; it is waived, not denied


def test_override_by_worker_is_ignored():
    # A lane cannot self-exempt -- the whole point of writing the arbitration
    # down (#10223 precedent on lane claims).
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-po-2026",
        "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: lean"))
    assert v["guard_pass"] is False


def test_override_without_replacement_is_ignored():
    # "HOLD sans remplacement = echec coordinateur" (section 3): a marker
    # naming no successor is not a decision, it is an abdication.
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01", "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA"))
    assert v["guard_pass"] is False


def test_override_naming_the_blocking_genre_is_vacuous():
    # A waiver that promises to replay the same adjacency is not a waiver.
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01",
        "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: guard"))
    assert v["guard_pass"] is False
    assert "n'en est pas une" in v["reason"]


def test_override_replacement_goes_through_the_alias_table():
    # Same normalisation as the genre comparison itself: `slidev` folds to
    # `slides`, so a coordinator writing either names the same successor.
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01",
        "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: slidev"))
    assert v["guard_pass"] is True
    assert v["override_next"] == "slides"


def test_override_genre_outside_the_enum_passes_through():
    # variation-protocol section 1: a genre outside the list is an alias the
    # merge-gate normalises, "pas une violation" -- so an unrecognised
    # successor is kept verbatim rather than dropping the marker. It still
    # lifts, because what makes an override non-vacuous is that it DIFFERS
    # from the blocking genre, not that it sits in the enum.
    # (#13475 note: the historical example word `documentation` now resolves
    # to `docs` through the alias table -- replaced with a word that is
    # still genuinely outside the enum, which is what this test pins.)
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01",
        "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: fictioninedit"))
    assert v["guard_pass"] is True
    assert v["override_next"] == "fictioninedit"


def test_last_coordinator_marker_wins():
    ov = vag.parse_override([
        {"author": "myia-po-2026", "body": "[G-VAR-3 OVERRIDE] next: lean"},
        {"author": "myia-ai-01", "body": "[G-VAR-3 OVERRIDE] next: qc"},
    ])
    assert ov is not None and ov["next_genre"] == "qc"
    assert vag.check(_BLOCKED, merged_prev=("guard", 11675), override=ov)["guard_pass"] is True


def test_override_does_not_touch_the_advisory_branch():
    # DEEP/MED adjacency was never blocking; the override must not turn it
    # into something else.
    v = vag.check(
        "Grain: DEEP/lean -- lane myia-po-2026:CoursIA -- prev: DEEP/lean #11600",
        override=_ov("myia-ai-01", "[G-VAR-3 OVERRIDE] next: qc"))
    assert v["guard_pass"] is True
    assert v["adjacent"] is True
    assert v.get("overridden") is not True


def test_parse_override_tolerates_gh_author_object():
    # `gh pr view --json comments` nests the login; accept both shapes.
    ov = vag.parse_override([{"author": {"login": "myia-ai-01"},
                              "body": "[G-VAR-3 OVERRIDE] next: lean"}])
    assert ov is not None and ov["author"] == "myia-ai-01"


def test_parse_override_empty_and_malformed():
    assert vag.parse_override(None) is None
    assert vag.parse_override([]) is None
    assert vag.parse_override(
        [{"author": "myia-ai-01", "body": "rien a voir"}]) is None


# --- Malformed override is ANNOUNCED, never confusable with absent (#12096) --
#
# #11963: the coordinator posted `[G-VAR-3 OVERRIDE] lane <...>` with the
# marker ending at the lane echo -- `next:` never came. parse_override
# returned None, the SAME value as "no comment of the coordinator at all",
# the gate re-blocked mute, and the coordinator read the silence as the guard
# ignoring the arbitration. "Rejete" and "absent" must never share a return
# value. A helper returning only the negative control proves nothing: an
# unplugged organ produces the same output -- these tests pin the WORDS.

def test_malformed_override_missing_next_is_announced():
    # Acceptance negative A of #12096: coordinator marker WITHOUT `next:`.
    # The gate must block AND the verdict must name the rejected marker,
    # its author, and the reason -- this is the #11963 shape verbatim.
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01", "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA"))
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["overridden"] is False
    assert "lu et rejete" in v["reason"]
    assert "myia-ai-01" in v["reason"]
    assert "`next:` manquant" in v["reason"]
    assert "Forme attendue" in v["reason"]


def test_malformed_override_next_off_line_is_announced():
    # Acceptance negative B of #12096: `next:` on the LINE FOLLOWING the
    # marker -- the exact form that failed in #11963 (the regex is
    # single-line by design, CommonMark-style; the remedy is feedback, not
    # multiline parsing).
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01",
        "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA\nnext: lean"))
    assert v["guard_pass"] is False
    assert "pas sur la meme ligne" in v["reason"]
    assert "lu et rejete" in v["reason"]


def test_malformed_override_bad_genre_shape_is_announced():
    # `next:` whose value is not a genre shape (digit-first, punctuation):
    # the third malformed clause of #12096. Distinct from out-of-enum
    # genres, which pass through verbatim (section 1 -- see
    # test_override_genre_outside_the_enum_passes_through).
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01", "[G-VAR-3 OVERRIDE] next: 123"))
    assert v["guard_pass"] is False
    assert "n'est pas un genre" in v["reason"]
    assert v["override_rejected"]["author"] == "myia-ai-01"


def test_override_rejected_field_is_named_and_absence_means_unread():
    # Acceptance 5 of #12096: the added verdict field is NAMED so a future
    # reader of the verdict knows its absence means "no coordinator marker
    # read", never "not looked".
    v_bad = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01", "[G-VAR-3 OVERRIDE] sans next"))
    assert v_bad["override_rejected"]["reason"]  # named, carries the reason
    v_clean = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=None)
    assert "override_rejected" not in v_clean  # absent = nothing was read
    # the vacuous next:-names-the-blocked-genre case carries the field too
    v_vacuous = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01", "[G-VAR-3 OVERRIDE] next: guard"))
    assert v_vacuous["override_rejected"]["author"] == "myia-ai-01"


def test_malformed_override_by_worker_stays_invisible():
    # Acceptance negative C of #12096, documented choice: a WORKER-authored
    # malformed marker remains indistinguishable from absent (a lane cannot
    # self-exempt, and a worker's marker carries no arbitration to reject).
    # It blocks, and announces nothing -- same as a well-formed worker marker.
    ov = vag.parse_override([{"author": "myia-po-2026",
                              "body": "[G-VAR-3 OVERRIDE] sans next"}])
    assert ov is None
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=ov)
    assert v["guard_pass"] is False
    assert "override_rejected" not in v


def test_well_formed_override_still_lifts_after_12096():
    # POSITIVE CONTROL of the #12096 batch: the three-state parse did not
    # break the path it exists to serve. Same shape as
    # test_override_by_coordinator_lifts_with_named_replacement, kept here
    # so the malformed cases above are provably not passing by accident of
    # a disconnected helper.
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=_ov(
        "myia-ai-01", "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: qc"))
    assert v["guard_pass"] is True
    assert v["overridden"] is True
    assert v["override_next"] == "qc"


def test_13730_jsboige_is_NOT_a_coordinator_login():
    # #13730 mirror of #13316: `jsboige` is the shared push identity of
    # every lane, not a coordinator. A well-formed override authored by
    # `jsboige` is therefore INVISIBLE to parse_override (worker cannot
    # self-exempt by section 1 + choice C of #12096), and the gate stays
    # down. This pins the post-#13316 hardening at the adjacency organ.
    ov = vag.parse_override([
        {"author": "jsboige", "body": "[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- next: qc"},
    ])
    assert ov is None  # invisible: shared-identity author is not a coordinator
    v = vag.check(_BLOCKED, merged_prev=("guard", 11675), override=ov)
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["overridden"] is False


def test_parse_override_malformed_reasons_distinct():
    # The three malformed clauses produce three DISTINCT reasons -- a single
    # generic "malformed" message would put the diagnosis burden back on the
    # coordinator (#12096: "avec la raison et la forme attendue").
    r_missing = vag.parse_override([{"author": "myia-ai-01",
                                     "body": "[G-VAR-3 OVERRIDE] lane x:y"}])
    r_offline = vag.parse_override([{"author": "myia-ai-01",
                                     "body": "[G-VAR-3 OVERRIDE] lane x:y\nnext: lean"}])
    r_shape = vag.parse_override([{"author": "myia-ai-01",
                                   "body": "[G-VAR-3 OVERRIDE] next: 7days"}])
    assert "manquant" in r_missing["malformed"]
    assert "meme ligne" in r_offline["malformed"]
    assert "n'est pas un genre" in r_shape["malformed"]


# --- A prose MENTION must not revoke a valid earlier override (#13261) -------
#
# #13234, run 33111721678: the gate went red 62 s after a coordinator review
# comment that merely QUOTED the marker between backticks to explain a
# check_unaddressed_nits false positive. parse_override scanned the thread
# newest-first and RETURNED on the malformed branch, so the later mention
# masked the valid override posted 3h49 earlier. Two fixes, tested here
# together and separately: (a) the malformed verdict becomes a FALLBACK --
# the scan continues and only concludes "malformed" when no well-formed
# marker exists; (b) code spans/blocks are stripped before matching, so
# discussing the marker in backticks arms nothing.

_OVERRIDE_13261_OK = ("[G-VAR-3 OVERRIDE] lane myia-po-2026:CoursIA -- "
                      "next: lean")
_MENTION_BACKTICK = ("Le faux positif de check_unaddressed_nits : ce n'est "
                     "pas un `[G-VAR-3 OVERRIDE]` manquant, la lane est "
                     "conforme.")
_MENTION_PLAIN = ("Pour rappel le marqueur [G-VAR-3 OVERRIDE] exige un "
                  "remplacant nomme apres la mention next, sur la meme "
                  "ligne que le marqueur.")


def test_13261_case_C_backtick_mention_after_override_keeps_it():
    # Route (b): the quoted marker is stripped, the mention comment carries
    # no marker at all, the valid override below it survives.
    ov = vag.parse_override([
        {"author": "myia-ai-01", "body": _OVERRIDE_13261_OK},
        {"author": "myia-ai-01", "body": _MENTION_BACKTICK},
    ])
    assert ov is not None and "malformed" not in ov
    assert ov["next_genre"] == "lean"


def test_13261_case_C_plain_mention_after_override_keeps_it():
    # Route (a): a plain-text marker (no backticks, no next:) IS read as
    # malformed -- but only as fallback: the scan continues to the older
    # comment and finds the valid override.
    ov = vag.parse_override([
        {"author": "myia-ai-01", "body": _OVERRIDE_13261_OK},
        {"author": "myia-ai-01", "body": _MENTION_PLAIN},
    ])
    assert ov is not None and "malformed" not in ov
    assert ov["next_genre"] == "lean"


def test_13261_case_D_controls_stay_held():
    # NEGATIVE CONTROL, same invocation: D must stay rejected in BOTH forms.
    # A fix that would let prose grant an override would be worse than the
    # defect (auto-exemption by simply talking about the marker).
    ov_plain = vag.parse_override([{"author": "myia-ai-01",
                                    "body": _MENTION_PLAIN}])
    assert ov_plain is not None and "malformed" in ov_plain
    # backticked mention alone: stripped to nothing -> "absent", the
    # nothing-granted-nothing-rejected contract of fix (b).
    ov_code = vag.parse_override([{"author": "myia-ai-01",
                                   "body": _MENTION_BACKTICK}])
    assert ov_code is None


def test_13261_case_B_third_party_comment_after_override_keeps_it():
    # Control B of the issue matrix, unchanged by the fix.
    ov = vag.parse_override([
        {"author": "myia-ai-01", "body": _OVERRIDE_13261_OK},
        {"author": "myia-po-2025", "body": _MENTION_PLAIN},
    ])
    assert ov is not None and ov["next_genre"] == "lean"


def test_13261_marker_in_fenced_block_grants_and_rejects_nothing():
    # Fix (b), fenced form: a marker fully inside a code block is
    # discussion -- neither an override nor a malformed rejection.
    ov = vag.parse_override([
        {"author": "myia-ai-01",
         "body": "```\n[G-VAR-3 OVERRIDE] lane x:y -- next: lean\n```"}])
    assert ov is None
    # and it must not MASK a real override posted later in the thread either
    ov2 = vag.parse_override([
        {"author": "myia-ai-01", "body": _OVERRIDE_13261_OK},
        {"author": "myia-ai-01",
         "body": "exemple : ```[G-VAR-3 OVERRIDE] next: qc```"},
    ])
    assert ov2 is not None and "malformed" not in ov2
    assert ov2["next_genre"] == "lean"


def test_13261_malformed_fallback_is_the_MOST_RECENT_rejection():
    # When no valid override exists, the fallback keeps the pre-fix
    # newest-first semantics: the MOST RECENT coordinator rejection is the
    # announced one (its reason is the actionable one).
    ov = vag.parse_override([
        {"author": "myia-ai-01", "body": "[G-VAR-3 OVERRIDE] lane x:y"},
        {"author": "myia-ai-01", "body": "[G-VAR-3 OVERRIDE] next: 7days"},
    ])
    assert ov is not None and "malformed" in ov
    assert "n'est pas un genre" in ov["malformed"]  # the newer, not "manquant"


# --- The stripper must follow GitHub's RENDERING of code (#13273) -----------
#
# Found in review of #13263 (which fixed #13261): two deviations of opposite
# polarity, same root -- what the stripper calls "code" is not what GitHub
# renders as code.
#
#   sous-match (fail-closed): OVERRIDE_EXPECTED_FORM DISPLAYS the marker
#   between backticks, so a coordinator recopying the recommended form posts
#   a span-wrapped marker that stripping erased -> silent None. Remedy taken:
#   option 2 of the issue -- a span whose ENTIRE content is a well-formed
#   override is UNWRAPPED, not erased (this also future-proofs copy-paste
#   from any doc that puts the marker in code).
#
#   sur-match (fail-open): an UNCLOSED fence matched only up to the next ```
#   (or never), so a marker after a dangling ``` stayed live text while
#   GitHub renders it as code. Remedy: an unclosed fence extends to the end
#   of the body.

_SPAN_FULL_MARKER = ("`[G-VAR-3 OVERRIDE] lane myia-ai-01:CoursIA -- "
                     "next: qc`")


def test_13273_case_B_help_text_recopy_unwraps_full_marker_span():
    # The exact entry the tool recommends, posted the way it displays it:
    # the span's ENTIRE content is a well-formed override -> unwrapped and
    # read as a live decision.
    ov = vag.parse_override([
        {"author": "myia-ai-01", "body": _SPAN_FULL_MARKER}])
    assert ov is not None and "malformed" not in ov
    assert ov["next_genre"] == "qc"


def test_13273_partial_or_trailing_span_stays_inert():
    # Only a span whose content is the marker AND NOTHING ELSE is unwrapped.
    # Marker without next: (partial) and marker with trailing words inside
    # the span both render as code on GitHub and stay inert.
    ov_partial = vag.parse_override([
        {"author": "myia-ai-01",
         "body": "`[G-VAR-3 OVERRIDE] lane x:y`"}])
    assert ov_partial is None
    ov_trailing = vag.parse_override([
        {"author": "myia-ai-01",
         "body": "`[G-VAR-3 OVERRIDE] lane x:y -- next: lean voici pourquoi`"}])
    assert ov_trailing is None


def test_13273_marker_in_unclosed_fence_grants_nothing():
    # Positive control from the issue: a fence never closed swallows the
    # marker -- GitHub renders it as code, so it grants nothing.
    body = ("voici la forme:\n```\n"
            "[G-VAR-3 OVERRIDE] lane myia-ai-01:CoursIA -- next: lean\n")
    ov = vag.parse_override([{"author": "myia-ai-01", "body": body}])
    assert ov is None


def test_13273_span_full_marker_inside_unclosed_fence_grants_nothing():
    # The unwrap must not resurrect a span sitting INSIDE an unclosed fence:
    # the fence pass runs first and erases to end of body.
    body = "exemple :\n```\n" + _SPAN_FULL_MARKER + "\n"
    ov = vag.parse_override([{"author": "myia-ai-01", "body": body}])
    assert ov is None


def test_13273_unwrapped_marker_is_a_full_fledged_newest_decision():
    # An unwrapped marker is not merely tolerated: newest-first, it beats an
    # older nude override -- the span-recopy is the coordinator's LAST word.
    ov = vag.parse_override([
        {"author": "myia-ai-01", "body": _OVERRIDE_13261_OK},
        {"author": "myia-ai-01", "body": _SPAN_FULL_MARKER},
    ])
    assert ov is not None and "malformed" not in ov
    assert ov["next_genre"] == "qc"


# --- merged-sequence predecessor (#12095) ----------------------------------
#
# G-VAR-3 adjacency is a property of the MERGED sequence, which moves while a
# PR sits open. The `prev:` field is frozen at open time, so a PR acquires a
# false violation purely by aging. These cases pin BOTH directions from issue
# #11963 -- the false positive (declared guard, real predecessor
# notebook-python -> pass) and the symmetric false negative (declared
# notebook-python, real predecessor guard -> still blocks) -- plus the
# no-merged-PR fallback and the other-lane isolation.

_MERGED_LANE = "myia-po-2024:CoursIA-2"

# The #11963 shape: `prev: MED/guard #11841` was exact at redaction
# (2026-08-20T08:27Z), but the lane merged four grains since, the last being
# notebook-python. The declared field says `guard`, the real predecessor is
# `notebook-python` -- the gate must not block a PR the rule never aimed at.
_MERGED_11963 = [
    {"number": 12025, "mergedAt": "2026-08-20T23:30:00Z",
     "body": "Grain: DEEP/notebook-python -- lane myia-po-2024:CoursIA-2 -- prev: MED/tooling #1"},
    {"number": 12022, "mergedAt": "2026-08-21T03:16:00Z",
     "body": "Grain: DEEP/notebook-python -- lane myia-po-2024:CoursIA-2 -- prev: MED/tooling #2"},
    {"number": 12059, "mergedAt": "2026-08-21T03:17:00Z",
     "body": "Grain: DEEP/notebook-python -- lane myia-po-2024:CoursIA-2 -- prev: MED/tooling #3"},
    {"number": 12063, "mergedAt": "2026-08-21T04:25:00Z",
     "body": "Grain: LIGHT/notebook-python -- lane myia-po-2024:CoursIA-2 -- prev: MED/tooling #4"},
]


def test_resolve_merged_prev_genre_picks_last_lane_pr():
    mp = vag.resolve_merged_prev_genre(_MERGED_11963, _MERGED_LANE)
    assert mp == ("notebook-python", 12063)


def test_resolve_skips_other_lanes_and_untagged():
    merged = _MERGED_11963 + [
        {"number": 12100, "mergedAt": "2026-08-21T05:00:00Z",
         "body": "Grain: LIGHT/guard -- lane myia-po-2023:CoursIA -- prev: MED/tooling #5"},
        {"number": 12101, "mergedAt": "2026-08-21T05:30:00Z",
         "body": "No Grain tag here."},
    ]
    mp = vag.resolve_merged_prev_genre(merged, _MERGED_LANE)
    assert mp == ("notebook-python", 12063)


def test_11963_declared_guard_merged_notebook_python_passes():
    # The issue's measured case: the declared `prev: MED/guard #11841` was
    # exact at redaction, but the real predecessor from the merged sequence is
    # notebook-python. The gate must PASS -- this is the false positive #12095
    # fixes (a PR blocked by the passage of time, not by its own genre).
    body = ("Grain: MED/guard -- lane myia-po-2024:CoursIA-2 -- "
            "prev: MED/guard #11841")
    v = vag.check(body, merged_prev=vag.resolve_merged_prev_genre(
        _MERGED_11963, _MERGED_LANE))
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["prev_genre"] == "notebook-python"
    assert v["prev_source"] == "merged-sequence"
    assert v["prev_pr"] == 12063
    assert v["declared_prev_genre"] == "guard"


def test_symmetric_false_negative_still_blocks():
    # Positive control (same invocation): the lane REALLY merged a guard last.
    # Even if the declared prev announces a different genre, the gate must
    # still block -- the symmetric false negative the issue names.
    body = ("Grain: MED/guard -- lane myia-po-2024:CoursIA-2 -- "
            "prev: MED/notebook-python #12063")
    merged = [
        {"number": 12025, "mergedAt": "2026-08-20T23:30:00Z",
         "body": "Grain: DEEP/notebook-python -- lane myia-po-2024:CoursIA-2 -- prev: MED/tooling #1"},
        {"number": 12063, "mergedAt": "2026-08-21T04:25:00Z",
         "body": "Grain: LIGHT/guard -- lane myia-po-2024:CoursIA-2 -- prev: MED/tooling #2"},
    ]
    v = vag.check(body, merged_prev=vag.resolve_merged_prev_genre(merged, _MERGED_LANE))
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["prev_genre"] == "guard"
    assert v["prev_source"] == "merged-sequence"


def test_no_merged_pr_falls_back_to_declared():
    # A lane with no merged grain has no merged sequence to consult: the gate
    # falls back to the declared `prev:` (the pre-#12095 behaviour), no crash,
    # and the verdict is honest about the source. Because that declared field
    # is unmeasured (#11963), a fallback never hard-bans -- it downgrades to
    # ADVISORY (#15184).
    v = vag.check(_BLOCKED, merged_prev=vag.resolve_merged_prev_genre([], "myia-po-2026:CoursIA"))
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["unmeasured"] is True
    assert v["prev_source"] == "declared"
    # A declaring-different-genre case passes too, same non-blocking fallback.
    v2 = vag.check(
        "Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- prev: MED/tooling #12063",
        merged_prev=vag.resolve_merged_prev_genre(None, "myia-po-2026:CoursIA"))
    assert v2["guard_pass"] is True
    assert v2["blocking"] is False
    assert v2["prev_source"] == "declared"


def test_declared_prev_is_advisory_not_block():
    # G-VAR-3 gate: a hard ban (exit 1, section 2) must not be rendered on
    # `prev_source=="declared"` -- the `prev:` field is frozen at PR-open time
    # (#12095/#11963), so a same-genre adjacency on unmeasured data downgrades
    # to ADVISORY with `unmeasured: true`, exit 0. The coordinator, not the
    # CI, adjudicates the adjacency (#15184).
    v = vag.check(_BLOCKED)
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is False
    assert v["unmeasured"] is True
    assert v["prev_source"] == "declared"
    assert "ADVISORY" in v["reason"]


def test_merged_sequence_other_lane_ignored():
    # A merged PR from ANOTHER lane must not become this lane's predecessor.
    merged = [
        {"number": 12025, "mergedAt": "2026-08-20T23:30:00Z",
         "body": "Grain: LIGHT/guard -- lane myia-po-2023:CoursIA -- prev: MED/tooling #1"},
    ]
    mp = vag.resolve_merged_prev_genre(merged, "myia-po-2026:CoursIA")
    assert mp == (None, None)


# --- #13475 : BLOCK fail-CLOSED sur genre inconnu ----------------------------
#
# Le trou G-VAR-3 : deux grains declares avec le MEME mot invente comparaient
# egaux mais echappaient au test d'appartenance a LIGHT_GENRES -- le verdict
# tombait ADVISORY (autorise), jamais BLOCK. Le remede : le predicat partage
# `genre_counts_light` (fail-CLOSED -- un genre non resolu compte LIGHT), et
# la raison nomme GENRE-UNKNOWN pour que l'auteur sache qu'il retague, pas
# qu'il dispute une adjacence.


def test_repeated_invented_genre_blocks():
    # Controle positif : avant #13475 ce cas rendait adjacent=True,
    # blocking=False (advisory). Le ban doit s'appliquer aussi aux mots
    # inventes -- sinon G-VAR-3 reste contournable par choix de mot. Measured
    # on the merged sequence: an invented word twice in a row is still the
    # absolute ban when the lane actually produced it (#15184). The genre is
    # passed canonicalised (``inexistant``), exactly as the real caller
    # ``resolve_merged_prev_genre`` returns it.
    v = vag.check(
        "Grain: LIGHT/zzz-inexistant -- lane myia-po-2023:CoursIA-2 -- prev: LIGHT/zzz-inexistant #1",
        merged_prev=("inexistant", 1),
    )
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["adjacent"] is True
    # La raison nomme le hors-table : l'action attendue est le retag, pas la
    # dispute d'adjacence.
    assert "GENRE-UNKNOWN" in v["reason"]


def test_repeated_prose_now_blocks_through_the_alias():
    # `prose` -> docs (alignement table/texte de regle, #13475) : deux grains
    # LIGHT/prose consecutifs = adjacence docs/docs = ban absolu. Avant,
    # prose restait verbatim hors LIGHT_GENRES -> advisory seulement. Measured
    # on the merged sequence so the alias-driven ban is a real one (#15184).
    v = vag.check(
        "Grain: LIGHT/prose -- lane myia-po-2023:CoursIA-2 -- prev: LIGHT/prose #1",
        merged_prev=("docs", 1),
    )
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["genre"] == "docs"
    assert v["prev_genre"] == "docs"


def test_single_unknown_genre_after_different_prev_still_passes():
    # Le fail-closed ne transforme pas tout en BLOCK : genres differents ->
    # pas d'adjacence, PASS (le cas G-VAR-2, cap comptable, attrapera le
    # mot inconnu de son cote).
    v = vag.check(
        "Grain: LIGHT/zzz-inexistant -- lane myia-po-2023:CoursIA-2 -- prev: MED/tooling #1"
    )
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is False


def test_med_unknown_genre_same_prev_is_advisory_not_blocking():
    # Reserve ai-01 sur #13585 (demande 2) : un grain MED declare dont le mot
    # de genre est hors-table, consecutif au MEME mot hors-table, ne declenche
    # PAS le ban G-VAR-3 -- le tier MED declare se lit sans ambiguite, le
    # retag est demande par le ledger GENRE-UNKNOWN, pas par une requalification
    # en LIGHT. Le cas LIGHT reste bloquant (fail-CLOSED d'origine #13475).
    body_med = "Grain: MED/secrets -- lane myia-po-2026:CoursIA -- prev: MED/secrets 13540"
    v = vag.check(body_med)
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is True
    assert "advisory" in v["reason"]
    body_light = "Grain: LIGHT/secrets -- lane myia-po-2026:CoursIA -- prev: LIGHT/secrets 13540"
    v2 = vag.check(body_light, merged_prev=("secrets", 13540))
    assert v2["guard_pass"] is False
    assert v2["blocking"] is True


# --- #14357: the mechanical MED/DEEP + disjoint-files exemption --------------
#
# The #14357 exception lives in the G-VAR-2 organ
# (variation_light_cap.run_exception_status) but the G-VAR-3 BLOCKING organ is
# variation_adjacency_guard.py -- an exemption one organ codifies and the
# blocking organ does not consume is inert (the #12100 `# codeql[...]` class).
# The exemption only fires when ALL FOUR of: DECLARED MED/DEEP tier, a
# MERGED-sequence predecessor, both diffs readable, and the diffs DISJOINT.
# The controls pin the fail-closed edges and the positive controls ai-01 asked
# to keep (a LIGHT tier, or overlapping files, stays blocked).

_MED_GUARD = ("Grain: MED/guard -- lane myia-po-2027:CoursIA -- "
              "prev: MED/guard #14959")
_MED_GUARD_MERGED = ("guard", 14959)


def test_14357_med_guard_disjoint_files_exempts():
    # The case the exemption exists for: a MED/DEEP grain (declared MED, LIGHT
    # genre word `guard`) whose diff does not touch the predecessor's -> PASS,
    # marked exempted, not blocked.
    v = vag.check(
        _MED_GUARD, merged_prev=_MED_GUARD_MERGED,
        prev_files={"scripts/ci/other.py"},
        current_files={"scripts/variation_light_cap.py"})
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["exempted"] is True
    assert v["adjacent"] is False
    assert v["prev_source"] == "merged-sequence"
    assert v["prev_pr"] == 14959
    assert "#14357" in v["reason"]


def test_14357_med_guard_overlapping_files_still_blocks():
    # POSITIVE CONTROL: MED/DEEP but the diffs OVERLAP -> the exemption must
    # not open. Two guard grains touching the same file is not the case #14357
    # exempts; it stays the monoculture the ban exists to stop.
    v = vag.check(
        _MED_GUARD, merged_prev=_MED_GUARD_MERGED,
        prev_files={"scripts/variation_light_cap.py"},
        current_files={"scripts/variation_light_cap.py"})
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v.get("exempted") is not True


def test_14357_light_tier_disjoint_files_still_blocks():
    # POSITIVE CONTROL: declared LIGHT + disjoint files is NOT exempt -- the
    # exemption needs a POSITIVE MED/DEEP tier read; a LIGHT guard after a
    # guard is the exact monoculture, disjoint or not.
    v = vag.check(
        "Grain: LIGHT/guard -- lane myia-po-2027:CoursIA -- "
        "prev: LIGHT/guard #14959",
        merged_prev=("guard", 14959),
        prev_files={"scripts/ci/other.py"},
        current_files={"scripts/variation_light_cap.py"})
    assert v["guard_pass"] is False
    assert v["blocking"] is True


def test_14357_unreadable_files_fail_closed():
    # Either diff unreadable (None) is never "disjoint" -- the exemption is
    # fail-closed: unreadable != absent overlap, it is simply not proven.
    for pv, cw in ((None, {"a.py"}), ({"a.py"}, None), (None, None)):
        v = vag.check(
            _MED_GUARD, merged_prev=_MED_GUARD_MERGED,
            prev_files=pv, current_files=cw)
        assert v["guard_pass"] is False, (pv, cw)
        assert v["blocking"] is True


def test_14357_declared_prev_source_is_not_exempt():
    # The predecessor on a `declared` prev is unmeasured (the silent-fallback
    # defect (#12095)): on an unmeasured source the gate awards NEITHER the
    # disjoint-files exemption NOR a hard ban -- it downgrades to ADVISORY
    # (#15184). The exemption stays reserved for a measured merged-sequence
    # predecessor (see the merged control above).
    v = vag.check(
        _MED_GUARD, merged_prev=(None, None),
        prev_files={"scripts/ci/other.py"},
        current_files={"scripts/variation_light_cap.py"})
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["unmeasured"] is True
    assert v["prev_source"] == "declared"
    assert v.get("exempted") is not True


def test_14357_exemption_does_not_touch_different_genres():
    # If the genres differ the gate passes before the LIGHT branch; the new
    # exemption inputs must not change that (no adjacency, no exemption flag).
    v = vag.check(
        "Grain: MED/notebook-python -- lane myia-po-2027:CoursIA -- "
        "prev: MED/guard #14959",
        merged_prev=("guard", 14959),
        prev_files={"scripts/ci/other.py"},
        current_files={"notebooks/x.ipynb"})
    assert v["guard_pass"] is True
    assert v.get("exempted") is not True


def test_unreadable_merged_window_is_loud_in_verdict(tmp_path, capsys):
    # #15184: a merged-prs window that was requested but could not be read must
    # surface inside the JSON verdict itself (prev_fallback), not only on
    # stderr -- otherwise the fallback to the declared `prev:` is silent again,
    # the pre-#12636 defect this closes. On a declared predecessor the gate is
    # advisory (exit 0), and the note is preserved in the reason.
    body_file = tmp_path / "body.txt"
    body_file.write_text(_BLOCKED, encoding="utf-8")
    rc = vag.main([
        "--body-file", str(body_file),
        "--merged-prs-file", str(tmp_path / "does-not-exist.json"),
    ])
    out = capsys.readouterr()
    assert rc == 0
    verdict = json.loads(out.out)
    assert verdict["guard_pass"] is True
    assert verdict["blocking"] is False
    assert verdict["unmeasured"] is True
    assert verdict["prev_source"] == "declared"
    assert "prev_fallback" in verdict
    assert "window merge illisible" in verdict["prev_fallback"]
    assert "window merge illisible" in verdict["reason"]


# --- #15739 : le referentiel du verdict (peremption visible) ----------------

# Le cas fondateur, mesure le 2026-09-12 : dix PRs LIGHT/docs de
# myia-po-2025:CoursIA rouges pendant que le predecesseur etait docs (#15723),
# puis #15687 (MED/notebook-python, merge 08:15:17Z) a deplace le predecesseur
# -- les dix verdicts affiches restaient rouges sans que rien ne les re-tourne.
_FOUNDER_BODY = (
    "Grain: LIGHT/docs — lane myia-po-2025:CoursIA — prev: LIGHT/docs #15723"
)
_SEQ_A = [  # sequence AVANT le merge basculeur : le predecesseur est docs
    {"number": 15723, "body": "Grain: LIGHT/docs — lane myia-po-2025:CoursIA",
     "mergedAt": "2026-09-12T07:00:00Z"},
]
_SEQ_B = _SEQ_A + [  # #15687 merge : le predecesseur devient notebook-python
    {"number": 15687, "body": "Grain: MED/notebook-python — lane myia-po-2025:CoursIA",
     "mergedAt": "2026-09-12T08:15:17Z"},
]


def test_sequence_as_of_helper():
    assert vag.sequence_as_of(None) is None
    assert vag.sequence_as_of([]) is None
    got = vag.sequence_as_of(_SEQ_B)
    assert got == "2026-09-12T08:15:17Z"


def test_15739_deux_etats_du_cas_fondateur(tmp_path, capsys):
    """Controle positif exigé par l'acceptance : un rouge d'adjacence, puis un
    merge de la même lane changeant le genre du prédécesseur -- la sortie du
    check nomme les DEUX états (rouge avec son référentiel, recalcul vert)."""
    body_file = tmp_path / "body.txt"
    body_file.write_text(_FOUNDER_BODY, encoding="utf-8")

    seq_a = tmp_path / "seq_a.json"
    seq_a.write_text(json.dumps(_SEQ_A), encoding="utf-8")
    rc_a = vag.main(["--body-file", str(body_file), "--merged-prs-file", str(seq_a)])
    red = json.loads(capsys.readouterr().out)

    # Etat 1 (le rouge perissable) : bloquant, ET son referentiel est nomme.
    assert rc_a == 1
    assert red["guard_pass"] is False and red["blocking"] is True
    assert red["prev_pr"] == 15723
    assert red["prev_genre"] == "docs"
    assert red["prev_source"] == "merged-sequence"
    assert red["sequence_as_of"] == "2026-09-12T07:00:00Z"

    seq_b = tmp_path / "seq_b.json"
    seq_b.write_text(json.dumps(_SEQ_B), encoding="utf-8")
    rc_b = vag.main(["--body-file", str(body_file), "--merged-prs-file", str(seq_b)])
    green = json.loads(capsys.readouterr().out)

    # Etat 2 (le recalcul apres merge de la meme lane) : passant, prevourseur
    # deplace, sequence datee au merge basculeur -- les deux verdicts
    # distinguish un rouge vivant d'un rouge perime par leur referentiel.
    assert rc_b == 0
    assert green["guard_pass"] is True
    assert green["prev_pr"] == 15687
    assert green["prev_genre"] == "notebook-python"
    assert green["sequence_as_of"] == "2026-09-12T08:15:17Z"


def test_15739_sequence_as_of_null_sans_fenetre(tmp_path, capsys):
    """Sans fenetre de merges, le verdict repose sur l'axe declared : pas de
    sequence a dater, le champ est null (jamais une date fabriquee)."""
    body_file = tmp_path / "body.txt"
    body_file.write_text(_FOUNDER_BODY, encoding="utf-8")
    rc = vag.main(["--body-file", str(body_file)])
    verdict = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert verdict["prev_source"] == "declared"
    assert verdict["sequence_as_of"] is None


def test_15739_argv_sans_body_ni_pr_nombre():
    """La validation d'argv echoue proprement (exit 2) quand aucun mode n'est
    fourni -- pas de crash silencieux en aval."""
    try:
        vag.main([])
    except SystemExit as e:
        assert e.code == 2
    else:
        raise AssertionError("main([]) doit sortir en argparse error")


# ---------------------------------------------------------------------------
# #26988 : exemption de G-VAR-3 pour la lane designee (decision user Q194 a)
# ---------------------------------------------------------------------------
#
# Le 16/11/2026, les PRs #26715 et #26899 de la lane `myia-ai-01:CoursIA-2`
# (les reparations de l'organe de merge) etaient rouges pour la seule raison
# que G-VAR-3 banit deux grains LIGHT de meme genre d'affilee : ce sont deux
# `MED/guard`. Les Grain tags ci-dessous sont **verbatim**, releves sur
# GitHub le 16/11/2026 -- la fixture est la sequence reelle, pas un cas
# invente.

GRAIN_26715 = ("Grain: MED/guard — lane myia-ai-01:CoursIA-2 — "
               "prev: MED/tooling #26704")
GRAIN_26899 = ("Grain: MED/guard — lane myia-ai-01:CoursIA-2 — "
               "prev: MED/guard #26891")

MERGED_26715 = {
    "number": 26715,
    "body": GRAIN_26715,
    "mergedAt": "2026-11-16T17:03:43Z",
    "baseRefName": "main",
}


def test_26988_controle_positif_la_lane_designee_passe():
    """Controle POSITIF : la sequence reelle de #26715, sur la lane inscrite.

    Le predecesseur mesure (sequence mergee) est `guard`, le grain est
    `guard` : sans exemption, l'organe rend HOLD. Avec l'exemption, il
    passe -- et le verdict dit pourquoi.
    """
    v = vag.check(GRAIN_26899, merged_prev=("guard", 26715))
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v.get("lane_exempt") is True
    assert v["genre"] == "guard"
    assert v["prev_genre"] == "guard"
    assert v["prev_source"] == "merged-sequence"
    assert "26988" in v["reason"]


def test_26988_controle_negatif_une_lane_non_inscrite_reste_bloquee():
    """Controle NEGATIF : la MEME sequence, sur une lane non inscrite.

    L'exemption est une liste de lanes, pas une fin de regle : une lane non
    inscrite sur la meme sequence de genres est toujours HOLD.
    """
    corps = GRAIN_26899.replace("myia-ai-01:CoursIA-2", "myia-po-2024:CoursIA-2")
    v = vag.check(corps, merged_prev=("guard", 26715))
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert "lane_exempt" not in v


def test_26988_la_lane_du_coordinateur_n_est_pas_inscrite():
    """`myia-ai-01:CoursIA` (le coordinateur) n'est pas dans la liste.

    L'exemption vaut pour la lane DESIGNEE pour les organes de CI et de
    merge, pas pour le coordinateur : la liste ne s'elargit pas par
    proximite de nom.
    """
    corps = GRAIN_26899.replace("myia-ai-01:CoursIA-2", "myia-ai-01:CoursIA")
    v = vag.check(corps, merged_prev=("guard", 26715))
    assert v["blocking"] is True
    assert "myia-ai-01:CoursIA" not in vag.G_VAR3_EXEMPT_LANES
    assert "myia-ai-01:CoursIA-2" in vag.G_VAR3_EXEMPT_LANES


_NOMS_EXEMPTION = {"EXEMPT_LANES", "G_VAR3_EXEMPT_LANES"}
_MODULE_DECISION = "scripts/ci/variation_adjacency_decision.py"


def _peut_declarer_exemption(texte):
    return "EXEMPT_LANES" in texte or any(lane in texte for lane in decision.EXEMPT_LANES)


def _declarations_exemption_python(texte, chemin=""):
    """Repérer les listes déclarées, y compris une copie sous un autre nom."""
    if not _peut_declarer_exemption(texte):
        return []
    declarations = []
    for noeud in ast.walk(ast.parse(texte, filename=chemin)):
        if isinstance(noeud, ast.Assign):
            cibles, valeur = noeud.targets, noeud.value
        elif isinstance(noeud, ast.AnnAssign) and noeud.value is not None:
            cibles, valeur = [noeud.target], noeud.value
        else:
            continue
        noms = {c.id for c in cibles if isinstance(c, ast.Name)}
        # #19308 définit un dictionnaire homonyme pour l'identité des auteurs.
        if (chemin == "scripts/ci/check_lane_pr_identity.py"
                and noms == {"EXEMPT_LANES"} and isinstance(valeur, ast.Dict)):
            continue
        if isinstance(valeur, ast.Name) and valeur.id == "EXEMPT_LANES":
            continue  # Réexportation de la même liste.
        if isinstance(valeur, ast.Attribute) and valeur.attr == "EXEMPT_LANES":
            continue
        if (isinstance(valeur, ast.Call) and isinstance(valeur.func, ast.Name)
                and valeur.func.id in {"frozenset", "set", "tuple", "list"}
                and len(valeur.args) == 1):
            valeur = valeur.args[0]
        copie = (isinstance(valeur, (ast.Set, ast.List, ast.Tuple))
                 and valeur.elts
                 and all(isinstance(e, ast.Constant) for e in valeur.elts)
                 and {e.value for e in valeur.elts} == decision.EXEMPT_LANES)
        if noms & _NOMS_EXEMPTION or copie:
            declarations.append(noeud.lineno)
    return declarations


def _exemption_workflow(texte):
    """Inspecter les clés YAML et les affectations dans les étapes de commande."""
    import shlex

    if not _peut_declarer_exemption(texte):
        return False

    def copie(valeur):
        if isinstance(valeur, str) and valeur.lstrip().startswith("["):
            try:
                valeur = json.loads(valeur)
            except json.JSONDecodeError:
                return False
        return (isinstance(valeur, list)
                and all(isinstance(lane, str) for lane in valeur)
                and set(valeur) == decision.EXEMPT_LANES)

    def parcourir(objet):
        if isinstance(objet, list):
            return any(parcourir(element) for element in objet)
        if not isinstance(objet, dict):
            return False
        for cle, valeur in objet.items():
            if cle in _NOMS_EXEMPTION:
                return True
            if cle == "env" and isinstance(valeur, dict):
                if any(copie(v) for v in valeur.values()):
                    return True
            if cle == "run" and isinstance(valeur, str):
                for ligne in valeur.splitlines():
                    affectation = re.match(r"\s*(?:export\s+)?(\w+)\s*=\s*(.*)", ligne)
                    if not affectation:
                        continue
                    nom, contenu = affectation.groups()
                    if nom in _NOMS_EXEMPTION:
                        return True
                    try:
                        arguments = shlex.split(contenu, comments=True)
                    except ValueError:
                        continue
                    if len(arguments) == 1 and copie(arguments[0]):
                        return True
            if parcourir(valeur):
                return True
        return False

    return parcourir(yaml.safe_load(texte))


def test_26988_la_liste_est_declaree_en_un_seul_endroit():
    """La garde réexporte l'objet de décision. Toute seconde liste échoue."""
    racine = Path(__file__).resolve().parents[2]
    assert vag.G_VAR3_EXEMPT_LANES is decision.EXEMPT_LANES
    occurrences = []
    for chemin in racine.glob("scripts/**/*.py"):
        rel = chemin.relative_to(racine).as_posix()
        if rel.startswith("scripts/tests/"):
            continue
        texte = chemin.read_text(encoding="utf-8-sig")
        occurrences.extend((rel, n) for n in _declarations_exemption_python(texte, rel))
    assert [rel for rel, _ in occurrences] == [_MODULE_DECISION], occurrences
    for motif in ("*.yml", "*.yaml"):
        for chemin in (racine / ".github/workflows").glob(motif):
            assert not _exemption_workflow(chemin.read_text(encoding="utf-8")), chemin


def test_33039_detection_declarations_et_non_mentions():
    lane = next(iter(decision.EXEMPT_LANES))
    copie = f"AUTRE = frozenset({sorted(decision.EXEMPT_LANES)!r})"
    liste_json = json.dumps(sorted(decision.EXEMPT_LANES))
    assert _declarations_exemption_python(f"EXEMPT_LANES = set()\n{copie}") == [1, 2]
    assert _declarations_exemption_python("G_VAR3_EXEMPT_LANES: set = set()")
    for texte in ("from x import EXEMPT_LANES", "G_VAR3_EXEMPT_LANES = EXEMPT_LANES",
                  f"print({lane!r})", f"# {copie}", 'message = "G_VAR3_EXEMPT_LANES"'):
        assert not _declarations_exemption_python(texte)
    for texte in (f"env:\n  AUTRE: {liste_json}", f"env:\n  AUTRE: '{liste_json}'",
                  f"run: |\n  export AUTRE='{liste_json}' # copie",
                  "env: {EXEMPT_LANES: vide}", "run: G_VAR3_EXEMPT_LANES=vide"):
        assert _exemption_workflow(texte)
    for texte in (f"# AUTRE: {lane}", f"run: echo '{lane}'",
                  f"env:\n  TARGET_LANE: {lane}", f"run: export TARGET_LANE='{lane}'",
                  f"env:\n  MESSAGE: 'Lane désignée {lane}'",
                  f"run: MESSAGE='Lane désignée {lane}'", f"run: echo '{liste_json}'",
                  "name: G_VAR3_EXEMPT_LANES", "run: message='G_VAR3_EXEMPT_LANES'"):
        assert not _exemption_workflow(texte)


def test_33039_diagnostic_conserve_le_nom_public():
    source = Path(decision.__file__).read_text(encoding="utf-8")
    assert "G_VAR3_EXEMPT_LANES" in source
    verdict = vag.check(GRAIN_26899, merged_prev=("guard", 26715))
    assert "G_VAR3_EXEMPT_LANES (#26988, decision user Q194 a du 16/11/2026)" in verdict["reason"]


def test_26988_l_exemption_ne_touche_pas_gvar2():
    """G-VAR-2 (budget LIGHT) reste applique : son organe ignore la liste.

    L'exemption leve le ban d'adjacence, pas le budget ni le plancher.
    """
    racine = Path(__file__).resolve().parents[2]
    source = (racine / "scripts" / "variation_light_cap.py").read_text(
        encoding="utf-8", errors="replace")
    assert "G_VAR3_EXEMPT_LANES" not in source
    assert "myia-ai-01:CoursIA-2" not in source


def test_26988_la_regle_nomme_la_liste_et_issue():
    """La règle, le skill et les deux passages de référence citent la définition."""
    assert list(exemptions.erreurs()) == []


def test_26988_cli_avec_la_fenetre_mergee_reelle(tmp_path, capsys):
    """Au niveau du CLI : la fixture de la fenetre mergee (#26715 reelle).

    La fenetre est ecrite dans un fichier comme le fait le workflow, avec
    le vrai `mergedAt` de #26715 ; le verdict doit etre vert et nommer
    l'exemption.
    """
    corps = tmp_path / "body.txt"
    corps.write_text(GRAIN_26899, encoding="utf-8")
    fenetre = tmp_path / "merged.json"
    fenetre.write_text(json.dumps([MERGED_26715]), encoding="utf-8")
    rc = vag.main(["--body-file", str(corps), "--merged-prs-file", str(fenetre)])
    verdict = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert verdict["guard_pass"] is True
    assert verdict.get("lane_exempt") is True
    assert verdict["prev_pr"] == 26715
    assert verdict["prev_source"] == "merged-sequence"
