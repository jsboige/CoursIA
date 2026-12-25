#!/usr/bin/env python3
"""Tests for `scripts.check_pr_path_collisions` (issues #13359, #13615).

The detector core is PURE (no network, no `gh`); idempotency and comment
rendering are also pure. Only the CLI driver (`list_open_prs`,
`find_marker`, `post_comment`) touches GitHub -- those are exercised by the
live `--dry-run`, not by these offline unit tests.

The positive controls are SYNTHETIC pairs seeded directly into the pure
detector, plus the two HISTORICAL pairs of #13615 replayed at their state of
then, so the suite is reproducible offline and fails loudly if the detector
breaks. The negative controls (stacked pair, artifact-only overlap) are as
load-bearing as the positives: a guard that reports everything reports
nothing (#13615).
"""
from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import subprocess as _subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

_SCRIPT = Path(__file__).resolve().parent.parent / "check_pr_path_collisions.py"
_spec = importlib.util.spec_from_file_location("check_pr_path_collisions", _SCRIPT)
assert _spec and _spec.loader, f"could not load {_SCRIPT}"
_mod = importlib.util.module_from_spec(_spec)
sys.modules["check_pr_path_collisions"] = _mod
_spec.loader.exec_module(_mod)

PrRow = _mod.PrRow
PathCollision = _mod.PathCollision
detect_path_collisions = _mod.detect_path_collisions
collisions_for_pr = _mod.collisions_for_pr
render_comment = _mod.render_comment
find_marker_comment = _mod.find_marker_comment
COMMENT_MARKER_START = _mod.COMMENT_MARKER_START
SELF_TEST_PAIR = _mod.SELF_TEST_PAIR
SELF_TEST_SHARED_PATH = _mod.SELF_TEST_SHARED_PATH
HISTORICAL_STRONG_PAIRS = _mod.HISTORICAL_STRONG_PAIRS


def _pr(number: int, paths: list[str], title: str = "", body: str = "",
        base_ref: str = "", head_ref: str = "", state: str = "open",
        merged_at: str = "") -> PrRow:
    return PrRow(number=number, title=title, paths=tuple(paths), body=body,
                 base_ref=base_ref, head_ref=head_ref, state=state,
                 merged_at=merged_at)


class TestDetectPathCollisions(unittest.TestCase):
    def test_empty_input(self):
        result = detect_path_collisions([])
        self.assertEqual(result.total_prs_scanned, 0)
        self.assertEqual(result.n_collisions, 0)
        self.assertEqual(result.colliding_prs, [])

    def test_single_pr_unique_path(self):
        """Acceptance #1: a PR touching a path no other PR touches -> no collision."""
        result = detect_path_collisions([_pr(1, ["only/unique.ipynb"])])
        self.assertEqual(result.n_collisions, 0)
        self.assertEqual(result.colliding_prs, [])

    def test_positive_control_fabricated_pair(self):
        """Acceptance #2: two PRs sharing a path -> the pair is detected."""
        a, b = SELF_TEST_PAIR
        result = detect_path_collisions([
            _pr(a, [SELF_TEST_SHARED_PATH]),
            _pr(b, [SELF_TEST_SHARED_PATH]),
        ])
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertEqual((c.a_number, c.b_number), (a, b))
        self.assertIn(SELF_TEST_SHARED_PATH, c.shared_paths)
        self.assertEqual(result.colliding_prs, [a, b])

    def test_both_sides_warned_naming_other(self):
        """Acceptance #2 (cont): each side's comment names the other by number."""
        a, b = SELF_TEST_PAIR
        result = detect_path_collisions([
            _pr(a, [SELF_TEST_SHARED_PATH], title="A"),
            _pr(b, [SELF_TEST_SHARED_PATH], title="B"),
        ])
        ca = render_comment(a, "A", collisions_for_pr(a, result.collisions))
        cb = render_comment(b, "B", collisions_for_pr(b, result.collisions))
        self.assertIn(f"#{b}", ca)
        self.assertIn(f"#{a}", cb)

    def test_multi_path_aggregation(self):
        result = detect_path_collisions([
            _pr(10, ["x/a.ipynb", "x/b.ipynb"]),
            _pr(11, ["x/a.ipynb"]),
        ])
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertEqual(c.shared_paths, ("x/a.ipynb",))

    def test_pr_with_no_files_skipped(self):
        result = detect_path_collisions(
            [_pr(1, []), _pr(2, ["z.ipynb"])]
        )
        self.assertEqual(result.n_collisions, 0)

    def test_large_pool_over_thirty(self):
        """Acceptance #4: detection stays correct on a pool larger than 30."""
        prs = [_pr(n, [f"f{n}.ipynb"]) for n in range(1, 41)]
        prs.append(_pr(41, ["f1.ipynb"]))  # collides with PR 1
        result = detect_path_collisions(prs)
        self.assertEqual(result.total_prs_scanned, 41)
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertIn(1, (c.a_number, c.b_number))
        self.assertIn(41, (c.a_number, c.b_number))


class TestTiering(unittest.TestCase):
    """#13615: strong = shared file + common cited issue, weak otherwise."""

    def test_strong_when_common_issue_in_title(self):
        result = detect_path_collisions([
            _pr(1, ["x.ipynb"], title="fix(#11703): deliver X"),
            _pr(2, ["x.ipynb"], title="fix(#11703): deliver X (take 2)"),
        ])
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertEqual(c.tier, "strong")
        self.assertEqual(c.common_issues, (11703,))

    def test_weak_when_issues_disjoint(self):
        """Shared README, different issues -> weak, NOT dropped (#13615 posts it)."""
        result = detect_path_collisions([
            _pr(1, ["README.md"], title="docs: fix intro (#100)"),
            _pr(2, ["README.md"], title="docs: fix links (#200)"),
        ])
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertEqual(c.tier, "weak")
        self.assertEqual(c.common_issues, ())

    def test_strong_when_common_issue_only_in_body(self):
        """Body keywords (Closes/Fixes/See/refs/Part of) also cite issues.

        The pre-#13615 filter read titles only, so a pair whose common issue
        lived in both bodies was tiered weak. #13615 measures the emission
        channel by title AND body.
        """
        result = detect_path_collisions([
            _pr(1, ["n/x.ipynb"], title="feat: X", body="Closes #12373"),
            _pr(2, ["n/x.ipynb"], title="fix: Y", body="See #12373 for context."),
        ])
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertEqual(c.tier, "strong")
        self.assertIn(12373, c.common_issues)

    def test_body_keyword_scoped_not_incidental(self):
        """An incidental ``#N`` in the body (no cite keyword) does NOT count."""
        row = PrRow(number=1, title="", paths=(), body="discussed in #999 elsewhere")
        self.assertNotIn(999, row.cited_issues())
        row2 = PrRow(number=2, title="", paths=(), body="Refs #999")
        self.assertIn(999, row2.cited_issues())

    def test_cited_issues_merges_title_and_body(self):
        row = PrRow(number=1, title="fix(a,#12/#13): x", paths=(),
                    body="Closes #12. Part of #77.")
        self.assertEqual(row.cited_issues(), {12, 13, 77})

    def test_strong_collisions_selector(self):
        result = detect_path_collisions([
            _pr(1, ["x.ipynb"], title="fix(#10): a"),
            _pr(2, ["x.ipynb"], title="fix(#10): b"),
            _pr(3, ["y.ipynb"], title="docs(#20): c"),
            _pr(4, ["y.ipynb"], title="docs(#30): d"),
        ])
        strong = _mod.strong_collisions(result.collisions)
        self.assertEqual([(c.a_number, c.b_number) for c in strong], [(1, 2)])
        self.assertEqual(
            [(c.a_number, c.b_number) for c in result.collisions],
            [(1, 2), (3, 4)],
        )


class TestExclusions(unittest.TestCase):
    """#13615 negative controls: expected overlaps report NOTHING."""

    def test_stacked_pair_excluded(self):
        """Base of one = head of the other -> the overlap IS the stack."""
        result = detect_path_collisions([
            _pr(900010, ["stacked/x.md"], title="base tranche",
                base_ref="main", head_ref="feature/stack-1"),
            _pr(900011, ["stacked/x.md"], title="upper tranche",
                base_ref="feature/stack-1", head_ref="feature/stack-2"),
        ])
        self.assertEqual(result.n_collisions, 0)
        self.assertIn((900010, 900011), result.stacked_pairs_excluded)

    def test_same_base_different_heads_not_stacked(self):
        """Two tranches on a COMMON base are siblings, not a stack -> signal."""
        result = detect_path_collisions([
            _pr(10, ["x.md"], title="a", base_ref="main", head_ref="feature/one"),
            _pr(11, ["x.md"], title="b", base_ref="main", head_ref="feature/two"),
        ])
        self.assertEqual(result.n_collisions, 1)

    def test_stacked_needs_both_refs_known(self):
        """Missing base/head data never stacks anything (fail-open to signal)."""
        result = detect_path_collisions([
            _pr(10, ["x.md"], title="a", head_ref="feature/one"),
            _pr(11, ["x.md"], title="b", base_ref="feature/one"),
        ])
        self.assertEqual(result.n_collisions, 1)

    def test_catalog_artifacts_excluded(self):
        """COURSE_CATALOG.generated.* overlap carries no signal."""
        result = detect_path_collisions([
            _pr(1, ["COURSE_CATALOG.generated.json", "x/a.md"], title="a"),
            _pr(2, ["COURSE_CATALOG.generated.json", "COURSE_CATALOG.generated.md"],
                 title="b"),
        ])
        self.assertEqual(result.n_collisions, 0)

    def test_twin_registry_excluded(self):
        """twin_pairs.d/ rebaselines overlap structurally, permanently."""
        result = detect_path_collisions([
            _pr(1, ["scripts/notebook_tools/twin_pairs.d/Search/Part3-Cas-pratiques/app-1-nqueens.yaml"],
                title="a"),
            _pr(2, ["scripts/notebook_tools/twin_pairs.d/app-2-pct.yaml"],
                title="b"),
        ])
        self.assertEqual(result.n_collisions, 0)

    def test_mixed_pair_survives_on_signal_path(self):
        """Artifact overlap + one real shared path -> still reported."""
        result = detect_path_collisions([
            _pr(1, ["COURSE_CATALOG.generated.md", "real/n.ipynb"], title="a"),
            _pr(2, ["real/n.ipynb"], title="b"),
        ])
        self.assertEqual(result.n_collisions, 1)
        self.assertEqual(result.collisions[0].shared_paths, ("real/n.ipynb",))


class TestHistoricalPairs(unittest.TestCase):
    """#13615 acceptance: the two real pairs replayed at their state of then."""

    def test_both_historical_pairs_flagged_strong(self):
        for a, b, path, issue in HISTORICAL_STRONG_PAIRS:
            with self.subTest(pair=f"#{a}/#{b}"):
                result = detect_path_collisions([
                    _pr(a, [path, f"other/{a}.md"], title=f"feat(#{issue}): x",
                        body=f"Closes #{issue}"),
                    _pr(b, [path], title=f"fix(#{issue}): y",
                        body=f"See #{issue}"),
                ])
                self.assertEqual(result.n_collisions, 1)
                c = result.collisions[0]
                self.assertEqual(c.tier, "strong")
                self.assertIn(issue, c.common_issues)
                self.assertIn(path, c.shared_paths)

    def test_historical_paths_exist_in_repo(self):
        """The fixtures encode REAL repo paths (verified on main), not inventions."""
        import subprocess
        for _, _, path, _ in HISTORICAL_STRONG_PAIRS:
            with self.subTest(path=path):
                proc = subprocess.run(
                    ["git", "cat-file", "-e", f"HEAD:{path}"],
                    capture_output=True,
                )
                self.assertEqual(
                    proc.returncode, 0,
                    f"fixture path {path} does not exist in the checkout",
                )


class TestTerminalMergedPairs(unittest.TestCase):
    """#15578: the collision must NOT vanish when one side merges.

    The founding instance: #15455 merged at 2026-09-11T08:37Z while #15513 was
    still open, over five identical paths. Under the pre-fix pool
    (``--state open`` only) the pair was invisible -- so the organ was loudest
    while the risk was theoretical and mute once the substance was on ``main``.
    """

    def test_founding_instance_is_terminal_not_silent(self):
        """Acceptance 1+2: a merged side yields a TERMINAL verdict, named."""
        f_open, f_merged, f_paths, f_extra = _mod.FOUNDING_TERMINAL_PAIR
        result = detect_path_collisions([
            _pr(f_open, list(f_paths), title="tooling(notebook): detecteur"),
            _pr(f_merged, list(f_paths) + [f_extra],
                title="tooling(#15405): detecteur",
                state="merged", merged_at="2026-09-11T08:37:34Z"),
        ])
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        # Deterministic pair order is (lowest, highest) -- #15455 < #15513.
        self.assertEqual((c.a_number, c.b_number), (f_merged, f_open))
        self.assertEqual(c.tier, "terminal")
        self.assertEqual(c.merged_side, f_merged)
        self.assertEqual(len(c.shared_paths), len(f_paths))
        self.assertEqual(result.terminal_collisions, [c])

    def test_terminal_is_distinct_from_the_open_tiers(self):
        """The verdict is terminal, NOT a graduation of strong/weak."""
        _, f_merged, f_paths, _ = _mod.FOUNDING_TERMINAL_PAIR
        result = detect_path_collisions([
            _pr(1, list(f_paths), title="fix(#42): same issue"),
            _pr(f_merged, list(f_paths), title="fix(#42): same issue",
                state="merged"),
        ])
        c = result.collisions[0]
        self.assertEqual(c.tier, "terminal")
        self.assertNotEqual(c.tier, "strong")
        # A terminal pair is NOT strong: it must not reach the label path,
        # which would tag the merged side of a closed thread.
        self.assertEqual(result.strong_collisions, [])

    def test_both_merged_pair_is_history_not_a_collision(self):
        """Acceptance 4: two merged sides are both on main -> NOTHING."""
        result = detect_path_collisions([
            _pr(900050, ["gone/x.md"], state="merged"),
            _pr(900051, ["gone/x.md"], state="merged"),
        ])
        self.assertEqual(result.n_collisions, 0)
        self.assertIn((900050, 900051), result.merged_pairs_excluded)

    def test_terminal_carries_the_measured_overlap_ratio(self):
        """Acceptance 3: the verdict is auditable, not merely asserted.

        The founding pair's real overlap is 5 of 5 and 5 of 6 -> 0.833..., so a
        fixture scoring a perfect 1.00 would hide how close the gate runs to
        its threshold.
        """
        f_open, f_merged, f_paths, f_extra = _mod.FOUNDING_TERMINAL_PAIR
        result = detect_path_collisions([
            _pr(f_open, list(f_paths)),
            _pr(f_merged, list(f_paths) + [f_extra], state="merged"),
        ])
        c = result.collisions[0]
        self.assertAlmostEqual(c.overlap_ratio, 5 / 6)

    def test_incidental_low_overlap_merged_pair_is_excluded(self):
        """A shared ``.gitignore`` is not a double delivery (#15578 calibration).

        Ungated, this measurement put 95 pairs on 36 of 63 open PRs -- every
        other open PR -- which is the "reports everything" collapse the module
        docstring warns about.
        """
        result = detect_path_collisions([
            _pr(900070, [".gitignore"] + [f"big/{i}.py" for i in range(11)]),
            _pr(900071, [".gitignore"], state="merged"),
        ])
        self.assertEqual(result.n_collisions, 0)
        self.assertIn((900070, 900071), result.merged_low_overlap_excluded)
        self.assertEqual(result.terminal_collisions, [])

    def test_overlap_ratio_boundary_is_inclusive(self):
        """Exactly at the threshold is KEPT: the gate is a floor, not a cliff."""
        n_shared = int(round(_mod.TERMINAL_MIN_OVERLAP_RATIO * 4))
        shared = [f"s/{i}.py" for i in range(n_shared)]
        result = detect_path_collisions([
            _pr(900080, shared + [f"a/{i}.py" for i in range(4 - n_shared)]),
            _pr(900081, shared + [f"b/{i}.py" for i in range(4 - n_shared)],
                state="merged"),
        ])
        self.assertEqual(result.terminal_collisions[0].overlap_ratio,
                         _mod.TERMINAL_MIN_OVERLAP_RATIO)

    def test_overlap_ratio_of_an_empty_side_is_zero(self):
        """A degenerate denominator must never read as a perfect overlap."""
        empty = _mod.PrRow(number=1, title="", paths=())
        other = _mod.PrRow(number=2, title="", paths=("a/x.md",))
        self.assertEqual(
            _mod.terminal_overlap_ratio(("a/x.md",), empty, other), 0.0,
        )

    def test_open_pair_tier_untouched_beside_a_merged_row(self):
        """Acceptance 4: no inflation, no deflation of open/open pairs."""
        result = detect_path_collisions([
            _pr(1, ["open/y.md"], title="fix(#500): a"),
            _pr(2, ["open/y.md"], title="fix(#500): b"),
            _pr(3, ["gone/z.md"], title="merged", state="merged"),
        ])
        self.assertEqual(result.n_collisions, 1)
        self.assertEqual(result.collisions[0].tier, "strong")
        self.assertIsNone(result.collisions[0].merged_side)

    def test_weak_open_pair_stays_weak_beside_a_merged_row(self):
        result = detect_path_collisions([
            _pr(1, ["README.md"], title="docs(#1): a"),
            _pr(2, ["README.md"], title="docs(#2): b"),
            _pr(3, ["gone/z.md"], state="merged"),
        ])
        self.assertEqual(result.collisions[0].tier, "weak")

    def test_actionable_selector_keeps_terminal_and_drops_weak(self):
        """--same-issue-only must not swallow the loudest signal it has."""
        _, f_merged, f_paths, _ = _mod.FOUNDING_TERMINAL_PAIR
        result = detect_path_collisions([
            _pr(1, ["README.md"], title="docs(#1): a"),
            _pr(2, ["README.md"], title="docs(#2): b"),
            _pr(700, list(f_paths), title="open side"),
            _pr(f_merged, list(f_paths), title="merged side", state="merged"),
        ])
        self.assertEqual(
            sorted(c.tier for c in result.actionable_collisions()),
            ["terminal"],
        )

    def test_terminal_render_names_the_merged_side_and_main(self):
        """Acceptance 2: the comment NAMES the merged side and says `main`."""
        f_open, f_merged, f_paths, _ = _mod.FOUNDING_TERMINAL_PAIR
        result = detect_path_collisions([
            _pr(f_open, list(f_paths), title="tooling(notebook): detecteur"),
            _pr(f_merged, list(f_paths), title="tooling(#15405): detecteur",
                state="merged"),
        ])
        body = render_comment(
            f_open, "tooling(notebook): detecteur",
            collisions_for_pr(f_open, result.collisions),
        )
        self.assertIn("terminal", body)
        self.assertIn(f"#{f_merged}", body)
        self.assertIn("`main`", body)
        self.assertIn(_mod.COMMENT_MARKER_END, body)

    def test_merged_side_render_does_not_claim_the_open_side_is_merged(self):
        """Rendering for the merged number names the merged one, not the other."""
        f_open, f_merged, f_paths, _ = _mod.FOUNDING_TERMINAL_PAIR
        result = detect_path_collisions([
            _pr(f_open, list(f_paths), title="open side"),
            _pr(f_merged, list(f_paths), title="merged side", state="merged"),
        ])
        body = render_comment(
            f_merged, "merged side", collisions_for_pr(f_merged, result.collisions)
        )
        self.assertIn(f"**#{f_merged}**", body)
        self.assertIn("est deja sur", body)

    def test_widening_the_pool_does_not_churn_open_pair_comments(self):
        """The pre-existing comment body is byte-identical -> no mass re-post.

        Widening the pool must not rewrite the comment of a PR whose situation
        did not change: a churned body means a PATCH per open PR on the first
        run, which is exactly the write storm the marker protocol avoids.
        """
        open_rows = [
            _pr(1, ["x.ipynb"], title="fix(#9): a"),
            _pr(2, ["x.ipynb"], title="fix(#9): b"),
        ]
        before = detect_path_collisions(open_rows)
        after = detect_path_collisions(
            open_rows + [_pr(3, ["gone/z.md"], title="m", state="merged")]
        )
        b_before = render_comment(1, "fix(#9): a",
                                  collisions_for_pr(1, before.collisions))
        b_after = render_comment(1, "fix(#9): a",
                                 collisions_for_pr(1, after.collisions))
        self.assertEqual(b_before, b_after)
        self.assertNotIn("terminal", b_before)


class TestTerminalVerdictDoesNotOverclaim(unittest.TestCase):
    """#15768: the terminal verdict must state a FACT, not a conclusion.

    The gap being closed: the organ observes a shared PATH and asserted a
    consumed SUBSTANCE. `grep` on the module shows no `diff`/`blob`/`hunk`/
    `additions`/`deletions` anywhere -- there is no content comparison to base
    the conclusion on. The founding instance is #15454/#15502, and it is the
    sharpest possible one: both PRs touch exactly ONE path -- the same one --
    so the overlap ratio is a PERFECT 1.00 while the deliveries are disjoint.
    No threshold could have saved it; only the wording can.
    """

    def _overclaim_rows(self, merged_issue: int, open_issue: int,
                        state: str = "merged"):
        n_open, n_merged, path, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        return [
            _pr(n_open, [path], title=f"docs(probas,#{open_issue}): segmenter"),
            _pr(n_merged, [path], title=f"fix(probas,#{merged_issue}): couleur",
                state=state),
        ]

    def test_overclaim_instance_is_terminal_at_a_perfect_path_overlap(self):
        """Measured fixture: 1 of 1 path on BOTH sides -> ratio exactly 1.00."""
        n_open, n_merged, path, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        result = detect_path_collisions(self._overclaim_rows(15022, 14871))
        self.assertEqual(result.n_collisions, 1)
        c = result.collisions[0]
        self.assertEqual((c.a_number, c.b_number), (n_open, n_merged))
        self.assertEqual(c.tier, "terminal")
        self.assertEqual(c.merged_side, n_merged)
        self.assertAlmostEqual(c.overlap_ratio, 1.0)
        self.assertEqual(c.shared_paths, (path,))

    def test_the_fixture_path_really_exists_in_the_checkout(self):
        """A measured fixture, not an invented one: the path is a real file."""
        _, _, path, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        proc = _subprocess.run(
            ["git", "cat-file", "-e", f"HEAD:{path}"],
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, f"{path} not in the checkout")

    def test_terminal_render_does_not_claim_the_substance_is_consumed(self):
        """Acceptance 1: the unprovable claim is out of the output vocabulary."""
        n_open, n_merged, _, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        result = detect_path_collisions(self._overclaim_rows(15022, 14871))
        body = render_comment(
            n_open, "docs(probas,#14871): segmenter",
            collisions_for_pr(n_open, result.collisions),
        )
        for banned in ("substance est consommee", "deja integre",
                       "travail deja", "is consumed", "already integrated"):
            self.assertNotIn(banned, body, f"unprovable claim: {banned!r}")
        # ... while still rendering the FACT it can prove.
        self.assertIn("terminal", body)
        self.assertIn(f"**#{n_merged}**", body)
        self.assertIn("est deja sur", body)

    def test_both_sides_render_the_same_fact_without_a_conclusion(self):
        """The merged side's thread gets the fact too, not a verdict."""
        _, n_merged, _, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        result = detect_path_collisions(self._overclaim_rows(15022, 14871))
        body = render_comment(
            n_merged, "fix(probas,#15022): couleur",
            collisions_for_pr(n_merged, result.collisions),
        )
        self.assertIn(f"**#{n_merged}**", body)
        self.assertNotIn("substance est consommee", body)
        self.assertNotIn("deja integre", body)

    def test_a_common_issue_is_rendered_on_the_terminal_tier(self):
        """Acceptance 4: the one honest hint is no longer silently dropped."""
        n_open, n_merged, _, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        # Both sides cite the SAME issue -- the strongest overlap evidence
        # this organ can hold. Pre-fix it was computed, serialized to JSON,
        # and omitted from the comment.
        result = detect_path_collisions(self._overclaim_rows(14871, 14871))
        c = result.collisions[0]
        self.assertEqual(c.tier, "terminal")
        self.assertEqual(c.common_issues, (14871,))
        body = render_comment(
            n_open, "docs(probas,#14871): segmenter",
            collisions_for_pr(n_open, result.collisions),
        )
        self.assertIn("#14871", body)
        # ... but a shared issue is still EVIDENCE, not proof: the verdict
        # must not harden into the redundancy claim it cannot support.
        self.assertNotIn("substance est consommee", body)

    def test_disjoint_issues_leave_no_common_issue_marker(self):
        """The founding instance cites disjoint issues, and says so by silence."""
        n_open, _, _, _, _ = _mod.FOUNDING_OVERCLAIM_PAIR
        result = detect_path_collisions(self._overclaim_rows(15022, 14871))
        c = result.collisions[0]
        self.assertEqual(c.tier, "terminal")
        self.assertEqual(c.common_issues, ())
        body = render_comment(
            n_open, "docs(probas,#14871): segmenter",
            collisions_for_pr(n_open, result.collisions),
        )
        self.assertNotIn("issues communes", body)

    def test_open_tier_rendering_is_untouched_by_the_wording_change(self):
        """Acceptance 5: no open/open pair changes body or tier."""
        result = detect_path_collisions([
            _pr(1, ["a/x.ipynb"], title="fix(#7): a"),
            _pr(2, ["a/x.ipynb"], title="fix(#7): b"),
            _pr(3, ["a/x.ipynb"], title="docs(#9): c"),
            _pr(4, ["gone/y.md"], title="fix(#8): d", state="merged"),
        ])
        strong = [c for c in result.collisions if c.tier == "strong"]
        weak = [c for c in result.collisions if c.tier == "weak"]
        self.assertEqual(len(strong), 1)
        self.assertEqual(len(weak), 2)
        body = render_comment(1, "fix(#7): a",
                              collisions_for_pr(1, result.collisions))
        # The open-tier lines are byte-identical to pre-#15768: no ratio, no
        # terminal prose, no closing note.
        self.assertNotIn("terminal", body)
        self.assertNotIn("recouvrement de chemins", body)
        self.assertIn("- **fort** --", body)
        self.assertIn("- **faible** --", body)


class TestMergedPoolWiring(unittest.TestCase):
    """The gh-side wiring of #15578: window filter + never comment a merge."""

    def test_list_recently_merged_prs_filters_state_and_window(self):
        payload = [
            {"number": 10, "title": "in window", "state": "MERGED",
             "mergedAt": "2026-09-10T00:00:00Z", "files": [{"path": "a.md"}]},
            {"number": 11, "title": "too old", "state": "MERGED",
             "mergedAt": "2026-08-01T00:00:00Z", "files": [{"path": "a.md"}]},
            {"number": 12, "title": "not merged after all", "state": "OPEN",
             "mergedAt": "", "files": [{"path": "a.md"}]},
        ]
        with mock.patch.object(_mod, "_gh_json", return_value=payload):
            rows = _mod.list_recently_merged_prs("owner/repo", "2026-09-08", 500)
        self.assertEqual([r.number for r in rows], [10])
        self.assertTrue(rows[0].is_merged)

    def test_merged_window_zero_disables_the_merged_pool(self):
        """0 is a real opt-out, and it must not call the merged listing."""
        calls = []

        def _fake_merged(repo, since, limit):
            calls.append(since)
            return []

        with mock.patch.object(_mod, "list_open_prs", return_value=[]),              mock.patch.object(_mod, "list_recently_merged_prs",
                               side_effect=_fake_merged),              mock.patch.object(_mod, "_repo_default", return_value="o/r"),              mock.patch.object(_mod, "scan_markers", return_value=({}, set())),              mock.patch.object(_mod, "label_strong_pairs", return_value=None):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = _mod._cli(["--merged-window-days", "0"])
        self.assertEqual(rc, 0)
        self.assertEqual(calls, [])

    def test_cli_comments_the_open_side_and_never_the_merged_one(self):
        """Acceptance 2 wired: the write set is the OPEN side of the pair."""
        f_open, f_merged, f_paths, _ = _mod.FOUNDING_TERMINAL_PAIR
        open_rows = [_pr(f_open, list(f_paths), title="open side")]
        merged_rows = [_pr(f_merged, list(f_paths), title="merged side",
                           state="merged")]
        written: list[int] = []
        posted_bodies: list[str] = []

        def _capture_post(repo, number, body, dry_run):
            written.append(number)
            posted_bodies.append(body)
            return True

        with mock.patch.object(_mod, "list_open_prs", return_value=open_rows),              mock.patch.object(_mod, "list_recently_merged_prs",
                               return_value=merged_rows),              mock.patch.object(_mod, "_repo_default", return_value="o/r"),              mock.patch.object(_mod, "scan_markers", return_value=({}, set())),              mock.patch.object(_mod, "label_strong_pairs", return_value=None),              mock.patch.object(_mod, "post_comment", side_effect=_capture_post):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = _mod._cli([])
        self.assertEqual(rc, 0)
        self.assertEqual(written, [f_open])
        self.assertNotIn(f_merged, written)
        self.assertIn("terminal", posted_bodies[0])
        self.assertIn(str(f_merged), posted_bodies[0])


class TestCommentProtocol(unittest.TestCase):
    def test_render_comment_is_marker_framed(self):
        result = detect_path_collisions(
            [_pr(1, ["x.ipynb"]), _pr(2, ["x.ipynb"])]
        )
        body = render_comment(1, "t", collisions_for_pr(1, result.collisions))
        self.assertIn(COMMENT_MARKER_START, body)
        self.assertIn(_mod.COMMENT_MARKER_END, body)
        self.assertIn("#2", body)

    def test_render_comment_names_tier_and_issues(self):
        """#13615: the comment names the tier, the paths AND the common issues."""
        result = detect_path_collisions([
            _pr(1, ["x.ipynb"], title="fix(#42): a"),
            _pr(2, ["x.ipynb"], title="fix(#42): b"),
        ])
        body = render_comment(1, "t", collisions_for_pr(1, result.collisions))
        self.assertIn("fort", body)
        self.assertIn("#42", body)
        self.assertIn("x.ipynb", body)

    def test_render_comment_weak_tier_no_issue_line(self):
        result = detect_path_collisions([
            _pr(1, ["README.md"], title="docs(#100): a"),
            _pr(2, ["README.md"], title="docs(#200): b"),
        ])
        body = render_comment(1, "t", collisions_for_pr(1, result.collisions))
        self.assertIn("faible", body)
        self.assertNotIn("issues communes", body)

    def test_find_marker_comment_idempotent(self):
        """Acceptance #3: a re-run finds the existing marker comment (no dup)."""
        comments = [
            {"id": 111, "body": "unrelated"},
            {"id": 222, "body": "noise <!-- PR-PATH-COLLISION:START --> tail"},
            {"id": 333, "body": "different"},
        ]
        self.assertEqual(find_marker_comment(comments), "222")

    def test_find_marker_comment_absent(self):
        self.assertIsNone(find_marker_comment([]))
        self.assertIsNone(find_marker_comment([{"id": 1, "body": "plain"}]))

    def test_deterministic_order(self):
        prs = [
            _pr(7, ["x.ipynb"]),
            _pr(3, ["x.ipynb", "y.ipynb"]),
            _pr(5, ["y.ipynb"]),
        ]
        result = detect_path_collisions(prs)
        numbers = [(c.a_number, c.b_number) for c in result.collisions]
        self.assertEqual(numbers, [(3, 5), (3, 7)])
        result2 = detect_path_collisions(prs)
        self.assertEqual(result.as_dict(), result2.as_dict())


class TestThreeVerbs(unittest.TestCase):
    """#13489: post/update/retract planned over the UNION colliding ∪ markers."""

    def _collision(self, a, b, path="shared/x.ipynb"):
        return PathCollision(a_number=a, b_number=b, shared_paths=(path,))

    def test_union_covers_marker_carrier_no_longer_colliding(self):
        """THE structural fix: a resolved PR stays in the iteration set.

        Before #13489 the loop iterated colliding PRs only, so a PR whose
        neighbour merged was never visited again and its stale advisory could
        never be retracted.
        """
        plan = _mod.plan_actions(
            colliding_prs=[10],
            collisions=[self._collision(10, 11)],
            title_by_number={10: "A", 11: "B"},
            marker_by_number={
                20: ("999", _mod.render_comment(20, "old", [self._collision(20, 21)]))
            },
            resolved_on="2026-08-29T00:00Z",
        )
        retracts = [a for a in plan if a.verb == "retract"]
        self.assertEqual([a.number for a in retracts], [20])
        self.assertEqual(retracts[0].comment_id, "999")
        self.assertIn(_mod.RESOLVED_SIGNATURE, retracts[0].body)

    def test_post_when_no_marker(self):
        plan = _mod.plan_actions(
            colliding_prs=[10, 11],
            collisions=[self._collision(10, 11)],
            title_by_number={10: "A", 11: "B"},
            marker_by_number={10: None, 11: None},
            resolved_on="2026-08-29T00:00Z",
        )
        self.assertEqual(
            [(a.number, a.verb) for a in plan], [(10, "post"), (11, "post")]
        )

    def test_update_when_body_drifted(self):
        """Neighbour changed: the old comment names the WRONG PR -> refresh."""
        old_body = _mod.render_comment(10, "A", [self._collision(10, 99)])
        plan = _mod.plan_actions(
            colliding_prs=[10],
            collisions=[self._collision(10, 11)],
            title_by_number={10: "A"},
            marker_by_number={10: ("77", old_body)},
            resolved_on="2026-08-29T00:00Z",
        )
        updates = [a for a in plan if a.verb == "update"]
        self.assertEqual(len(updates), 1)
        self.assertEqual(updates[0].comment_id, "77")
        self.assertIn("#11", updates[0].body)

    def test_none_when_body_current(self):
        body = _mod.render_comment(10, "A", [self._collision(10, 11)])
        plan = _mod.plan_actions(
            colliding_prs=[10],
            collisions=[self._collision(10, 11)],
            title_by_number={10: "A"},
            marker_by_number={10: ("77", body)},
            resolved_on="2026-08-29T00:00Z",
        )
        self.assertEqual([(a.number, a.verb) for a in plan], [(10, "none")])

    def test_recollision_swaps_resolution_note_back_to_advisory(self):
        note = _mod.render_resolution_comment(10, "2026-08-28T00:00Z")
        plan = _mod.plan_actions(
            colliding_prs=[10],
            collisions=[self._collision(10, 11)],
            title_by_number={10: "A"},
            marker_by_number={10: ("77", note)},
            resolved_on="2026-08-29T00:00Z",
        )
        self.assertEqual([(a.number, a.verb) for a in plan], [(10, "update")])
        self.assertNotIn(_mod.RESOLVED_SIGNATURE, plan[0].body)

    def test_already_resolved_stays_none(self):
        note = _mod.render_resolution_comment(20, "2026-08-28T00:00Z")
        plan = _mod.plan_actions(
            colliding_prs=[],
            collisions=[],
            title_by_number={},
            marker_by_number={20: ("77", note)},
            resolved_on="2026-08-29T00:00Z",
        )
        self.assertEqual([(a.number, a.verb) for a in plan], [(20, "none")])

    def test_resolution_note_shape(self):
        note = _mod.render_resolution_comment(20, "2026-08-29T00:00Z")
        self.assertIn(_mod.COMMENT_MARKER_START, note)
        self.assertTrue(_mod.is_resolution_note(note))
        self.assertIn("2026-08-29T00:00Z", note)
        self.assertFalse(_mod.is_resolution_note(_mod.render_comment(20, "t", [])))
        self.assertFalse(_mod.is_resolution_note(None))

    def test_find_marker_entry_returns_id_and_body(self):
        body = "x <!-- PR-PATH-COLLISION:START --> y"
        self.assertEqual(_mod.find_marker_entry([{"id": 55, "body": body}]), ("55", body))
        self.assertIsNone(_mod.find_marker_entry([{"id": 1, "body": "plain"}]))

    def test_find_marker_reads_the_rest_route_not_graphql(self):
        """The id must be spendable by the PATCH writer (#14421).

        ``find_marker_entry`` is pure and cannot tell a database id from a
        GraphQL node id -- both are truthy strings, so every unit test above
        passes under either source. The defect therefore lives entirely in
        the *fetch*, which is why this test asserts on the argv rather than
        on the returned tuple.

        Measured 2026-09-04 on #14495: ``gh pr view --json comments`` renders
        ``IC_kwDOH2Odns8AAAABSfMUxw`` where the REST collection renders
        ``5535634631``; ``GET /repos/.../issues/comments/IC_kwDO...`` answers
        ``404 Not Found``. ``edit_comment`` spends this id on that very route,
        so a GraphQL id makes every update and retract 404 while POST keeps
        working -- ``post=13 update=0 retract=0`` in run 364.
        """
        seen = {}

        def _capture(argv, **kwargs):
            argv = list(argv)
            seen["argv"] = argv
            page = [{"id": 5535634631,
                     "body": "x " + _mod.COMMENT_MARKER_START + " y"}]
            return _subprocess.CompletedProcess(
                argv, 0, stdout=json.dumps([page]), stderr="")

        with mock.patch.object(_mod.subprocess, "run", side_effect=_capture):
            entry = _mod.find_marker("owner/repo", 4242)

        self.assertIsNotNone(entry)
        self.assertEqual(entry[0], "5535634631")
        # The REST collection, addressable by the PATCH sibling ...
        self.assertIn("api", seen["argv"][:2])
        self.assertIn("repos/owner/repo/issues/4242/comments", seen["argv"])
        # ... paginated, so a marker past page 1 is not misread as absent ...
        self.assertIn("--paginate", seen["argv"])
        # ... and never the GraphQL projection, whose ids are not spendable.
        self.assertNotIn("view", seen["argv"])
        self.assertFalse(
            [a for a in seen["argv"] if a == "comments"],
            "'--json comments' returns GraphQL node ids the writer cannot use",
        )


class TestGhRowExtraction(unittest.TestCase):
    def test_from_gh_dict_reads_body_and_refs(self):
        row = PrRow.from_gh_dict({
            "number": 7,
            "title": "fix(#9): t",
            "body": "Closes #9",
            "baseRefName": "main",
            "headRefName": "feature/x",
            "files": [{"path": "a\\b.ipynb"}, {"path": ""}],
        })
        self.assertEqual(row.paths, ("a/b.ipynb",))
        self.assertEqual(row.body, "Closes #9")
        self.assertEqual(row.base_ref, "main")
        self.assertEqual(row.head_ref, "feature/x")
        self.assertEqual(row.cited_issues(), {9})


class TestWriteFailureReporting(unittest.TestCase):
    """#13623 acceptance 4: a forced write failure is WARNed and not confirmed.

    Positive control: the defect itself is that a non-zero rc is swallowed. A
    test must force a non-zero rc and prove BOTH that the WARN appears AND that
    the write reports failure (so the caller's ``confirmed`` count excludes it)
    -- otherwise "no write fails" is indistinguishable from "failures are not
    looked at".
    """

    @staticmethod
    def _proc(rc: int, stderr: str, stdout: str = "") -> _subprocess.CompletedProcess:
        return _subprocess.CompletedProcess(
            args=[], returncode=rc, stdout=stdout, stderr=stderr
        )

    def _run(self, fn, *args, rc: int, stderr: str) -> tuple[bool, str]:
        stderr_buf = io.StringIO()
        with mock.patch.object(
            _mod.subprocess, "run", return_value=self._proc(rc, stderr)
        ):
            with contextlib.redirect_stderr(stderr_buf):
                ok = fn(*args, dry_run=False)
        return ok, stderr_buf.getvalue()

    def test_post_comment_warns_and_reports_failure(self):
        ok, err = self._run(
            _mod.post_comment, "repo", 123, "body", rc=1, stderr="gh: permission denied"
        )
        self.assertFalse(ok)
        self.assertIn("WARN: write failed for #123", err)
        self.assertIn("permission denied", err)

    def test_edit_comment_warns_and_reports_failure(self):
        stderr_buf = io.StringIO()
        with mock.patch.object(
            _mod.subprocess, "run", return_value=self._proc(1, "gh: rate limit")
        ):
            with contextlib.redirect_stderr(stderr_buf):
                ok = _mod.edit_comment("repo", 123, "id456", "body", dry_run=False)
        self.assertFalse(ok)
        self.assertIn("WARN: write failed for #123", stderr_buf.getvalue())
        self.assertIn("rate limit", stderr_buf.getvalue())

    def test_post_comment_success_silent(self):
        ok, err = self._run(
            _mod.post_comment, "repo", 123, "body", rc=0, stderr=""
        )
        self.assertTrue(ok)
        self.assertNotIn("WARN", err)

    def test_edit_comment_success_silent(self):
        stderr_buf = io.StringIO()
        with mock.patch.object(
            _mod.subprocess, "run", return_value=self._proc(0, "")
        ):
            with contextlib.redirect_stderr(stderr_buf):
                ok = _mod.edit_comment("repo", 123, "id456", "body", dry_run=False)
        self.assertTrue(ok)
        self.assertNotIn("WARN", stderr_buf.getvalue())

    def test_dry_run_never_calls_gh(self):
        with mock.patch.object(
            _mod.subprocess, "run", side_effect=AssertionError("gh must not run in dry-run")
        ) as mocked:
            ok = _mod.post_comment("repo", 123, "body", dry_run=True)
            self.assertTrue(ok)
            mocked.assert_not_called()


class TestWriteChannelAndMuteVisibility(unittest.TestCase):
    """#14236. Two defects were measured on run 33597345910 (2026-09-02):
    30 of 33 planned writes returned ``Not Found (HTTP 404)``, and the run
    concluded ``success`` anyway. The first is addressed by changing channel,
    the second by making the loss able to turn a run red."""

    @staticmethod
    def _proc(rc: int, stderr: str = "", stdout: str = ""):
        return _subprocess.CompletedProcess(
            args=[], returncode=rc, stdout=stdout, stderr=stderr
        )

    def test_post_comment_uses_the_rest_endpoint_not_gh_pr_comment(self):
        """``gh pr comment`` reaches the comment through GraphQL, which
        reports a missing permission as NOT_FOUND -- indistinguishable from a
        PR that does not exist. REST answers with the real status code."""
        seen = {}

        def _capture(argv, **kwargs):
            seen["argv"] = list(argv)
            return self._proc(0)

        with mock.patch.object(_mod.subprocess, "run", side_effect=_capture):
            ok = _mod.post_comment("owner/repo", 4242, "hello", dry_run=False)

        self.assertTrue(ok)
        argv = seen["argv"]
        self.assertEqual(argv[:4], ["gh", "api", "--method", "POST"])
        self.assertIn("repos/owner/repo/issues/4242/comments", argv)
        # The channel that masked the failure must be gone, not merely
        # supplemented: a fallback would restore the masking on the retry.
        self.assertNotIn("comment", argv[:3])

    def test_post_comment_transmits_the_body_not_the_temp_path(self):
        """The endpoint assertion above is blind to what is actually SENT.

        ``gh api -f key=@path`` sends the literal string ``@path``; only
        ``-F`` dereferences it, and ``--input <json>`` -- what the PATCH
        sibling ``edit_comment`` already used -- sidesteps the ``@``
        semantics entirely. Under ``-f body=@<tmp>`` every marker posted the
        name of a temporary file instead of the report, and, since the marker
        string was then absent from the body, ``find_marker_entry`` could no
        longer find its own comment and posted a fresh one on each run.

        Measured on 2026-09-03: #14447 carried 4 such comments, and 7 of the
        40 most recent PRs were affected. The test therefore reads the
        payload back rather than trusting the argv shape."""
        seen = {}

        def _capture(argv, **kwargs):
            argv = list(argv)
            seen["argv"] = argv
            # The temp file still exists here: post_comment unlinks it in its
            # `finally`, after subprocess.run returns.
            idx = argv.index("--input")
            seen["payload"] = json.loads(
                Path(argv[idx + 1]).read_text(encoding="utf-8")
            )
            return self._proc(0)

        with mock.patch.object(_mod.subprocess, "run", side_effect=_capture):
            ok = _mod.post_comment("owner/repo", 4242, "hello #900", dry_run=False)

        self.assertTrue(ok)
        self.assertEqual(seen["payload"]["body"], "hello #900")
        # No argument may carry the "@<path>" form that caused the defect.
        self.assertFalse(
            [a for a in seen["argv"] if a.startswith("body=@")],
            "the body must not be passed as a literal @path",
        )

    def test_edit_comment_payload_carries_the_body(self):
        """The PATCH sibling was already correct -- and nothing pinned it.

        Both writers now build the same ``--input <json>`` payload, so the
        next reader is invited to factor them together. The POST control
        above would keep such a refactor honest on its own half only: with
        no control here, ``edit_comment`` could slide into the very
        ``-f body=@<tmp>`` form that was just removed and the suite would
        stay green. The PATCH case is the worse of the two -- it overwrites
        the existing marker with the name of a temp file, destroying the
        report instead of merely duplicating it.
        """
        seen = {}

        def _capture(argv, **kwargs):
            argv = list(argv)
            seen["argv"] = argv
            self.assertIn(
                "--input", argv,
                "the PATCH writer must send a JSON payload, not a -f/-F field",
            )
            idx = argv.index("--input")
            seen["payload"] = json.loads(
                Path(argv[idx + 1]).read_text(encoding="utf-8")
            )
            return self._proc(0)

        with mock.patch.object(_mod.subprocess, "run", side_effect=_capture):
            ok = _mod.edit_comment(
                "owner/repo", 4242, "id-901", "updated #901", dry_run=False
            )

        self.assertTrue(ok)
        self.assertEqual(seen["argv"][:4], ["gh", "api", "--method", "PATCH"])
        self.assertIn("repos/owner/repo/issues/comments/id-901", seen["argv"])
        self.assertEqual(seen["payload"]["body"], "updated #901")
        self.assertFalse(
            [a for a in seen["argv"] if a.startswith("body=@")],
            "the body must not be passed as a literal @path",
        )

    def test_failed_write_is_warned_and_returns_false(self):
        buf = io.StringIO()
        with mock.patch.object(
            _mod.subprocess, "run",
            return_value=self._proc(1, "gh: Not Found (HTTP 404)"),
        ):
            with contextlib.redirect_stderr(buf):
                ok = _mod.post_comment("owner/repo", 13817, "body", dry_run=False)
        self.assertFalse(ok)
        self.assertIn("WARN", buf.getvalue())
        self.assertIn("13817", buf.getvalue())

    def _cli_with_one_planned_write(self, extra_argv, write_rc):
        """Drive _cli end-to-end over a synthetic two-PR collision.

        The pair is built so exactly one comment is planned; ``write_rc``
        decides whether that write is confirmed."""
        rows = [
            _pr(101, ["a/shared.py"], title="one", body="See #900"),
            _pr(102, ["a/shared.py"], title="two", body="See #900"),
        ]
        calls = {"n": 0}

        def _fake_run(argv, **kwargs):
            calls["n"] += 1
            if argv[:2] == ["gh", "api"]:
                return self._proc(write_rc, "gh: Not Found (HTTP 404)"
                                  if write_rc else "")
            return self._proc(0, stdout="[]")

        with mock.patch.object(_mod, "list_open_prs", return_value=rows),              mock.patch.object(_mod, "_repo_default", return_value="owner/repo"),              mock.patch.object(_mod, "scan_markers", return_value=({}, set())),              mock.patch.object(_mod, "label_strong_pairs", return_value=None),              mock.patch.object(_mod.subprocess, "run", side_effect=_fake_run):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = _mod._cli(extra_argv)
        return rc, out.getvalue(), err.getvalue()

    def test_write_loss_turns_the_run_red_when_asked(self):
        """Positive control: the flag must actually be able to fail."""
        rc, stdout, stderr = self._cli_with_one_planned_write(
            ["--fail-on-write-loss"], write_rc=1
        )
        self.assertEqual(rc, 1)
        self.assertIn("write(s) failed", stderr)
        self.assertIn("::error", stdout)

    def test_no_write_loss_stays_green_under_the_same_flag(self):
        """Negative control: the flag must not fail a healthy run -- without
        this, a check that always fails carries no information either."""
        rc, stdout, _ = self._cli_with_one_planned_write(
            ["--fail-on-write-loss"], write_rc=0
        )
        self.assertEqual(rc, 0)
        self.assertNotIn("::error", stdout)

    def test_write_loss_alone_does_not_fail_without_the_flag(self):
        """The organ stays advisory by default: callers that do not opt in
        keep the exit-0 contract the header promises."""
        rc, stdout, _ = self._cli_with_one_planned_write([], write_rc=1)
        self.assertEqual(rc, 0)
        self.assertIn("::error", stdout)



if __name__ == "__main__":
    unittest.main()


class TestForkPrsSkipped(unittest.TestCase):
    """#28872 : une PR venue d'un fork ne recoit pas de commentaire et n'est
    pas partenaire de collision ; le compteur reste visible dans le JSON."""

    def _run_cli(self, open_rows, merged_rows=None):
        written: list[int] = []
        with mock.patch.object(_mod, "list_open_prs", return_value=open_rows),              mock.patch.object(_mod, "list_recently_merged_prs",
                               return_value=merged_rows or []),              mock.patch.object(_mod, "_repo_default", return_value="o/r"),              mock.patch.object(_mod, "scan_markers", return_value=({}, set())),              mock.patch.object(_mod, "label_strong_pairs", return_value=None),              mock.patch.object(_mod, "post_comment",
                               side_effect=lambda r, n, b, d: written.append(n) or True):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = _mod._cli([])
        self.assertEqual(rc, 0)
        return json.loads(out.getvalue()), written

    def test_fork_pr_gets_no_comment_and_is_no_collision_partner(self):
        internal = _pr(101, ["x.ipynb"])
        fork = _mod.PrRow(**{**_pr(28184, ["x.ipynb"], title="TP").__dict__,
                            "is_fork": True})
        payload, written = self._run_cli([internal, fork])
        self.assertEqual(written, [])
        self.assertEqual(payload["n_collisions"], 0)
        self.assertEqual(payload["skipped_fork"], 1)
        self.assertEqual(payload["skipped_fork_numbers"], [28184])

    def test_internal_pair_still_collides(self):
        payload, written = self._run_cli([_pr(101, ["x.ipynb"]), _pr(102, ["x.ipynb"])])
        self.assertGreaterEqual(payload["n_collisions"], 1)
        self.assertEqual(payload["skipped_fork"], 0)
        self.assertEqual(sorted(written), [101, 102])

    def test_fork_flag_read_from_gh_dict(self):
        d = {"number": 1, "files": [], "isCrossRepository": True}
        self.assertTrue(PrRow.from_gh_dict(d).is_fork)
        self.assertFalse(PrRow.from_gh_dict({"number": 2, "files": []}).is_fork)
