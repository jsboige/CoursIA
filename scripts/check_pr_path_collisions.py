#!/usr/bin/env python3
"""ADVISORY detector: open PRs sharing a file path (issues #13359, #13615).

Why this exists
---------------
`scripts/coordination/detect_duplicate_issues.py` catches duplicate ISSUES (same title, same time
window). It cannot see the more expensive defect: two OPEN pull requests
touching at least one identical file path, opened by the SAME lane or by
coordinateur, usually for the same issue.

Measured firsthand 2026-08-28 on #13296 / #13339 -- the lane
`myia-po-2027:CoursIA-2` opened the same notebook
`Lean-16j-Conway-Hashlife-Correctness-Native.ipynb` twice, 4 h 32 apart, on the
same issue #11703. The second one carried the only corrected README total and
the better markdown, and the worse one was merged. Each duplicate costs twice
the work AND twice the CI (every `pull_request` here fires ~30 runs, cf #12567).

Why no guard saw it
-------------------
`check_lane_claim.py` cannot, by construction -- a lane never blocks ITSELF; the
claim lock only arbitrates across lanes. The only rule covering this case is
the prose ``L898`` (`.claude/rules/proactive-coordination.md`), a rule WITHOUT
an organ: it asks every agent to run four `gh` commands from memory before each
write. It failed twice in the same episode, and the coordinator missed it at
merge time too.

What it does (#13359)
---------------------
Lists all OPEN pull requests, builds a path -> {PR numbers} map, and reports
every unordered pair sharing at least one file path. For each PR involved it
posts (or updates/retracts) ONE advisory comment naming the other PR(s) and the
shared paths. The comment is marker-framed and idempotent: a re-run never
creates a duplicate; a PR whose collisions are resolved loses its comment.

Où vit la décision (#26364, tranche T7)
-----------------------------------------
La COUCHE DE DÉCISION de cet organe -- le regroupement des PRs par chemin
partagé, le tiering (fort / faible / terminal), les exclusions, le rendu du
commentaire d'avertissement, le plan post/update/retract et le résumé humain
-- vit dans ``scripts/pr_path_collisions_detect.py``, un module PUR : aucune
lecture de fichier, aucun appel réseau, aucune écriture, aucun code de sortie,
aucune lecture de l'horloge. Cet organe garde les EFFETS (la lecture du pool de
PRs, l'écriture des commentaires et des libellés, la fenêtre des PRs
fusionnées) et RELIT chaque symbole depuis le module -- une seule définition,
deux consommateurs. ``label_strong_pairs`` reste ici : elle écrit sur
GitHub. Seul son cœur pur -- les numéros à libeller -- est calculé par le
module.

Tiering and false positives (#13615)
------------------------------------
Each pair carries a tier, computed from the issues each PR cites (title ``#N``
convention, plus body keywords ``Closes|Fixes|Resolves|See|refs|Part of #N``):

- **strong** -- shared file AND a common cited issue. The double-delivery
  case: three real pairs in one night (#13556/#13530 and #12737/#13385 both
  cost hard manual arbitration or full duplication).
- **weak** -- shared file, disjoint issues. Same risk class, weaker signal
  (family ``README.md`` edits land here legitimately).

Two classes of expected overlap are excluded entirely, or the guard becomes
noise that gets ignored:

- **Stacked PRs** -- the base of one is the head of the other: the overlap is
  the stack itself, never a conflict.
- **Generated artifacts** -- ``COURSE_CATALOG.generated.*`` and the twin
  registry's **pair-level files** (``twin_pairs.d/<pair>.yaml``, touched by
  every ``--update`` attestation of the pair): permanent structural overlap
  with zero signal. The registry's **per-entry journal files**
  (``twin_pairs.d/<pair>/NNNN-*.yaml``) are NOT excluded: two PRs sharing
  one is the duplicate-remediation collision measured on #23515/#23520
  (three lanes shipped the same renumbering the same morning), and the
  journal index is the sort key that breaks ``main`` when duplicated
  (#14911/#15345).

Strong pairs are additionally labelled ``pr-overlap`` (label on both sides),
giving the coordinator a filterable queue. Weak pairs get the comment only.

Terminal verdict: a merged side (#15578)
----------------------------------------
The candidate pool was ``--state open`` exclusively, so a collision *vanished
from the report at the exact moment it became irreversible*: when one side
merged. The organ was loudest while the risk was theoretical, and mute once one
side was on ``main``.

Measured on the founding instance: at 2026-09-10T23:18Z the advisory posted a
``faible`` collision between #15513 and #15455 over five identical paths --
two independent implementations of the same paragraph-length detector. #15455
merged at 2026-09-11T08:37Z, the pair left the pool, and the signal went
silent although the duplicate was by then CONSUMED: the lane found it by
itself and escalated without delivering.

The pool therefore also carries PRs merged within a bounded window
(``--merged-window-days`` -- an argument, never a buried constant):

- a pair with ONE merged side is **terminal**. It is not graduated and not
  tiered: one side is already on ``main``, and the comment says exactly that --
  and nothing more. What the organ observes is a shared PATH; two PRs can
  overlap on every path and still deliver disjoint substance (#15454/#15502
  shared 1 of 1 path on both sides -- the gate's maximum -- and nothing else).
  "The substance is consumed" would be a content comparison this organ never
  performs, so the terminal comment does not make it. Terminal *replaces the
  silence*, it does not inflate the open tiers;
- a pair with BOTH sides merged carries no signal (both are already on
  ``main``: history, not a collision) and is excluded, like stacked pairs;
- the tier of OPEN/OPEN pairs is untouched (#15578 acceptance 4). The lesson
  is not "everything is strong": it is that the state of the other side
  dominates the path overlap.

Only OPEN PRs are ever commented. An advisory written on a merged PR would be
noise on a closed thread, and the actionable side is always the open one.

Scope (from #13359)
-------------------
- Invent NO new claim lock. Do not touch `check_lane_claim.py` -- the claim
  protocol stays the cross-lane arbiter. This covers the intra-lane blind spot
  and the coordinator-at-merge blind spot, neither of which the claim sees.
- The organ never blocks, never closes, never picks a winner: it renders the
  overlap VISIBLE (comment + label); the ordering decision stays with the
  coordinator (#13615).

Usage
-----
::

    # Detect + post/retract advisory comments + label strong pairs:
    python scripts/check_pr_path_collisions.py

    # Log only, post/label nothing (CI workflow_dispatch dry_run):
    python scripts/check_pr_path_collisions.py --dry-run

    # Positive/negative-control self-test (synthetic + historical fixtures,
    # no network):
    python scripts/check_pr_path_collisions.py --self-test

Exit codes:
  0 -- always (advisory). Even a report of collisions exits 0; the actionable
       payload is the comment + the label + the JSON, never the green
       conclusion.
  2 -- only under --self-test, if a control was NOT satisfied (the detector
       is broken and would silence the signal it was built for).

CLI flags
---------
``--limit``       cap PRs fetched via ``gh pr list`` (default 500; the default
                  ``gh pr list`` limit is 30 -- a silent cap that hid entire
                  stacks this month). 500 covers the whole open pool here.
``--merged-window-days``
                  depth of the MERGED pool, in days (default 3; 0 disables).
                  The bound is an argument, never a buried constant (#15578).
``--repo``        override repo (default: gh default / GITHUB_REPOSITORY).
``--dry-run``     log detections, post/retract/label nothing.
``--same-issue-only``
                  post only the actionable tiers: STRONG (both PRs cite a
                  common issue) and TERMINAL (the other side already merged).
                  Cuts the shared-README noise.
--json            always on stdout.
--self-test       run the offline control suite; exit 2 if any control fails.
"""

from __future__ import annotations

import argparse
import json
from datetime import datetime, timedelta, timezone
import os
import subprocess
import sys
import tempfile
from typing import Iterable

# La COUCHE DE DÉTECTION des collisions de chemins sort dans
# `scripts/pr_path_collisions_detect.py` : le module ne parle à personne --
# ni réseau, ni horloge, ni disque, ni journal : il DÉCIDE, l'organe LIT. La
# LECTURE du pool de PRs, les ÉCRITURES (commentaires, libellés) et
# l'horloge de la fenêtre des PRs fusionnées restent ici.
try:
    import pr_path_collisions_detect
except ImportError:  # charge via importlib dans les tests (hors scripts/)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import pr_path_collisions_detect  # type: ignore[no-redef]  # noqa: E402

# La surface de l'organe ne change pas : chaque symbole ci-dessous est RELU
# depuis le module -- une seule définition, deux consommateurs (l'organe et ses
# consommateurs : la suite de tests, le harnais d'équivalence). Jamais une
# recopie : une copie divergerait en silence au premier changement de lane.
COMMENT_MARKER_START = pr_path_collisions_detect.COMMENT_MARKER_START
COMMENT_MARKER_END = pr_path_collisions_detect.COMMENT_MARKER_END
RESOLVED_SIGNATURE = pr_path_collisions_detect.RESOLVED_SIGNATURE
OVERLAP_LABEL = pr_path_collisions_detect.OVERLAP_LABEL
TIER_STRONG = pr_path_collisions_detect.TIER_STRONG
TIER_WEAK = pr_path_collisions_detect.TIER_WEAK
TIER_TERMINAL = pr_path_collisions_detect.TIER_TERMINAL
MERGED_STATE = pr_path_collisions_detect.MERGED_STATE
TERMINAL_MIN_OVERLAP_RATIO = pr_path_collisions_detect.TERMINAL_MIN_OVERLAP_RATIO
EXCLUDED_EXACT_PATHS = pr_path_collisions_detect.EXCLUDED_EXACT_PATHS
EXCLUDED_PATH_RES = pr_path_collisions_detect.EXCLUDED_PATH_RES
_CITES_RE = pr_path_collisions_detect._CITES_RE
_is_signal_path = pr_path_collisions_detect._is_signal_path
PathCollision = pr_path_collisions_detect.PathCollision
PrRow = pr_path_collisions_detect.PrRow
ScanResult = pr_path_collisions_detect.ScanResult
PlannedAction = pr_path_collisions_detect.PlannedAction
terminal_overlap_ratio = pr_path_collisions_detect.terminal_overlap_ratio
is_stacked = pr_path_collisions_detect.is_stacked
detect_path_collisions = pr_path_collisions_detect.detect_path_collisions
collisions_for_pr = pr_path_collisions_detect.collisions_for_pr
render_comment = pr_path_collisions_detect.render_comment
render_resolution_comment = pr_path_collisions_detect.render_resolution_comment
is_resolution_note = pr_path_collisions_detect.is_resolution_note
plan_actions = pr_path_collisions_detect.plan_actions
label_target_numbers = pr_path_collisions_detect.label_target_numbers
_fmt_pairs = pr_path_collisions_detect._fmt_pairs
_format_human_summary = pr_path_collisions_detect._format_human_summary


# Default depth of the merged window. The useful window is the one in which a
# still-open branch could have been opened before the merge and can still be
# unaware of it -- a few days, not a quarter. Overridden by the CLI argument
# ``--merged-window-days`` (the bound is an argument, not a buried constant).
DEFAULT_MERGED_WINDOW_DAYS = 3


# The synthetic positive control. NOT a live repo pair (those are volatile:
# they merge and vanish). It is seeded straight into the pure detector, so the
# self-test is reproducible offline and fails loudly if the detector breaks.
SELF_TEST_PAIR = (900001, 900002)
SELF_TEST_SHARED_PATH = "MyIA.AI.Notebooks/foo/bar.ipynb"

# Historical pairs from #13615, replayed at their state of then as self-test
# fixtures (acceptance: the positive controls MUST be flagged). The shared
# paths and common issues are the ones measured in the issue.
HISTORICAL_STRONG_PAIRS: tuple[tuple[int, int, str, int], ...] = (
    # Hard manual arbitration: one PR moves a theorem out of ErdosSpencer.lean
    # while the other writes inside the moved region.
    (13556, 13530,
     "MyIA.AI.Notebooks/Search/discrepancy_lean/Discrepancy/ErdosSpencer.lean",
     13508),
    # Full double-delivery of the same notebook; the worse one was merged.
    (12737, 13385,
     "MyIA.AI.Notebooks/GameTheory/GameTheory-04-NashEquilibrium-Python.ipynb",
     13313),
)

# The founding instance of #15578, replayed at its state of then: #15455 merged
# at 2026-09-11T08:37Z while #15513 was still open, over the same five paths --
# two independent implementations of the same paragraph-length detector. The
# paths are READ FROM THE TWO PRS (``gh pr view --json files``), not invented.
# Under the pre-#15578 pool (``--state open`` only) the pair is invisible, and
# that invisibility IS the defect.
FOUNDING_TERMINAL_PAIR: tuple[int, int, tuple[str, ...], str] = (
    15513, 15455,
    (
        ".github/workflows/paragraph-length-advisory.yml",
        "scripts/notebook_tools/README.md",
        "scripts/notebook_tools/detect_paragraph_length.py",
        "scripts/notebook_tools/tests/fixtures/paragraph_wall_md.md",
        "scripts/notebook_tools/tests/test_detect_paragraph_length.py",
    ),
    # #15455's sixth path, unshared -- the real overlap is 5 of 5 and 5 of 6,
    # i.e. 0.83, NOT a trivial 1.00. A fixture that scores a perfect ratio
    # would prove the gate admits the founding case for a reason the live pool
    # never offers.
    "scripts/ci/check_self_hosted_runner_policy.py",
)

# The founding instance of the OVERCLAIM (#15768), replayed at its state of
# then, and the sharpest fixture this suite has: both PRs touch EXACTLY ONE
# path -- the same one -- so the overlap ratio is a PERFECT 1.00, the gate's
# maximum. And the two deliveries share no substance at all:
#
#   #15454  docs(probas,#14871)  split a 3336-char wall paragraph in README.md
#   #15502  fix(probas,#15022)   explicit mermaid node text colour, same file
#
# The issues are DISJOINT, and the paths identical. No threshold on path
# overlap could separate them, because path overlap is not content overlap --
# which is why the fix is the verdict's WORDING, not the gate.
# Paths read from `gh api .../pulls/<n>/files`; issues from the two titles.
FOUNDING_OVERCLAIM_PAIR: tuple[int, int, str, int, int] = (
    15454, 15502, "MyIA.AI.Notebooks/Probas/README.md", 14871, 15022,
)


def strong_collisions(collisions: Iterable[PathCollision]) -> list[PathCollision]:
    """Keep only STRONG-tier collisions (shared file AND common cited issue).

    Replaces the pre-#13615 title-only filter: the tier is computed inside
    ``detect_path_collisions`` from title + keyword-scoped body citations, so
    the CLI mode no longer needs a separate title map.
    """
    return [c for c in collisions if c.tier == TIER_STRONG]


def find_marker_comment(comments: Iterable[dict]) -> str | None:
    """Id of the existing marker comment in ``comments``, or None (pure)."""
    entry = find_marker_entry(comments)
    return entry[0] if entry else None


def find_marker_entry(comments: Iterable[dict]) -> tuple[str, str] | None:
    """(id, body) of the existing marker comment, or None (pure).

    Both are needed by the update/retract paths: the id addresses the
    ``PATCH /issues/comments/{id}`` call, the body decides post vs update vs
    retract (issue #13489).
    """
    for c in comments or []:
        body = c.get("body") or ""
        if COMMENT_MARKER_START in body:
            if c.get("id") is None:
                return None
            return str(c["id"]), body
    return None


# ---------------------------------------------------------------------------
# gh wiring
# ---------------------------------------------------------------------------

def _gh_json(args: list[str], *, stdin: str | None = None) -> object:
    """Run a gh command, return parsed JSON (or None if empty). Raise on failure."""
    proc = subprocess.run(
        ["gh", *args],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh failed ({proc.returncode}): "
            f"{proc.stderr.strip() or proc.stdout.strip()}"
        )
    if not proc.stdout.strip():
        return None
    return json.loads(proc.stdout)


def _repo_default() -> str:
    env_repo = os.environ.get("GITHUB_REPOSITORY")
    if env_repo:
        return env_repo
    out = subprocess.run(
        ["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"],
        capture_output=True, text=True, encoding="utf-8",
    ).stdout.strip()
    return out or "jsboige/CoursIA"


def list_open_prs(repo: str, limit: int) -> list[PrRow]:
    """Open PRs with numbers, titles, bodies, base/head refs and file paths."""
    raw = _gh_json([
        "pr", "list", "--repo", repo, "--state", "open",
        "--limit", str(limit),
        "--json", "number,title,body,baseRefName,headRefName,files,isCrossRepository",
    ]) or []
    return [PrRow.from_gh_dict(d) for d in raw]


def list_recently_merged_prs(
    repo: str, since_date: str, limit: int,
) -> list[PrRow]:
    """PRs merged on or after ``since_date`` (``YYYY-MM-DD``), with paths.

    The window is bounded SERVER-side (``merged:>=``) because ``gh pr list``
    orders by CREATION date: a purely client-side window over a truncated page
    would systematically lose the long-lived branches -- exactly the ones that
    collide most. The client-side re-filter is kept as a cheap invariant (the
    search qualifier and the ``mergedAt`` field must agree; a divergence would
    make the pool silently wrong) and it is what makes the function testable
    without the network.

    A failure is NOT swallowed here. The caller decides -- an advisory organ
    that goes mute on a query quirk is the very defect #15578 reports.
    """
    raw = _gh_json([
        "pr", "list", "--repo", repo, "--state", "merged",
        "--search", f"merged:>={since_date}",
        "--limit", str(limit),
        "--json",
        "number,title,body,baseRefName,headRefName,files,state,mergedAt,isCrossRepository",
    ]) or []
    rows: list[PrRow] = []
    for d in raw:
        row = PrRow.from_gh_dict(d)
        if row.state != MERGED_STATE:
            continue
        if row.merged_at and row.merged_at[:10] < since_date:
            continue
        rows.append(row)
    return rows


def find_marker(repo: str, number: int) -> tuple[str, str] | None:
    """(id, body) of the marker comment on PR ``number``, or None.

    Reads the REST collection, NOT ``gh pr view --json comments`` (#14421).
    The two routes disagree on what ``id`` means, and only one of them is
    addressable by the writer:

    ==========================================  ==========================
    source                                      ``id`` of a comment
    ==========================================  ==========================
    ``gh pr view --json comments`` (GraphQL)    ``IC_kwDOH2Odns8AAAAB...``
    ``gh api repos/O/R/issues/N/comments``      ``5535634631``
    ==========================================  ==========================

    ``edit_comment`` spends that id on ``PATCH /repos/{repo}/issues/comments/
    {id}``, a REST route that only accepts the database id. Fed a GraphQL
    node id it answers ``404 Not Found`` -- deterministically, for every
    update and every retract, while POST (which needs no id at all) keeps
    succeeding. That asymmetry is the whole signature of #14421: run 364
    reported ``post=13 update=0 retract=0``, 13/13 creations confirmed and
    0/10 in-place writes, and the organ stayed mute ~39 h because it could
    never refresh a marker it had already posted.

    ``--paginate`` matters: a PR whose marker sits past the first page of
    comments would otherwise read as "no marker" and be re-POSTED as a
    duplicate. ``--slurp`` wraps the pages in an outer list, flattened here.
    """
    pages = _gh_json(["api", "--paginate", "--slurp",
                      f"repos/{repo}/issues/{number}/comments"]) or []
    comments = [c for page in pages for c in page]
    return find_marker_entry(comments)


def scan_markers(
    repo: str, numbers: Iterable[int],
) -> tuple[dict[int, tuple[str, str] | None], set[int]]:
    """Marker state for each PR. Returns (state, failed).

    A PR whose comment fetch fails is reported in ``failed`` and excluded from
    planning: treating a fetch failure as "no marker" would let a colliding PR
    be re-POSTED as a duplicate. Advisory organ: a scan failure logs and skips,
    never reds.
    """
    state: dict[int, tuple[str, str] | None] = {}
    failed: set[int] = set()
    for number in numbers:
        try:
            state[number] = find_marker(repo, number)
        except RuntimeError:
            failed.add(number)
    return state, failed


def post_comment(repo: str, number: int, body: str, dry_run: bool) -> bool:
    """POST the marker comment on PR ``number``. Returns True iff the write
    succeeded. A non-zero rc is WARNed, never silently swallowed (#13623).

    Goes through the REST endpoint rather than ``gh pr comment`` (#14236).
    Measured on run 33597345910 (2026-09-02): ``gh pr comment`` returned
    ``Not Found (HTTP 404)`` for 30 of 33 planned writes, on OPEN PRs, in the
    same job where ``gh pr edit --add-label`` wrote successfully with the same
    token -- so the token had write access and the numbers were valid. The
    GraphQL path ``gh pr comment`` takes reports a missing permission as
    ``NOT_FOUND`` rather than ``403``, which is what made the failure
    unreadable. REST returns the real status code, so if this still fails the
    next log names the actual cause instead of masking it.

    The payload travels by ``--input <json>``, never ``-f body=@<file>``.
    ``gh api`` expands a leading ``@`` for ``-F``/``--field`` only; ``-f``
    posts the path as a literal string, which is how every marker came to
    read ``@/tmp/tmpXXXXXXXX.md`` instead of the report (#14541). ``-F``
    would read the file but also coerces ``true``/``123``/``null`` to
    non-string JSON, and a comment body is always a string. ``--input``
    avoids both, and is what the PATCH sibling already used.
    """
    if dry_run:
        return True
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", encoding="utf-8", delete=False
    ) as tf:
        json.dump({"body": body}, tf, ensure_ascii=False)
        tmp_path = tf.name
    try:
        proc = subprocess.run(
            ["gh", "api", "--method", "POST",
             f"repos/{repo}/issues/{number}/comments",
             "--input", tmp_path],
            capture_output=True, text=True, check=False, encoding="utf-8",
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
    if proc.returncode != 0:
        print(
            f"WARN: write failed for #{number} — rc={proc.returncode}, "
            f"{(proc.stderr or proc.stdout).strip()[:200]}",
            file=sys.stderr,
        )
        return False
    return True


def edit_comment(repo: str, number: int, comment_id: str, body: str,
                 dry_run: bool) -> bool:
    """PATCH the existing marker comment in place (update or retract swap).

    ``gh pr comment --edit-last`` is not enough: the marker is not guaranteed
    to be the PR's last comment. The REST id from ``find_marker_entry``
    addresses the comment directly. Returns True iff the write succeeded; a
    non-zero rc is WARNed, never silently swallowed (#13623).
    """
    if dry_run:
        return True
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", encoding="utf-8", delete=False
    ) as tf:
        json.dump({"body": body}, tf, ensure_ascii=False)
        tmp_path = tf.name
    try:
        proc = subprocess.run(
            ["gh", "api", "--method", "PATCH",
             f"repos/{repo}/issues/comments/{comment_id}",
             "--input", tmp_path],
            capture_output=True, text=True, check=False, encoding="utf-8",
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
    if proc.returncode != 0:
        print(
            f"WARN: write failed for #{number} — rc={proc.returncode}, "
            f"{(proc.stderr or proc.stdout).strip()[:200]}",
            file=sys.stderr,
        )
        return False
    return True


def label_strong_pairs(
    repo: str,
    strong: Iterable[PathCollision],
    dry_run: bool,
) -> None:
    """Apply the ``pr-overlap`` label to both sides of every STRONG pair.

    Weak pairs get the comment only: the label is the coordinator's actionable
    queue, and family-README overlaps would flood it. Writes are checked and
    logged (#13623's silent-write class is a known defect of the older wiring;
    no NEW unchecked write is added here). Adding an already-present label is
    a no-op success, so this is idempotent per re-run. Never removes: once a
    pair resolves, the resolution note speaks for it.

    Cette fonction n'a pas été déplacée dans le module de détection : elle
    ÉCRIT sur GitHub. Seule sa DÉCISION -- les numéros à libeller -- est pure,
    et le module la calcule (``label_target_numbers``) : l'organe mesure,
    le module décide.
    """
    if dry_run:
        return
    create = subprocess.run(
        ["gh", "label", "create", OVERLAP_LABEL, "--repo", repo,
         "--color", "D93F0B",
         "--description",
         "Advisory: another open PR touches the same files (organ #13615)"],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )
    if create.returncode != 0 and "already exists" not in (create.stderr or ""):
        print(f"WARN: label create {OVERLAP_LABEL} failed: "
              f"{(create.stderr or create.stdout).strip()}", file=sys.stderr)
    numbers = label_target_numbers(strong)
    for number in numbers:
        proc = subprocess.run(
            ["gh", "pr", "edit", str(number), "--repo", repo,
             "--add-label", OVERLAP_LABEL],
            capture_output=True, text=True, check=False, encoding="utf-8",
        )
        if proc.returncode != 0:
            print(f"WARN: add label {OVERLAP_LABEL} to #{number} failed: "
                  f"{(proc.stderr or proc.stdout).strip()}", file=sys.stderr)
        else:
            print(f"  label {OVERLAP_LABEL} -> #{number}", file=sys.stderr)


def _self_test() -> int:
    """Offline control suite (#13615 acceptance), no network.

    Positive: the synthetic pair, both historical strong pairs. Negative: a
    stacked pair and an artifact-only pair produce NOTHING. A guard that
    reports everything reports nothing -- the negatives are as load-bearing
    as the positives.
    """
    failures: list[str] = []

    def check(name: str, ok: bool) -> None:
        print(f"{'OK  ' if ok else 'FAIL'} {name}")
        if not ok:
            failures.append(name)

    prs = [
        PrRow(number=SELF_TEST_PAIR[0], title="A", paths=(SELF_TEST_SHARED_PATH,)),
        PrRow(number=SELF_TEST_PAIR[1], title="B", paths=(SELF_TEST_SHARED_PATH,)),
        PrRow(number=900003, title="C", paths=("only/unique.ipynb",)),
    ]
    result = detect_path_collisions(prs)
    check("synthetic pair detected",
          any(c.a_number == SELF_TEST_PAIR[0]
              and c.b_number == SELF_TEST_PAIR[1]
              and SELF_TEST_SHARED_PATH in c.shared_paths
              for c in result.collisions))

    # Historical positive controls (#13615 acceptance): both pairs flagged
    # strong, at their state of then.
    for a, b, path, issue in HISTORICAL_STRONG_PAIRS:
        rows = [
            PrRow(number=a, title=f"feat(#{issue}): x",
                  paths=(path,), body=f"Closes #{issue}"),
            PrRow(number=b, title=f"fix(#{issue}): y",
                  paths=(path, f"other/{b}.md"), body=f"See #{issue}"),
        ]
        res = detect_path_collisions(rows)
        coll = next((c for c in res.collisions
                     if {c.a_number, c.b_number} == {a, b}), None)
        check(f"historical #{a}/#{b} flagged strong with #{issue}",
              coll is not None
              and coll.tier == TIER_STRONG
              and issue in coll.common_issues
              and path in coll.shared_paths)

    # Founding instance of #15578 (#15578 acceptance 3): one side merged ->
    # TERMINAL and the merged side is NAMED. Reverting the fix reds this
    # control -- an open-only pool does not even carry the merged row, so the
    # pair disappears (measured: see the PR body's replay of the suite against
    # the pre-fix script).
    f_open, f_merged, f_paths, f_extra = FOUNDING_TERMINAL_PAIR
    founding = detect_path_collisions([
        PrRow(number=f_open, title="tooling(notebook): detecteur", paths=f_paths),
        PrRow(number=f_merged, title="tooling(#15405): detecteur",
              paths=f_paths + (f_extra,),
              state=MERGED_STATE, merged_at="2026-09-11T08:37:34Z"),
    ])
    term = next((c for c in founding.collisions
                 if {c.a_number, c.b_number} == {f_open, f_merged}), None)
    check(f"founding #{f_open}/#{f_merged} flagged terminal, merged side named",
          term is not None
          and term.tier == TIER_TERMINAL
          and term.merged_side == f_merged
          and len(term.shared_paths) == len(f_paths))

    # Calibration control: the gate must ADMIT the founding case, and it must
    # do so at its REAL ratio (5 of 5 and 5 of 6 = 0.83), not a fixture-perfect
    # 1.00. If someone raises TERMINAL_MIN_OVERLAP_RATIO past the measured
    # duplicate, this reds -- which is the point.
    check(f"founding pair clears the gate at its measured ratio "
          f"(>= {TERMINAL_MIN_OVERLAP_RATIO:.0%})",
          term is not None
          and term.overlap_ratio is not None
          and abs(term.overlap_ratio - 5 / 6) < 1e-9
          and len(f_extra) > 0)

    # Calibration negative: an incidental shared path is NOT a double
    # delivery. A 12-file PR sharing one `.gitignore` with a 1-file merged PR
    # is noise, and posting it is how the organ becomes unreadable.
    low = detect_path_collisions([
        PrRow(number=900070, title="feat: big",
              paths=(".gitignore",) + tuple(f"big/{i}.py" for i in range(11))),
        PrRow(number=900071, title="fix: small", paths=(".gitignore",),
              state=MERGED_STATE),
    ])
    check("incidental low-overlap merged pair is excluded, not reported",
          low.n_collisions == 0
          and (900070, 900071) in low.merged_low_overlap_excluded)

    # ... and a terminal pair is NOT dropped by the --same-issue-only filter:
    # one side being already merged is the loudest FACT this organ sees.
    check("terminal survives the actionable (same-issue-only) selector",
          [c.tier for c in founding.actionable_collisions()] == [TIER_TERMINAL])

    # #15768 acceptance 1+3: the OVERCLAIM instance. A PERFECT path overlap
    # (1 of 1 on both sides) over two DISJOINT issues must still land terminal
    # -- and the rendered comment must not conclude that the substance is
    # consumed. Reverting the wording turns this red: the pre-fix body said
    # "la substance est consommee".
    o_open, o_merged, o_path, o_open_issue, o_merged_issue = FOUNDING_OVERCLAIM_PAIR
    overclaim = detect_path_collisions([
        PrRow(number=o_open, title=f"docs(probas,#{o_open_issue}): segmenter",
              paths=(o_path,)),
        PrRow(number=o_merged,
              title=f"fix(probas,#{o_merged_issue}): couleur mermaid",
              paths=(o_path,), state=MERGED_STATE),
    ])
    oc = next((c for c in overclaim.collisions
               if {c.a_number, c.b_number} == {o_open, o_merged}), None)
    check(f"overclaim #{o_open}/#{o_merged}: perfect path overlap is terminal",
          oc is not None
          and oc.tier == TIER_TERMINAL
          and oc.overlap_ratio == 1.0
          and oc.common_issues == ())
    body = render_comment(o_open, "docs(probas): segmenter",
                          collisions_for_pr(o_open, overclaim.collisions))
    check("overclaim: the terminal comment does NOT claim the substance is "
          "consumed",
          "substance est consommee" not in body
          and "deja integre" not in body
          and "deja sur" in body)

    # Negative: TWO merged sides are history, not a collision -> NOTHING.
    both_merged = detect_path_collisions([
        PrRow(number=900050, title="old a", paths=("gone/x.md",),
              state=MERGED_STATE),
        PrRow(number=900051, title="old b", paths=("gone/x.md",),
              state=MERGED_STATE),
    ])
    check("both-merged pair produces no collision",
          both_merged.n_collisions == 0
          and (900050, 900051) in both_merged.merged_pairs_excluded)

    # Acceptance 4: a merged row must not inflate (nor deflate) an unrelated
    # OPEN/OPEN pair -- the open tiers keep their own behaviour.
    mixed = detect_path_collisions([
        PrRow(number=900060, title="fix(#500): a", paths=("open/y.md",)),
        PrRow(number=900061, title="fix(#500): b", paths=("open/y.md",)),
        PrRow(number=900062, title="merged z", paths=("gone/z.md",),
              state=MERGED_STATE),
    ])
    check("open pair keeps its strong tier beside a merged row",
          any(c.tier == TIER_STRONG
              and {c.a_number, c.b_number} == {900060, 900061}
              for c in mixed.collisions))

    # Acceptance 4 (negative half): a merged row sharing NO path adds nothing.
    check("merged row without a shared path is not reported",
          mixed.n_collisions == 1)

    # Negative: stacked pair (base of one = head of the other) -> NOTHING.
    stacked = detect_path_collisions([
        PrRow(number=900010, title="base tranche", paths=("stacked/x.md",),
              base_ref="main", head_ref="feature/stack-1"),
        PrRow(number=900011, title="upper tranche", paths=("stacked/x.md",),
              base_ref="feature/stack-1", head_ref="feature/stack-2"),
    ])
    check("stacked pair produces no collision",
          stacked.n_collisions == 0
          and (900010, 900011) in stacked.stacked_pairs_excluded)

    # Negative: artifact-only overlap (catalogue + twin registry) -> NOTHING.
    artifacts = detect_path_collisions([
        PrRow(number=900020, title="a", paths=(
            "COURSE_CATALOG.generated.json", "COURSE_CATALOG.generated.md",
            "scripts/notebook_tools/twin_pairs.d/app-1-nqueens.yaml")),
        PrRow(number=900021, title="b", paths=(
            "COURSE_CATALOG.generated.json",
            "scripts/notebook_tools/twin_pairs.d/app-2-pct.yaml")),
    ])
    check("artifact-only overlap produces no collision",
          artifacts.n_collisions == 0)

    # Negative: two PRs sharing only a PAIR-level twin file -> still nothing
    # (every --update attestation of a pair touches it: structural overlap).
    pair_level_only = detect_path_collisions([
        PrRow(number=900022, title="a", paths=(
            "scripts/notebook_tools/twin_pairs.d/gametheory-11-bayesiangames.yaml",)),
        PrRow(number=900023, title="b", paths=(
            "scripts/notebook_tools/twin_pairs.d/gametheory-11-bayesiangames.yaml",)),
    ])
    check("twin pair-level file overlap produces no collision",
          pair_level_only.n_collisions == 0)

    # Positive control (measured 2026-10-30, #23515/#23520): two PRs sharing
    # the SAME per-entry journal file IS the duplicate-remediation collision.
    # The previous blanket exclusion of twin_pairs.d/ made the organ blind to
    # it -- three lanes shipped the same renumbering the same morning. This
    # is the LANE-side pre-detection; merge_ready.py's twin_collision_reason
    # (5bis) remains the merge-time index-collision guard -- complementary
    # layers, different surfaces.
    entry_shared = detect_path_collisions([
        PrRow(number=900024, title="fix(twin,#8057): renumeroter 0018", paths=(
            "scripts/notebook_tools/twin_pairs.d/gametheory-11-bayesiangames/"
            "0020-2026-10-29-myia-po-2023-CoursIA-2.yaml",)),
        PrRow(number=900025, title="fix(twin,#8057): renumeroter 0018 bis", paths=(
            "scripts/notebook_tools/twin_pairs.d/gametheory-11-bayesiangames/"
            "0020-2026-10-29-myia-po-2023-CoursIA-2.yaml",)),
    ])
    check("twin per-entry journal file overlap produces a collision",
          entry_shared.n_collisions == 1
          and entry_shared.collisions[0].a_number in (900024, 900025)
          and entry_shared.collisions[0].b_number in (900024, 900025))

    # Tier discrimination: shared path, disjoint issues -> weak, not strong.
    weak = detect_path_collisions([
        PrRow(number=900030, title="docs(#100): intro", paths=("README.md",)),
        PrRow(number=900031, title="docs(#200): links", paths=("README.md",)),
    ])
    check("disjoint-issue overlap is weak tier",
          weak.n_collisions == 1 and weak.collisions[0].tier == TIER_WEAK
          and weak.collisions[0].common_issues == ())

    # Body keyword extraction: issues cited only in the body still tier the
    # pair strong (the title-only filter of #13359 missed these).
    body_only = detect_path_collisions([
        PrRow(number=900040, title="feat: X", paths=("n/x.ipynb",),
              body="Closes #12373\n\nPart of #9."),
        PrRow(number=900041, title="fix: Y", paths=("n/x.ipynb",),
              body="See #12373 for context."),
    ])
    check("body-only common issue tiers strong",
          body_only.n_collisions == 1
          and body_only.collisions[0].tier == TIER_STRONG
          and 12373 in body_only.collisions[0].common_issues)

    if failures:
        print(f"SELF-TEST FAILED ({len(failures)} control(s)): {failures}")
        return 2
    print("SELF-TEST OK: all controls satisfied")
    return 0


def _cli(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
    )
    ap.add_argument("--limit", type=int, default=500,
                    help="open PRs to scan (default 500; gh's own default is 30)")
    ap.add_argument("--repo", default=None,
                    help="repo (default: gh default / GITHUB_REPOSITORY)")
    ap.add_argument("--dry-run", action="store_true",
                    help="log detections, post/label nothing")
    ap.add_argument("--same-issue-only", action="store_true",
                    help="post only STRONG-tier collisions (both PRs cite a "
                         "common issue in title or body)")
    ap.add_argument(
        "--fail-on-write-loss", action="store_true",
        help=(
            "Exit non-zero when confirmed writes fall short of planned ones. "
            "The organ still blocks nothing -- it runs on schedule only, is "
            "absent from the required set and from the PR gate roster -- but "
            "a red run is the one signal a muted organ cannot produce on its "
            "own. Without it, 30 failed writes out of 33 concluded `success` "
            "(#14236), and a green run reads as `nothing to report`."
        ),
    )
    ap.add_argument(
        "--merged-window-days", type=int,
        default=DEFAULT_MERGED_WINDOW_DAYS,
        help=(
            "depth of the MERGED pool, in days (default "
            f"{DEFAULT_MERGED_WINDOW_DAYS}). A pair whose other side merged "
            "inside the window is reported with the terminal verdict instead "
            "of vanishing (#15578). 0 disables the merged pool entirely, "
            "restoring the pre-#15578 behaviour."
        ),
    )
    ap.add_argument("--self-test", action="store_true",
                    help="run the offline control suite; exit 2 if any fails")
    args = ap.parse_args(argv)

    if args.self_test:
        return _self_test()

    repo = args.repo or _repo_default()
    try:
        open_prs = list_open_prs(repo, args.limit)
    except RuntimeError as e:
        print(str(e), file=sys.stderr)
        return 0  # advisory: a listing failure must not red the run

    merged_prs: list[PrRow] = []
    if args.merged_window_days > 0:
        since = (
            datetime.now(timezone.utc) - timedelta(days=args.merged_window_days)
        ).strftime("%Y-%m-%d")
        try:
            merged_prs = list_recently_merged_prs(repo, since, args.limit)
        except RuntimeError as e:
            # Never silent. A lost merged pool returns the organ to the very
            # muteness #15578 reports, and a green run would read as "nothing
            # to report". The loss is logged here AND left visible in the JSON
            # (merged_prs_scanned=0 over a window that cannot be empty).
            print(
                f"WARN: merged pool unavailable ({args.merged_window_days}d "
                f"window, since {since}) -- falling back to open PRs only: {e}",
                file=sys.stderr,
            )

    skipped_fork = [p.number for p in open_prs + merged_prs if p.is_fork]
    open_prs = [p for p in open_prs if not p.is_fork]
    merged_prs = [p for p in merged_prs if not p.is_fork]
    prs = open_prs + merged_prs
    open_numbers = {p.number for p in open_prs}
    result = detect_path_collisions(prs)

    if args.same_issue_only and result.collisions:
        # STRONG and TERMINAL (#15578): a terminal pair is not the family-
        # README noise this flag exists to cut, it is the loudest FACT the
        # organ has -- one side is already on main.
        result.collisions = result.actionable_collisions()
        result.colliding_prs = sorted(
            {n for c in result.collisions for n in (c.a_number, c.b_number)}
        )

    payload = result.as_dict()
    payload["skipped_fork"] = len(skipped_fork)
    payload["skipped_fork_numbers"] = skipped_fork
    print(json.dumps(payload, ensure_ascii=False, indent=2))
    print(_format_human_summary(result), file=sys.stderr)

    # Plan over the UNION (colliding ∩ open) ∪ marker-carriers (#13489).
    # Merged PRs are excluded from the write set (#15578): an advisory on a
    # closed thread is noise, and the actionable side of a terminal pair is
    # always the open one. The marker scan stays on the OPEN pool for the same
    # reason -- no API call is spent on a PR that can never be written to.
    title_by_number = {p.number: p.title for p in open_prs}
    marker_by_number, scan_failed = scan_markers(
        repo, [p.number for p in open_prs]
    )
    for number in sorted(scan_failed):
        print(
            f"WARN: comment scan failed for #{number} -- skipped this run "
            "(no post/update/retract planned for it)",
            file=sys.stderr,
        )
    plan = [
        a for a in plan_actions(
            sorted(set(result.colliding_prs) & open_numbers),
            result.collisions, title_by_number,
            marker_by_number,
            datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
        )
        if a.number not in scan_failed
    ]

    counts: dict[str, int] = {}
    for a in plan:
        counts[a.verb] = counts.get(a.verb, 0) + 1
    prefix = "would-" if args.dry_run else ""
    print(
        "actions: "
        + " ".join(
            f"{v}={counts.get(v, 0)}" for v in ("post", "update", "retract", "none")
        ),
        file=sys.stderr,
    )
    confirmed: dict[str, int] = {}
    for a in plan:
        if a.verb == "none":
            continue
        print(f"  {prefix}{a.verb} #{a.number}", file=sys.stderr)
        if a.verb == "post":
            ok = post_comment(repo, a.number, a.body, args.dry_run)
        else:  # update | retract: both are an in-place PATCH by comment id
            ok = edit_comment(repo, a.number, a.comment_id, a.body, args.dry_run)
        if ok:
            confirmed[a.verb] = confirmed.get(a.verb, 0) + 1

    # Label both sides of every strong pair (#13615). In --same-issue-only
    # mode every posted collision is strong; otherwise re-derive the tier.
    label_strong_pairs(repo, result.strong_collisions, args.dry_run)

    if not args.dry_run:
        print(
            "writes confirmed: "
            + " ".join(
                f"{v}={confirmed.get(v, 0)}" for v in ("post", "update", "retract")
            ),
            file=sys.stderr,
        )
        attempted = sum(counts.get(v, 0) for v in ("post", "update", "retract"))
        ok_count = sum(confirmed.get(v, 0) for v in ("post", "update", "retract"))
        failures = attempted - ok_count
        if failures:
            msg = (
                f"{failures} write(s) failed -- planned {attempted}, "
                f"confirmed {ok_count}"
            )
            print(f"advisory: {msg}", file=sys.stderr)
            # An annotation surfaces the loss on the run page itself, where a
            # `success` conclusion would otherwise be the only thing visible.
            print(f"::error title=collision organ mute::{msg}", file=sys.stdout)
            if args.fail_on_write_loss:
                return 1

    return 0  # advisory on the merge path: blocks no PR, gates no check


if __name__ == "__main__":
    sys.exit(_cli())
