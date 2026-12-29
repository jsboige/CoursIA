"""Tests for scripts/check_docs_reference_lane.py -- the perennial-reference lane (#14623).

Covers both directions of the contract in their two modes (review of #22527):

  tree mode (default) : marker presence + coverage floor over the whole
      perennial set -- dates are NOT compared, because a squash-merge rewrites
      ``%cs`` to the merge time and a tree-wide date equality would redden
      ``main`` at each merge crossing a UTC day;
  PR mode (``--base``) : dates are compared, only for the docs the PR modifies,
      against each doc's own last commit (fail-closed on git errors).

The integrity direction needs real git history, so the fixture is a temporary
repository whose commit dates are pinned via ``GIT_COMMITTER_DATE`` -- that
makes the freshness comparison deterministic.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "docs"))

import check_docs_reference_lane as ref

# Header whose date agrees with a 2026-10-25 commit.
HEADER = "> REFERENCE — vivante — dernière révision 2026-10-25"


def _git(cwd: Path, *args: str, env: dict | None = None) -> None:
    subprocess.run(
        ["git", *args],
        cwd=cwd,
        check=True,
        env=env,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )


@pytest.fixture()
def git_tree(tmp_path: Path) -> Path:
    """A temporary git repository with an empty docs/reference/ tree and an
    empty base commit tagged ``base0`` -- the ref PR-mode tests diff against."""
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "t@t")
    _git(tmp_path, "config", "user.name", "t")
    (tmp_path / "docs" / "reference").mkdir(parents=True)
    (tmp_path / ".keep").write_text("", encoding="utf-8")
    _commit(tmp_path)  # base commit, dated 2026-10-25
    _git(tmp_path, "tag", "base0")
    return tmp_path


def _commit(tree: Path, when: str = "2026-10-25 12:00:00 +0000") -> None:
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = when
    env["GIT_COMMITTER_DATE"] = when
    _git(tree, "add", "-A", env=env)
    _git(tree, "commit", "-q", "-m", "c", env=env)


def _write(tree: Path, rel: str, body: str) -> Path:
    path = tree / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")
    return path


def _reasons(report: dict) -> list[str]:
    return [f["reason"].split(":")[0] for f in report["findings"]]


def _header(day: str) -> str:
    """The perennial marking for a given revision date."""
    return "> REFERENCE — vivante — dernière révision {d}".format(d=day)


# ---------------------------------------------------------------------------
# Tree mode: marker + floor only (survives the squash)
# ---------------------------------------------------------------------------


def test_fresh_header_is_conforme(git_tree: Path) -> None:
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree)  # commit date 2026-10-25 == header date
    report = ref.run(root=git_tree, baseline=1)
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["perenne_covered"] == 1
    assert report["mode"] == "tree"


def test_tree_mode_ignores_dates_entirely(git_tree: Path) -> None:
    # Same stale header as below, but tree mode deliberately does not read git
    # dates: on a squash-merged main, %cs is the merge time and a tree-wide
    # date equality would redden main at each merge crossing a UTC day.
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree, when="2026-10-24 12:00:00 +0000")
    report = ref.run(root=git_tree, baseline=1)
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 0


def test_squash_dated_next_day_does_not_redden(git_tree: Path) -> None:
    """The defect measured in review of #22527: a squash-merge carries the
    merge time as committer date. Simulate it -- branch head dated D, squash
    commit on main dated D+1 touching the same doc -- and require that the
    organ stays CONFORME on the squashed main (tree mode), while the date
    machinery still holds where it is readable (PR mode on the branch)."""
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{HEADER}\n# Reference\n")
    _commit(git_tree)  # D = 2026-10-25, header agrees

    # Branch: revise the content at D (header still agrees with the branch).
    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{HEADER}\n# Reference\n\nrevu sur la branche\n")
    _commit(git_tree)  # still D
    branch_report = ref.run(root=git_tree, baseline=1, base="base0")
    assert branch_report["verdict"] == "CONFORME", branch_report["findings"]
    assert branch_report["date_checked"] == 1

    # Squash onto main: one commit whose committer date is D+1 (merge time),
    # author preserved -- the exact shape of a GitHub squash-merge.
    _git(git_tree, "checkout", "-q", "main")
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = "2026-10-25 12:00:00 +0000"  # preserved author
    env["GIT_COMMITTER_DATE"] = "2026-10-26 14:00:00 +0000"  # merge time
    _git(git_tree, "checkout", "pr", "--", doc, env=env)
    _git(git_tree, "add", "-A", env=env)
    _git(git_tree, "commit", "-q", "-m", "squash (#N)", env=env)

    # Tree mode on the squashed main: marker + floor only -> CONFORME. The
    # pre-rework organ compared the header (D) to %cs (D+1) and reddened.
    report = ref.run(root=git_tree, baseline=1)
    assert report["verdict"] == "CONFORME", report["findings"]


# ---------------------------------------------------------------------------
# PR mode: dates, only for the docs the PR modifies
# ---------------------------------------------------------------------------


def test_pr_mode_detects_stale_touched_doc(git_tree: Path) -> None:
    # Header says 2026-10-25 but the file was last revised 2026-10-24.
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree, when="2026-10-24 12:00:00 +0000")
    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]
    assert report["date_checked"] == 1
    assert report["mode"] == "pr"


def test_pr_mode_checks_only_touched_docs(git_tree: Path) -> None:
    # A stale untouched doc (last revised on the base) must NOT be a finding:
    # the PR did not modify it, and after a squash its %cs is unreadable noise.
    stale = "> REFERENCE — vivante — dernière révision 2026-10-25"
    _write(git_tree, "docs/reference/stale.md", f"{stale}\n# Stale\n")
    _commit(git_tree, when="2026-10-24 12:00:00 +0000")  # base: stale already
    _git(git_tree, "tag", "-f", "base0")

    fresh = "> REFERENCE — vivante — dernière révision 2026-10-25"
    _write(git_tree, "docs/reference/fresh.md", f"{fresh}\n# Fresh\n")
    _commit(git_tree)  # touched by the PR, date agrees

    report = ref.run(root=git_tree, baseline=2, base="base0")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 1  # fresh.md only


def test_pr_mode_flags_touched_doc_with_unrefreshed_header(git_tree: Path) -> None:
    # The real signal the organ exists for: the PR revises a doc on 10-25 but
    # its header still says 10-24 -- revision without refresh.
    old = "> REFERENCE — vivante — dernière révision 2026-10-24"
    _write(git_tree, "docs/reference/doc.md", f"{old}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25: content revised, header left at 10-24
    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]


def test_doc_touched_then_restored_to_base_is_not_the_prs_revision(
    git_tree: Path,
) -> None:
    # #27838: the PR edited a doc, then a later commit of the same PR put it
    # back byte-identical to the base. Its net diff is empty, so its header is
    # not the PR's to refresh -- the PR's own commits alone must not redden it.
    old = "> REFERENCE — vivante — dernière révision 2026-10-20"
    body = f"{old}\n# Reference\n"
    _write(git_tree, "docs/reference/doc.md", body)
    _commit(git_tree, when="2026-10-20 12:00:00 +0000")
    _git(git_tree, "tag", "-f", "base0")

    _write(git_tree, "docs/reference/doc.md", body + "edit\n")
    _commit(git_tree, when="2026-10-21 12:00:00 +0000")
    _write(git_tree, "docs/reference/doc.md", body)  # restored to the base
    _commit(git_tree, when="2026-10-23 12:00:00 +0000")

    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 0


def test_git_failure_is_a_find_not_a_pass(tmp_path: Path) -> None:
    # Not a git repo: reading the PR's own commits fails -> finding, never a
    # pass. (The finding is GIT_LOG_FAILED since the rework: the PR's own
    # commits -- not a diff -- are what the date check reads.)
    (tmp_path / "docs" / "reference").mkdir(parents=True)
    _write(tmp_path, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    report = ref.run(root=tmp_path, baseline=1, base="main")
    assert report["verdict"] == "VIOLATION"
    assert "GIT_LOG_FAILED" in _reasons(report)


# ---------------------------------------------------------------------------
# PR mode: the PR's OWN commits -- the coordinator's arbitration (2026-11-04)
# ---------------------------------------------------------------------------
#
# The organ used to compare each touched doc's header with its last commit
# ON THE BRANCH (``git log -1 -- <file>``). That commit is not necessarily
# the PR's: on a stacked PR, or after an update-branch, it can be a commit
# of the base branch or of main -- whose date says nothing about the header
# the PR's author was supposed to refresh. Measured on the real tree: 16 of
# the 33 marked docs have a header that differs from their last commit on
# main (the squash shape: a commit dated at merge time, header untouched).


def test_stacked_pr_does_not_redden_on_a_doc_modified_in_the_base_only(
    git_tree: Path,
) -> None:
    """A stacked PR is answerable only for the docs ITS OWN commits touch.

    This is the false positive of #24482: the PR is stacked on a base branch
    that is behind ``main``, and ``main`` had touched a doc (the squash
    shape -- a commit dated at merge time, header untouched). The PR never
    modified that doc, yet the guard compared its header with main's commit
    and reddened. The base ref here is the PR's base (the stack), and the
    commits ``main`` brought in through the merge are not the PR's.
    """
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25, tagged base0

    # the base branch of the stacked PR (created before main moved)
    _git(git_tree, "checkout", "-q", "-b", "stack")
    _write(git_tree, "docs/reference/base.md", f"{_header('2026-10-26')}\n# Base\n")
    _commit(git_tree, when="2026-10-26 12:00:00 +0000")

    # main moves: a commit dated 2026-10-28 that touches the doc WITHOUT
    # refreshing its header (the squash shape, measured on 16 of the 33
    # marked docs of the real tree)
    _git(git_tree, "checkout", "-q", "main")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nmain\n")
    _commit(git_tree, when="2026-10-28 12:00:00 +0000")

    # the PR branches off the STACK (not off main: a PR is cut from its own
    # base branch) and touches ANOTHER doc
    _git(git_tree, "checkout", "-q", "-b", "pr", "stack")
    _write(git_tree, "docs/reference/other.md", f"{_header('2026-10-27')}\n# Other\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")

    # the PR merges main (update-branch shape): main's commit becomes
    # reachable from the PR's head WITHOUT being the PR's own commit
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = "2026-10-29 12:00:00 +0000"
    env["GIT_COMMITTER_DATE"] = "2026-10-29 12:00:00 +0000"
    _git(git_tree, "merge", "-q", "--no-ff", "-m", "merge main", "main", env=env)

    report = ref.run(root=git_tree, baseline=3, base="stack")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 1  # only the doc the PR itself touched


def test_merge_of_main_into_the_branch_does_not_redden(git_tree: Path) -> None:
    """An update-branch must not make main's docs the PR's business.

    The PR did everything right: it revised the doc and refreshed the
    header to its own commit date. But ``main`` had touched the same doc
    (the squash shape) and the branch merged ``main`` -- the guard compared
    the header with main's commit and reddened a correct PR.
    """
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25, tagged base0

    # the PR revises the doc and refreshes the header to ITS OWN date
    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-27')}\n# Reference\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")

    # main moves: a commit dated 2026-10-28 that touches the doc WITHOUT
    # refreshing its header (the squash shape) -- it appends, it does not
    # touch the header line, so the merge below stays clean
    _git(git_tree, "checkout", "-q", "main")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nmain\n")
    _commit(git_tree, when="2026-10-28 12:00:00 +0000")
    _git(git_tree, "tag", "main0")  # the base ref the CI passes: origin/<base_ref>

    # the PR merges main (update-branch shape); the two edits touch
    # different lines, so the merge is clean
    _git(git_tree, "checkout", "-q", "pr")
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = "2026-10-29 12:00:00 +0000"
    env["GIT_COMMITTER_DATE"] = "2026-10-29 12:00:00 +0000"
    _git(git_tree, "merge", "-q", "--no-ff", "-m", "merge main", "main", env=env)

    report = ref.run(root=git_tree, baseline=1, base="main0")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 1


# ---------------------------------------------------------------------------
# PR mode: the conflict-resolving merge is one of the PR's revisions (#27861)
# ---------------------------------------------------------------------------


def _merge_with_conflict_resolved(tree: Path, doc: str, resolution: str, when: str) -> None:
    """Start a merge that conflicts on ``doc``, resolve it by hand and commit
    -- the founder shape of #27861 (PR #27242, merge 2b0573f8): the revision
    lives INSIDE the merge commit, invisible to ``--no-merges``."""
    subprocess.run(
        ["git", "-C", str(tree), "merge", "--no-ff", "-m", "merge main", "main"],
        check=False,
        capture_output=True,
    )  # exits 1: conflict on doc -- expected
    _write(tree, doc, resolution)
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = when
    env["GIT_COMMITTER_DATE"] = when
    _git(tree, "add", "-A", env=env)
    _git(tree, "commit", "-q", "-m", "merge main (conflit resolu)", env=env)


def test_conflict_resolving_merge_counts_as_revision(git_tree: Path) -> None:
    """The founder false positive of #27861: the PR merges main, resolves the
    conflict on the doc IN the merge and the refreshed header is part of the
    resolution. Pre-fix, ``--no-merges`` measured the doc at its last ordinary
    commit (the branch's, dated before) and reddened the correct header."""
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25, tagged base0

    # the PR revises the doc and refreshes the header to its own date
    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-26')}\n# Reference\n\nrevu sur la branche\n")
    _commit(git_tree, when="2026-10-26 12:00:00 +0000")

    # main rewrites the same lines (squash shape): the merge will conflict
    _git(git_tree, "checkout", "-q", "main")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nmain\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")

    # the PR merges main and the RESOLUTION carries the refreshed header,
    # dated at the merge -- pre-fix: STALE_DATE en-tete 10-29 != 10-26
    _git(git_tree, "checkout", "-q", "pr")
    _merge_with_conflict_resolved(
        git_tree,
        doc,
        f"{_header('2026-10-29')}\n# Reference\n\nrevu sur la branche, main\n",
        "2026-10-29 12:00:00 +0000",
    )

    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 1


def test_conflict_resolving_merge_with_unrefreshed_header_reddens(git_tree: Path) -> None:
    """Non-weakening control: a conflict resolution is a real revision, so a
    header left at the pre-merge date is a genuine STALE_DATE. Pre-fix the
    merge was invisible and this stale header passed; the fix must not only
    clear false positives -- it must catch this one (#27861 constraint)."""
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25, tagged base0

    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-26')}\n# Reference\n\nrevu sur la branche\n")
    _commit(git_tree, when="2026-10-26 12:00:00 +0000")

    _git(git_tree, "checkout", "-q", "main")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nmain\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")

    # the resolution revises the doc but KEEPS the pre-merge header date
    _git(git_tree, "checkout", "-q", "pr")
    _merge_with_conflict_resolved(
        git_tree,
        doc,
        f"{_header('2026-10-26')}\n# Reference\n\nrevu sur la branche, main\n",
        "2026-10-29 12:00:00 +0000",
    )

    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]
    assert report["date_checked"] == 1


def test_trivial_merge_does_not_become_the_prs_revision(git_tree: Path) -> None:
    """The #24482 constraint survives the fix: a merge whose tree EQUALS the
    auto-merge on docs/ (a plain update-branch) revises nothing -- the docs
    main modified through it must stay main's business, not the PR's. Without
    the auto-merge comparison, this would count doc.md at the merge date
    (2026-10-29) and redden its untouched 2026-10-25 header."""
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25
    _git(git_tree, "tag", "-f", "base0")  # the PR starts from the tree that owns doc.md

    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, "docs/reference/other.md", f"{_header('2026-10-26')}\n# Other\n")
    _commit(git_tree, when="2026-10-26 12:00:00 +0000")

    # main appends to doc.md on a DIFFERENT line: the merge below is clean
    _git(git_tree, "checkout", "-q", "main")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nmain\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")

    _git(git_tree, "checkout", "-q", "pr")
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = "2026-10-29 12:00:00 +0000"
    env["GIT_COMMITTER_DATE"] = "2026-10-29 12:00:00 +0000"
    _git(git_tree, "merge", "-q", "--no-ff", "-m", "merge main", "main", env=env)

    report = ref.run(root=git_tree, baseline=2, base="base0")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 1  # other.md only; doc.md is main's business


def test_positive_control_still_reddens(git_tree: Path) -> None:
    """The signal the organ exists for is untouched by the rework: the PR
    revises a doc in its OWN commit and leaves the header at the old date.
    """
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)  # 2026-10-25, tagged base0
    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nrevu\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")
    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]
    assert report["date_checked"] == 1


def test_base_own_header_does_not_redden_the_pr_that_merged_it(git_tree: Path) -> None:
    """#34189: the PR revises a doc on D-1; the BASE revises the same doc on D
    and refreshes its header; the PR merges the base (a trivial merge on
    docs/, so the merge is not the PR's revision). The header the PR now
    carries is the BASE's revision date: that finding belongs to the PR that
    made the change, not to the one that merged the base. Without the
    exemption the organ read "en-tete 2026-10-25 != derniere revision
    2026-10-24" on a PR that had refreshed nothing."""
    doc = "docs/reference/doc.md"
    body = "# Reference\nligne A\nligne B\nligne C\nligne D\n"
    _write(git_tree, doc, f"{_header('2026-10-24')}\n{body}")
    _commit(git_tree, when="2026-10-23 12:00:00 +0000")
    _git(git_tree, "tag", "-f", "base0")  # the tree the PR starts from

    # the PR's own revision on 2026-10-24: the body, the header untouched
    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-24')}\n# Reference\nligne A\nligne B (PR)\nligne C\nligne D\n")
    _commit(git_tree, when="2026-10-24 12:00:00 +0000")

    # the base revises the same doc on 2026-10-25 and refreshes its header
    _git(git_tree, "checkout", "-q", "main")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n{body}\nrevu par la base\n")
    _commit(git_tree, when="2026-10-25 12:00:00 +0000")

    # the PR merges the base: the two sides touched different lines, so the
    # merge is clean -- and a clean merge is a TRIVIAL one on docs/, which
    # stays the base's business, not the PR's revision
    _git(git_tree, "checkout", "-q", "pr")
    env = os.environ.copy()
    env["GIT_AUTHOR_DATE"] = "2026-10-26 12:00:00 +0000"
    env["GIT_COMMITTER_DATE"] = "2026-10-26 12:00:00 +0000"
    _git(git_tree, "merge", "-q", "--no-ff", "-m", "merge main", "main", env=env)

    report = ref.run(root=git_tree, baseline=1, base="main", head="pr")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["date_checked"] == 1


def test_older_header_still_reddens_even_when_the_base_carries_it(
    git_tree: Path,
) -> None:
    """The negative control of the exemption: a header OLDER than the PR's own
    last revision stays ``STALE_DATE``, even when the base carries that very
    date (the PR revised the doc and left its date behind)."""
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree, when="2026-10-25 12:00:00 +0000")
    _git(git_tree, "tag", "-f", "base0")

    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference (PR)\n")
    _commit(git_tree, when="2026-10-26 12:00:00 +0000")

    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]
    assert report["date_checked"] == 1


def test_date_set_by_the_pr_itself_still_reddens(git_tree: Path) -> None:
    """The other neighbour of the exemption: a date the PR sets itself -- one
    the base does not carry -- stays ``STALE_DATE``, even when it is NEWER
    than the PR's own revision (a date in the future)."""
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree, when="2026-10-25 12:00:00 +0000")
    _git(git_tree, "tag", "-f", "base0")

    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-27')}\n# Reference (PR)\n")
    _commit(git_tree, when="2026-10-26 12:00:00 +0000")

    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]
    assert report["date_checked"] == 1


def test_merge_ref_checkout_needs_the_head_option(git_tree: Path) -> None:
    """The fast lane runs this organ on the MERGE ref (#25510). There, the
    first-parent chain of ``HEAD`` follows the base and holds none of the PR's
    commits: without ``--head`` the check is vacuously green. With the PR head
    named, the same stale header reddens.
    """
    doc = "docs/reference/doc.md"
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n")
    _commit(git_tree)
    _git(git_tree, "tag", "base1")
    _git(git_tree, "checkout", "-q", "-b", "pr")
    _write(git_tree, doc, f"{_header('2026-10-25')}\n# Reference\n\nrevu\n")
    _commit(git_tree, when="2026-10-27 12:00:00 +0000")
    _git(git_tree, "tag", "pr-head")
    _git(git_tree, "checkout", "-q", "main")
    _git(git_tree, "merge", "-q", "--no-ff", "-m", "merge ref", "pr")

    blind = ref.run(root=git_tree, baseline=1, base="base1")
    assert blind["verdict"] == "CONFORME"
    assert blind["date_checked"] == 0

    report = ref.run(root=git_tree, baseline=1, base="base1", head="pr-head")
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["STALE_DATE"]
    assert report["date_checked"] == 1


# ---------------------------------------------------------------------------
# Coverage (both modes)
# ---------------------------------------------------------------------------


def test_coverage_below_floor_is_a_violation(git_tree: Path) -> None:
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=5)  # only 1 marked, floor 5
    assert report["verdict"] == "VIOLATION"
    assert _reasons(report) == ["COVERAGE_BELOW_FLOOR"]


def test_coverage_at_floor_is_conforme(git_tree: Path) -> None:
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=1)
    assert report["verdict"] == "CONFORME", report["findings"]


def test_unmarked_doc_is_not_a_finding(git_tree: Path) -> None:
    # A perennial doc without the header is simply not (yet) covered: no finding,
    # and with floor 0 the tree is conforme.
    _write(git_tree, "docs/reference/plain.md", "# Plain reference\n\ntexte\n")
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=0)
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["perenne_covered"] == 0
    assert report["perenne_total"] == 1


def test_transient_and_archive_are_excluded(git_tree: Path) -> None:
    # A report header in the transient lane and a dated file in the archive must
    # not be counted as perennial, nor integrity-checked.
    _write(
        git_tree,
        "docs/transients/2026-10-25-rapport.md",
        "> RAPPORT — 2026-10-25 — perimetre — figé\n# Rapport\n",
    )
    _write(git_tree, "docs/archive/vieux.md", f"{HEADER}\n# Vieux\n")
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=0, base="base0")
    assert report["perenne_total"] == 0
    assert report["verdict"] == "CONFORME", report["findings"]


def test_generated_artefact_is_excluded(git_tree: Path) -> None:
    # A generated catalog with a stale header is not a hand-maintained reference.
    _write(
        git_tree,
        "docs/COURSE_CATALOG.generated.md",
        "> REFERENCE — vivante — dernière révision 2020-01-01\n# Catalogue\n",
    )
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=0, base="base0")
    assert report["perenne_total"] == 0
    assert report["verdict"] == "CONFORME", report["findings"]


# ---------------------------------------------------------------------------
# Header shape
# ---------------------------------------------------------------------------


def test_dash_and_accent_variants_are_tolerated(git_tree: Path) -> None:
    # Hyphen dashes + unaccented "derniere revision": the writer's variant.
    tolerant = "> REFERENCE - vivante - derniere revision 2026-10-25"
    _write(git_tree, "docs/reference/variant.md", f"{tolerant}\n# V\n")
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=1, base="base0")
    assert report["verdict"] == "CONFORME", report["findings"]


def test_quoted_header_deep_in_body_is_ignored(git_tree: Path) -> None:
    # A header quoted well below the header window is not a marking.
    body = (
        "# Doc perenne\n\n" + "\n".join(f"ligne {i}" for i in range(12)) + f"\n\n{HEADER}\n"
    )
    _write(git_tree, "docs/reference/quoted.md", body)
    _commit(git_tree)
    report = ref.run(root=git_tree, baseline=0, base="base0")
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["perenne_covered"] == 0


# ---------------------------------------------------------------------------
# CLI + wiring
# ---------------------------------------------------------------------------


def test_cli_exit_codes_and_json(git_tree: Path, capsys: pytest.CaptureFixture) -> None:
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree, when="2026-10-24 12:00:00 +0000")  # stale in PR mode
    assert ref.main(
        ["--root", str(git_tree), "--baseline", "1", "--base", "base0", "--json"]
    ) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["verdict"] == "VIOLATION"
    assert payload["mode"] == "pr"


def test_cli_tree_mode_json(git_tree: Path, capsys: pytest.CaptureFixture) -> None:
    _write(git_tree, "docs/reference/doc.md", f"{HEADER}\n# Reference\n")
    _commit(git_tree, when="2026-10-24 12:00:00 +0000")  # ignored in tree mode
    assert ref.main(["--root", str(git_tree), "--baseline", "1", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["mode"] == "tree"


def test_real_tree_is_conforme() -> None:
    """Wiring: the repository's own tree must satisfy the convention at its
    first-wave baseline (9 marked docs; tree mode = marker + floor, dates are
    the PR guard's job)."""
    report = ref.run()
    assert report["verdict"] == "CONFORME", report["findings"]
    assert report["perenne_covered"] >= 9
