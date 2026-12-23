#!/usr/bin/env python3
"""Tests for the bot-branch delivery pattern (.github/workflows/*).

Issue #10136 (GH006 / `PR gate` blocks bot push to main): catalog-cron.yml
and translation-sync.yml used to do `git push origin HEAD:main` directly.
That fails on main's branch protection because the `PR gate` status check is
required and a `schedule:` (or `push:` on main itself) trigger never produces
that check. The structural fix is to push to a long-lived branch
(`chore/<name>-pending`) and open / update a PR via github-script.

This test pins the pattern:

  (1) neither workflow pushes directly to main;
  (2) both workflows use a long-lived `chore/<name>-pending` branch;
  (3) both workflows open / update a PR via github-script;
  (4) the push step hard-fails on rejection (no silent skip).

It does NOT execute the workflows — it parses the YAMLs and greps the bash
sections for forbidden / required substrings.
"""
from __future__ import annotations

import re
from pathlib import Path
from typing import Iterable

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS_DIR = REPO_ROOT / ".github" / "workflows"

CATALOG_CRON = WORKFLOWS_DIR / "catalog-cron.yml"
TRANSLATION_SYNC = WORKFLOWS_DIR / "translation-sync.yml"


def _yaml_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def _extract_run_blocks(yaml_text: str) -> list[str]:
    """Return the raw text of every `run: |` shell block (single-line or multi).

    Matches the `run:` directive (with pipe or folded scalar) and captures the
    block contents. We do not parse YAML structurally here because the goal is
    a SUBSTRING pin over the actual shell text — yaml round-trip through
    PyYAML would lose the `# comment` lines that matter for the lint.
    """
    blocks: list[str] = []
    # The pattern: `run: |` or `run: >` followed by indented lines until the
    # next YAML key (line not indented, starting with optional whitespace then
    # non-space). We grab the run-header's first indented run block, naive but
    # sufficient for these two workflows.
    pattern = re.compile(
        r"(?:^|\n)\s*-?\s*run:\s*[|>][+-]?\s*\n((?:\s+.*\n?)+)", re.MULTILINE
    )
    for match in pattern.finditer(yaml_text):
        blocks.append(match.group(1))
    return blocks


def _extract_github_script_blocks(yaml_text: str) -> list[str]:
    """Return the JS source of every `uses: actions/github-script` step."""
    blocks: list[str] = []
    pattern = re.compile(
        r"uses:\s*actions/github-script@[^\n]+\n\s+with:\s*\n\s+script:\s*\|\s*\n"
        r"((?:\s{8,}.*\n?)+)",
        re.MULTILINE,
    )
    for match in pattern.finditer(yaml_text):
        blocks.append(match.group(1))
    return blocks


# Any `git push ... origin ...`, options tolerated between the two words.
#
# Pinning the bare literal `git push origin` made this suite blind to a *more*
# correct implementation: #10416 changed the push to
# `git push --force-with-lease origin "HEAD:$BRANCH"` (mono-writer bot branch,
# hard-fail on rejection) and the option slipped between `push` and `origin`,
# so both pins below stopped finding any push block at all -- four red tests
# for a change that satisfied what they assert. The forbidden-form pin at (1)
# was already written option-tolerantly ("with any separator and any options");
# this restores the same tolerance on the positive side. See #10416 (the change
# that exposed the asymmetry) and #10145 (which introduced these pins).
_PUSH_TO_ORIGIN = re.compile(r"git\s+push\b[^\n]*\borigin\b")


def _find_push_block(blocks: list[str], *, exclude_main: bool = False) -> str | None:
    """First run-block pushing to origin; optionally skip ones targeting main."""
    for block in blocks:
        if not _PUSH_TO_ORIGIN.search(block):
            continue
        if exclude_main and "HEAD:main" in block:
            continue
        return block
    return None


@pytest.fixture(scope="module")
def catalog_cron_text() -> str:
    return _yaml_text(CATALOG_CRON)


@pytest.fixture(scope="module")
def translation_sync_text() -> str:
    return _yaml_text(TRANSLATION_SYNC)


# ---------------------------------------------------------------------------
# (1) Neither workflow pushes directly to main.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "workflow_path,workflow_label",
    [(CATALOG_CRON, "catalog-cron.yml"), (TRANSLATION_SYNC, "translation-sync.yml")],
)
def test_no_direct_push_to_main(workflow_path: Path, workflow_label: str) -> None:
    """No `git push ... HEAD:main` substring anywhere in the workflow.

    A direct push to main from a `schedule:` (catalog-cron) or a `push:` on
    main (translation-sync) trigger is blocked by GH006 because the `PR gate`
    status check is required and neither trigger produces it (issue #10136,
    catalog-cron run 31293765051, 2026-08-09T04:03Z).
    """
    text = _yaml_text(workflow_path)
    # Match `git push ... HEAD:main` with any separator and any options.
    # `git push origin HEAD:main` is the canonical forbidden form.
    forbidden = re.compile(r"git\s+push[^#\n]*HEAD:main", re.IGNORECASE)
    assert not forbidden.search(text), (
        f"{workflow_label}: contains forbidden `git push ... HEAD:main` "
        f"sub-string. Issue #10136 requires the bot to push to a long-lived "
        f"`chore/<name>-pending` branch and open / update a PR via "
        f"github-script. First match: {forbidden.search(text).group(0)!r}"
    )


# ---------------------------------------------------------------------------
# (2) Both workflows push to a long-lived chore/<name>-pending branch.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "workflow_path,branch,workflow_label",
    [
        (CATALOG_CRON, "chore/catalog-refresh-pending", "catalog-cron.yml"),
        (TRANSLATION_SYNC, "chore/translation-sync-pending", "translation-sync.yml"),
    ],
)
def test_pushes_to_long_lived_branch(
    workflow_path: Path, branch: str, workflow_label: str
) -> None:
    """The push step must target the dedicated long-lived branch.

    The workflow can either inline the branch name (`git push origin
    HEAD:chore/<name>-pending`) or assign it to a bash variable first
    (`BRANCH="chore/<name>-pending"` then `git push origin "HEAD:$BRANCH"`).
    Both patterns are accepted; what matters is the push is NEVER to main.
    """
    text = _yaml_text(workflow_path)
    push_blocks = _extract_run_blocks(text)
    push_block = _find_push_block(push_blocks, exclude_main=True)
    assert push_block is not None, (
        f"{workflow_label}: no positive push block found (one that does not "
        f"target main)."
    )
    assert branch in text, (
        f"{workflow_label}: branch name {branch!r} does not appear in the "
        f"workflow. The push step must target this branch (whether via "
        f"variable interpolation or literal)."
    )
    # The push block must push to the branch, not to main.
    has_literal = f"HEAD:{branch}" in push_block
    has_via_var = (
        "HEAD:$BRANCH" in push_block
        or "HEAD:${BRANCH}" in push_block
        or "$BRANCH\"" in push_block  # quoted: "HEAD:$BRANCH"
    )
    assert has_literal or has_via_var, (
        f"{workflow_label}: push block does not target {branch!r}. "
        f"Found push block:\n{push_block}"
    )


# ---------------------------------------------------------------------------
# (3) Both workflows open / update a PR via github-script.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "workflow_path,branch,workflow_label",
    [
        (CATALOG_CRON, "chore/catalog-refresh-pending", "catalog-cron.yml"),
        (TRANSLATION_SYNC, "chore/translation-sync-pending", "translation-sync.yml"),
    ],
)
def test_opens_or_updates_pr_via_github_script(
    workflow_path: Path, branch: str, workflow_label: str
) -> None:
    """The workflow must use github-script to open or update the long-lived PR."""
    text = _yaml_text(workflow_path)
    blocks = _extract_github_script_blocks(text)
    assert blocks, (
        f"{workflow_label}: no `actions/github-script` step found. "
        f"Issue #10136 requires the bot to open / update the PR through "
        f"github-script (REST API), not via shell `gh pr create`."
    )
    # All blocks together must mention the long-lived branch AND at least one
    # of the open / update operations.
    joined = "\n".join(blocks)
    assert branch in joined, (
        f"{workflow_label}: github-script block does not mention {branch!r}."
    )
    has_open = "pulls.create" in joined
    has_list = "pulls.list" in joined
    has_comment = "createComment" in joined
    assert has_open and has_list, (
        f"{workflow_label}: github-script must call `pulls.create` (new PR) "
        f"and `pulls.list` (detect existing PR). Found open={has_open}, "
        f"list={has_list}."
    )
    # On subsequent runs an existing PR must be updated (comment at minimum,
    # so a maintainer sees a new commit landed).
    assert has_comment, (
        f"{workflow_label}: github-script must call `createComment` to "
        f"ping the existing PR's maintainer on subsequent pushes."
    )


# ---------------------------------------------------------------------------
# (4) Push step hard-fails on rejection (::error + exit 1).
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "workflow_path,workflow_label",
    [(CATALOG_CRON, "catalog-cron.yml"), (TRANSLATION_SYNC, "translation-sync.yml")],
)
def test_push_hard_fails_on_rejection(
    workflow_path: Path, workflow_label: str
) -> None:
    """The push step must `exit 1` AND echo a `::error` annotation on failure.

    Silent skips hide the GH006 / GH001 failure mode from the Actions tab
    and from on-call maintainers (incident #10136 root cause).
    """
    text = _yaml_text(workflow_path)
    blocks = _extract_run_blocks(text)
    push_block = _find_push_block(blocks)
    assert push_block is not None, (
        f"{workflow_label}: no `git push ... origin` step found."
    )
    # The push block must check the exit code (via `if !` or explicit $? test)
    # and exit 1 with an ::error annotation.
    assert "::error" in push_block, (
        f"{workflow_label}: push step does not emit `::error` on failure."
    )
    assert "exit 1" in push_block, (
        f"{workflow_label}: push step does not `exit 1` on failure."
    )


# ---------------------------------------------------------------------------
# (5) Concurrency block keeps bot from clobbering its own branch.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "workflow_path,workflow_label",
    [(CATALOG_CRON, "catalog-cron.yml"), (TRANSLATION_SYNC, "translation-sync.yml")],
)
def test_concurrency_block_present(workflow_path: Path, workflow_label: str) -> None:
    """Top-level `concurrency:` block must be present with cancel-in-progress: false."""
    text = _yaml_text(workflow_path)
    # Concurrency block at workflow level (not inside a job).
    pattern = re.compile(
        r"^concurrency:\s*\n(?:\s+\S+.*\n)+", re.MULTILINE
    )
    match = pattern.search(text)
    assert match is not None, (
        f"{workflow_label}: no top-level `concurrency:` block. Two concurrent "
        f"runs would race the push to the long-lived branch and clobber each "
        f"other."
    )
    assert "cancel-in-progress: false" in match.group(0), (
        f"{workflow_label}: concurrency block must use "
        f"`cancel-in-progress: false` (sequential, not cancel-on-collision)."
    )


# ---------------------------------------------------------------------------
# (6) Commit messages carry `[skip ci]` so the bot does not re-trigger.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "workflow_path,workflow_label",
    [(CATALOG_CRON, "catalog-cron.yml"), (TRANSLATION_SYNC, "translation-sync.yml")],
)
def test_skip_ci_in_commit_message(
    workflow_path: Path, workflow_label: str
) -> None:
    """Bot commits must include `[skip ci]` to prevent infinite loops."""
    text = _yaml_text(workflow_path)
    assert "[skip ci]" in text, (
        f"{workflow_label}: bot commit message must contain `[skip ci]` to "
        f"prevent the workflow from re-firing on its own push."
    )


# ---------------------------------------------------------------------------
# (7) The `Prepare` step does NOT rebase on origin/main.
#     Issue #10373 (12 failed runs 2026-08-10): rebasing the previous bot
#     commit on a fresh main produces structural add/add conflicts as soon as
#     any human PR lands a derived file (rendered notebook or CSV). The fix
#     is an unconditional reset (`git checkout -B <branch> origin/main`) -- the
#     bot commit holds no curated state worth preserving because T1->T4
#     regenerate the full derived set, and the cron workflows regenerate the
#     catalog from origin/main directly. This test pins that invariant.
# ---------------------------------------------------------------------------

PREPARE_STEP_RE = re.compile(
    # `- name: Prepare ...` step, capture the run block following it
    r"(?P<header>- name: Prepare [^\n]*\n\s+run:\s*\|\s*\n)"
    r"(?P<body>(?:\s+.*\n?)+)"
)


def _prepare_run_block(yaml_text: str) -> str:
    """Return the run block of the `Prepare chore/...-pending branch` step."""
    match = PREPARE_STEP_RE.search(yaml_text)
    assert match is not None, "no `Prepare ...-pending branch` step found"
    return match.group("body")


@pytest.mark.parametrize(
    "workflow_path,workflow_label",
    [(CATALOG_CRON, "catalog-cron.yml"), (TRANSLATION_SYNC, "translation-sync.yml")],
)
def test_prepare_step_does_not_rebase(
    workflow_path: Path, workflow_label: str
) -> None:
    """The `Prepare` step must reset onto origin/main, never rebase.

    Rebasing the previous bot commit onto a fresh main causes structural
    add/add conflicts (issue #10373, 12 runs failed 2026-08-10). The bot
    commit holds no curated state worth preserving -- the catalog workflows
    regenerate from origin/main directly, and the translation workflow
    regenerates derived files via T1->T4 on every run.
    """
    text = _yaml_text(workflow_path)
    prepare_block = _prepare_run_block(text)
    # Forbidden: `git rebase origin/main` -- the previous failure mode.
    assert "git rebase origin/main" not in prepare_block, (
        f"{workflow_label}: `Prepare` step uses `git rebase origin/main`. "
        f"Issue #10373 shows this fails structurally as soon as any human PR "
        f"touches a derived file. Use `git checkout -B <branch> origin/main` "
        f"instead (unconditional reset). Found:\n{prepare_block}"
    )
    # Required: an unconditional reset to origin/main. Accept `checkout -B`
    # (in-place branch reset) as the canonical form.
    assert "git checkout -B" in prepare_block and "origin/main" in prepare_block, (
        f"{workflow_label}: `Prepare` step must unconditionally reset the "
        f"branch onto origin/main via `git checkout -B <branch> origin/main`. "
        f"Found:\n{prepare_block}"
    )


# ---------------------------------------------------------------------------
# (8) The generation step re-roots when `main` moved during the job (#28962).
#     A head pushed as a child of an older main is CONFLICTING the instant it
#     is pushed whenever the advance touched a generated file -- and a
#     conflicting PR gets no `pull_request` run, so the required `PR gate`
#     never exists at that head.
# ---------------------------------------------------------------------------

REGENERATE_STEP_RE = re.compile(
    r"(?P<header>- name: Regenerate catalog [^\n]*\n\s+run:\s*\|\s*\n)"
    r"(?P<body>(?:\s+.*\n?)+)",
    re.MULTILINE,
)


def _regenerate_run_block(yaml_text: str) -> str:
    """Return the run block of the `Regenerate catalog ...` step."""
    match = REGENERATE_STEP_RE.search(yaml_text)
    assert match is not None, "no `Regenerate catalog` step found"
    return match.group("body")


def test_regenerate_step_reroots_on_moving_main(
    catalog_cron_text: str,
) -> None:
    """#28962 + #26198: the delivery branch contains the current main, in a bounded loop.

    Measured 2026-12-05 on delivery PR #30616: head `705e411ec9` was pushed
    from base `7febc74a` (main 17:03Z) at 18:39:47Z while main already carried
    `c8fd01d989` (18:36Z, `_quarto.yml`). The PR was therefore conflicting at
    push time, `actions/runs?head_sha=705e411` returned 0 run, and the sweep
    posted `PR gate: FAIL -- platform did not deliver: no always-on check
    observed`.

    Measured 2026-12-23 on delivery PR #32823 (#26198): the regeneration takes
    47 min, so the pushed head was ALWAYS a sibling of `main` -- never its
    descendant. The delivery PR was then merged by a three-way merge on a
    stale base, and it conflicted on the files two actors write (this cron and
    the rename PRs). The head must CONTAIN the main it is generated against, at
    push time.
    """
    block = _regenerate_run_block(catalog_cron_text)
    # The generators must live in a single function, so the loop cannot run a
    # partial set on a retry.
    assert "regen() {" in block, (
        "catalog-cron.yml: the artifact generators are no longer grouped in a "
        "`regen()` function; a re-root retry would regenerate a partial set."
    )
    for command in (
        "generate_catalog.py",
        "expand_catalog_markers.py",
        "generate_health_dashboard.py",
        "generate_parcours.py",
        "regen_quarto_render.py",
        "build_golden_set.py",
    ):
        assert command in block, (
            f"catalog-cron.yml: `{command}` is not invoked by the regeneration "
            f"step any more. Found:\n{block}"
        )
    # The loop: fetch, prove the base, regenerate, re-root on the CURRENT
    # main, probe the phantom paths.
    assert "for attempt in 1 2 3" in block, (
        "catalog-cron.yml: the regeneration step has no bounded re-root loop; "
        "a slow job pushes a child of an older main, which is conflicting at "
        "push time and receives no CI run (#28962)."
    )
    assert 'git checkout -f -B "$BRANCH" "$base"' in block, (
        "catalog-cron.yml: the re-root must reset the branch onto the fetched "
        "`origin/main` base (never rebase the bot commit, #10373)."
    )
    # #26198 (2026-12-23) : the delivery branch must CONTAIN the current
    # `main` when the head is pushed, not merely be regenerated from a base
    # that has since moved. The regeneration takes 47 min (measured, run
    # 51313007709), so the pushed head was always a SIBLING of `main`; the
    # delivery PR was then merged by a three-way merge on a stale base, and
    # it CONFLICTED on the files two actors write (this cron and the rename
    # PRs) -- measured on PR #32823, conflicts in `_quarto.yml`,
    # `docs/curriculum/ia-symbolique.md`, `docs/curriculum/trading.md`.
    # Since 2026-12-20 the delivery has not landed and the daily promise
    # fails every day.
    assert "catalog_delivery_reroot.py" in block, (
        "catalog-cron.yml: the loop must re-root the delivery branch on the "
        "CURRENT main after the regeneration (merge it in), so the pushed "
        "head contains main and the delivery PR is a fast-forward instead of "
        "a conflicting three-way merge (#26198)."
    )
    assert "--main-ref origin/main" in block, (
        "catalog-cron.yml: the re-rooting must target the current "
        "`origin/main`."
    )
    # The mergeability probe is GONE (#26198) : it measured the mergeability
    # at the instant of the push, which expires before the merge happens.
    # It is replaced by a structural guarantee -- the branch contains main.
    # The check reads the COMMENTS OUT : the block still cites the probe in
    # the amendment that explains its removal.
    executed = "\n".join(
        line for line in block.splitlines() if not line.strip().startswith("#")
    )
    assert "git merge-tree --write-tree" not in executed, (
        "catalog-cron.yml: the mergeability probe measures a mergeability "
        "that expires before the delivery PR is merged (main moves in "
        "minutes) -- it certified a PR that was CONFLICTING hours later "
        "(#26198). The structural guarantee replaces it."
    )
    assert "check_catalog_freshness.py --revision" in block, (
        "catalog-cron.yml: the loop must probe whether the delivery publishes "
        "a path the current main has deleted or renamed -- the phantom paths "
        "of the audit of 2026-12-08 (#28962)."
    )
    # Exhausting the bound is a named failure, not a silent stale push.
    assert "Catalog phantom" in block and "exit 1" in block, (
        "catalog-cron.yml: exhausting the re-root attempts must fail the job "
        "with a named ::error carrying the reason (#28962)."
    )
