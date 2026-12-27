#!/usr/bin/env python3
"""Invariants for the scheduled catalogue delivery workflow."""

from __future__ import annotations

import re
import shlex
from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "catalog-cron.yml"
REQUIRED_DEPENDENCY_ARTIFACTS = {
    "docs/curriculum/manifeste-dependances.json",
    "docker-configurations/notebook-runner/requirements-learning.txt",
    "docker-configurations/notebook-runner/requirements-learning.lock.txt",
}


def _run_block(step_id: str) -> str:
    document = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    for job in document["jobs"].values():
        for step in job["steps"]:
            if step.get("id") == step_id:
                return str(step["run"])
    raise AssertionError(f"workflow step id not found: {step_id}")


def test_catalog_cron_stages_all_dependency_projection_artifacts() -> None:
    """The cron delivery must commit the complete generated dependency set."""
    run = re.sub(r"\\[ \t]*\n[ \t]*", " ", _run_block("drift"))
    git_add_lines = re.findall(r"(?m)^\s*git add\b[^\n]*", run)
    staged_paths = {
        token
        for line in git_add_lines
        for token in shlex.split(line)[2:]
        if not token.startswith("${")
    }

    missing = REQUIRED_DEPENDENCY_ARTIFACTS - staged_paths
    assert not missing, (
        "catalog-cron must include every dependency projection file in its "
        f"git add list; missing: {sorted(missing)}"
    )


def test_projection_changed_flag_is_not_reset_inside_regen() -> None:
    """A true result from an earlier re-root attempt must survive later attempts."""
    run = _run_block("catalog-regen")
    reset = "dependency_projection_changed=false"
    regen_start = run.index("regen() {")
    regen_end = run.index("\n}", regen_start)
    retry_loop = run.index("for attempt in 1 2 3;")
    reset_positions = [match.start() for match in re.finditer(re.escape(reset), run)]

    assert len(reset_positions) == 1, (
        "dependency_projection_changed must be initialized once, not reset "
        "by each regen() attempt"
    )
    assert regen_end < reset_positions[0] < retry_loop, (
        "the projection flag must be initialized after the regen() definition "
        "and before the retry loop"
    )
