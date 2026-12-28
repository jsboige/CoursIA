#!/usr/bin/env python3
"""Rejoue le preflight de scripts-tests.yml sur un depot Git unborn."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[4]
WORKFLOW = ROOT / ".github" / "workflows" / "scripts-tests.yml"
STEP_NAME = '      - name: "Purger un work dir reutilise au graphe incomplet (#15387)"'


def extract_preflight_run() -> str:
    """Extrait le bloc run exact du preflight depuis le workflow YAML."""
    lines = WORKFLOW.read_text(encoding="utf-8").splitlines()
    try:
        start = lines.index(STEP_NAME)
    except ValueError as exc:
        raise AssertionError("preflight step not found in scripts-tests.yml") from exc

    run_index = next(
        (index for index in range(start + 1, len(lines)) if lines[index].strip() == "run: |"),
        None,
    )
    if run_index is None:
        raise AssertionError("preflight step has no literal bash run block")

    body_indent = len(lines[run_index]) - len(lines[run_index].lstrip()) + 2
    body: list[str] = []
    for line in lines[run_index + 1 :]:
        if line.strip() and len(line) - len(line.lstrip()) < body_indent:
            break
        body.append(line[body_indent:] if line.strip() else "")
    return "\n".join(body)


class WorkdirPreflightTests(unittest.TestCase):
    def test_unborn_repository_is_purged_before_checkout(self) -> None:
        # ignore_cleanup_errors : sous Windows, le processus bash garde le
        # dossier du workspace ouvert jusqu'a sa sortie -- la purge du .git
        # doit pouvoir etre observee meme si le nettoyage final echoue.
        with tempfile.TemporaryDirectory(
            prefix="workdir-preflight-", ignore_cleanup_errors=True
        ) as temp_dir:
            workspace = Path(temp_dir) / "CoursIA"
            workspace.mkdir()
            subprocess.run(
                ["git", "init", "-q", "-b", "main", str(workspace)],
                check=True,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            count = subprocess.run(
                ["git", "-C", str(workspace), "rev-list", "--all", "--count"],
                check=True,
                capture_output=True,
                text=True,
                encoding="utf-8",
            ).stdout.strip()
            self.assertEqual(count, "0", "fixture must reproduce successful zero-count rev-list")

            env = os.environ.copy()
            env["GITHUB_WORKSPACE"] = str(workspace)
            result = subprocess.run(
                ["bash", "-e", "-c", extract_preflight_run()],
                cwd=workspace,
                env=env,
                check=False,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=30,
            )

            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse((workspace / ".git").exists(), result.stdout)
            self.assertIn("graphe vide ou HEAD/objet invalide", result.stdout)


if __name__ == "__main__":
    unittest.main()
