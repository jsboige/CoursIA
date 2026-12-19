"""Tests de l'inventaire statique des appelants (#25366 T3)."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ICI = Path(__file__).resolve().parent
sys.path.insert(0, str(ICI.parent))

import root_script_callers as callers


def _repo(tmp_path: Path, files: dict[str, str]) -> Path:
    """Créer un petit index Git pour mesurer uniquement les fichiers suivis."""
    root = tmp_path / "repo"
    root.mkdir()
    subprocess.run(["git", "init", str(root)], check=True, capture_output=True)
    for relpath, content in files.items():
        target = root / relpath
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    subprocess.run(
        ["git", "-C", str(root), "add", "--", *files],
        check=True,
        capture_output=True,
    )
    return root


def test_inventory_covers_tracked_root_scripts_only(tmp_path):
    root = _repo(
        tmp_path,
        {
            "scripts/used.py": "print('used')\n",
            "scripts/__init__.py": "\"\"\"Package marker.\"\"\"\n",
            "scripts/nested/ignored.py": "print('nested')\n",
            "untracked.py": "print('not indexed')\n",
        },
    )

    result = callers.measure(root)

    assert result["tracked_root_python_scripts"] == 2
    assert [row["path"] for row in result["scripts"]] == [
        "scripts/__init__.py",
        "scripts/used.py",
    ]


def test_workflow_command_is_candidate_but_documentation_is_not(tmp_path):
    root = _repo(
        tmp_path,
        {
            "scripts/used.py": "print('used')\n",
            ".github/workflows/run.yml": (
                "jobs:\n  test:\n    steps:\n"
                "      - run: python scripts/used.py --check\n"
            ),
            "docs/guide.md": "Run `python scripts/used.py` to see an example.\n",
        },
    )

    row = callers.measure(root)["scripts"][0]

    assert row["static_status"] == "invocation-candidate"
    assert row["reference_count"] == 2
    assert row["invocation_candidate_count"] == 1
    assert {example["surface"] for example in row["examples"]} == {
        "workflow",
        "documentation",
    }


def test_bare_basename_in_nested_path_is_not_an_invocation_candidate(tmp_path):
    root = _repo(
        tmp_path,
        {
            "scripts/tool.py": "print('root')\n",
            "scripts/legacy/tool.py": "print('nested')\n",
            "scripts/launcher.py": (
                "import subprocess\n"
                "subprocess.run(['python', 'scripts/legacy/tool.py'])\n"
            ),
        },
    )

    row = next(row for row in callers.measure(root)["scripts"]
               if row["path"] == "scripts/tool.py")

    assert row["reference_count"] == 1
    assert row["invocation_candidate_count"] == 0
    assert row["static_status"] == "reference-only"
    assert row["examples"][0]["match"] == "basename-only"


def test_no_match_is_reported_as_unresolved_not_dead(tmp_path):
    root = _repo(tmp_path, {"scripts/orphan.py": "print('orphan')\n"})

    row = callers.measure(root)["scripts"][0]

    assert row["static_status"] == "no-static-reference"
    assert row["reference_count"] == 0
    assert "dead" not in row["static_status"]


def test_examples_are_bounded_but_counts_are_complete(tmp_path):
    root = _repo(
        tmp_path,
        {
            "scripts/used.py": "print('used')\n",
            "docs/a.md": "scripts/used.py\n",
            "docs/b.md": "scripts/used.py\n",
            "docs/c.md": "scripts/used.py\n",
        },
    )

    row = callers.measure(root, examples_per_script=2)["scripts"][0]

    assert row["reference_count"] == 3
    assert len(row["examples"]) == 2
    assert row["examples_truncated"] is True


def test_main_resolves_relative_output_under_repo_root(tmp_path):
    root = _repo(tmp_path, {"scripts/used.py": "print('used')\n"})

    result = callers.main([
        "--repo-root", str(root), "--output", "reports/callers.json",
    ])

    report = json.loads(
        (root / "reports/callers.json").read_text(encoding="utf-8")
    )
    assert result == 0
    assert report["tracked_root_python_scripts"] == 1
