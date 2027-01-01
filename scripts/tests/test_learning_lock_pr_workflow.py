"""Contrat de la vérification des dépendances des carnets en PR."""

import os
import re
import subprocess
from pathlib import Path

import pytest

from ._bash_resolution import resolve_bash

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github/workflows/learning-lock-pr.yml"
STEP = "      - name: Vérifier les dépendances des séries sur un manifeste temporaire\n"


def test_scope_and_checkout() -> None:
    workflow = WORKFLOW.read_text(encoding="utf-8")
    assert "'MyIA.AI.Notebooks/**/*requirements*.txt'" in workflow
    assert "            MyIA.AI.Notebooks/\n" in workflow


@pytest.mark.parametrize(
    "failure,expected,missing", [("", 0, False), ("manifest", 17, False),
                                  ("projection", 18, False), ("", 0, True)]
)
def test_check_propagates_failures_and_warns_on_drift(
    tmp_path: Path, failure: str, expected: int, missing: bool
) -> None:
    workflow = WORKFLOW.read_text(encoding="utf-8")
    block = workflow.split(STEP, 1)[1].split("\n      # Chaque organe", 1)[0]
    script = "\n".join(line[10:] for line in block.splitlines()[1:])
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    python = bin_dir / "python3"
    python.write_text(
        "#!/bin/sh\n"
        'case "$1" in\n'
        '  *dependency_manifest.py) [ "$FAILURE" != manifest ] || exit 17 ;;\n'
        '  *emit_learning_requirements.py) [ "$FAILURE" != projection ] || exit 18; '
        'while [ "$1" != "--out" ]; do shift; done; printf "new\\n" > "$2" ;;\n'
        "esac\n",
        encoding="utf-8",
    )
    python.chmod(0o755)
    # La cible du fixture est celle réellement comparée par le workflow.
    match = re.search(r'cmp -s "\$out/requirements-learning\.txt" (\S+)', script)
    assert match is not None
    target = tmp_path / match.group(1)
    target.parent.mkdir(parents=True)
    if not missing:
        target.write_text("old\n", encoding="utf-8")
    env = dict(os.environ, PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
               RUNNER_TEMP=str(tmp_path), FAILURE=failure)
    result = subprocess.run([resolve_bash(), "-c", script], cwd=tmp_path,
                            env=env, text=True, encoding="utf-8", errors="replace",
                            capture_output=True, check=False)
    assert result.returncode == expected, result.stderr
    if not failure:
        assert "::warning title=Projection différente::" in result.stdout
        if missing:
            assert not target.exists()
        else:
            assert target.read_text(encoding="utf-8") == "old\n"
