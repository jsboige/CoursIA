"""Tests for the #34244 .gitignore descent / exception decisions.

379 tracked files fell under exclusion rules (measured on origin/main,
24/12/2026). Types 1 (content belongs in the repo) and 3 (right rule,
wrong level) are applied here; type 2 (content leaves the repo in a
separate PR after a verified preservation copy) is deliberately left
alone -- the rules stay and the samples below assert they still bite.

The tests do NOT depend on the repository state -- they instantiate a
fixture repo with copies of the six .gitignore files at their relative
paths and ask ``git check-ignore`` for verdict on a battery of paths.

See https://github.com/jsboige/CoursIA/issues/34244.
"""
from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]

GITIGNORE_FILES = [
    ".gitignore",
    "MyIA.AI.Notebooks/QuantConnect/.gitignore",
    "MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/.gitignore",
    "MyIA.AI.Notebooks/GenAI/.gitignore",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/.gitignore",
    "docker-configurations/services/comfyui-qwen/.gitignore",
]

# (path, expected ignored)
SAMPLES = [
    # Root: archive reports visible, fresh reports ignored.
    ("docs/archive/x/rapports/r.md", False),
    ("rapports/r.md", True),
    # Root: slidev reference renders visible, other exports ignored.
    ("slides/S1/slidev-export/a.png", False),
    ("slides/S1/slidev-export/a.txt", True),
    # Root: models placeholders + JSON assets visible, binaries ignored.
    ("docker-configurations/shared/models/.gitkeep", False),
    ("docker-configurations/shared/models/x.pt", True),
    # Root: shared VS Code settings visible.
    (".vscode/settings.json", False),
    # Root: prover history JSON visible, other formats ignored.
    ("MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/.prover_history/x.json", False),
    ("MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/.prover_history/x.txt", True),
    # Root: final validations visible, drafts ignored.
    ("MyIA.AI.Notebooks/GenAI/Texte/VALIDATION_TEXTE_FINAL.md", False),
    ("MyIA.AI.Notebooks/GenAI/Texte/VALIDATION_TEXTE_BROUILLON.md", True),
    # GenAI (descended): root reports ignored, nested data artefacts visible.
    ("MyIA.AI.Notebooks/GenAI/X_REPORT.md", True),
    ("MyIA.AI.Notebooks/GenAI/Plateformes/paired_scenario_report.md", False),
    # ML-Training-Pipeline (descended): JSON aggregates visible, raw series ignored.
    ("MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/results/x.json", False),
    ("MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/results/x.csv", True),
    ("MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/results/x.json", False),
    # ML-Training-Pipeline: shadow/*.csv re-placed; project measures visible.
    ("MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/shadow/foo.csv", True),
    ("MyIA.AI.Notebooks/QuantConnect/projects/LowBeta-Industries-QC/measures/bab_legs.csv", False),
    # QuantConnect: datasets README visible, data ignored; local-id config stays ignored.
    ("MyIA.AI.Notebooks/QuantConnect/datasets/panier/README.md", False),
    ("MyIA.AI.Notebooks/QuantConnect/datasets/crypto/BTC.csv", True),
    ("MyIA.AI.Notebooks/QuantConnect/projects/AllWeather/config.json", True),
    # comfyui-qwen (descended): workspace generated output ignored.
    ("docker-configurations/services/comfyui-qwen/workspace/out.bin", True),
    # agent_tests (type 1, rules removed): traces and knowledge base visible.
    ("MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/traces/x.json", False),
    ("MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/proof_knowledge.json", False),
]


def _have_git() -> bool:
    return shutil.which("git") is not None


@pytest.fixture(scope="module")
def fixture_repo(tmp_path_factory) -> Path:
    repo = tmp_path_factory.mktemp("fixture_repo_34244")
    for rel in GITIGNORE_FILES:
        target = repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text((REPO_ROOT / rel).read_text(encoding="utf-8"), encoding="utf-8")
    subprocess.run(["git", "init", "--quiet"], cwd=repo, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=repo, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=repo, check=True)
    subprocess.run(["git", "add", ".gitignore", *GITIGNORE_FILES], cwd=repo, check=True)
    return repo


def _check_ignore(repo: Path, target_path: str) -> bool:
    result = subprocess.run(
        ["git", "check-ignore", "-q", "--no-index", target_path],
        cwd=repo, capture_output=True, text=True, check=False,
        encoding="utf-8", errors="replace",
    )
    if result.returncode in (0, 1):
        return result.returncode == 0
    raise RuntimeError(f"git check-ignore failed: {result.stderr}")


@pytest.mark.skipif(not _have_git(), reason="git required")
@pytest.mark.parametrize("path,expected", SAMPLES)
def test_gitignore_decisions_34244(fixture_repo: Path, path: str, expected: bool) -> None:
    assert _check_ignore(fixture_repo, path) is expected, path
