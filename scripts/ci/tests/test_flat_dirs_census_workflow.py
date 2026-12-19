"""CPU integration tests for the flat directory census workflow."""
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest
import yaml


ROOT = Path(__file__).resolve().parents[3]
WORKFLOW = ROOT / ".github/workflows/repertoires-plats-census.yml"
DETECTOR = "scripts/ci/flat_dirs/check_flat_dirs.py"
CANON = "docs/reference/canon-fichiers-plats.json"
UNIT_TESTS = "scripts/ci/tests/test_check_flat_dirs.py"
SELECT = "Selection des outils et de la base"
SELF_TEST = "Detector self-test (positive + negative control)"
UNIT_STEP = "Tests unitaires de l'organe"
CENSUS = "Census des repertoires a fichiers plats"
RATCHET = "Cliquet base-vs-PR (advisory)"


def _bash():
    """Return a bash that receives the child environment.

    On Windows, ``bash`` on PATH is WSL's launcher, which drops custom
    environment variables at the interop boundary (measured: ``BASE_REF``
    vanishes). Git Bash passes them through, so prefer it explicitly.
    """
    if sys.platform == "win32":
        for candidate in (Path(os.environ.get("ProgramFiles", "")),
                          Path(os.environ.get("ProgramFiles(x86)", ""))):
            executable = candidate / "Git" / "bin" / "bash.exe"
            if executable.is_file():
                return str(executable)
    return shutil.which("bash")


BASH = _bash()
pytestmark = pytest.mark.skipif(BASH is None, reason="workflow shell requires bash")


def _steps():
    workflow = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    return {step["name"]: step for step in workflow["jobs"]["census"]["steps"]
            if "name" in step}


def _run(command, cwd, env, *, check=True):
    return subprocess.run(command, cwd=cwd, env=env, text=True, encoding="utf-8",
                          errors="replace", stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=check)


def _git(repo, *args):
    return _run(["git", *args], repo, os.environ).stdout.strip()


def _commit(repo, message):
    _git(repo, "add", "-A")
    _git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
         "commit", "-m", message)


def _base_repo(tmp_path):
    """Create a base commit and the commit that introduced both components."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-b", "base")
    (repo / "README.md").write_text("fixture\n", encoding="utf-8")
    _commit(repo, "base root")
    for relative in (DETECTOR, UNIT_TESTS, CANON):
        destination = repo / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes((ROOT / relative).read_bytes())
    _commit(repo, "introduce detector")
    return repo, _git(repo, "rev-parse", "HEAD")


def _workflow_env(tmp_path, base_sha):
    env = os.environ.copy()
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env["PATH"]
    env.update(
        BASE_REF=base_sha,
        GITHUB_ENV=str(tmp_path / "github-env"),
        GITHUB_STEP_SUMMARY=str(tmp_path / "summary"),
        RUNNER_TEMP=str(tmp_path / "runner-temp"),
    )
    Path(env["RUNNER_TEMP"]).mkdir()
    return env


def _run_step(repo, name, env, *, check=True):
    command = _steps()[name]["run"]
    if name == UNIT_STEP:
        # Pytest is already installed in the test environment; avoid workflow pip install.
        command = "\n".join(line for line in command.splitlines()
                            if "pip install" not in line)
    return _run([BASH, "-e", "-o", "pipefail", "-c", command], repo, env,
                check=check)


def _select_tools(repo, env):
    _run_step(repo, SELECT, env)
    # GitHub exposes these appended lines as environment variables to later steps.
    env.update(line.split("=", 1) for line in Path(env["GITHUB_ENV"]).read_text().splitlines())


def test_ancienne_branche_utilise_les_outils_base_et_signale_ajout(tmp_path):
    repo, base_sha = _base_repo(tmp_path)
    _git(repo, "checkout", "-b", "old-pr", f"{base_sha}^")
    (repo / "scripts/ci").mkdir(parents=True)
    (repo / "scripts/ci/nouveau.py").write_text("VALUE = 1\n", encoding="utf-8")
    (repo / ".github/workflows").mkdir(parents=True)
    (repo / ".github/workflows/ancien-temoin.yml").touch()
    _commit(repo, "add a flat file and workflow")

    env = _workflow_env(tmp_path, base_sha)
    _select_tools(repo, env)
    assert Path(env["FLAT_DIRS_TOOLS"]).is_dir()
    assert env["FLAT_DIRS_TOOLS"] != "scripts/ci"
    assert env["FLAT_DIRS_BASE"] == base_sha
    _run_step(repo, SELF_TEST, env)
    _run_step(repo, UNIT_STEP, env)
    census = _run_step(repo, CENSUS, env)
    assert "dette de nommage déclarée" in census.stdout
    assert "workflows hors registre mesurés : 1" in census.stdout
    ratchet = _run_step(repo, RATCHET, env)
    assert "::warning::flat-dirs:" in ratchet.stdout
    assert "nouveau.py" in ratchet.stdout
    assert "Nouveau workflow hors registre : .github/workflows/ancien-temoin.yml" in ratchet.stdout
    assert "scripts/ci/nouveau.py" in Path(env["GITHUB_STEP_SUMMARY"]).read_text()


def test_branche_moderne_conserve_le_detecteur_et_expose_son_signal(tmp_path):
    repo, base_sha = _base_repo(tmp_path)
    _git(repo, "checkout", "-b", "modern-pr", base_sha)
    detector = repo / DETECTOR
    detector.write_text("raise SystemExit(37)\n", encoding="utf-8")
    _commit(repo, "make detector self-test emit a distinct failure code")

    env = _workflow_env(tmp_path, base_sha)
    _select_tools(repo, env)
    assert env["FLAT_DIRS_TOOLS"] == "scripts/ci"
    result = _run_step(repo, SELF_TEST, env, check=False)
    assert result.returncode == 37


def test_branche_moderne_sans_les_deux_composants_ne_peut_pas_les_restaurer(tmp_path):
    repo, base_sha = _base_repo(tmp_path)
    _git(repo, "checkout", "-b", "modern-pr", base_sha)
    (repo / DETECTOR).unlink()
    (repo / UNIT_TESTS).unlink()
    _commit(repo, "remove both detector components")

    env = _workflow_env(tmp_path, base_sha)
    _select_tools(repo, env)
    assert env["FLAT_DIRS_TOOLS"] == "scripts/ci"
    result = _run_step(repo, SELF_TEST, env, check=False)
    assert result.returncode != 0
    assert "check_flat_dirs.py" in result.stdout
