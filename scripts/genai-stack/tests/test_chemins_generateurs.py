"""Les generateurs GenAI ne dependent plus d'un chemin propre a un poste.

Trois organes : la lecture des cles des generateurs Oversight, les dossiers de
travail PT-18 / PT-23 et l'interpreteur par defaut de la sonde MiniCPM5.
Stdlib et git seuls : ni reseau, ni GPU, ni vraie cle.
"""
from __future__ import annotations

import importlib.util
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[3]
GENAI = RACINE / "MyIA.AI.Notebooks" / "GenAI"
OVERSIGHT = GENAI / "Security" / "Oversight"
MESURES = GENAI / "PostTraining" / "_measurements"
CLES = "oversight_cles"
VARIABLES = ("OPENROUTER_API_KEY", "VLLM_API_KEY_MEDIUM")
FACTICE = "CLE-FACTICE-DE-TEST"


def _charge(chemin: Path, nom: str):
    spec = importlib.util.spec_from_file_location(nom, chemin)
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    try:
        spec.loader.exec_module(module)
    finally:
        sys.modules.pop(nom, None)
    return module


def _git(dossier: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(dossier), *args], check=True, capture_output=True)


@pytest.fixture
def depot(tmp_path, monkeypatch):
    """Un arbre principal et un vrai worktree, chacun avec le module des cles."""
    for variable in (*VARIABLES, "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR"):
        monkeypatch.delenv(variable, raising=False)
    principal, worktree = tmp_path / "principal", tmp_path / "worktree"
    principal.mkdir()
    _git(principal, "init", "-q")
    _git(principal, "-c", "user.name=essai", "-c", "user.email=essai@example.test",
         "-c", "commit.gpgsign=false", "commit", "-q", "--allow-empty", "-m", "essai")
    _git(principal, "worktree", "add", "-q", "-b", "essai", str(worktree))
    relatif = OVERSIGHT.relative_to(RACINE)
    for arbre in (principal, worktree):
        (arbre / relatif).mkdir(parents=True)
        (arbre / ".secrets").mkdir()
        shutil.copy(OVERSIGHT / f"{CLES}.py", arbre / relatif)
    return principal, worktree, _charge(worktree / relatif / f"{CLES}.py", CLES)


SOURCES = (
    ("openrouter", "OPENROUTER_API_KEY", "master.env", "OPENROUTER_API_KEY"),
    ("vllm", "VLLM_API_KEY_MEDIUM", "vllm_api_key_medium.txt", None),
)


def test_worktree_retrouve_l_arbre_principal(depot):
    principal, worktree, module = depot
    assert module.arbre_principal().resolve() == principal.resolve()
    (principal / ".secrets" / "master.env").write_text(
        f"OPENROUTER_API_KEY={FACTICE}-principal\n", encoding="utf-8")
    (principal / ".secrets" / "vllm_api_key_medium.txt").write_text(
        f"{FACTICE}-txt\n", encoding="utf-8")
    assert module.charge_cles(SOURCES) == {
        "openrouter": f"{FACTICE}-principal", "vllm": f"{FACTICE}-txt"}


def test_ordre_environnement_puis_arbre_courant(depot, monkeypatch):
    principal, worktree, module = depot
    for arbre, nom in ((principal, "principal"), (worktree, "courant")):
        (arbre / ".secrets" / "master.env").write_text(
            f"OPENROUTER_API_KEY={FACTICE}-{nom}\n", encoding="utf-8")
    assert module.charge_cles(SOURCES) == {"openrouter": f"{FACTICE}-courant"}
    monkeypatch.setenv("OPENROUTER_API_KEY", f"{FACTICE}-env")
    assert module.charge_cles(SOURCES) == {"openrouter": f"{FACTICE}-env"}


def test_aucune_source_aucune_cle(depot):
    principal, _, module = depot
    (principal / ".secrets" / "vllm_api_key_medium.txt").write_text("", encoding="utf-8")
    assert module.charge_cles(SOURCES) == {}


@pytest.mark.parametrize("fonction, variable, windows, compte", [
    ("pt18_runs_dir", "PT18_RUNS_DIR", "D:/dev/pt18_runs", "pt18_runs"),
    ("pt23_runs_dir", "PT23_RUNS_DIR", "D:/dev/pt23_runs", "pt23_runs"),
])
def test_dossiers_de_travail(monkeypatch, fonction, variable, windows, compte):
    module = _charge(MESURES / "pt_runs_dirs.py", "pt_runs_dirs")
    calcule = getattr(module, fonction)
    monkeypatch.delenv(variable, raising=False)
    with monkeypatch.context() as contexte:
        contexte.setattr(os, "name", "nt")
        sous_windows = calcule()
        contexte.setattr(os, "name", "posix")
        ailleurs = calcule()
    assert sous_windows == windows
    assert ailleurs == os.path.join(os.path.expanduser("~"), compte)
    monkeypatch.setenv(variable, "/un/dossier")
    assert calcule() == "/un/dossier"


def test_interpreteur_de_la_sonde(monkeypatch, tmp_path, capsys):
    sonde = _charge(RACINE / "scripts" / "genai-stack" / "probe_minicpm5_duel.py",
                    "probe_chemins")
    monkeypatch.setattr(sonde, "VENV_PYTHON_WINDOWS", tmp_path / "absent")
    assert sonde.default_venv_python() == Path(sys.executable)
    present = tmp_path / "python.exe"
    present.write_text("", encoding="utf-8")
    monkeypatch.setattr(sonde, "VENV_PYTHON_WINDOWS", present)
    assert sonde.default_venv_python() == present

    monkeypatch.setattr(sys, "argv", [
        "probe", "--model-mini", str(tmp_path), "--model-qwen", str(tmp_path),
        "--report", str(tmp_path / "r.json"),
        "--venv-python", str(tmp_path / "nulle-part")])
    assert sonde.main() == 2
    assert "interpreteur introuvable" in capsys.readouterr().err


def test_master_env_de_la_sonde_depuis_un_worktree(depot, monkeypatch):
    principal, worktree, _ = depot
    sonde = _charge(RACINE / "scripts" / "genai-stack" / "probe_minicpm5_duel.py",
                    "probe_chemins")
    (principal / ".secrets" / "master.env").write_text(
        f"OPENROUTER_API_KEY={FACTICE}\n", encoding="utf-8")
    monkeypatch.setattr(sonde, "_REPO_ROOT", worktree)
    monkeypatch.setattr(sonde, "MASTER_ENV_CANDIDATES",
                        (worktree / ".secrets" / "master.env",))
    assert sonde.load_master_env(("OPENROUTER_API_KEY",)) == {"OPENROUTER_API_KEY": FACTICE}
