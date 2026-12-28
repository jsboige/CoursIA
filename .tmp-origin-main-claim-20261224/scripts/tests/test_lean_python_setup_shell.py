"""Teste le noyau ``python3-wsl`` : script d'installation et validateur.

Le vrai script ``setup_wsl_python.sh`` est exécuté avec un HOME temporaire :
``python3`` crée un faux venv dont les commandes notent leurs arguments, et
``grep`` simule la lecture de ``/proc/version``. Les derniers tests vérifient
que ``validate_lean_setup.py`` nomme le bon système sous Linux et macOS et
cherche les paquets dans les venvs.
"""

import importlib.util
import os
from pathlib import Path
import subprocess

import pytest

# Chemin écrit en entier : le recensement des lectures hors filtre CI ne
# reconnaît que les chemins littéraux.
SCRIPT = (Path(__file__).resolve().parents[2]
          / "MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/setup_wsl_python.sh")
SCRIPTS = SCRIPT.parent

# Code de retour de grep sur /proc/version : 0 = marqueur WSL trouvé,
# 1 = Linux natif, 2 = fichier absent (macOS).
GREP_LINUX, GREP_MACOS, GREP_WSL = 1, 2, 0


def _write_stub(path: Path, body: str) -> None:
    # newline="\n" : un shebang CRLF casse l'interpréteur sous msys.
    path.write_text("#!/bin/bash\n" + body, newline="\n")
    path.chmod(0o755)


@pytest.fixture
def setup(tmp_path: Path, bash: str, stub_as_function):
    commands = tmp_path / "bin"
    commands.mkdir()
    home = tmp_path / "home"
    home.mkdir()
    log = tmp_path / "venv-calls.log"
    venv_stub = tmp_path / "venv-stub"
    _write_stub(venv_stub, 'echo "$(basename "$0") $*" >> "$STUB_LOG"\n')
    _write_stub(commands / "python3", '''if [[ "$1 $2" == "-m venv" ]]; then
  mkdir -p "$3/bin"
  echo "export PATH=\\"$3/bin:\\$PATH\\"" > "$3/bin/activate"
  cp "$VENV_STUB" "$3/bin/python3"
  cp "$VENV_STUB" "$3/bin/pip"
fi
''')
    _write_stub(commands / "grep", 'exit "$FAKE_GREP_STATUS"\n')
    env = os.environ.copy()
    env.update(PATH=os.pathsep.join((str(commands), env["PATH"])),
               HOME=home.as_posix(), STUB_LOG=log.as_posix(),
               VENV_STUB=venv_stub.as_posix())
    stub_as_function(commands, ("python3", "grep"), env)

    def run(grep_status: int):
        result = subprocess.run(
            [bash, SCRIPT.as_posix()], capture_output=True, check=False,
            encoding="utf-8", errors="replace",
            env=env | {"FAKE_GREP_STATUS": str(grep_status)})
        calls = log.read_text().splitlines() if log.exists() else []
        return result, [c for c in calls if "ipykernel install" in c]

    return home, run


@pytest.mark.parametrize("grep_status", [GREP_LINUX, GREP_MACOS],
                         ids=["linux", "macos"])
def test_native_system_registers_only_the_python3_wsl_kernel(setup, grep_status):
    _, run = setup
    result, installs = run(grep_status)
    assert result.returncode == 0, result.stdout + result.stderr
    # Une seule déclaration, sous le nom que demandent les carnets : le noyau
    # `python3` de l'utilisateur n'est jamais visé.
    assert installs == [
        "python3 -m ipykernel install --user --name python3-wsl "
        "--display-name Python 3 (python3-wsl)"
    ]
    assert "noyau python3-wsl est enregistre" in result.stdout


def test_wsl_registers_nothing_and_names_the_remaining_step(setup):
    home, run = setup
    result, installs = run(GREP_WSL)
    assert result.returncode == 0, result.stdout + result.stderr
    assert (home / ".python3-wsl-venv/bin/python3").is_file()
    assert installs == []
    assert "aucun noyau Jupyter n'a ete enregistre" in result.stdout
    assert r"%APPDATA%\jupyter\kernels\python3-wsl\kernel.json" in result.stdout
    assert "est pret pour les notebooks" not in result.stdout


def test_second_run_on_native_system_succeeds(setup):
    _, run = setup
    assert run(GREP_LINUX)[0].returncode == 0
    result, installs = run(GREP_LINUX)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "Creation du venv" not in result.stdout
    assert len(installs) == 2 and installs[0] == installs[1]


# --- Validateur sous Linux et macOS natifs --------------------------------


@pytest.fixture(scope="module")
def validator():
    spec = importlib.util.spec_from_file_location(
        "validate_lean_setup_natif", SCRIPTS / "validate_lean_setup.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def host(validator, monkeypatch, tmp_path):
    """Simule un système dont les venvs sont complets et le python courant nu."""
    monkeypatch.setattr(validator.Path, "home", lambda: tmp_path)
    monkeypatch.delenv("LEAN4_VENV", raising=False)
    for venv in (".lean4-venv", ".python3-wsl-venv"):
        (tmp_path / venv / "bin").mkdir(parents=True)
        (tmp_path / venv / "bin" / "python3").write_text("")
    for name in ("check_python", "check_command", "check_jupyter_kernel",
                 "check_kernel_wrapper", "check_env_file", "check_lean_runner"):
        monkeypatch.setattr(validator, name, lambda *a, **k: True)
    monkeypatch.setattr(validator, "check_lean_toolchain", lambda: [True] * 3)
    # Aucun paquet dans le python qui lance le validateur.
    monkeypatch.setattr(validator, "check_python_package", lambda *a, **k: False)
    monkeypatch.setattr(validator.subprocess, "run",
                        lambda argv, **k: subprocess.CompletedProcess(argv, 0))

    real_read_text = Path.read_text

    def _simulate(system, proc_version=""):
        def _read_text(self, *args, **kwargs):
            if self.as_posix() == "/proc/version":
                return proc_version
            return real_read_text(self, *args, **kwargs)

        monkeypatch.setattr("platform.system", lambda: system)
        monkeypatch.setattr(Path, "read_text", _read_text)

    return _simulate


@pytest.mark.parametrize("system, label", [("Linux", "LINUX"), ("Darwin", "MACOS")])
def test_native_system_is_named_and_reads_the_venvs(validator, host, capsys,
                                                    system, label):
    host(system, "Linux version 6.8.0-generic")
    assert validator.validate_windows() is True
    out = capsys.readouterr().out
    assert f"ENVIRONNEMENT {label}" in out
    assert "WINDOWS" not in out


@pytest.mark.parametrize("system, proc_version", [
    ("Windows", ""),
    ("Linux", "Linux version 5.15.153.1-microsoft-standard-WSL2"),
])
def test_windows_and_wsl_keep_the_windows_report(validator, host, capsys,
                                                 system, proc_version):
    host(system, proc_version)
    assert validator.validate_windows() is False
    assert "ENVIRONNEMENT WINDOWS" in capsys.readouterr().out


def test_wsl_option_on_native_linux_does_not_claim_wsl(validator, host, capsys):
    host("Linux", "Linux version 6.8.0-generic")
    assert validator.validate_wsl() is True
    out = capsys.readouterr().out
    assert "ENVIRONNEMENT LINUX" in out
    assert "WSL OK" not in out and "Venv Python WSL" not in out
