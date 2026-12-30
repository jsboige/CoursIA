"""Teste le script d'installation OpenSpiel de GameTheory avec des commandes simulées.

Le vrai script est exécuté, avec un HOME temporaire. La détection de WSL lit
`/proc/version` avec `grep` : un `grep` simulé suffit donc à jouer les deux cas.
"""

import os
from pathlib import Path
import subprocess

import pytest

SCRIPT = (Path(__file__).resolve().parents[2]
          / "MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_openspiel.sh")

# Chaque commande simulée note son appel dans $CALLS avant d'agir.
STUBS = {
    "uname": 'echo "$FAKE_OS"',
    "id": 'echo "$FAKE_UID"',
    "grep": '''if [[ "$*" == */proc/version* ]]; then [[ "$FAKE_WSL" == 1 ]]; exit; fi
exec /usr/bin/grep "$@"''',
    "sudo": 'echo "sudo $*" >> "$CALLS"\nexec "$@"',
    "apt": 'echo "apt $*" >> "$CALLS"\ntouch "$CALLS.apt"',
    "pip": 'echo "pip $*" >> "$CALLS"',
    "jupyter": 'echo "jupyter $*" >> "$CALLS"',
    "wslpath": 'echo "C:/faux/chemin"',
    # `-m venv` échoue tant qu'apt n'a pas été appelé quand VENV_NEEDS_APT=1,
    # et laisse alors un dossier sans pip, comme Debian sans python3-venv.
    "python3": '''[[ "$1" == -c ]] && exit 0
echo "python3 $*" >> "$CALLS"
if [[ "$1 $2" == "-m venv" ]]; then
  mkdir -p "$3/bin"
  [[ "$VENV_NEEDS_APT" == 1 && ! -f "$CALLS.apt" ]] && exit 1
  : > "$3/bin/activate"
  printf '#!/bin/bash\\n' > "$3/bin/pip"
  chmod +x "$3/bin/pip"
fi''',
}


@pytest.fixture
def setup(tmp_path: Path, bash: str, stub_as_function):
    commands = tmp_path / "bin"
    commands.mkdir()
    for name, body in STUBS.items():
        stub = commands / name
        # newline="\n" : un shebang CRLF casse l'interpreteur sous msys.
        stub.write_text(f"#!/bin/bash\n{body}\n", encoding="utf-8", newline="\n")
        stub.chmod(0o755)
    home = tmp_path / "home"
    home.mkdir()
    calls = tmp_path / "calls.log"
    env = os.environ.copy()
    env.update(PATH=os.pathsep.join((str(commands), env["PATH"])),
               HOME=home.as_posix(), CALLS=calls.as_posix())
    stub_as_function(commands, tuple(STUBS), env)

    def run(*, system: str = "Linux", wsl: bool = False, uid: int = 1000,
            venv_needs_apt: bool = False):
        calls.write_text("")
        result = subprocess.run(
            [bash, SCRIPT.as_posix()], capture_output=True, check=False,
            encoding="utf-8", errors="replace",
            env=env | {"FAKE_OS": system, "FAKE_WSL": str(int(wsl)),
                       "FAKE_UID": str(uid),
                       "VENV_NEEDS_APT": str(int(venv_needs_apt))})
        return result, calls.read_text().splitlines()

    return home, run


def registrations(calls):
    return [c for c in calls if c.startswith("python3 -m ipykernel install")]


def apt_calls(calls):
    return [c for c in calls if c.startswith(("apt ", "sudo "))]


@pytest.mark.parametrize("system", ["Linux", "Darwin"])
def test_native_registers_gametheory_kernel_only_and_can_be_rerun(setup, system):
    home, run = setup
    for attempt in (1, 2):
        result, calls = run(system=system)
        assert result.returncode == 0, result.stdout + result.stderr
        assert not apt_calls(calls)
        kernel, = registrations(calls)
        assert "--user --name gametheory-wsl " in kernel
        # Sous Windows, Git bash réécrit HOME en /c/... : comparer la fin du chemin.
        assert f"/{home.name}/.gametheory-venv/bin:${{PATH}}" in kernel
        assert "--name python3" not in kernel
        assert any("open_spiel" in c for c in calls if c.startswith("pip "))
        # La seconde exécution réutilise l'environnement.
        assert any(c.startswith("python3 -m venv") for c in calls) == (attempt == 1)
    assert not (home / ".gametheory-kernel-wrapper.sh").exists()
    assert "PowerShell" not in result.stdout


@pytest.mark.parametrize("uid,prefix", [(1000, ["sudo apt update", "apt update"]),
                                        (0, ["apt update"])])
def test_native_linux_uses_apt_only_when_venv_fails(setup, uid, prefix):
    _, run = setup
    result, calls = run(uid=uid, venv_needs_apt=True)
    assert result.returncode == 0, result.stdout + result.stderr
    assert apt_calls(calls)[:len(prefix)] == prefix
    assert any(c.startswith("apt install -y") and "python3-venv" in c for c in calls)
    assert any(c.startswith("sudo ") for c in calls) == (uid != 0)
    assert len([c for c in calls if c.startswith("python3 -m venv")]) == 2
    assert len(registrations(calls)) == 1


def test_macos_never_calls_apt_and_says_what_to_install(setup):
    _, run = setup
    result, calls = run(system="Darwin", venv_needs_apt=True)
    assert result.returncode != 0
    assert not apt_calls(calls)
    assert "brew install python" in result.stdout
    assert not registrations(calls)


def test_wsl_keeps_its_path(setup):
    home, run = setup
    result, calls = run(wsl=True)
    assert result.returncode == 0, result.stdout + result.stderr
    assert apt_calls(calls)[:3] == [
        "sudo apt update", "apt update",
        "sudo apt install -y python3-pip python3-venv python3-full"]
    kernel, = registrations(calls)
    assert "--user --name python3 --display-name Python 3 (WSL)" in kernel
    assert (home / ".gametheory-kernel-wrapper.sh").is_file()
    assert "setup_wsl_kernel.ps1" in result.stdout
