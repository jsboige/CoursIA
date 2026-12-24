"""Exécute le script de configuration avec des commandes externes simulées."""

import os
from pathlib import Path
import subprocess

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "environment/setup_environment.sh"


@pytest.fixture
def setup(tmp_path: Path, bash: str, stub_as_function):
    commands = tmp_path / "bin"
    commands.mkdir()
    run_dir = tmp_path / "run"
    run_dir.mkdir()

    def stub(name: str, body: str) -> None:
        # newline="\n" : un shebang CRLF casse l'interpreteur sous msys.
        path = commands / name
        path.write_text("#!/bin/bash\n" + body + "\n", newline="\n")
        path.chmod(0o755)

    stub("python3", '''if [[ "$1" == --version ]]; then echo 'Python 3.12'; fi
if [[ "$1" == -c && "$2" == *EXTERNALLY-MANAGED* ]]; then
  [[ "${FAIL_STEP:-}" == managed ]] && echo oui || echo non
fi
if [[ "$1 $2 $3" == '-m pip show' ]]; then
  [[ "${FAIL_STEP:-}" == pip || "${FAIL_STEP:-}" == managed ]] && exit 1
fi
if [[ "$1 $2 $3" == '-m pip install' ]]; then
  echo "$4" >> pip-calls.txt
  [[ "${FAIL_STEP:-}" == pip ]] && { echo 'ERROR: No matching distribution found'; exit 1; }
fi
if [[ "$1 $2" == '-m ipykernel' && "${FAIL_STEP:-}" == python ]]; then exit 1; fi
exit 0''')
    stub("dotnet", '''case "$*" in
  'nuget list source') [[ "${FAIL_STEP:-}" == nuget ]] && exit 1; echo nuget.org;;
  'nuget add source'*) exit 1;;
  'tool list -g')
    case "${FAIL_STEP:-}" in interactive|fresh-dotnet|sdk) exit 1;; esac
    echo microsoft.dotnet-interactive;;
  'tool install '*)
    if [[ "${FAIL_STEP:-}" == fresh-dotnet ]]; then
      /bin/mkdir -p "$DOTNET_CLI_HOME/.dotnet/tools"; exit 0
    fi
    echo "Tool 'microsoft.dotnet-interactive' failed to install."; exit 1;;
  '--list-sdks') echo '9.0.100 [/usr/share/dotnet/sdk]';;
  'interactive jupyter install')
    [[ "${FAIL_STEP:-}" == dotnet ]] && exit 1
    [[ "${FAIL_STEP:-}" == fresh-dotnet && ":$PATH:" != *"$DOTNET_CLI_HOME/.dotnet/tools:"* ]] && exit 1;;
  '--version') echo 9.0;;
esac
exit 0''')
    stub("jupyter", '''if [[ "$1" == --data-dir ]]; then
  [[ "${FAIL_STEP:-}" == data ]] && exit 1
  [[ "${FAIL_STEP:-}" == empty ]] || echo "$DATA_DIR"
fi
exit 0''')
    stub("mkdir", '''[[ "${FAIL_STEP:-}" == mkdir ]] && exit 1
exec /bin/mkdir "$@"''')
    env = os.environ.copy()
    # Separateur et chemins natifs : MSYS convertit le PATH Windows lui-meme,
    # et les chemins passes a bash sont en forme POSIX (issue #27685).
    env.update(PATH=os.pathsep.join((str(commands), env["PATH"])),
               DATA_DIR=(tmp_path / "data").as_posix(),
               DOTNET_CLI_HOME=(tmp_path / "dotnet-home").as_posix())
    stub_as_function(commands, ("python3", "dotnet", "jupyter", "mkdir"), env)

    def run(*args: str, fail: str = "") -> subprocess.CompletedProcess:
        return subprocess.run([bash, SCRIPT.as_posix(), *args], cwd=run_dir,
                              env=env | {"FAIL_STEP": fail},
                              encoding="utf-8", errors="replace",
                              capture_output=True, check=False)

    return run_dir, run


@pytest.mark.parametrize("failure,checkpoint,label", [
    ("data", "jupyter_directory_setup", "Répertoire Jupyter"),
    ("empty", "jupyter_directory_setup", "Répertoire Jupyter"),
    ("mkdir", "jupyter_directory_setup", "Répertoire Jupyter"),
    ("python", "python_kernel_install", "Kernel Python"),
    ("dotnet", "dotnet_kernel_install", "Kernels .NET"),
    ("nuget", "dotnet_nuget_config", "Configuration NuGet"),
    ("interactive", "dotnet_interactive_install", "Installation .NET Interactive"),
])
def test_failure_and_resume(setup, failure, checkpoint, label):
    run_dir, run = setup
    failed = run("--auto-fix", fail=failure)
    assert failed.returncode == 2, failed.stdout + failed.stderr
    assert label in failed.stdout and "CONFIGURATIONS ÉCHOUÉES" in failed.stdout
    assert checkpoint not in (run_dir / "setup_checkpoint.txt").read_text().splitlines()
    resumed = run("--auto-fix", "--resume")
    assert resumed.returncode == 0, resumed.stdout + resumed.stderr
    assert checkpoint in (run_dir / "setup_checkpoint.txt").read_text().splitlines()


def test_dry_and_force_resume(setup):
    run_dir, run = setup
    dry = run("--check", "--force", "--auto-fix", "--resume", fail="data")
    assert dry.returncode == 0, dry.stdout + dry.stderr
    assert "Packages requis : 9/9 (100.0%)" in dry.stdout
    assert "manquant (mode --check" not in dry.stdout
    assert not list(run_dir.iterdir())
    assert run("--auto-fix").returncode == 0
    failed = run("--auto-fix", "--resume", "--force", fail="data")
    assert failed.returncode == 2
    assert "jupyter_directory_setup" not in (run_dir / "setup_checkpoint.txt").read_text().splitlines()
    assert run("--auto-fix", "--resume").returncode == 0


def test_python_gere_par_le_systeme_arrete_avant_toute_installation(setup):
    """PEP 668 : pip refuserait chaque paquet, --user compris."""
    run_dir, run = setup
    stopped = run("--auto-fix", fail="managed")
    assert stopped.returncode == 2, stopped.stdout + stopped.stderr
    assert "PEP 668" in stopped.stdout
    assert "python3 -m venv venv" in stopped.stdout
    assert "source venv/bin/activate" in stopped.stdout
    assert "Installation de" not in stopped.stdout
    assert not (run_dir / "pip-calls.txt").exists()

    probe = run("--check", fail="managed")
    assert "[WARNING] Ce Python est géré par le système" in probe.stdout
    recovery = probe.stdout.split("COMMANDE DE RÉCUPÉRATION")[1]
    assert recovery.index("-m venv venv") < recovery.index("-m pip install numpy")


def test_reprise_hors_du_venv_est_arretee(setup):
    """Un premier passage dans un venv ne dispense pas la reprise du contrôle PEP 668."""
    run_dir, run = setup
    assert run("--auto-fix", fail="pip").returncode == 2  # préliminaires enregistrés
    (run_dir / "pip-calls.txt").unlink()

    resumed = run("--auto-fix", "--resume", fail="managed")
    assert resumed.returncode == 2, resumed.stdout + resumed.stderr
    assert "SETUP ARRÊTÉ" in resumed.stdout
    assert not (run_dir / "pip-calls.txt").exists()


def test_echec_pip_affiche_sa_cause(setup):
    run_dir, run = setup
    failed = run("--auto-fix", fail="pip")
    assert failed.returncode == 2
    assert "cause : ERROR: No matching distribution found" in failed.stdout
    assert (run_dir / "pip-calls.txt").exists()


def test_outil_dotnet_utilisable_des_son_installation(setup):
    """Le répertoire des outils .NET entre dans le PATH de la suite du script."""
    run_dir, run = setup
    done = run("--auto-fix", fail="fresh-dotnet")
    assert done.returncode == 0, done.stdout + done.stderr
    assert "Kernels .NET installés avec succès" in done.stdout
    assert ".dotnet/tools absent du PATH" in done.stdout


def test_sdk_9_seul_dit_que_le_sdk_10_manque(setup):
    _, run = setup
    failed = run("--auto-fix", fail="sdk")
    assert failed.returncode == 2
    assert "cause : Tool 'microsoft.dotnet-interactive' failed to install." in failed.stdout
    assert "demande le SDK .NET 10 ; installés : 9.0.100" in failed.stdout
