#!/usr/bin/env python3
"""
Script de validation de l'environnement Lean pour GameTheory
Adapte de la serie Lean existante

Usage (depuis MyIA.AI.Notebooks/GameTheory/):
    python scripts/validate_lean_setup.py        # Windows, ou Linux/macOS natif
    python scripts/validate_lean_setup.py --wsl  # Test dans WSL
"""

import json
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path
import argparse


class Colors:
    GREEN = '\033[92m'
    RED = '\033[91m'
    YELLOW = '\033[93m'
    BLUE = '\033[94m'
    END = '\033[0m'
    BOLD = '\033[1m'


def print_section(title):
    print(f"\n{Colors.BOLD}{Colors.BLUE}{'='*60}{Colors.END}")
    print(f"{Colors.BOLD}{Colors.BLUE}{title:^60}{Colors.END}")
    print(f"{Colors.BOLD}{Colors.BLUE}{'='*60}{Colors.END}\n")


def print_ok(msg):
    print(f"{Colors.GREEN}[OK]{Colors.END} {msg}")


def print_error(msg):
    print(f"{Colors.RED}[X]{Colors.END} {msg}")


def print_warning(msg):
    print(f"{Colors.YELLOW}[!]{Colors.END} {msg}")


def check_python():
    """Verifie Python >= 3.8"""
    version = f"{sys.version_info.major}.{sys.version_info.minor}"
    if sys.version_info >= (3, 8):
        print_ok(f"Python {version}")
        return True
    else:
        print_error(f"Python {version} (3.8+ requis)")
        return False


def check_command(cmd, name, version_flag="--version"):
    """Verifie si une commande existe et retourne sa version"""
    # Sur Linux/WSL, sourcer .elan/env pour elan/lean/lake
    if platform.system() == "Linux" and cmd in ["elan", "lean", "lake", "repl"]:
        try:
            bash_cmd = f"source ~/.elan/env 2>/dev/null && {cmd} {version_flag}"
            result = subprocess.run(
                ["bash", "-c", bash_cmd],
                capture_output=True,
                text=True, encoding="utf-8", errors="replace",
                timeout=10
            )
            if result.returncode == 0:
                version = result.stdout.strip().split('\n')[0]
                print_ok(f"{name}: {version}")
                return True
        except Exception:
            pass

    # Methode standard
    path = shutil.which(cmd)
    if path:
        try:
            result = subprocess.run(
                [cmd, version_flag],
                capture_output=True,
                text=True, encoding="utf-8", errors="replace",
                timeout=5
            )
            version = result.stdout.strip().split('\n')[0]
            print_ok(f"{name}: {version}")
            return True
        except Exception as e:
            print_warning(f"{name}: Trouve mais erreur version ({e})")
            return True
    else:
        print_error(f"{name}: Non trouve")
        return False


def check_python_package(pkg_name, import_name=None):
    """Verifie si un package Python est installe"""
    if import_name is None:
        import_name = pkg_name.replace("-", "_")

    try:
        mod = __import__(import_name)
        version = getattr(mod, "__version__", "unknown")
        print_ok(f"{pkg_name}: {version}")
        return True
    except ImportError:
        print_error(f"{pkg_name}: Non installe")
        return False


def list_kernel_specs() -> dict:
    """Noyaux Jupyter vus par CET interpreteur : {nom: spec}.

    La commande `jupyter` n'est pas forcement dans le PATH (environnement non
    active) : on interroge `jupyter_client`, sinon `python -m jupyter`.
    """
    try:
        from jupyter_client.kernelspec import KernelSpecManager
    except ImportError:
        result = subprocess.run(
            [sys.executable, "-m", "jupyter", "kernelspec", "list", "--json"],
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            timeout=30
        )
        if result.returncode != 0:
            raise RuntimeError("Jupyter absent de cet interpreteur "
                               f"({sys.executable}) : pip install jupyter")
        specs = json.loads(result.stdout)["kernelspecs"]
    else:
        specs = KernelSpecManager().get_all_specs()
    return {name: info.get("spec", {}) for name, info in specs.items()}


def check_jupyter_kernel(kernel_name):
    """Verifie si un kernel Jupyter est enregistre"""
    try:
        names = list_kernel_specs()
    except Exception as e:
        print_error(f"Kernel Jupyter: Erreur verification ({e})")
        return False
    if any(kernel_name.lower() in name.lower() for name in names):
        print_ok(f"Kernel Jupyter: {kernel_name}")
        return True
    print_error(f"Kernel Jupyter: {kernel_name} non trouve")
    return False


def _load_inspect_kernel_wrapper():
    """Import the canonical wrapper check from scripts/lean/lean_kernel_check.py.

    Returns None if the shared helper cannot be located (graceful degradation).
    """
    here = Path(__file__).resolve()
    for parent in here.parents:
        candidate = parent / "scripts" / "lean" / "lean_kernel_check.py"
        if candidate.exists():
            sys.path.insert(0, str(candidate.parent))
            try:
                from lean_kernel_check import inspect_kernel_wrapper
                return inspect_kernel_wrapper
            except Exception:
                return None
    return None


_inspect_kernel_wrapper = _load_inspect_kernel_wrapper()


def check_kernel_wrapper(kernel_name="lean4-wsl"):
    """Verifie que kernel.json pointe vers le bon wrapper Python (v5), pas l'ancien bash.

    Detecte la regression du 2026-05-27 (issue #1618). Logique canonique partagee via
    scripts/lean/lean_kernel_check.py (auparavant absente de ce validateur GameTheory).
    """
    if _inspect_kernel_wrapper is None:
        print_warning("kernel.json: helper lean_kernel_check introuvable (check ignore)")
        return True
    status, message = _inspect_kernel_wrapper(kernel_name)
    {"ok": print_ok, "error": print_error, "warning": print_warning}[status](message)
    return status == "ok"


def check_social_choice_lean():
    """Verifie l'etat canonique de social_choice_lean (plus un lake depuis #4365).

    Depuis l'absorption #6058 (EPIC #4365), les modules vivent dans
    SocialChoice/social_choice_core_lean/SocialChoice/ et la coquille technique (lakefile.lean,
    lean-toolchain, lake-manifest.json) a ete retiree. Etats canoniques :
    dossier absent (sortie T3 de #24183) ou tombstone documentaire (markdown
    seuls). Un lakefile* qui reaparait est une resurrection du 9e lake,
    interdite par la consolidation #24183.
    """
    project_path = Path(__file__).parent.parent / "social_choice_lean"

    if not project_path.exists():
        print_ok("social_choice_lean: absent (canon post-T3, #24183)")
        return True

    lakefiles = sorted(p.name for p in project_path.glob("lakefile*"))
    if lakefiles:
        print_error(
            "social_choice_lean: lakefile ressuscite ("
            + ", ".join(lakefiles)
            + ") -- resurrection du 9e lake interdite (#24183)"
        )
        return False

    print_ok("social_choice_lean: tombstone documentaire sans lake (canon #4365/#24183)")
    return True


def check_lean_runner():
    """Verifie lean_runner.py dans la serie Lean"""
    lean_runner_path = Path(__file__).parent.parent.parent / "SymbolicAI" / "Lean" / "lean_runner.py"

    if not lean_runner_path.exists():
        print_error(f"lean_runner.py: Manquant ({lean_runner_path})")
        return False

    # Essayer d'importer
    sys.path.insert(0, str(lean_runner_path.parent))
    try:
        import lean_runner
        print_ok(f"lean_runner.py: OK ({lean_runner_path.stat().st_size} bytes)")
        return True
    except Exception as e:
        print_error(f"lean_runner.py: Erreur import ({e})")
        return False


def native_system():
    """Rend "Linux" ou "macOS" hors de Windows et de WSL, sinon None.

    Un conteneur Docker lance sous un noyau WSL lit "microsoft" dans
    /proc/version sans etre dans WSL : /.dockerenv le distingue.
    """
    system = platform.system()
    if system == "Darwin":
        return "macOS"
    if system != "Linux":
        return None
    if Path("/.dockerenv").exists():
        return "Linux"
    try:
        kernel = Path("/proc/version").read_text(errors="replace").lower()
    except OSError:
        kernel = ""
    return None if "microsoft" in kernel or "wsl" in kernel else "Linux"


def check_native_command(cmd, name, elan_home):
    """Comme check_command, en cherchant d'abord dans $ELAN_HOME/bin.

    Sous Linux et macOS natifs, elan, lean et repl ne sont pas forcement sur
    le PATH du processus qui lance ce validateur.
    """
    path = elan_home / "bin" / cmd
    if not (path.is_file() and os.access(path, os.X_OK)):
        path = shutil.which(cmd)
    if not path:
        print_error(f"{name}: Non trouve")
        return False
    try:
        result = subprocess.run(
            [str(path), "--version"],
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            stdin=subprocess.DEVNULL,  # repl lit son entree standard
            env={**os.environ, "ELAN_HOME": str(elan_home)},
            timeout=30
        )
    except Exception as e:
        print_warning(f"{name}: Trouve mais erreur version ({e})")
        return True
    if result.returncode != 0:
        print_error(f"{name}: {path} echoue (code {result.returncode})")
        return False
    version = result.stdout.strip().split('\n')[0]
    print_ok(f"{name}: {version or path}")
    return True


def check_venv_et_wrapper(venv_path, wrapper_path):
    """Verifie le venv Lean, le wrapper du kernel et les paquets du venv."""
    checks = []

    # Venv Python du kernel Lean
    if venv_path.exists():
        print_ok(f"Venv Lean4: {venv_path}")
        checks.append(True)
    else:
        print_error(f"Venv Lean4: Manquant ({venv_path})")
        checks.append(False)

    # Wrapper
    if wrapper_path.exists():
        print_ok(f"Kernel wrapper: {wrapper_path}")
        checks.append(True)
    else:
        print_error(f"Kernel wrapper: Manquant ({wrapper_path})")
        checks.append(False)

    # Packages dans venv
    venv_python = venv_path / "bin" / "python3"
    if venv_python.exists():
        for pkg in ["lean4_jupyter", "ipykernel"]:
            try:
                result = subprocess.run(
                    [str(venv_python), "-c", f"import {pkg.replace('-', '_')}"],
                    capture_output=True,
                    timeout=5
                )
                if result.returncode == 0:
                    print_ok(f"{pkg} (venv)")
                    checks.append(True)
                else:
                    print_error(f"{pkg} (venv): Non installe")
                    checks.append(False)
            except Exception as e:
                print_error(f"{pkg} (venv): Erreur ({e})")
                checks.append(False)

    return checks


def validate_native(system):
    """Validation pour Linux ou macOS natif (ni Windows, ni WSL).

    Memes variables que setup_wsl_lean4.sh : ELAN_HOME, LEAN4_VENV et
    LEAN4_WRAPPER_PATH.
    """
    print_section(f"VALIDATION ENVIRONNEMENT {system.upper()}")

    home = Path.home()
    elan_home = Path(os.environ.get("ELAN_HOME") or home / ".elan")
    venv_path = Path(os.environ.get("LEAN4_VENV") or home / ".lean4-venv")
    wrapper_path = Path(
        os.environ.get("LEAN4_WRAPPER_PATH") or home / ".lean4-kernel-wrapper.py"
    )

    checks = [check_python()]
    checks.append(check_native_command("elan", "elan", elan_home))
    checks.append(check_native_command("lean", "Lean 4", elan_home))
    checks.append(check_native_command("repl", "REPL", elan_home))
    checks.extend(check_venv_et_wrapper(venv_path, wrapper_path))

    # Kernel Jupyter
    checks.append(check_jupyter_kernel("lean4-wsl"))
    checks.append(check_kernel_wrapper("lean4-wsl"))

    # Paquets Python des carnets et projets Lean, comme sous Windows
    for package in ("nashpy", "numpy", "sympy"):
        checks.append(check_python_package(package))
    checks.append(check_social_choice_lean())
    checks.append(check_lean_runner())

    # Resultat
    total = len(checks)
    success = sum(checks)

    print_section(f"RESULTAT {system.upper()}")

    if success == total:
        print_ok(f"Tous les composants {system} OK ({success}/{total})")
        return True
    else:
        print_warning(f"Composants {system} OK: {success}/{total}")
        print("\nPour installer les composants manquants:")
        print("  bash scripts/setup_lean4_native.sh")
        print("  python3 -m pip install -r requirements.txt")
        return False


def validate_windows():
    """Validation par defaut : Windows, ou Linux/macOS natif."""
    native = native_system()
    if native:
        return validate_native(native)

    print_section("VALIDATION ENVIRONNEMENT GAMETHEORY LEAN")

    checks = []

    # Composants de base
    checks.append(check_python())
    checks.append(check_command("elan", "elan"))
    checks.append(check_command("lean", "Lean 4"))
    checks.append(check_command("lake", "Lake"))

    # Packages Python
    checks.append(check_python_package("lean4-jupyter", "lean4_jupyter"))
    checks.append(check_python_package("nashpy"))
    checks.append(check_python_package("numpy"))
    checks.append(check_python_package("sympy"))

    # Kernels Lean
    checks.append(check_jupyter_kernel("lean4"))
    checks.append(check_jupyter_kernel("lean4-wsl"))
    checks.append(check_kernel_wrapper("lean4-wsl"))

    # Projets Lean
    checks.append(check_social_choice_lean())
    checks.append(check_lean_runner())

    # Resultat
    total = len(checks)
    success = sum(checks)

    print_section("RESULTAT")

    if success == total:
        print_ok(f"Tous les composants OK ({success}/{total})")
        return True
    else:
        print_warning(f"Composants OK: {success}/{total}")
        print("\nPour installer les composants manquants:")
        print("  1. Executez dans WSL: bash scripts/setup_wsl_lean4.sh")
        print("  2. Executez PowerShell: .\\scripts\\setup_lean4_kernel.ps1")
        print("  3. Redemarrez VSCode")
        return False


def validate_wsl():
    """Validation pour environnement WSL"""
    print_section("VALIDATION ENVIRONNEMENT WSL")

    checks = []

    # Composants de base
    checks.append(check_python())
    checks.append(check_command("elan", "elan"))
    checks.append(check_command("lean", "Lean 4"))
    checks.append(check_command("repl", "REPL"))

    checks.extend(check_venv_et_wrapper(
        Path.home() / ".lean4-venv", Path.home() / ".lean4-kernel-wrapper.py"
    ))

    # Resultat
    total = len(checks)
    success = sum(checks)

    print_section("RESULTAT WSL")

    if success == total:
        print_ok(f"Tous les composants WSL OK ({success}/{total})")
        return True
    else:
        print_warning(f"Composants WSL OK: {success}/{total}")
        print("\nPour installer les composants manquants:")
        print("  bash scripts/setup_wsl_lean4.sh")
        return False


def main():
    parser = argparse.ArgumentParser(description="Valide l'environnement Lean pour GameTheory")
    parser.add_argument("--wsl", action="store_true", help="Valider dans WSL")
    args = parser.parse_args()

    print(f"{Colors.BOLD}VALIDATION ENVIRONNEMENT LEAN 4 - GAMETHEORY{Colors.END}")
    print(f"Script: {__file__}")

    if args.wsl:
        success = validate_wsl()
    else:
        success = validate_windows()

    sys.exit(0 if success else 1)


if __name__ == "__main__":
    main()
