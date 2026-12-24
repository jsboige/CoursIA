#!/usr/bin/env bash
# CI-CHECK: --check
#   ^ Dry mode read by the CI advisory guard (bash-syntax-advisory.yml, #10643).
#     --check probes host readiness and installs NOTHING (a missing package is
#     reported, never installed), writes no checkpoint and no log file, and
#     implies no --auto-fix (NuGet / .NET / kernel installers stay off). The
#     bare default (no flag) still installs missing packages: only --check is
#     dry.
# =============================================================================
# SETUP ENVIRONNEMENT NOTEBOOKS - CoursIA (Linux / macOS)
# =============================================================================
# Cross-platform twin of setup_environment.ps1. Installs the Python packages,
# .NET tooling and Jupyter kernels the CoursIA notebooks rely on, with a
# checkpoint/resume mechanism so an interrupted run can pick up where it left.
#
# Usage: ./scripts/environment/setup_environment.sh [--auto-fix] [--install-optional] [--force] [--resume] [--check]
#   --auto-fix          Configure NuGet / .NET Interactive / Jupyter kernels (default: only check)
#   --install-optional  Also install the optional ML packages (torch, tensorflow, ...)
#   --force             Reinstall even already-installed packages
#   --resume            Reload checkpoints from a previous (interrupted) run
#   --check             Dry probe: report missing packages without installing,
#                      write no checkpoint/log, ignore --auto-fix (exit codes
#                      keep their semantics: 0 all present, 1 <=2 missing, 2 more)
#
# Differences from the PowerShell version:
#   - Detects python3 first, falls back to python (macOS often only has python3).
#   - No APPDATA: the Jupyter kernels dir is resolved via `jupyter --data-dir`.
#   - No Windows admin check; on Unix root is *discouraged* for pip (warning).
#   - Un Python géré par le système (PEP 668 : Debian, Ubuntu, Homebrew) refuse
#     pip : le script s'arrête aussitôt et donne la recette venv.
#   - Checkpoints stored as a plain text file (one name per line), no JSON dep.
#
# Exit codes: 0 = clean, 1 = warnings (<=2 required failures) or no usable
# Python, 2 = failed.
# See: scripts/environment/setup_environment.ps1 (canonical Windows version).
# =============================================================================

set -uo pipefail   # NB: no -e — like the .ps1, we collect per-step failures and report at the end.

# ---------------------------------------------------------------------------
# Args
# ---------------------------------------------------------------------------
AUTO_FIX=0
INSTALL_OPTIONAL=0
FORCE=0
RESUME=0
CHECK_ONLY=0
for arg in "$@"; do
  case "$arg" in
    --auto-fix|-a)      AUTO_FIX=1 ;;
    --install-optional) INSTALL_OPTIONAL=1 ;;
    --force|-f)         FORCE=1 ;;
    --resume|-r)        RESUME=1 ;;
    --check|-c)         CHECK_ONLY=1 ;;
    --help|-h)
      awk 'NR > 1 && !/^#/ { exit } NR > 1' "$0"   # l'en-tête, quelle que soit sa longueur
      exit 0 ;;
    *) echo "[WARN] Unknown argument: $arg" ;;
  esac
done
# --check is dry: the auto-fix installers (NuGet source, .NET Interactive,
# kernels) must never run under it even if both flags were passed.
if [[ $CHECK_ONLY -eq 1 ]]; then
  if [[ $AUTO_FIX -eq 1 ]]; then
    echo "[INFO] --check implies no --auto-fix: installers stay off."
  fi
  AUTO_FIX=0
  # --force demande une réinstallation, sans objet pour une sonde à sec.
  FORCE=0
fi

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------
CHECKPOINT_FILE="setup_checkpoint.txt"
LOG_FILE="setup_$(date +%Y%m%d_%H%M%S).log"

REQUIRED=(numpy pandas matplotlib scikit-learn scipy z3-solver ortools jupyter ipykernel)
OPTIONAL=(seaborn torch stable-baselines3 pyro-ppl pygad deap networkx plotly tensorflow)

BASIC=(numpy pandas matplotlib scipy)
ML=(scikit-learn jupyter ipykernel)
ADVANCED=(z3-solver ortools)
TEST_PKGS=(numpy pandas matplotlib sklearn scipy z3 ortools)

FAILED_REQUIRED=()
FAILED_AUTO_FIX=()
SUCCESS_COUNT=0
OPTIONAL_SUCCESS=0

# ---------------------------------------------------------------------------
# Color helpers (disabled when stdout is not a TTY)
# ---------------------------------------------------------------------------
if [[ -t 1 ]]; then
  C_GREEN=$'\033[32m'; C_YELLOW=$'\033[33m'; C_RED=$'\033[31m'
  C_CYAN=$'\033[36m';  C_YELLOW_H=$'\033[1;33m'; C_RESET=$'\033[0m'
else
  C_GREEN=""; C_YELLOW=""; C_RED=""; C_CYAN=""; C_YELLOW_H=""; C_RESET=""
fi

section() { printf '\n%s=== %s ===%s\n' "$C_GREEN" "$1" "$C_RESET"; }

action() {  # action MSG [STATUS]
  local msg="$1" status="${2:-INFO}"
  case "$status" in
    SUCCESS) printf '%s[%s] %s%s\n' "$C_GREEN"  "$status" "$msg" "$C_RESET" ;;
    WARNING) printf '%s[%s] %s%s\n' "$C_YELLOW" "$status" "$msg" "$C_RESET" ;;
    ERROR)   printf '%s[%s] %s%s\n' "$C_RED"    "$status" "$msg" "$C_RESET" ;;
    *)       printf '%s[%s] %s%s\n' "$C_CYAN"   "$status" "$msg" "$C_RESET" ;;
  esac
}

# ---------------------------------------------------------------------------
# Python / pip detection
# ---------------------------------------------------------------------------
if command -v python3 >/dev/null 2>&1; then
  PYTHON=python3
elif command -v python >/dev/null 2>&1; then
  PYTHON=python
else
  action "Python non disponible — installez Python 3.10+ (python.org / apt / brew)." "ERROR"
  exit 1
fi
PIP=( "$PYTHON" -m pip )

if ! "$PYTHON" -c 'import sys; sys.exit(sys.version_info < (3, 10))' 2>/dev/null; then
  action "$("$PYTHON" --version 2>&1) trop ancien — les notebooks demandent Python 3.10 ou plus." "ERROR"
  exit 1
fi

# PEP 668 : le Python de Debian, d'Ubuntu ou de Homebrew porte un marqueur
# EXTERNALLY-MANAGED. Hors d'un venv, pip y refuse toute installation, --user
# compris, sauf si l'utilisateur a réglé break-system-packages.
externally_managed() {
  "$PYTHON" -c '
import os, sys, sysconfig
marqueur = os.path.join(sysconfig.get_path("stdlib"), "EXTERNALLY-MANAGED")
hors_venv = sys.prefix == sys.base_prefix
print("oui" if hors_venv and os.path.exists(marqueur) else "non")
' 2>/dev/null
}
venv_recipe() {
  printf '    %s -m venv venv      # Debian/Ubuntu : sudo apt install python3-venv\n' "$PYTHON"
  printf '    source venv/bin/activate\n'
}
EXTERNALLY_MANAGED=0
if [[ "$(externally_managed)" == oui ]] \
   && ! "${PIP[@]}" config list 2>/dev/null | grep -qiE "break-system-packages='?(true|1|yes|on)"; then
  EXTERNALLY_MANAGED=1
fi

# Dernière ligne utile d'une sortie d'erreur : la cause, sans le journal entier.
last_error() {
  local line
  line="$(printf '%s\n' "$1" | grep -iE '^(error|erreur)|: error' | tail -1)"
  [[ -n "$line" ]] || line="$(printf '%s\n' "$1" | grep -v '^[[:space:]]*$' | tail -1)"
  printf '%s' "$line"
}
report_cause() {  # report_cause OUTPUT -> affiche la cause si la commande en a donné une
  local cause; cause="$(last_error "$1")"
  [[ -z "$cause" ]] || printf '    cause : %s\n' "$cause"
}

# Rend un répertoire de commandes visible pour la suite du script. Un outil
# installé à l'instant reste introuvable tant que son répertoire n'est pas
# dans le PATH.
use_bin_dir() {
  [[ -d "$1" ]] || return 0
  case ":$PATH:" in
    *":$1:"*) return 0 ;;
  esac
  export PATH="$PATH:$1"
  action "$1 absent du PATH : ajouté pour cette exécution" "WARNING"
  printf '    À rendre permanent dans ~/.bashrc ou ~/.zshrc : export PATH="$PATH:%s"\n' "$1"
}
DOTNET_TOOLS_DIR="${DOTNET_CLI_HOME:-$HOME}/.dotnet/tools"

# ---------------------------------------------------------------------------
# Checkpoints (plain text, one name per line)
# ---------------------------------------------------------------------------
is_done() { [[ -f "$CHECKPOINT_FILE" ]] && grep -qx "$1" "$CHECKPOINT_FILE"; }
save_checkpoint() {
  # --check writes nothing: the checkpoint file is part of the install flow.
  [[ $CHECK_ONLY -eq 1 ]] && return 0
  printf '%s\n' "$1" >> "$CHECKPOINT_FILE"; action "Checkpoint: $1" "SUCCESS"
}
skip_if_done() {  # skip_if_done CHECKPOINT DESCRIPTION -> 0 if should skip
  # --check never trusts a checkpoint: it re-probes the host every run, so a
  # package uninstalled after a completed setup is reported as missing again.
  [[ $CHECK_ONLY -eq 1 ]] && return 1
  if is_done "$1" && [[ $FORCE -eq 0 ]]; then
    action "Étape déjà terminée: $2" "INFO"
    return 0
  fi
  return 1
}

# ---------------------------------------------------------------------------
# Pip install helpers
# ---------------------------------------------------------------------------
pip_installed() {  # pip_installed PKG -> 0 if installed
  "${PIP[@]}" show "$1" >/dev/null 2>&1
}

install_pip_package() {  # install_pip_package PKG [OPTIONAL]
  local pkg="$1" optional="${2:-0}"
  # --check never installs: a missing package is the finding, not a job.
  if [[ $CHECK_ONLY -eq 1 ]]; then
    action "$pkg manquant (mode --check : installation non tentée)" "WARNING"
    return 1
  fi
  action "Installation de $pkg via $PYTHON -m pip..." "INFO"
  local output
  if output="$("${PIP[@]}" install "$pkg" 2>&1)"; then
    action "$pkg installé avec succès" "SUCCESS"
    return 0
  fi
  if [[ $optional -eq 1 ]]; then
    action "Échec de l'installation de $pkg" "WARNING"
  else
    action "Échec de l'installation de $pkg" "ERROR"
  fi
  report_cause "$output"
  return 1
}

# ---------------------------------------------------------------------------
# .NET helpers
# ---------------------------------------------------------------------------
setup_dotnet_nuget() {
  if skip_if_done "dotnet_nuget_config" "Configuration NuGet"; then return 0; fi
  if ! command -v dotnet >/dev/null 2>&1; then
    action ".NET SDK non disponible — configuration NuGet ignorée (https://dotnet.microsoft.com/download)" "WARNING"
    return 1
  fi
  if dotnet nuget list source 2>/dev/null | grep -q "nuget.org"; then
    action "Source NuGet déjà configurée" "SUCCESS"
    save_checkpoint "dotnet_nuget_config"
    return 0
  fi
  local output
  if output="$(dotnet nuget add source https://api.nuget.org/v3/index.json -n nuget.org 2>&1)"; then
    action "Source NuGet ajoutée avec succès" "SUCCESS"
    save_checkpoint "dotnet_nuget_config"
    return 0
  fi
  action "Échec de la configuration NuGet" "ERROR"
  report_cause "$output"
  return 1
}

install_dotnet_interactive() {
  use_bin_dir "$DOTNET_TOOLS_DIR"
  if skip_if_done "dotnet_interactive_install" ".NET Interactive"; then return 0; fi
  if ! command -v dotnet >/dev/null 2>&1; then
    action ".NET SDK non disponible — installez-le (https://dotnet.microsoft.com/download)" "WARNING"
    return 1
  fi
  action ".NET SDK détecté : $(dotnet --version)" "SUCCESS"
  if dotnet tool list -g 2>/dev/null | grep -q "microsoft.dotnet-interactive"; then
    action ".NET Interactive déjà installé" "SUCCESS"
    save_checkpoint "dotnet_interactive_install"
    return 0
  fi
  action "Installation de .NET Interactive..." "INFO"
  local output
  if output="$(dotnet tool install -g Microsoft.dotnet-interactive --version 1.0.712001 2>&1)"; then
    action ".NET Interactive installé avec succès" "SUCCESS"
    save_checkpoint "dotnet_interactive_install"
    use_bin_dir "$DOTNET_TOOLS_DIR"
    return 0
  fi
  action "Échec de l'installation .NET Interactive" "ERROR"
  report_cause "$output"
  if ! dotnet --list-sdks 2>/dev/null | grep -qE '^[1-9][0-9]\.'; then
    printf '    cette version demande le SDK .NET 10 ; installés : %s\n' \
      "$(dotnet --list-sdks 2>/dev/null | awk '{print $1}' | paste -sd ' ' -)"
  fi
  return 1
}

setup_jupyter_directory() {
  if skip_if_done "jupyter_directory_setup" "Répertoire Jupyter"; then return 0; fi
  if ! command -v jupyter >/dev/null 2>&1; then
    action "Jupyter non disponible — répertoire kernels ignoré" "WARNING"; return 1
  fi
  local data_path kernels_path
  if ! data_path="$(jupyter --data-dir 2>/dev/null)" || [[ -z "$data_path" ]]; then
    action "Impossible de déterminer le répertoire de données Jupyter" "ERROR"; return 1
  fi
  kernels_path="$data_path/kernels"
  if ! mkdir -p "$kernels_path"; then
    action "Impossible de créer le répertoire kernels : $kernels_path" "ERROR"; return 1
  fi
  action "Répertoire kernels Jupyter: $kernels_path" "SUCCESS"
  save_checkpoint "jupyter_directory_setup"
}

install_python_kernel() {
  if skip_if_done "python_kernel_install" "Kernel Python"; then return 0; fi
  action "Installation du kernel Python..." "INFO"
  local output
  if output="$("$PYTHON" -m ipykernel install --user 2>&1)"; then
    action "Kernel Python installé avec succès" "SUCCESS"
    save_checkpoint "python_kernel_install"
  else
    action "Échec de l'installation du kernel Python" "ERROR"
    report_cause "$output"
    return 1
  fi
}

install_dotnet_kernels() {
  if skip_if_done "dotnet_kernel_install" "Kernels .NET"; then return 0; fi
  if ! command -v dotnet-interactive >/dev/null 2>&1 && ! command -v dotnet >/dev/null 2>&1; then
    action "dotnet-interactive non disponible — installation des kernels .NET ignorée" "WARNING"; return 1
  fi
  action "Installation des kernels .NET Interactive..." "INFO"
  local output
  if output="$(dotnet interactive jupyter install 2>&1)"; then
    action "Kernels .NET installés avec succès" "SUCCESS"
    save_checkpoint "dotnet_kernel_install"
  else
    action "Échec de l'installation des kernels .NET" "ERROR"
    report_cause "$output"
    return 1
  fi
}

# =============================================================================
# INITIALISATION
# =============================================================================
section "INITIALISATION"
if [[ $CHECK_ONLY -eq 1 ]]; then
  action "Mode --check : sonde sans installation, aucun fichier écrit." "INFO"
elif [[ $RESUME -eq 1 && $FORCE -eq 0 ]]; then
  if [[ -f "$CHECKPOINT_FILE" ]]; then
    action "Mode reprise activé — checkpoints chargés depuis $CHECKPOINT_FILE" "INFO"
  else
    action "Aucun checkpoint trouvé, démarrage complet" "INFO"
  fi
else
  rm -f "$CHECKPOINT_FILE"
fi

# =============================================================================
# VÉRIFICATIONS PRÉLIMINAIRES
# =============================================================================
section "VÉRIFICATIONS PRÉLIMINAIRES"

# Avant le point de reprise : une reprise lancée hors du venv doit être arrêtée elle aussi.
if [[ $EXTERNALLY_MANAGED -eq 1 ]]; then
  action "Ce Python est géré par le système (PEP 668) : pip y refuse toute installation" \
    "$( [[ $CHECK_ONLY -eq 1 ]] && echo WARNING || echo ERROR )"
  if [[ $CHECK_ONLY -eq 0 ]]; then
    printf '  Créez un environnement virtuel, activez-le, puis relancez ce script :\n'
    venv_recipe
    printf '\n%s[FAIL] SETUP ARRÊTÉ : rien installé, environnement virtuel requis%s\n' "$C_RED" "$C_RESET"
    exit 2
  fi
fi

if skip_if_done "preliminaries" "Vérifications préliminaires"; then
  : # already done in a previous resumed run
else
  # Root check — on Unix, running pip as root is discouraged (unlike Windows admin).
  if [[ "$(id -u)" -eq 0 ]]; then
    action "Script exécuté en tant que root — préférez un utilisateur ordinaire et un venv" "WARNING"
  fi
  if py_ver="$("$PYTHON" --version 2>&1)"; then
    action "Python détecté : $py_ver" "SUCCESS"
  else
    action "Python non disponible" "ERROR"; exit 1
  fi
  if [[ $EXTERNALLY_MANAGED -eq 1 ]]; then
    action "Ce Python est géré par le système (PEP 668) : pip y refuse toute installation" \
      "$( [[ $CHECK_ONLY -eq 1 ]] && echo WARNING || echo ERROR )"
    if [[ $CHECK_ONLY -eq 0 ]]; then
      printf '  Créez un environnement virtuel, activez-le, puis relancez ce script :\n'
      venv_recipe
      printf '\n%s[FAIL] SETUP ARRÊTÉ : rien installé, environnement virtuel requis%s\n' "$C_RED" "$C_RESET"
      exit 2
    fi
  fi
  save_checkpoint "preliminaries"
fi

# =============================================================================
# INSTALLATION PACKAGES REQUIS (3 phases)
# =============================================================================
section "INSTALLATION PACKAGES REQUIS"

install_phase() {  # install_phase CHECKPOINT DESCRIPTION PHASE_NAME PACKAGES...
  local checkpoint="$1" description="$2" phase_name="$3"; shift 3
  local pkgs=("$@") phase_success=0
  if skip_if_done "$checkpoint" "$description"; then
    SUCCESS_COUNT=$((SUCCESS_COUNT + ${#pkgs[@]}))
    return 0
  fi
  action "$phase_name" "INFO"
  for pkg in "${pkgs[@]}"; do
    if pip_installed "$pkg" && [[ $FORCE -eq 0 ]]; then
      action "$pkg déjà installé" "SUCCESS"
      phase_success=$((phase_success + 1))
    elif install_pip_package "$pkg" 0; then
      phase_success=$((phase_success + 1))
    else
      FAILED_REQUIRED+=("$pkg")
    fi
  done
  if [[ $phase_success -eq ${#pkgs[@]} ]]; then
    save_checkpoint "$checkpoint"
  fi
  SUCCESS_COUNT=$((SUCCESS_COUNT + phase_success))
}

install_phase "python_packages_basic"    "Packages Python de base"     "Phase 1/3: Packages de base - numpy, pandas, matplotlib, scipy"    "${BASIC[@]}"
install_phase "python_packages_ml"       "Packages ML et Jupyter"      "Phase 2/3: Packages ML et Jupyter - scikit-learn, jupyter, ipykernel" "${ML[@]}"
install_phase "python_packages_advanced" "Packages Python avancés"     "Phase 3/3: Packages avancés - z3-solver, ortools"                 "${ADVANCED[@]}"

action "Packages requis installés : $SUCCESS_COUNT/${#REQUIRED[@]}" "INFO"

# =============================================================================
# INSTALLATION PACKAGES OPTIONNELS
# =============================================================================
if [[ $INSTALL_OPTIONAL -eq 1 ]]; then
  if ! skip_if_done "python_packages_optional" "Packages Python optionnels"; then
    section "INSTALLATION PACKAGES OPTIONNELS"
    for pkg in "${OPTIONAL[@]}"; do
      if pip_installed "$pkg" && [[ $FORCE -eq 0 ]]; then
        action "$pkg déjà installé" "SUCCESS"
        OPTIONAL_SUCCESS=$((OPTIONAL_SUCCESS + 1))
      elif install_pip_package "$pkg" 1; then
        OPTIONAL_SUCCESS=$((OPTIONAL_SUCCESS + 1))
      fi
    done
    save_checkpoint "python_packages_optional"
    action "Packages optionnels installés : $OPTIONAL_SUCCESS/${#OPTIONAL[@]}" "INFO"
  fi
fi

# =============================================================================
# CONFIGURATION .NET ET NUGET
# =============================================================================
section "CONFIGURATION .NET ET NUGET"
if [[ $AUTO_FIX -eq 1 ]]; then
  setup_dotnet_nuget || FAILED_AUTO_FIX+=("Configuration NuGet")
else
  action " (--auto-fix requis pour configurer NuGet)" "INFO"
fi

# =============================================================================
# CONFIGURATION .NET INTERACTIVE
# =============================================================================
section "CONFIGURATION .NET INTERACTIVE"
if [[ $AUTO_FIX -eq 1 ]]; then
  install_dotnet_interactive || FAILED_AUTO_FIX+=("Installation .NET Interactive")
else
  action " (--auto-fix requis pour installer .NET Interactive)" "INFO"
fi

# =============================================================================
# CONFIGURATION JUPYTER ET KERNELS
# =============================================================================
section "CONFIGURATION JUPYTER ET KERNELS"
if ! command -v jupyter >/dev/null 2>&1; then
  # Installé par la phase 2, mais dans un répertoire que le PATH ignore
  # (installation utilisateur, ou venv appelé sans être activé).
  while IFS= read -r scripts_dir; do
    [[ -x "$scripts_dir/jupyter" ]] && use_bin_dir "$scripts_dir"
  done < <("$PYTHON" -c '
import sysconfig
print(sysconfig.get_path("scripts"))
print(sysconfig.get_path("scripts", sysconfig.get_preferred_scheme("user")))
' 2>/dev/null)
fi
if command -v jupyter >/dev/null 2>&1; then
  action "Jupyter détecté : jupyter_core $(jupyter --version 2>/dev/null | awk '/jupyter_core/ {print $NF}')" "SUCCESS"
  if [[ $AUTO_FIX -eq 1 ]]; then
    setup_jupyter_directory || FAILED_AUTO_FIX+=("Répertoire Jupyter")
    install_python_kernel || FAILED_AUTO_FIX+=("Kernel Python")
    install_dotnet_kernels || FAILED_AUTO_FIX+=("Kernels .NET")
    action "Kernels Jupyter disponibles :" "INFO"
    jupyter kernelspec list 2>/dev/null | sed 's/^/    /'
  fi
else
  action "Jupyter non disponible dans le PATH" "ERROR"
  [[ $AUTO_FIX -eq 1 ]] && FAILED_AUTO_FIX+=("Jupyter non disponible")
fi

# =============================================================================
# TESTS DE L'ENVIRONNEMENT
# =============================================================================
section "TESTS DE L'ENVIRONNEMENT"

declare -a TEST_RESULTS=()
import_name_for() {  # map distribution name -> import name
  case "$1" in
    z3-solver) echo "z3" ;;
    scikit-learn) echo "sklearn" ;;
    *) echo "$1" ;;
  esac
}

action "Tests d'import des packages installés..." "INFO"
for pkg in "${TEST_PKGS[@]}"; do
  imp="$(import_name_for "$pkg")"
  if "$PYTHON" -c "import $imp" >/dev/null 2>&1; then
    action "Test import $pkg" "SUCCESS"
    TEST_RESULTS+=("OK")
  else
    action "Test import $pkg" "WARNING"
    TEST_RESULTS+=("FAILED")
  fi
done
PASSED_TESTS=0
for r in "${TEST_RESULTS[@]}"; do [[ "$r" == "OK" ]] && PASSED_TESTS=$((PASSED_TESTS + 1)); done

# =============================================================================
# RAPPORT FINAL
# =============================================================================
section "RAPPORT FINAL"

TOTAL_REQUIRED=${#REQUIRED[@]}
INSTALLED_REQUIRED=$((TOTAL_REQUIRED - ${#FAILED_REQUIRED[@]}))
SUCCESS_RATE=$(awk -v i="$INSTALLED_REQUIRED" -v t="$TOTAL_REQUIRED" 'BEGIN { printf "%.1f", (i/t)*100 }')
# Integer "rate < 90%" check (bash has no float compare): installed*10 < total*9
if (( INSTALLED_REQUIRED * 10 < TOTAL_REQUIRED * 9 )); then RATE_LOW=1; else RATE_LOW=0; fi

printf "\n%sRÉSULTATS DE L'INSTALLATION:%s\n" "$C_YELLOW_H" "$C_RESET"
rate_color="$C_GREEN"; [[ $RATE_LOW -eq 1 ]] && rate_color="$C_RED"
printf '%s- Packages requis : %s/%s (%s%%)%s\n' "$rate_color" "$INSTALLED_REQUIRED" "$TOTAL_REQUIRED" "$SUCCESS_RATE" "$C_RESET"

if [[ $INSTALL_OPTIONAL -eq 1 ]]; then
  opt_color="$C_GREEN"; [[ $OPTIONAL_SUCCESS -lt 5 ]] && opt_color="$C_YELLOW"
  printf '%s- Packages optionnels : %s/%s%s\n' "$opt_color" "$OPTIONAL_SUCCESS" "${#OPTIONAL[@]}" "$C_RESET"
fi

test_color="$C_GREEN"; [[ $PASSED_TESTS -ne ${#TEST_PKGS[@]} ]] && test_color="$C_YELLOW"
printf "%s- Tests d'import : %s/%s%s\n" "$test_color" "$PASSED_TESTS" "${#TEST_PKGS[@]}" "$C_RESET"

if [[ ${#FAILED_REQUIRED[@]} -gt 0 ]]; then
  printf '\n%sPACKAGES REQUIS ÉCHOUÉS:%s\n' "$C_RED" "$C_RESET"
  for pkg in "${FAILED_REQUIRED[@]}"; do printf '%s  - %s%s\n' "$C_RED" "$pkg" "$C_RESET"; done
  printf '\n%sCOMMANDE DE RÉCUPÉRATION:%s\n' "$C_YELLOW" "$C_RESET"
  if [[ $EXTERNALLY_MANAGED -eq 1 ]]; then venv_recipe; fi
  printf '    %s -m pip install %s\n' "$PYTHON" "${FAILED_REQUIRED[*]}"
fi

if [[ ${#FAILED_AUTO_FIX[@]} -gt 0 ]]; then
  printf '\n%sCONFIGURATIONS ÉCHOUÉES:%s\n' "$C_RED" "$C_RESET"
  for step in "${FAILED_AUTO_FIX[@]}"; do printf '%s  - %s%s\n' "$C_RED" "$step" "$C_RESET"; done
fi

printf '\n%sRECOMMANDATIONS:%s\n' "$C_CYAN" "$C_RESET"
[[ $RATE_LOW -eq 1 ]] && \
  printf '  1. Réexécuter: ./scripts/environment/setup_environment.sh --auto-fix --force\n'
printf "  2. Tester l'environnement: ./scripts/environment/audit_environment.sh\n"
printf '  3. Pour les packages optionnels: ./scripts/environment/setup_environment.sh --install-optional\n'

# Log final (skipped under --check: the dry probe leaves no file behind)
if [[ $CHECK_ONLY -eq 1 ]]; then
  printf '\nMode --check : aucun log écrit.\n'
else
  {
    echo "SETUP ENVIRONNEMENT - $(date)"
    echo "================================"
    echo "Packages requis installés: $INSTALLED_REQUIRED/$TOTAL_REQUIRED ($SUCCESS_RATE%)"
    echo "Packages échoués: ${FAILED_REQUIRED[*]}"
    echo "Configurations échouées: ${FAILED_AUTO_FIX[*]}"
    echo "Tests d'import réussis: $PASSED_TESTS/${#TEST_PKGS[@]}"
  } > "$LOG_FILE"
  printf '\nLog sauvegardé: %s\n' "$LOG_FILE"
fi

# Exit code (same semantics as the .ps1)
if [[ ${#FAILED_AUTO_FIX[@]} -gt 0 ]]; then
  printf '\n%s[FAIL] SETUP ÉCHOUÉ : configuration automatique incomplète%s\n' "$C_RED" "$C_RESET"
  exit 2
elif [[ ${#FAILED_REQUIRED[@]} -eq 0 && $PASSED_TESTS -eq ${#TEST_PKGS[@]} ]]; then
  printf '\n%s[OK] SETUP TERMINÉ AVEC SUCCÈS%s\n' "$C_GREEN" "$C_RESET"
  exit 0
elif [[ ${#FAILED_REQUIRED[@]} -le 2 ]]; then
  printf '\n%s[WARN] SETUP TERMINÉ AVEC AVERTISSEMENTS%s\n' "$C_YELLOW" "$C_RESET"
  exit 1
else
  printf '\n%s[FAIL] SETUP ÉCHOUÉ%s\n' "$C_RED" "$C_RESET"
  exit 2
fi
