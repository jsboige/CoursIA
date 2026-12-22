#!/bin/bash
# Setup script for Lean 4 in WSL Ubuntu, or natively on Linux / macOS
# This script installs Lean 4 and lean4_jupyter for the GameTheory notebooks
#
# Usage: bash setup_wsl_lean4.sh
#
# Sous WSL, le kernel Jupyter `lean4-wsl` est enregistre cote Windows par
# setup_lean4_kernel.ps1. Hors WSL (Linux ou macOS natif), ce script
# l'enregistre lui-meme a l'etape 8 : les notebooks Lean declarent ce nom de
# kernel, qui doit donc exister sous ce nom sur toutes les plateformes.

set -e

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
VENV_PATH="${LEAN4_VENV:-$HOME/.lean4-venv}"
REPL_DIR="${LEAN4_REPL_DIR:-$HOME/repl}"
WRAPPER_PATH="${LEAN4_WRAPPER_PATH:-$HOME/.lean4-kernel-wrapper.py}"

# Version de Lean des lakes du depot, lue dans game_theory_lean/lean-toolchain
# (la version epinglee par la grande majorite des lakes). Le REPL doit etre
# compile avec cette version : un REPL d'une autre version ne charge pas les
# .olean des lakes, et la branche master du REPL suit la derniere toolchain.
LEAN_TOOLCHAIN="$(tr -d '[:space:]' < "$SCRIPT_DIR/../game_theory_lean/lean-toolchain")"
LEAN_TAG="${LEAN_TOOLCHAIN##*:}"

# Version de Lean des notebooks de SymbolicAI/Lean qui n'ont pas de lake : le
# kernel la lit dans le lean-toolchain le plus proche en remontant les dossiers,
# et refuse de demarrer sans un REPL de cette version.
SERIES_DIR="$SCRIPT_DIR/../../SymbolicAI/Lean"
SERIES_TOOLCHAIN="$(tr -d '[:space:]' < "$SERIES_DIR/lean-toolchain")"
SERIES_TAG="${SERIES_TOOLCHAIN##*:}"

echo "=============================================="
echo "   INSTALLATION DE LEAN 4 DANS WSL"
echo "=============================================="
echo ""

# Colors for output
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[1;33m'
NC='\033[0m' # No Color

log_info() { echo -e "${GREEN}[INFO]${NC} $1"; }
log_warn() { echo -e "${YELLOW}[WARN]${NC} $1"; }
log_error() { echo -e "${RED}[ERROR]${NC} $1"; }

# 1. Check prerequisites
log_info "Verification des prerequis..."

if ! command -v python3 &> /dev/null; then
    log_error "Python3 n'est pas installe. Installez-le d'abord:"
    echo "  sudo apt update && sudo apt install -y python3 python3-pip python3-venv"
    exit 1
fi

if ! command -v git &> /dev/null; then
    log_info "Installation de git..."
    sudo apt update && sudo apt install -y git
fi

# 2. Install elan (Lean version manager)
log_info "Installation de elan (gestionnaire de versions Lean)..."

if [ -x "$ELAN_HOME/bin/elan" ]; then
    log_warn "elan est deja installe. Mise a jour..."
    [ ! -f "$ELAN_HOME/env" ] || source "$ELAN_HOME/env"
    elan self update || true
else
    export ELAN_HOME
    curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
    [ ! -f "$ELAN_HOME/env" ] || source "$ELAN_HOME/env"
fi
export ELAN_HOME
export PATH="$ELAN_HOME/bin:$PATH"

# Add to .bashrc if not already there
if [ "$ELAN_HOME" = "$HOME/.elan" ] && ! grep -q "elan/env" ~/.bashrc 2>/dev/null; then
    echo 'source "$HOME/.elan/env"' >> ~/.bashrc
    log_info "elan ajoute au .bashrc"
elif [ "$ELAN_HOME" != "$HOME/.elan" ]; then
    log_info "ELAN_HOME personnalise: sourcez $ELAN_HOME/env dans votre shell si besoin"
fi

# 3. Install Lean 4 (version des lakes du depot)
log_info "Installation de Lean 4 ($LEAN_TOOLCHAIN, version des lakes du depot)..."
elan default "$LEAN_TOOLCHAIN"

# Verify installation
LEAN_VERSION=$(lean --version)
log_info "Lean installe: $LEAN_VERSION"

# 4. Create Python virtual environment for lean4_jupyter
log_info "Creation de l'environnement Python: $VENV_PATH"

if [ -d "$VENV_PATH" ]; then
    log_warn "L'environnement existe deja. Mise a jour..."
else
    python3 -m venv "$VENV_PATH"
fi

source "$VENV_PATH/bin/activate"

# 5. Install lean4_jupyter and dependencies
# Fork du depot plutot que la version PyPI : le lean4_jupyter publie (0.0.2)
# echoue des la premiere cellule (sortie REPL vide, JSONDecodeError), et le
# fork lance le REPL directement avec le LEAN_PATH du lake, ce qui permet
# d'importer ses modules. Source de verite de l'URL et du tag :
# FORK_URL / FORK_TAG dans scripts/lean/setup_native_lean4_import.py.
LEAN4_JUPYTER_SPEC="lean4_jupyter @ git+https://github.com/jsboige/lean4_jupyter.git@v0.0.3-launch-errors"
log_info "Installation de lean4_jupyter (fork du depot) et dependances..."
pip install --upgrade pip
pip install ipykernel pyyaml "$LEAN4_JUPYTER_SPEC"
# pip remplace un fork deja installe quand sa version change, mais pas quand
# seul le tag change a version egale : il le tient alors pour satisfait
# (mesure, pip 24). --force-reinstall couvre ce cas ; --no-deps laisse en
# place les dependances que la ligne precedente a installees.
pip install --force-reinstall --no-deps "$LEAN4_JUPYTER_SPEC"

# 6. Install REPL (required by lean4_jupyter)
log_info "Installation du REPL Lean..."

if [ -d "$REPL_DIR" ]; then
    log_warn "REPL existe deja. Mise a jour..."
    cd "$REPL_DIR"
else
    mkdir -p "$(dirname -- "$REPL_DIR")"
    git clone https://github.com/leanprover-community/repl.git "$REPL_DIR"
    cd "$REPL_DIR"
fi
git fetch --tags --quiet || true

# Compile le REPL au tag $1 et l'installe sous le nom $2 dans $ELAN_HOME/bin.
# Un REPL d'une autre version ne charge pas les .olean : il en faut un par
# toolchain. La branche master du REPL suit la derniere, d'ou le tag explicite.
build_repl() {
    local tag="$1" name="$2"
    if ! git checkout --quiet "$tag"; then
        log_error "Tag $tag introuvable dans le depot du REPL. Commande de secours, a lancer depuis la racine du depot :"
        echo "  python scripts/lean/setup_native_lean4_import.py build-repl $tag"
        exit 1
    fi
    log_info "Compilation du REPL au tag $tag (peut prendre quelques minutes)..."
    lake build
    if [ ! -f "$REPL_DIR/.lake/build/bin/repl" ]; then
        log_error "REPL non trouve apres compilation"
        exit 1
    fi
    mkdir -p "$ELAN_HOME/bin"
    cp "$REPL_DIR/.lake/build/bin/repl" "$ELAN_HOME/bin/$name"
    log_info "REPL copie vers $ELAN_HOME/bin/$name"
}

# Le REPL des lakes garde le nom `repl` et se compile en dernier : le depot du
# REPL reste ainsi au tag des lakes. Le wrapper cherche les autres versions sous
# le nom `repl-<version>`.
if [ "$SERIES_TAG" != "$LEAN_TAG" ]; then
    build_repl "$SERIES_TAG" "repl-${SERIES_TAG#v}"
fi
build_repl "$LEAN_TAG" repl

# 7. Create the kernel wrapper script
log_info "Creation du wrapper pour le kernel..."

CANONICAL_WRAPPER="$SCRIPT_DIR/../../SymbolicAI/Lean/scripts/lean4-kernel-wrapper.py"
if [ ! -f "$CANONICAL_WRAPPER" ]; then
    log_error "Source canonique du wrapper absente: $CANONICAL_WRAPPER"
    exit 1
fi

# Le wrapper est canonique : copie directe depuis le depot. Aucun heredoc
# mort ne doit reintroduire de logique obsolete ; le source est versionne
# et revu dans MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/lean4-kernel-wrapper.py.
mkdir -p "$(dirname -- "$WRAPPER_PATH")"
cp "$CANONICAL_WRAPPER" "$WRAPPER_PATH"
log_info "Wrapper canonique copie depuis le depot"

chmod +x "$WRAPPER_PATH"
log_info "Wrapper cree: $WRAPPER_PATH"

# 8. Hors WSL : enregistrer le kernel Jupyter `lean4-wsl` pointant vers le venv
#    et le wrapper (sous WSL, c'est setup_lean4_kernel.ps1 qui l'enregistre cote Windows)
IS_WSL=0
if grep -qiE 'microsoft|wsl' /proc/version 2>/dev/null; then
    IS_WSL=1
fi
if [ "$IS_WSL" -eq 0 ]; then
    log_info "Plateforme native (hors WSL) : enregistrement du kernel lean4-wsl..."
    KERNEL_SRC="$(mktemp -d)"
    cat > "$KERNEL_SRC/kernel.json" <<KERNEL_EOF
{
  "argv": [
    "$VENV_PATH/bin/python3",
    "$WRAPPER_PATH",
    "-f", "{connection_file}"
  ],
  "env": {
    "ELAN_HOME": "$ELAN_HOME",
    "LEAN4_VENV": "$VENV_PATH"
  },
  "display_name": "Lean 4",
  "language": "lean4"
}
KERNEL_EOF
    jupyter kernelspec install --user --name lean4-wsl "$KERNEL_SRC"
    rm -rf "$KERNEL_SRC"
    log_info "Kernel lean4-wsl enregistre pour l'utilisateur courant"
fi

# 9. Verify installation
log_info "Verification de l'installation..."

echo ""
echo "--- Test REPL ---"
# Chaque REPL est lance depuis un dossier epingle a sa toolchain, comme le fait
# le wrapper : c'est elan qui choisit alors la bonne version de Lean.
test_repl() {
    local dir="$1" name="$2" tag="$3" reply
    reply="$(cd "$dir" && echo '{"cmd": "#eval Lean.versionString"}' | "$ELAN_HOME/bin/$name")" || true
    case "$reply" in
        *"\\\"${tag#v}\\\""*) echo "$name : Lean ${tag#v} OK" ;;
        *) log_error "$name ne repond pas avec Lean ${tag#v} : $reply"; exit 1 ;;
    esac
}
test_repl "$SCRIPT_DIR/../game_theory_lean" repl "$LEAN_TAG"
if [ "$SERIES_TAG" != "$LEAN_TAG" ]; then
    test_repl "$SERIES_DIR" "repl-${SERIES_TAG#v}" "$SERIES_TAG"
fi

echo ""
echo "--- Test lean4_jupyter ---"
"$VENV_PATH/bin/python3" -c "import lean4_jupyter; print('lean4_jupyter OK')"

echo ""
echo "=============================================="
echo -e "${GREEN}   INSTALLATION TERMINEE !${NC}"
echo "=============================================="
echo ""
if [ "$IS_WSL" -eq 1 ]; then
    echo "Etape suivante: Executez le script PowerShell Windows:"
    echo "  cd C:\\dev\\CoursIA\\MyIA.AI.Notebooks\\GameTheory\\scripts"
    echo "  .\\setup_lean4_kernel.ps1"
    echo ""
    echo "Puis redemarrez VSCode et selectionnez le kernel 'Lean 4 (WSL)'"
else
    echo "Kernel 'Lean 4' (nom lean4-wsl) enregistre : ouvrez un notebook Lean"
    echo "depuis son lake (repertoire contenant lakefile.lean ou lakefile.toml)."
    echo "Pour un lake qui depend de Mathlib : 'lake exe cache get' dans ce lake."
fi
echo ""
