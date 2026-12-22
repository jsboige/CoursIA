#!/usr/bin/env bash
# Setup script for Infer.NET Notebooks — Linux/macOS twin of setup_environment.ps1
# This script installs all required dependencies for running the Infer.NET notebook series
#
# Usage: bash scripts/setup_environment.sh [--skip-dotnet-interactive] [--skip-papermill]

set -euo pipefail

SKIP_DOTNET_INTERACTIVE=0
SKIP_PAPERMILL=0
for arg in "$@"; do
    case "$arg" in
        --skip-dotnet-interactive) SKIP_DOTNET_INTERACTIVE=1 ;;
        --skip-papermill) SKIP_PAPERMILL=1 ;;
        *) echo "Unknown option: $arg" >&2; exit 1 ;;
    esac
done

# Jupyter et papermill s'installent avec pip : choisir l'interpréteur une fois,
# et passer par lui partout. Debian, Ubuntu et macOS n'offrent souvent que python3.
PYTHON="$(command -v python || command -v python3 || true)"

timestamp() { date '+%H:%M:%S'; }
status()    { echo "[$(timestamp)] $1"; }

status "=== Infer.NET Notebooks Environment Setup ==="

# Check .NET SDK
status "Checking .NET SDK..."
if command -v dotnet >/dev/null 2>&1; then
    DOTNET_VERSION="$(dotnet --version)"
    status "  .NET SDK found: $DOTNET_VERSION"
else
    status "  .NET SDK not found. Please install from https://dotnet.microsoft.com/download" >&2
    exit 1
fi

# Check/Install dotnet-interactive
if [ "$SKIP_DOTNET_INTERACTIVE" -eq 0 ]; then
    status "Checking dotnet-interactive..."
    if dotnet tool list -g 2>/dev/null | grep -q "microsoft.dotnet-interactive"; then
        status "  dotnet-interactive already installed"
    else
        status "  Installing dotnet-interactive..."
        if dotnet tool install -g Microsoft.dotnet-interactive --version 1.0.712001; then
            status "  dotnet-interactive installed successfully"
        else
            status "  Failed to install dotnet-interactive" >&2
            exit 1
        fi
    fi

    # A global tool is only found once its directory is on the PATH, both by
    # the command below and by Jupyter when it starts a .NET kernel.
    TOOLS_DIR="${DOTNET_CLI_HOME:-$HOME}/.dotnet/tools"
    case ":$PATH:" in
        *":$TOOLS_DIR:"*) ;;
        *)
            export PATH="$PATH:$TOOLS_DIR"
            status "  $TOOLS_DIR was not on the PATH: added for this run."
            status "  Make it permanent in ~/.bashrc or ~/.zshrc: export PATH=\"\$PATH:$TOOLS_DIR\""
            ;;
    esac

    # Register Jupyter kernels
    status "Registering .NET Interactive Jupyter kernels..."
    if dotnet interactive jupyter install; then
        status "  Kernels registered successfully"
    else
        status "  Failed to register the .NET kernels" >&2
        exit 1
    fi
fi

# Check Python and pip
status "Checking Python..."
if [ -n "$PYTHON" ] && "$PYTHON" -c 'import sys; sys.exit(sys.version_info < (3, 10))'; then
    status "  Python found: $("$PYTHON" --version) ($PYTHON)"
else
    status "  Python 3.10 or later not found. Please install it first." >&2
    exit 1
fi

# Check/Install papermill
if [ "$SKIP_PAPERMILL" -eq 0 ]; then
    status "Checking papermill..."
    if "$PYTHON" -c "import papermill" 2>/dev/null; then
        status "  papermill already installed"
    else
        status "  Installing papermill..."
        if "$PYTHON" -m pip install papermill jupyter; then
            status "  papermill installed successfully"
        else
            status "  Failed to install papermill" >&2
            status "  If pip reports an externally managed environment, create a venv first:" >&2
            status "    $PYTHON -m venv venv && source venv/bin/activate" >&2
            exit 1
        fi
    fi
fi

# List available Jupyter kernels
status "Available Jupyter kernels:"
if "$PYTHON" -c "import jupyter_client" 2>/dev/null; then
    "$PYTHON" -m jupyter_client.kernelspecapp list
else
    status "  Jupyter is not installed for $PYTHON (option --skip-papermill)"
fi

status ""
status "=== Setup Complete ==="
status "You can now run the Infer.NET notebooks in:"
status "  MyIA.AI.Notebooks/Probas/Infer/"
status ""
status "To test notebooks with papermill:"
status "  python MyIA.AI.Notebooks/Probas/Infer/scripts/test_notebooks.py"
