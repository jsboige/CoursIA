#!/usr/bin/env bash
# Setup script for the DEDICATED ArgumentAnalysis execution environment
#
# Linux/macOS twin of setup_argumentanalysis_env.ps1 -- same env, same pins,
# same kernelspec name. The series' notebooks declare the kernelspec
# `coursia-argumentanalysis`, so the name is part of the contract: it must be
# identical on every seat of the cluster (CLAUDE.md regle H.2).
#
# Usage: bash scripts/setup_argumentanalysis_env.sh
#
# Creates:
#   - conda env 'coursia-argumentanalysis' (Python 3.13.16)
#   - the series dependencies, pinned on the learning-image lock
#     (docker-configurations/notebook-runner/requirements-learning.lock.txt)
#   - Jupyter kernel 'coursia-argumentanalysis'
#
# WHY A DEDICATED ENV: the shared seat Python 3.14.3 carries
# `agent-framework-foundry` 1.10.1, which requires
# `azure-ai-projects>=2.2.0,<3.0`, while `semantic-kernel==1.47.0` pins
# `azure-ai-projects==1.0.0` -- the two cannot share one env. The series gets
# its own; the shared seat env is never bumped.

set -euo pipefail

ENV_NAME="${ENV_NAME:-coursia-argumentanalysis}"
PYTHON_VERSION="${PYTHON_VERSION:-3.13.16}"
KERNEL_DISPLAY_NAME="${KERNEL_DISPLAY_NAME:-Python 3.13 (coursia-argumentanalysis, ArgumentAnalysis)}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REQUIREMENTS="$(cd "$SCRIPT_DIR/.." && pwd)/requirements.txt"

echo "=== Setup ArgumentAnalysis Environment ==="
echo "Env name: $ENV_NAME"
echo "Python: $PYTHON_VERSION"
echo ""

command -v conda >/dev/null 2>&1 || {
    echo "ERROR: conda not found." >&2
    exit 1
}
echo "[1/4] Using conda: $(command -v conda)"

if conda env list | grep -qE "^${ENV_NAME}\s"; then
    echo "[2/4] Conda env '$ENV_NAME' already exists, reusing..."
else
    echo "[2/4] Creating conda env '$ENV_NAME' (python=$PYTHON_VERSION)..."
    conda create -y -n "$ENV_NAME" -c conda-forge --override-channels \
        "python=$PYTHON_VERSION" pip ipykernel
fi

echo "[3/4] Installing pinned dependencies from requirements.txt..."
conda run -n "$ENV_NAME" python -m pip install --quiet -r "$REQUIREMENTS"

echo "[4/4] Registering Jupyter kernel..."
conda run -n "$ENV_NAME" python -m ipykernel install --user \
    --name "$ENV_NAME" --display-name "$KERNEL_DISPLAY_NAME"

echo ""
echo "=== Verification ==="
conda run -n "$ENV_NAME" python -c "import sys, semantic_kernel, numpy; print('python', sys.version.split()[0]); print('semantic-kernel', semantic_kernel.__version__); print('numpy', numpy.__version__)"
jupyter kernelspec list | grep "$ENV_NAME" || echo "  Kernel '$ENV_NAME': NOT FOUND"

echo ""
echo "Setup complete. Activate with: conda activate $ENV_NAME"
echo "Use kernel '$KERNEL_DISPLAY_NAME' for the ArgumentAnalysis notebooks."
