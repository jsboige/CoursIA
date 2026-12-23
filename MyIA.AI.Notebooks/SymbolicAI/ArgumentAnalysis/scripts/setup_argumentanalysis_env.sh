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

CONDA_EXE="$(command -v conda || true)"
if [ -z "$CONDA_EXE" ]; then
    for p in "$HOME/miniforge3/bin/conda" "$HOME/miniconda3/bin/conda" \
             "$HOME/anaconda3/bin/conda" "/opt/miniforge3/bin/conda" \
             "/opt/miniconda3/bin/conda" "/opt/anaconda3/bin/conda"; do
        if [ -x "$p" ]; then
            CONDA_EXE="$p"
            break
        fi
    done
fi
if [ -z "$CONDA_EXE" ]; then
    echo "ERROR: conda not found. Install Miniforge first." >&2
    echo "  https://conda-forge.org/download/ (steps: docs/reference/setup-linux-macos.md)" >&2
    exit 1
fi
echo "[1/4] Using conda: $CONDA_EXE"

if "$CONDA_EXE" env list | grep -qE "^${ENV_NAME}\s"; then
    echo "[2/4] Conda env '$ENV_NAME' already exists, reusing..."
else
    echo "[2/4] Creating conda env '$ENV_NAME' (python=$PYTHON_VERSION)..."
    "$CONDA_EXE" create -y -n "$ENV_NAME" -c conda-forge --override-channels \
        "python=$PYTHON_VERSION" pip ipykernel
fi

echo "[3/4] Installing pinned dependencies from requirements.txt..."
"$CONDA_EXE" run -n "$ENV_NAME" python -m pip install --quiet -r "$REQUIREMENTS"

echo "[4/4] Registering Jupyter kernel..."
"$CONDA_EXE" run -n "$ENV_NAME" python -m ipykernel install --user \
    --name "$ENV_NAME" --display-name "$KERNEL_DISPLAY_NAME"

echo ""
echo "=== Verification ==="
"$CONDA_EXE" run -n "$ENV_NAME" python -c "import sys, semantic_kernel, numpy; print('python', sys.version.split()[0]); print('semantic-kernel', semantic_kernel.__version__); print('numpy', numpy.__version__)"
# The list comes from the env itself: a base conda has no global `jupyter`.
KERNELS="$("$CONDA_EXE" run -n "$ENV_NAME" python -m jupyter_client.kernelspecapp list 2>/dev/null || true)"
grep -F -- "$ENV_NAME" <<<"$KERNELS" || echo "  Kernel '$ENV_NAME': NOT FOUND"

echo ""
echo "Setup complete. Activate with: conda activate $ENV_NAME"
echo "Use kernel '$KERNEL_DISPLAY_NAME' for the ArgumentAnalysis notebooks."
