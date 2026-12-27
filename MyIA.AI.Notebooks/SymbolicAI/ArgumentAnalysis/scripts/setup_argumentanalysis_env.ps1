# Setup script for the DEDICATED ArgumentAnalysis execution environment
#
# L'env `coursia-argumentanalysis` est l'environnement d'execution dedie de la
# serie ArgumentAnalysis (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis). Il
# porte la version de `semantic_kernel` que la serie exige (>= 1.47.0) ET les
# plugins du vendeur EPITA-IS (`argumentation_lib/_fallacy_workflow_plugin.py`),
# dont le decorateur `@kernel_function` recursif refuse les annotations
# `Optional` sous une version plus ancienne (#30552).
#
# Usage: .\setup_argumentanalysis_env.ps1
#         (Linux/macOS : bash scripts/setup_argumentanalysis_env.sh)
#
# Creates:
#   - conda env 'coursia-argumentanalysis' (Python 3.13.16)
#   - les dependances de la serie, epinglees sur le lock de l'image
#     d'apprentissage (docker-configurations/notebook-runner/
#     requirements-learning.lock.txt)
#   - Jupyter kernel 'coursia-argumentanalysis'
#
# Prerequisites:
#   - conda (miniforge3, miniconda3 ou anaconda)
#   - Java 11+ pour les carnets Tweety/JPype (le kernel lui-meme n'en a pas
#     besoin ; seul `jpype1` requiert un JRE au moment de l'execution)
#
# POURQUOI UN ENV DEDIE (et pas le Python partage du siege) :
# le Python 3.14.3 du siege porte `agent-framework-foundry` 1.10.1, qui exige
# `azure-ai-projects>=2.2.0,<3.0` (mesure : 2.3.0 installe). Or
# `semantic-kernel==1.47.0` epingle `azure-ai-projects==1.0.0` : les deux ne
# tiennent pas dans le meme env. La resolution mesuree du siege
# (`pip install --dry-run semantic-kernel==1.47.0`) annonce
# « Would install azure-ai-projects-1.0.0 » -- c'est un downgrade qui casserait
# la contrainte d'agent-framework-foundry. D'ou l'env dedie, et l'absence de
# toute montee de version sur l'env partage du siege.

param(
    [string]$EnvName = "coursia-argumentanalysis",
    [string]$PythonVersion = "3.13.16",
    [string]$KernelDisplayName = "Python 3.13 (coursia-argumentanalysis, ArgumentAnalysis)"
)

$ErrorActionPreference = "Stop"

Write-Host "=== Setup ArgumentAnalysis Environment ===" -ForegroundColor Green
Write-Host "Env name: $EnvName"
Write-Host "Python: $PythonVersion"
Write-Host ""

# 1. Check conda is available
$condaExe = Get-Command conda -ErrorAction SilentlyContinue
if (-not $condaExe) {
    $condaPaths = @(
        "C:\ProgramData\miniforge3\Scripts\conda.exe",
        "$env:USERPROFILE\miniforge3\Scripts\conda.exe",
        "C:\ProgramData\miniconda3\Scripts\conda.exe",
        "$env:USERPROFILE\miniconda3\Scripts\conda.exe",
        "$env:USERPROFILE\anaconda3\Scripts\conda.exe"
    )
    foreach ($p in $condaPaths) {
        if (Test-Path $p) {
            $condaExe = $p
            break
        }
    }
}

if (-not $condaExe) {
    Write-Host "ERROR: conda not found. Install Miniforge first." -ForegroundColor Red
    Write-Host "  https://conda-forge.org/download/"
    exit 1
}

Write-Host "[1/4] Using conda: $condaExe" -ForegroundColor Cyan

# 2. Create the env (conda-forge, comme les scripts d'env dedies de la serie
#    IIT/ICT : `setup_ict_env.ps1` / `setup_pyphi_env.ps1`).
$envList = & $condaExe env list 2>$null
if ($envList -match "$EnvName\s") {
    Write-Host "[2/4] Conda env '$EnvName' already exists, reusing..." -ForegroundColor Yellow
} else {
    Write-Host "[2/4] Creating conda env '$EnvName' (python=$PythonVersion)..." -ForegroundColor Cyan
    & $condaExe create -y -n $EnvName -c conda-forge --override-channels "python=$PythonVersion" pip ipykernel
}

# 3. Install the series dependencies, pinned on the learning-image lock.
$requirements = Join-Path $PSScriptRoot "..\requirements.txt"
if (-not (Test-Path $requirements)) {
    Write-Host "ERROR: requirements.txt not found at $requirements" -ForegroundColor Red
    exit 1
}
Write-Host "[3/4] Installing pinned dependencies from requirements.txt..." -ForegroundColor Cyan
& $condaExe run -n $EnvName python -m pip install --quiet -r $requirements

# 4. Register Jupyter kernel
Write-Host "[4/4] Registering Jupyter kernel..." -ForegroundColor Cyan
& $condaExe run -n $EnvName python -m ipykernel install --user --name $EnvName --display-name $KernelDisplayName

# Verify
Write-Host ""
Write-Host "=== Verification ===" -ForegroundColor Green

$stack = & $condaExe run -n $EnvName python -c "import sys, semantic_kernel, numpy; print('python', sys.version.split()[0]); print('semantic-kernel', semantic_kernel.__version__); print('numpy', numpy.__version__)" 2>&1
if ($LASTEXITCODE -eq 0) {
    Write-Host "  Stack:" -ForegroundColor Green
    $stack | ForEach-Object { Write-Host "    $_" -ForegroundColor Green }
} else {
    Write-Host "  Stack: IMPORT FAILED" -ForegroundColor Red
    Write-Host "  Error: $stack"
}

# The list comes from the env itself: a base conda has no global `jupyter`.
$kernelList = & $condaExe run -n $EnvName python -m jupyter_client.kernelspecapp list 2>$null
if ($kernelList -match $EnvName) {
    Write-Host "  Kernel '$EnvName': registered" -ForegroundColor Green
} else {
    Write-Host "  Kernel '$EnvName': NOT FOUND" -ForegroundColor Red
}

Write-Host ""
Write-Host "Setup complete. Activate with: conda activate $EnvName" -ForegroundColor Green
Write-Host "Use kernel '$KernelDisplayName' for the ArgumentAnalysis notebooks." -ForegroundColor Green
