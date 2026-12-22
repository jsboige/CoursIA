#!/bin/bash
# Prepare le venv ~/.python3-wsl-venv et ses dependances pour les carnets qui
# declarent le noyau Jupyter `python3-wsl`.
#
# Usage: bash setup_wsl_python.sh
#
# Hors WSL (Linux ou macOS), le script enregistre lui-meme le noyau
# `python3-wsl` pour l'utilisateur courant : les carnets declarent ce nom, qui
# doit donc exister sous ce nom sur tous les systemes. Le noyau `python3`
# n'est pas modifie. Sous WSL, aucun noyau n'est enregistre : la declaration
# se fait cote Windows et reste a faire (voir le message final).

set -e

echo "=== Configuration Python 3 (WSL) pour notebooks Lean ==="

# 1. Verifier que le venv existe
VENV_PATH="$HOME/.python3-wsl-venv"
if [ ! -d "$VENV_PATH" ]; then
    echo "Creation du venv: $VENV_PATH"
    python3 -m venv "$VENV_PATH"
fi

# 2. Activer le venv
source "$VENV_PATH/bin/activate"

# 3. Installer les dependances
echo "Installation des dependances Python..."
pip install --quiet --upgrade pip

# Dependances de base pour LLM
# ipykernel : exige par le kernel python3-wsl ET par validate_lean_setup.py
# (check "Packages dans venv" : import ipykernel) — sans lui le kernelspec
# pose sur ~/.python3-wsl-venv meurt au demarrage (ModuleNotFoundError).
pip install --quiet python-dotenv openai anthropic matplotlib ipykernel

# Semantic Kernel pour orchestration multi-agents (Lean-8)
echo "Installation de Semantic Kernel..."
pip install --quiet semantic-kernel

# 4. Verifier les installations
echo ""
echo "=== Verification ==="
python3 -c "import importlib.metadata as meta; print(f'- python-dotenv {meta.version(\"python-dotenv\")}')"
python3 -c "import importlib.metadata as meta; print(f'- openai {meta.version(\"openai\")}')"
python3 -c "import importlib.metadata as meta; print(f'- anthropic {meta.version(\"anthropic\")}')"
python3 -c "import importlib.metadata as meta; print(f'- matplotlib {meta.version(\"matplotlib\")}')"
python3 -c "import importlib.metadata as meta; print(f'- semantic-kernel {meta.version(\"semantic-kernel\")}')"

# 5. Hors WSL : enregistrer le noyau Jupyter `python3-wsl` sur le python du venv
IS_WSL=0
if grep -qiE 'microsoft|wsl' /proc/version 2>/dev/null; then
    IS_WSL=1
fi
if [ "$IS_WSL" -eq 0 ]; then
    echo ""
    echo "Plateforme native (hors WSL) : enregistrement du noyau python3-wsl..."
    "$VENV_PATH/bin/python3" -m ipykernel install --user --name python3-wsl \
        --display-name "Python 3 (python3-wsl)"
fi

echo ""
echo "=== Configuration terminee ==="
if [ "$IS_WSL" -eq 1 ]; then
    echo "Le venv est pret, mais aucun noyau Jupyter n'a ete enregistre."
    echo "Il reste une etape cote Windows : declarer le noyau python3-wsl dans"
    echo "  %APPDATA%\\jupyter\\kernels\\python3-wsl\\kernel.json"
    echo "Ce noyau doit lancer $VENV_PATH/bin/python3 par wsl.exe et traduire"
    echo "le chemin Windows du fichier de connexion en chemin /mnt/..."
    echo "Aucun script du depot ne cree ce fichier."
else
    echo "Le noyau python3-wsl est enregistre pour l'utilisateur courant."
    echo "Ce script n'installe pas les outils que certains carnets demandent en plus :"
    echo "lean-interact, lean-dojo, SWI-Prolog, moteurs ILP, cles API."
fi
