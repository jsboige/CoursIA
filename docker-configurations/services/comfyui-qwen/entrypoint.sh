#!/bin/bash
set -e

echo "🚀 Démarrage de l'entrypoint ComfyUI..."

# --- Privilege drop (Docker Desktop Windows bind-mount fix) ---
# The venv is bind-mounted from the Windows host. Docker Desktop maps Windows
# files as root-owned inside the container, so a `user: "1000:1000"` container
# cannot pip-install into venv/lib/.../site-packages (Permission denied -> the
# entrypoint crashes on requirements.txt when new deps must be installed, e.g.
# after a ComfyUI core upgrade). chown does NOT persist across container
# recreates on bind-mounts, so the fix must run on every start.
#
# We run the entrypoint as root (docker-compose has no `user:` directive), fix
# the ownership of /workspace/ComfyUI once, then re-exec as uid 1000 (bonsai)
# via gosu so the server itself never runs as root. (axe-2 #3164)
if [ "$(id -u)" = "0" ]; then
    # Install gosu if missing (python:3.11 base image does not ship it)
    if ! command -v gosu >/dev/null 2>&1; then
        echo "📦 Installation de gosu..."
        apt-get update -qq && apt-get install -y -qq gosu >/dev/null
    fi
    # opencv-python (PuLID / IPAdapter custom nodes) needs libGL.so.1 from
    # libgl1; the python:3.11 base image does not ship it, so `import cv2`
    # fails and every PuLID/IPAdapter node dies. Idempotent: only installs
    # when libGL.so.1 is absent.
    if ! ldconfig -p | grep -q libGL.so.1; then
        echo "📦 Installation de libgl1 (libGL.so.1 pour opencv)..."
        apt-get update -qq && apt-get install -y -qq libgl1 >/dev/null
    fi
    # Ensure uid-1000 user exists (for getpass.getuser() in torch._inductor)
    if ! getent passwd 1000 >/dev/null 2>&1; then
        useradd -u 1000 -o -m -s /bin/sh bonsai || true
    fi
    echo "🔧 Correction des permissions du workspace (chown 1000:1000)..."
    # Scope the chown to directories pip/custom-nodes must write to. Avoids
    # walking the multi-GB models/outputs/cache trees (very slow on bind-mount).
    chown -R 1000:1000 /workspace/ComfyUI/venv /workspace/ComfyUI/custom_nodes 2>/dev/null || true
    # Top-level files/dirs the entrypoint itself touches (login/, .secrets is ro)
    chown 1000:1000 /workspace/ComfyUI 2>/dev/null || true
    exec gosu bonsai bash "$0" "$@"
fi

# --- Below this point we run as uid 1000 (bonsai) ---

# Clonage si nécessaire
if [ ! -f "main.py" ]; then
    echo "📥 Clonage de ComfyUI..."
    if [ -d ".git" ]; then
        echo "🔄 Dépôt git déjà présent, pull..."
        git pull
    else
        echo "✨ Initialisation du dépôt..."
        git init
        git remote add origin https://github.com/comfyanonymous/ComfyUI.git
        git fetch
        git checkout -t origin/master -f
    fi
fi

# Installation venv si nécessaire
if [ ! -f "venv/bin/pip" ]; then
    echo "📦 Création du venv..."
    rm -rf venv 2>/dev/null || true
    python3 -m venv venv --copies
    # Installer pip manuellement si ensurepip n'est pas disponible
    if [ ! -f "venv/bin/pip" ]; then
        echo "📦 Installation manuelle de pip..."
        curl -sS https://bootstrap.pypa.io/get-pip.py | venv/bin/python3
    fi
    venv/bin/pip install torch torchvision torchaudio --extra-index-url https://download.pytorch.org/whl/cu121
fi

# Installation des dépendances (toujours vérifier)
echo "📦 Vérification des dépendances..."
venv/bin/pip install -r requirements.txt
venv/bin/pip install einops

# Compat triton 3.x / gemlite 0.4.x
# gemlite ecrit ses `early_config_prune` sous forme de generateur, alors que
# triton 3.8 consume le retour comme une collection taillee : le noeud Bonsai
# meurt alors sur `TypeError: object of type 'generator' has no len()`.
# Le patch materialise le retour du pruner (une ligne) ; il est idempotent :
# le rejeu sur un venv deja patche ne change rien.
if [ -f "patch_triton_gemlite_compat.py" ] && ls venv/lib/python*/site-packages/triton >/dev/null 2>&1; then
    echo "Patch compat triton/gemlite..."
    venv/bin/python3 patch_triton_gemlite_compat.py --venv "$(pwd)/venv" \
        || echo "Patch triton/gemlite NON applique : voir le message ci-dessus"
fi

# =============================================================================
# CUSTOM NODES INSTALLATION
# =============================================================================
echo "Verification des custom nodes..."

# 1. ComfyUI-Login (Authentification)
if [ "$COMFYUI_LOGIN_ENABLED" = "true" ]; then
    LOGIN_DIR="custom_nodes/ComfyUI-Login"
    if [ ! -d "$LOGIN_DIR" ]; then
        echo "Installation de ComfyUI-Login..."
        git clone https://github.com/liusida/ComfyUI-Login.git "$LOGIN_DIR"
        venv/bin/pip install -r "$LOGIN_DIR/requirements.txt"
    fi

    # Installation explicite des dépendances critiques pour l'auth
    echo "🔒 Installation des dépendances d'authentification..."
    venv/bin/pip install aiohttp_session aiohttp_security bcrypt cryptography

    # Configuration de l'authentification (génération du fichier PASSWORD)
    echo "🔐 Configuration de l'authentification..."
    venv/bin/python3 -c "
import bcrypt
import os
import sys

username = os.environ.get('COMFYUI_USERNAME', 'admin')
# Le chemin doit correspondre à celui attendu par ComfyUI-Login (dans le dossier racine de ComfyUI/login)
password_dir = os.path.join('login')
password_path = os.path.join(password_dir, 'PASSWORD')
secret_token_path = os.path.join('.secrets', 'qwen-api-user.token')

if not os.path.exists(password_dir):
    os.makedirs(password_dir)

hashed = None

# Try to load from mounted secret
if os.path.exists(secret_token_path):
    try:
        with open(secret_token_path, 'rb') as f:
            content = f.read().strip()
            if content:
                hashed = content
                print(f'✅ Token chargé depuis {secret_token_path}')
    except Exception as e:
        print(f'⚠️ Erreur lecture token secret: {e}')

# Fallback to generation from password
if not hashed:
    print('⚠️ Pas de token secret trouvé, génération depuis mot de passe...')
    password = os.environ.get('COMFYUI_PASSWORD', '').encode('utf-8')
    if not password:
        # Si pas de mot de passe, on ne fait rien (laisse ComfyUI sans auth ou avec ancienne config)
        # Mais ici on veut forcer une config si possible
        pass
    
    if password:
        salt = bcrypt.gensalt()
        hashed = bcrypt.hashpw(password, salt)

if hashed:
    with open(password_path, 'wb') as f:
        f.write(hashed + b'\n' + username.encode('utf-8'))
    print(f'✅ Utilisateur {username} configuré')
else:
    print('⚠️ Aucune configuration d\'authentification appliquée')
"
else
    echo "Authentification desactivee (COMFYUI_LOGIN_ENABLED != true)"
fi

# 2. ComfyUI_QwenImageWanBridge (Nodes Qwen optionnels)
WANBRIDGE_DIR="custom_nodes/ComfyUI_QwenImageWanBridge"
if [ ! -d "$WANBRIDGE_DIR" ]; then
    echo "Installation de ComfyUI_QwenImageWanBridge..."
    git clone https://github.com/wanfuzhizun/ComfyUI_QwenImageWanBridge.git "$WANBRIDGE_DIR" || echo "WanBridge: echec clone (optionnel)"
    if [ -d "$WANBRIDGE_DIR" ]; then
        venv/bin/pip install transformers accelerate safetensors sentencepiece
    fi
else
    echo "ComfyUI_QwenImageWanBridge deja present"
fi

# 3. ComfyUI-GGUF (chargeur GGUF, requis par l'edition Qwen-Image-Edit-2511)
GGUF_DIR="custom_nodes/ComfyUI-GGUF"
if [ ! -d "$GGUF_DIR" ]; then
    echo "Installation de ComfyUI-GGUF (optionnel)..."
    git clone https://github.com/city96/ComfyUI-GGUF.git "$GGUF_DIR" || echo "GGUF: echec clone (optionnel)"
    if [ -d "$GGUF_DIR" ]; then
        venv/bin/pip install gguf
    fi
fi

# 4. ComfyUI-nunchaku (Quantification INT4 SVDQuant - Recommande pour VRAM limitee)
# NOTE: Version 1.1.0 requise pour compatibilite avec nunchaku backend 1.0.1
#       Version 1.2.0+ introduit 'use_additional_t_cond' incompatible avec backend 1.0.1
NUNCHAKU_DIR="custom_nodes/ComfyUI-nunchaku"
NUNCHAKU_PLUGIN_VERSION="v1.1.0"
if [ ! -d "$NUNCHAKU_DIR" ]; then
    echo "Installation de ComfyUI-nunchaku ${NUNCHAKU_PLUGIN_VERSION} (INT4 quantization)..."
    git clone --branch ${NUNCHAKU_PLUGIN_VERSION} --depth 1 https://github.com/nunchaku-ai/ComfyUI-nunchaku.git "$NUNCHAKU_DIR" || echo "Nunchaku: echec clone"
    if [ -d "$NUNCHAKU_DIR" ]; then
        echo "Installation du backend nunchaku..."
        # Detecter version PyTorch pour installer le bon wheel pre-compile
        TORCH_VERSION=$(venv/bin/python -c "import torch; print(torch.__version__.split('+')[0])")
        TORCH_MAJOR=$(echo $TORCH_VERSION | cut -d. -f1)
        TORCH_MINOR=$(echo $TORCH_VERSION | cut -d. -f2)
        NUNCHAKU_WHEEL_URL="https://github.com/nunchaku-ai/nunchaku/releases/download/v1.0.1/nunchaku-1.0.1+torch${TORCH_MAJOR}.${TORCH_MINOR}-cp311-cp311-linux_x86_64.whl"

        echo "Installation nunchaku 1.0.1 pour PyTorch ${TORCH_MAJOR}.${TORCH_MINOR}..."
        wget -q -O /tmp/nunchaku.whl "$NUNCHAKU_WHEEL_URL" && \
        venv/bin/pip install /tmp/nunchaku.whl && \
        rm -f /tmp/nunchaku.whl || \
        echo "ATTENTION: Echec installation nunchaku wheel, fonctionnalites INT4 non disponibles"

        # Installer dependances du plugin
        venv/bin/pip install diffusers>=0.35 peft>=0.17
    fi
else
    echo "ComfyUI-nunchaku deja present"
fi

# =============================================================================
# RE-APPLICATION DU PATCH TRITON/GEMLITE (post custom nodes)
# =============================================================================
# Un custom node qui installe lui-meme gemlite/triton-windows via son
# requirements.txt (ex. ComfyUI-Bonsai-4B-2Bit au premier deploiement) peut
# reecrire triton/runtime/autotuner.py APRES le patch du debut de boot et
# l'effacer pour ce boot. Le script etant idempotent, ce second passage ne
# change rien sur un venv sain et retablit le patch sinon.
if [ -f "patch_triton_gemlite_compat.py" ] && ls venv/lib/python*/site-packages/triton >/dev/null 2>&1; then
    echo "Re-verification du patch triton/gemlite (post custom nodes)..."
    venv/bin/python3 patch_triton_gemlite_compat.py --venv "$(pwd)/venv" \
        || echo "Patch triton/gemlite NON applique : voir le message ci-dessus"
fi

# =============================================================================
# DEMARRAGE
# =============================================================================
echo "Demarrage du serveur ComfyUI..."
# --disable-pinned-memory : sans ce drapeau, le buffer epingle vaut 40 % de la
# RAM vue (~12 Go) et porte le RSS au repos a ~16 Go ; le chargement du UNET
# 7,25 Go + CLIP 9,35 Go depasse alors le plafond cgroup de 28 Gio et les
# lectures de poids echouent (HostBuffer.read_file_slice failed, pread ENOMEM).
exec venv/bin/python3 main.py --listen 0.0.0.0 --port 8188 --preview-method auto --use-split-cross-attention --disable-pinned-memory