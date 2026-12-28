#!/usr/bin/env python3
"""
config.py - Configuration partagee pour la stack GenAI

Source unique pour les constantes, chemins, services et configurations
utilisees par toutes les sous-commandes du CLI genai.py.
"""

from pathlib import Path
from typing import Dict, Any

# Chemins
SCRIPT_DIR = Path(__file__).resolve().parent
PROJECT_ROOT = SCRIPT_DIR.parent.parent
DOCKER_CONFIG_DIR = PROJECT_ROOT / "docker-configurations"
SERVICES_DIR = DOCKER_CONFIG_DIR / "services"
SHARED_MODELS_DIR = DOCKER_CONFIG_DIR / "shared" / "models"
GENAI_DIR = PROJECT_ROOT / "MyIA.AI.Notebooks" / "GenAI"
ENV_FILE = GENAI_DIR / ".env"
SECRETS_DIR = PROJECT_ROOT / ".secrets"
WORKFLOWS_DIR = SCRIPT_DIR / "workflows"


def load_env() -> Dict[str, str]:
    """Charge les variables d'environnement depuis le fichier .env GenAI."""
    env_vars = {}
    if ENV_FILE.exists():
        with open(ENV_FILE, 'r', encoding='utf-8') as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith('#') and '=' in line:
                    key, value = line.split('=', 1)
                    env_vars[key.strip()] = value.strip().strip('"').strip("'")
    return env_vars


# --- Services Docker ---
#
# `gpu_id` = index nvidia-smi de la carte reellement visee par le compose du
# service (verifie sur chaque docker-compose.yml de docker-configurations/
# services). Convention #28423 : `CUDA_DEVICE_ORDER=PCI_BUS_ID` fixe l'ordre
# CUDA sur l'ordre nvidia-smi, donc gpu_0 = RTX 3080 Ti (16 Go) et
# gpu_1 = RTX 3090 (24 Go). Sans cette variable, l'ordre CUDA est l'inverse.
#
# Allocation issue de l'arbitrage du 2026-12-21 sur #28423 (choix (a)) :
# comfyui-qwen reste sur la 3090 ; la 3080 Ti porte tts-api, forge-turbo et
# le serveur d'embeddings vLLM.
#
# Exclusivite mesuree : comfyui-qwen (6-8 Go au repos, pic mesure 20 755 Mio
# -- docs/ledgers/14549-tensorsharp-multimodal.md, c.272) et comfyui-video
# (18-20 Go) sont exclusifs sur la 3090 (24 576 Mio). Sur la
# 3080 Ti, forge-turbo (6-10 Go) ne cohabite pas avec le serveur
# d'embeddings : 4 683 Mio libres releves le 2026-12-21, moins que les 6-10 Go
# de Forge -- il faut arreter ce service pour le demarrer.
#
# Les cartouches GPU_CONFLICTS / GPU_ALLOCATION de
# scripts/genai-stack/commands/audio_apis.py sont encore sur l'ancienne
# convention inverse : leur conversion change les jeux de services arretes par
# `audio switch` et touche scripts/genai-stack/tests/test_genai_stack_pure.py,
# donc elle fait l'objet d'une PR de suivi.

SERVICES: Dict[str, Dict[str, Any]] = {
    # --- Services Image (existants) ---
    "comfyui-qwen": {
        "compose_dir": SERVICES_DIR / "comfyui-qwen",
        "container_name": "comfyui-qwen",
        "port": 8188,
        "health_endpoint": "/system_stats",
        "auth_type": "bearer",
        "auth_env_var": "COMFYUI_API_TOKEN",
        "gpu_id": 1,  # RTX 3090 (compose : GPU_PCI_INDEX=1)
        "vram_required": "20GB+",
        "remote_url": "https://qwen-image-edit.myia.io",
    },
    "forge-turbo": {
        "compose_dir": SERVICES_DIR / "forge-turbo",
        "container_name": "forge-turbo",
        "port": 17861,
        "health_endpoint": "/sdapi/v1/options",
        "auth_type": "basic",
        "auth_env_vars": ["FORGE_USER", "FORGE_PASSWORD"],
        "gpu_id": 0,  # RTX 3080 Ti (compose : CUDA_VISIBLE_DEVICES=0)
        "vram_required": "8GB+",
        "remote_url": "https://turbo.stable-diffusion-webui-forge.myia.io",
    },
    "vllm-zimage": {
        "compose_dir": SERVICES_DIR / "vllm-zimage",
        "container_name": "vllm-zimage",
        "port": 8001,
        "health_endpoint": "/health",
        "auth_type": None,
        "gpu_id": 1,  # RTX 3090 (compose : device_ids ['1'])
        "vram_required": "15GB+",
        "remote_url": "https://z-image.myia.io",
        "generation_endpoint": "/v1/images/generations",
    },
    # --- Services Audio (nouveau) ---
    "whisper-webui": {
        "compose_dir": SERVICES_DIR / "whisper-webui",
        "container_name": "whisper-webui",
        "port": 36540,
        "health_endpoint": "/",
        "auth_type": "basic",
        "auth_env_vars": ["WHISPER_USER", "WHISPER_PASSWORD"],
        "gpu_id": 1,  # RTX 3090 (compose : GPU_PCI_INDEX=1)
        "vram_required": "10GB+",
        "remote_url": "https://whisper-webui.myia.io",
    },
    # --- Audio APIs (OpenAI-compatible) ---
    "whisper-api": {
        "compose_dir": SERVICES_DIR / "whisper-api",
        "container_name": "whisper-api",
        "port": 8190,
        "health_endpoint": "/health",
        "auth_type": None,
        "gpu_id": 1,  # RTX 3090 (compose : GPU_PCI_INDEX=1)
        "vram_required": "4GB+",
        "remote_url": "https://whisper-api.myia.io",
    },
    "tts-api": {
        "compose_dir": SERVICES_DIR / "tts-api",
        "container_name": "tts-api",
        "port": 8191,
        "health_endpoint": "/health",
        "auth_type": None,
        "gpu_id": 0,  # RTX 3080 Ti (compose : GPU_PCI_INDEX=0)
        "vram_required": "2GB+",
        "remote_url": "https://tts-api.myia.io",
    },
    "musicgen-api": {
        "compose_dir": SERVICES_DIR / "musicgen-api",
        "container_name": "musicgen-api",
        "port": 8192,
        "health_endpoint": "/health",
        "auth_type": None,
        "gpu_id": 1,  # RTX 3090 (compose : GPU_DEVICE_ID=1)
        "vram_required": "6GB+",
        "remote_url": "https://musicgen-api.myia.io",
    },
    "demucs-api": {
        "compose_dir": SERVICES_DIR / "demucs-api",
        "container_name": "demucs-api",
        "port": 8193,
        "health_endpoint": "/health",
        "auth_type": None,
        "gpu_id": 1,  # RTX 3090 (compose : GPU_PCI_INDEX=1)
        "vram_required": "4GB+",
        "remote_url": "https://demucs-api.myia.io",
    },
    "funasr-api": {
        "compose_dir": SERVICES_DIR / "funasr-api",
        "container_name": "funasr-api",
        "port": 8194,
        "health_endpoint": "/health",
        "auth_type": None,
        "gpu_id": 1,  # RTX 3090 (compose : GPU_DEVICE_ID=1)
        "vram_required": "4GB+",
        "remote_url": "https://stt.myia.io/funasr",
    },
    # --- Services Video (nouveau) ---
    "comfyui-video": {
        "compose_dir": SERVICES_DIR / "comfyui-video",
        "container_name": "comfyui-video",
        "port": 8189,
        "health_endpoint": "/system_stats",
        "auth_type": "bearer",
        "auth_env_var": "COMFYUI_VIDEO_TOKEN",
        "gpu_id": 1,  # RTX 3090 (compose : .env du service, GPU_DEVICE_ID=1)
        "vram_required": "20GB+",
        "remote_url": "https://comfyui-video.myia.io",
    },
}


# --- Constantes ComfyUI ---

COMFYUI_URL = "http://localhost:8188"
FORGE_URL = "http://localhost:17861"
VLLM_ZIMAGE_URL = "http://localhost:8001"
WHISPER_URL = "http://localhost:36540"
WHISPER_REMOTE_URL = "https://whisper-webui.myia.io"
COMFYUI_VIDEO_URL = "http://localhost:8189"

# Nodes Qwen natifs (fournis par ComfyUI core)
EXPECTED_QWEN_NODES = [
    "ModelMergeQwenImage",
    "TextEncodeQwenImageEdit",
    "TextEncodeQwenImageEditPlus",
    "QwenImageDiffsynthControlnet",
]

# Nodes Nunchaku (fournis par ComfyUI-nunchaku plugin)
EXPECTED_NUNCHAKU_NODES = [
    "NunchakuQwenImageDiTLoader",
    "NunchakuLoraLoader",
]

# Nodes natifs ComfyUI requis pour le workflow Qwen Phase 29
REQUIRED_NATIVE_NODES = [
    "VAELoader",
    "CLIPLoader",
    "UNETLoader",
    "ModelSamplingAuraFlow",
    "CFGNorm",
    "ConditioningZeroOut",
    "EmptySD3LatentImage",
    "KSampler",
    "VAEDecode",
    "SaveImage",
]


# --- Mapping notebooks -> services ---

NOTEBOOK_SERVICE_MAP = {
    # --- Image (existant) ---
    "cloud": [
        "GenAIEnv-00-1-Environment-Setup-Python.ipynb",
        "GenAIEnv-00-2-Docker-Services-Management-Python.ipynb",
        "GenAIEnv-00-3-API-Endpoints-Configuration-Python.ipynb",
        "GenAIEnv-00-4-Environment-Validation-Python.ipynb",
        "GenAIEnv-00-5-ComfyUI-Local-Test-Python.ipynb",
        "Image-01-1-Generation-Image-Texte-API-Python.ipynb",
        "Image-01-2-Generation-Image-API-Python.ipynb",
        "Image-01-3-Basic-Image-Operations-Python.ipynb",
    ],
    "forge": [
        "Image-01-4-Generation-Image-Locale-Forge-Python.ipynb",
    ],
    "qwen": [
        "Image-01-5-Edition-Image-Prompt-Python.ipynb",
        "Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb",
    ],
    "zimage": [
        "Image-02-4-Z-Image-Lumina2-Python.ipynb",
    ],
    "multi": [
        "Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb",
        "Image-02-3-Generation-Image-MMDiT-Python.ipynb",
        "Image-03-1-Multi-Model-Comparison-Python.ipynb",
        "Image-03-2-Workflow-Orchestration-Python.ipynb",
        "Image-03-3-Performance-Optimization-Python.ipynb",
    ],
    "apps": [
        "Image-04-1-Educational-Content-Generation-Python.ipynb",
        "Image-04-2-Creative-Workflows-Python.ipynb",
        "Image-04-3-Production-Integration-Python.ipynb",
    ],

    # --- Audio ---
    "audio_api": [
        "Audio-01-1-TTS-Par-API-Intro-Python.ipynb",
        "Audio-01-2-STT-Par-API-Python.ipynb",
        "Audio-03-3-Realtime-Voice-API-Python.ipynb",
    ],
    "audio_local": [
        "Audio-01-3-Basic-Audio-Operations-Python.ipynb",
    ],
    "audio_whisper": [
        "Audio-01-4-STT-Local-GPU-Python.ipynb",
    ],
    "audio_tts_light": [
        "Audio-01-5-TTS-Local-ONNX-Python.ipynb",
    ],
    "audio_tts_heavy": [
        "Audio-02-01-TTS-Expressif-Controle-Emotion-Python.ipynb",
        "Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb",
    ],
    "audio_music": [
        "Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb",
        "Audio-02-04-Separation-Sources-Audio-Python.ipynb",
    ],
    "audio_orchestration": [
        "Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb",
        "Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb",
    ],
    "audio_apps": [
        "Audio-04-01-Educational-Audio-Content-Python.ipynb",
        "Audio-04-02-Transcription-Pipeline-Python.ipynb",
        "Audio-04-03-Music-Composition-Workflow-Python.ipynb",
        "Audio-04-04-Audio-Video-Sync-Python.ipynb",
    ],

    # --- Video ---
    "video_api": [
        "Video-01-2-Comprehension-Video-API-Python.ipynb",
        "Video-04-3-Generation-Video-Cloud-API-Python.ipynb",
    ],
    "video_local": [
        "Video-01-1-Video-Operations-Basics-Python.ipynb",
    ],
    "video_qwenvl": [
        "Video-01-3-Comprehension-Video-Locale-Python.ipynb",
    ],
    "video_enhance": [
        "Video-01-4-Video-Enhancement-Python.ipynb",
    ],
    "video_diffusion_light": [
        "Video-02-2-Generation-Video-Legere-Python.ipynb",
        "Video-02-3-Generation-Video-Multilingue-Python.ipynb",
        "Video-02-4-Image-to-Video-Diffusion-Python.ipynb",
    ],
    "video_diffusion_heavy": [
        "Video-01-5-Generation-Text-to-Video-Intro-Python.ipynb",
        "Video-02-1-Generation-Video-Locale-Python.ipynb",
    ],
    "video_orchestration": [
        "Video-03-1-Multi-Model-Video-Comparison-Python.ipynb",
        "Video-03-2-Video-Workflow-Orchestration-Python.ipynb",
    ],
    "video_comfyui": [
        "Video-03-3-ComfyUI-Video-Workflows-Python.ipynb",
    ],
    "video_apps": [
        "Video-04-1-Educational-Video-Generation-Python.ipynb",
        "Video-04-2-Creative-Video-Workflows-Python.ipynb",
        "Video-04-4-Production-Video-Pipeline-Python.ipynb",
    ],
}

# Groupes de notebooks par serie (meta-groupes)
NOTEBOOK_SERIES = {
    "image": ["cloud", "forge", "qwen", "zimage", "multi", "apps"],
    "audio": ["audio_api", "audio_local", "audio_whisper", "audio_tts_light",
              "audio_tts_heavy", "audio_music", "audio_orchestration", "audio_apps"],
    "video": ["video_api", "video_local", "video_qwenvl", "video_enhance",
              "video_diffusion_light", "video_diffusion_heavy", "video_orchestration",
              "video_comfyui", "video_apps"],
}

# Repertoires de recherche par serie
NOTEBOOK_SEARCH_DIRS = {
    "image": GENAI_DIR / "Image",
    "audio": GENAI_DIR / "Audio",
    "video": GENAI_DIR / "Video",
}


# --- Profils GPU ---

# Convention d'index (#28423) : gpu_0 = RTX 3080 Ti (16 Go), gpu_1 = RTX 3090
# (24 Go), c'est-a-dire l'ordre de nvidia-smi sous CUDA_DEVICE_ORDER=PCI_BUS_ID.
# Les cartes nommees ci-dessous suivent l'arbitrage du 2026-12-21 sur #28423
# (choix (a)) : comfyui-qwen reste sur la 3090 ; la 3080 Ti porte tts-api,
# forge-turbo et le serveur d'embeddings vLLM.
# comfyui-qwen (6-8 Go au repos, pic mesure 20 755 Mio) et comfyui-video
# (18-20 Go) sont exclusifs sur la 3090 : ils ne tiennent pas ensemble dans
# 24 576 Mio.
# Sur la 3080 Ti, forge-turbo (6-10 Go) demarre sur une carte libre : releve du
# 2026-12-21, il ne restait que 4 683 Mio avec le serveur d'embeddings.
GPU_PROFILES: Dict[str, Dict[str, Any]] = {
    "image_default": {
        "description": "Profil par defaut - services Image",
        "services_up": ["comfyui-qwen", "forge-turbo"],
        "services_down": ["comfyui-video"],
        "gpu_0_usage": "forge-turbo (6-10 Go, exige la 3080 Ti libre du serveur d'embeddings) + tts-api (charge a la demande) sur RTX 3080 Ti",
        "gpu_1_usage": "comfyui-qwen (6-8 Go au repos, pic mesure 20 755 Mio) seul sur RTX 3090",
    },
    "audio_api": {
        "description": "Notebooks Audio API-only (pas de GPU local requis)",
        "services_up": [],
        "services_down": [],
        "gpu_0_usage": "inchange",
        "gpu_1_usage": "inchange",
    },
    "audio_local_gpu": {
        "description": "Notebooks Audio avec modeles locaux (RTX 3090 pour kernel)",
        "services_up": [],
        "services_down": ["comfyui-qwen", "whisper-webui", "vllm-zimage", "comfyui-video"],
        "gpu_0_usage": "forge-turbo (6-10 Go) sur RTX 3080 Ti",
        "gpu_1_usage": "kernel notebook (jusqu'a 24 Go) sur RTX 3090",
    },
    "video_comfyui": {
        "description": "Video via ComfyUI avec nodes video (AnimateDiff, HunyuanVideo)",
        "services_up": ["comfyui-video"],
        "services_down": ["comfyui-qwen", "whisper-webui", "vllm-zimage"],
        "gpu_0_usage": "forge-turbo (6-10 Go) ou libre (RTX 3080 Ti)",
        "gpu_1_usage": "comfyui-video (20 Go) sur RTX 3090",
    },
    "video_local_heavy": {
        "description": "Video avec gros modeles locaux (HunyuanVideo 18GB, Qwen-VL 18GB)",
        "services_up": [],
        "services_down": ["comfyui-qwen", "whisper-webui", "vllm-zimage",
                          "comfyui-video", "forge-turbo"],
        "gpu_0_usage": "libre (RTX 3080 Ti disponible si besoin)",
        "gpu_1_usage": "kernel notebook (18-24 Go) sur RTX 3090",
    },
    "video_local_light": {
        "description": "Video avec modeles legers (LTX 8GB, Wan 10GB, SVD 10GB)",
        "services_up": [],
        "services_down": ["comfyui-qwen", "vllm-zimage", "comfyui-video", "forge-turbo"],
        "gpu_0_usage": "kernel notebook (8-10 Go) sur RTX 3080 Ti",
        "gpu_1_usage": "libre ou kernel notebook sur RTX 3090",
    },
    # --- Profils Audio APIs ---
    "audio_api_whisper": {
        "description": "Whisper API only (faster-whisper, 4GB VRAM)",
        "services_up": ["whisper-api"],
        "services_down": ["comfyui-qwen", "comfyui-video", "vllm-zimage", "demucs-api"],
        "gpu_0_usage": "libre",
        "gpu_1_usage": "whisper-api (4-6 Go) sur RTX 3090",
    },
    "audio_api_tts": {
        "description": "TTS API only (Kokoro, 2GB VRAM)",
        "services_up": ["tts-api"],
        "services_down": ["forge-turbo", "musicgen-api"],
        "gpu_0_usage": "tts-api (charge a la demande) sur RTX 3080 Ti",
        "gpu_1_usage": "libre",
    },
    "audio_api_music": {
        "description": "MusicGen API only (6GB VRAM)",
        "services_up": ["musicgen-api"],
        "services_down": ["forge-turbo", "tts-api"],
        "gpu_0_usage": "libre",
        "gpu_1_usage": "musicgen-api (6GB) sur RTX 3090",
    },
    "audio_api_demucs": {
        "description": "Demucs API only (4GB VRAM)",
        "services_up": ["demucs-api"],
        "services_down": ["comfyui-qwen", "comfyui-video", "whisper-api", "vllm-zimage"],
        "gpu_0_usage": "libre",
        "gpu_1_usage": "demucs-api (4 Go) sur RTX 3090",
    },
    "audio_all_apis": {
        "description": "Toutes les APIs Audio (switching GPU 0/1)",
        "services_up": ["whisper-api", "tts-api"],
        "services_down": ["comfyui-qwen", "comfyui-video", "forge-turbo", "vllm-zimage", "musicgen-api", "demucs-api"],
        "gpu_0_usage": "tts-api (charge a la demande) sur RTX 3080 Ti",
        "gpu_1_usage": "whisper-api (4-6 Go) sur RTX 3090",
    },
}

# Mapping groupe de notebooks -> profil GPU recommande
GROUP_GPU_PROFILE = {
    # Image
    "cloud": "image_default",
    "forge": "image_default",
    "qwen": "image_default",
    "zimage": "image_default",
    "multi": "image_default",
    "apps": "image_default",
    # Audio
    "audio_api": "audio_api",
    "audio_local": "audio_api",
    "audio_whisper": "audio_local_gpu",
    "audio_tts_light": "audio_local_gpu",
    "audio_tts_heavy": "audio_local_gpu",
    "audio_music": "audio_local_gpu",
    "audio_orchestration": "audio_local_gpu",
    "audio_apps": "audio_local_gpu",
    # Video
    "video_api": "audio_api",
    "video_local": "audio_api",
    "video_qwenvl": "video_local_heavy",
    "video_enhance": "video_local_light",
    "video_diffusion_light": "video_local_light",
    "video_diffusion_heavy": "video_local_heavy",
    "video_orchestration": "video_local_heavy",
    "video_comfyui": "video_comfyui",
    "video_apps": "video_local_heavy",
}


# --- Batches d'execution Audio/Video ---

EXECUTION_BATCHES = {
    1: {
        "name": "API-only + local sans GPU",
        "profile": "audio_api",
        "groups": ["audio_api", "audio_local", "video_api", "video_local"],
    },
    2: {
        "name": "Audio/Video GPU leger (2-6GB)",
        "profile": "video_local_light",
        "groups": ["audio_tts_light", "audio_music", "video_enhance"],
    },
    3: {
        "name": "Audio GPU moyen (8-10GB)",
        "profile": "audio_local_gpu",
        "groups": ["audio_whisper", "audio_tts_heavy"],
    },
    4: {
        "name": "Audio orchestration/apps (12-14GB)",
        "profile": "audio_local_gpu",
        "groups": ["audio_orchestration", "audio_apps"],
    },
    5: {
        "name": "Video GPU leger/moyen (8-12GB)",
        "profile": "video_local_light",
        "groups": ["video_diffusion_light"],
    },
    6: {
        "name": "Video GPU lourd (18-24GB, RTX 3090 exclusive)",
        "profile": "video_local_heavy",
        "groups": ["video_qwenvl", "video_diffusion_heavy"],
    },
    7: {
        "name": "Video ComfyUI (nodes video)",
        "profile": "video_comfyui",
        "groups": ["video_comfyui"],
    },
    8: {
        "name": "Video orchestration/apps (sequentiel)",
        "profile": "video_local_heavy",
        "groups": ["video_orchestration", "video_apps"],
    },
}


# --- Configurations modeles ---

MODEL_CONFIGS = {
    "nunchaku": {
        "unet": "svdq-int4_r128-qwen-image-edit-lightningv1.0-4steps.safetensors",
        "clip": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
        "vae": "qwen_image_vae.safetensors",
        "vram_required_mb": 4000,
        "steps": 4,
        "cfg": 1.0,
        "workflow": "workflow_qwen_nunchaku_t2i.json",
    },
    "qwen": {
        "unet": "qwen-image-edit-2511-Q4_K_M.gguf",
        "clip": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
        "vae": "qwen_image_vae.safetensors",
        "lora": "Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors",
        "vram_required_mb": 13100,
        "steps": 4,
        "cfg": 1.0,
        "workflow": "workflow_qwen_edit_2511.json",
    },
    "qwen_fp8": {
        "unet": "qwen_image_edit_2509_fp8_e4m3fn.safetensors",
        "clip": "qwen_2.5_vl_7b_fp8_scaled.safetensors",
        "vae": "qwen_image_vae.safetensors",
        "vram_required_mb": 29000,
        "steps": 20,
        "cfg": 1.0,
        "workflow": "workflow_qwen_native_t2i.json",
    },
    "zimage": {
        "checkpoint": "Lumina-Next-SFT",
        "unet": "z_image_turbo-Q5_K_M.gguf",
        "vae": "sdxl_vae.safetensors",
        "vram_required_mb": 10000,
    },
}
