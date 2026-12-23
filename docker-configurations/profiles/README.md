# Profils de Deploiement GenAI

Ce répertoire définit les profils de déploiement pour la stack GenAI.

## Contrainte Materielle

La machine dispose de deux GPUs avec des contraintes mémoire:

| GPU Index (nvidia-smi) | Modèle | VRAM | Usage Recommandé |
|-------------------------|--------|------|------------------|
| 0 | RTX 3080 Ti Laptop | 16 GB | Forge SD XL Turbo (carte libre), TTS API, serveur d'embeddings vLLM |
| 1 | RTX 3090 | 24 GB | ComfyUI Qwen, ComfyUI Video, vLLM Z-Image, Whisper, Demucs, TTS lourds |

**Convention d'index (#28423)** : les composes du banc fixent `CUDA_DEVICE_ORDER=PCI_BUS_ID`, donc l'index CUDA est celui de `nvidia-smi` (0 = RTX 3080 Ti, 1 = RTX 3090). Sans cette variable, l'ordre par défaut de CUDA est l'inverse : un masque `0` désigne alors la 3090. Toute déclaration GPU porte la variable avec son masque converti.

## Services Disponibles

| Service | Port | GPU | VRAM | Description |
|---------|------|-----|------|-------------|
| comfyui-qwen | 8188 | RTX 3090 | 20GB+ | Édition d'images Qwen-Image-Edit |
| forge-turbo | 17861 | RTX 3080 Ti | 8GB+ | Génération SDXL Turbo |
| vllm-zimage | 8001 | RTX 3090 | 15GB+ | Text-to-image Lumina/Z-Image |
| whisper-webui | 36540 | RTX 3090 | 10GB+ | Transcription Whisper (Gradio) |
| comfyui-video | 8189 | RTX 3090 | 20GB+ | Génération video (AnimateDiff) |

Les cartes sont celles de la décision #28423 §2, revues par l'arbitrage du 2026-12-21 (choix (a)) : `comfyui-qwen` reste sur la RTX 3090, la 3080 Ti accueille `forge-turbo`, `tts-api` et le serveur d'embeddings. `vllm-zimage` cible aussi la RTX 3090 : son compose fixe `CUDA_VISIBLE_DEVICES=${CUDA_VISIBLE_DEVICES:-1}`, `device_ids: ['1']` et le label `rtx-3090`. Le profil `image_default` ne démarre pas `vllm-zimage`; son lancement avec `comfyui-qwen` doit tenir compte de leurs besoins VRAM cumulés (15 Go+ et un pic mesuré de 20 755 Mio pour `comfyui-qwen`). `forge-turbo` vise la 3080 Ti : son compose épingle `CUDA_VISIBLE_DEVICES=0`, `device_ids: ['0']` et `CUDA_DEVICE_ORDER=PCI_BUS_ID`.

## Profils GPU

Gestion via CLI: `python scripts/genai-stack/genai.py gpu profile <action>`

### 1. `image_default` - Services Image (par défaut)

**Démarrer**: comfyui-qwen, forge-turbo
**Arrêter**: comfyui-video
**GPU 0 (RTX 3080 Ti)**: forge-turbo (6-10 Go, à démarrer sur une carte libre : le serveur d'embeddings occupe la majeure partie — 4 683 Mio libres relevés le 2026-12-21), tts-api (2 Go, charge à la demande)
**GPU 1 (RTX 3090)**: comfyui-qwen (6-8 Go au repos, pic mesuré 20 755 Mio) — seul sur la carte

`comfyui-qwen` et `comfyui-video` sont **exclusifs** sur la 3090 : le pic mesuré de `comfyui-qwen` (20 755 Mio) et les 18-20 Go de `comfyui-video` ne tiennent pas ensemble dans 24 576 Mio. `comfyui-qwen` et `forge-turbo` sont sur deux cartes différentes : ils peuvent donc **générer en même temps** (Qwen culmine à 20 755 Mio sur la 3090, Forge occupe la 3080 Ti), mais `forge-turbo` exige la 3080 Ti libre du serveur d'embeddings.

```bash
python scripts/genai-stack/genai.py gpu profile apply image_default
```

### 2. `audio_api` - Audio API-only

Aucun changement de services. Notebooks utilisant uniquement les APIs cloud (OpenAI TTS/STT).

```bash
python scripts/genai-stack/genai.py gpu profile apply audio_api
```

### 3. `audio_local_gpu` - Audio modeles locaux

**Arreter**: comfyui-qwen, whisper-webui, vllm-zimage, comfyui-video
**GPU 0 (RTX 3080 Ti)**: forge-turbo (6-10 Go, reste actif)
**GPU 1 (RTX 3090)**: Kernel notebook (jusqu'a 24 Go)

```bash
python scripts/genai-stack/genai.py gpu profile apply audio_local_gpu
```

Utilise pour: Whisper local, Chatterbox TTS, XTTS, MusicGen, Demucs.

### 4. `video_comfyui` - Video via ComfyUI

**Demarrer**: comfyui-video
**Arreter**: comfyui-qwen, whisper-webui, vllm-zimage
**GPU 0 (RTX 3080 Ti)**: forge-turbo (6-10 Go) ou Libre
**GPU 1 (RTX 3090)**: comfyui-video (20 Go)

```bash
python scripts/genai-stack/genai.py gpu profile apply video_comfyui
```

Utilise pour: AnimateDiff, HunyuanVideo via nodes ComfyUI.

### 5. `video_local_heavy` - Video gros modeles

**Arreter**: TOUS les services (comfyui-qwen, whisper-webui, vllm-zimage, comfyui-video, forge-turbo)
**GPU 0 (RTX 3080 Ti)**: Libre
**GPU 1 (RTX 3090)**: Kernel notebook (18-24 Go)

```bash
python scripts/genai-stack/genai.py gpu profile apply video_local_heavy
```

Utilise pour: HunyuanVideo (18GB), Qwen-VL (18GB), orchestration video.

### 6. `video_local_light` - Video modeles legers

**Arreter**: comfyui-qwen, vllm-zimage, comfyui-video, forge-turbo
**GPU 0 (RTX 3080 Ti)**: Kernel notebook (8-10 Go)
**GPU 1 (RTX 3090)**: Libre ou kernel

```bash
python scripts/genai-stack/genai.py gpu profile apply video_local_light
```

Utilise pour: LTX-Video (8GB), Wan 2.1 (10GB), SVD (10GB), ESRGAN (4GB).

## Batches d'Execution

Execution sequentielle des notebooks Audio/Video organisee en batches:

| Batch | Profil GPU | Notebooks | Description |
|-------|-----------|-----------|-------------|
| 1 | audio_api | 7 | API-only + local sans GPU |
| 2 | video_local_light | 3 | Audio/Video GPU leger (2-6GB) |
| 3 | audio_local_gpu | 2 | Audio GPU moyen (8-10GB) |
| 4 | audio_local_gpu | 6 | Audio orchestration/apps |
| 5 | video_local_light | 3 | Video GPU leger/moyen (8-12GB) |
| 6 | video_local_heavy | 3 | Video GPU lourd (18-24GB) |
| 7 | video_comfyui | 1 | Video ComfyUI nodes |
| 8 | video_local_heavy | 7 | Video orchestration/apps |

```bash
# Executer un batch specifique
python scripts/genai-stack/genai.py notebooks --batch 1

# Executer un groupe
python scripts/genai-stack/genai.py notebooks --group audio_api

# Executer une serie complete
python scripts/genai-stack/genai.py notebooks --series audio
```

## Estimation VRAM par Modele

### Image

| Modele | VRAM Min | GPU Cible |
|--------|----------|-----------|
| Qwen-Image-Edit-2509-FP8 (génération) | 12 GB | RTX 3090 |
| Z-Image Turbo (Lumina-Next) | 6 GB | RTX 3090 |
| SDXL Turbo | 6 GB | RTX 3080 Ti |

### Audio

| Modele | VRAM Min | GPU Cible |
|--------|----------|-----------|
| Whisper large-v3-turbo | 10 GB | RTX 3090 |
| Chatterbox TTS | 8 GB | RTX 3090 |
| XTTS v2 | 6 GB | RTX 3080 Ti |
| MusicGen medium | 10 GB | RTX 3090 |
| Demucs v4 | 4 GB | RTX 3090 |
| Kokoro TTS | 2 GB | RTX 3080 Ti |

### Video

| Modele | VRAM Min | GPU Cible |
|--------|----------|-----------|
| HunyuanVideo (INT8) | 18 GB | RTX 3090 |
| Qwen2.5-VL (video) | 18 GB | RTX 3090 |
| AnimateDiff | 12 GB | RTX 3090 |
| SVD (Stable Video Diffusion) | 10 GB | RTX 3090 |
| Wan 2.1/2.2 (INT8) | 10 GB | RTX 3090 |
| LTX-Video | 8 GB | RTX 3080 Ti |
| Real-ESRGAN/RIFE | 4 GB | RTX 3080 Ti |

## Commandes Utiles

```bash
# Status complet des services
python scripts/genai-stack/genai.py docker status

# Lister les profils GPU
python scripts/genai-stack/genai.py gpu profile list

# Detecter le profil actuel
python scripts/genai-stack/genai.py gpu profile current

# Verifier la VRAM disponible
python scripts/genai-stack/genai.py gpu

# Verifier si un modele tient (ex: 18000 MiB)
python scripts/genai-stack/genai.py gpu check-fit 18000 --gpu 1

# Appliquer automatiquement le profil pour un groupe
python scripts/genai-stack/genai.py gpu schedule video_diffusion_heavy

# Validation syntaxe notebooks Audio
python scripts/genai-stack/genai.py validate --notebooks --series audio

# Validation syntaxe notebooks Video
python scripts/genai-stack/genai.py validate --notebooks --series video
```

## Bonnes Pratiques

1. **Toujours verifier la VRAM** avant d'appliquer un profil
2. **Utiliser les profils GPU** pour gerer les services automatiquement
3. **Executer par batch** pour les notebooks Audio/Video
4. **Monitorer avec nvidia-smi** pendant l'utilisation intensive
5. **Whisper-WebUI et ComfyUI Qwen visent la meme carte** (GPU 1, la RTX 3090) : ils ne tournent pas en meme temps (10 Go+ et un pic de 20 755 Mio pour 24 576 Mio disponibles)

---

**Derniere mise a jour**: 2026-11-27
**Version**: 2.0.0
