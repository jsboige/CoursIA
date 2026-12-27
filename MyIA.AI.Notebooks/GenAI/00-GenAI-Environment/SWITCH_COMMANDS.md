# GenAI - Commandes de Switch Rapide pour le Cours

## État des Services (actuel)

```
forge-turbo    : UP   (GPU 0 - RTX 3080 Ti, port 17861)
comfyui-qwen   : DOWN (GPU 1 - RTX 3090, port 8188)
comfyui-video  : DOWN (GPU 1 - RTX 3090, port 8189)
```

> **Convention GPU** (arbitrage du 2026-12-21, #28423) : `GPU 0` = RTX 3080 Ti (16 Go), `GPU 1` = RTX 3090 (24 Go) ; l'ordre CUDA est figé par `CUDA_DEVICE_ORDER=PCI_BUS_ID`, donc les deux cartes ne sont pas interverties.
> `comfyui-qwen` et `comfyui-video` partagent la 3090 : ils sont **exclusifs** et ne peuvent pas tourner ensemble (6-8 Go au repos pour l'un, 18-20 Go pour l'autre, sur 24 576 Mio).
> `forge-turbo` occupe la 3080 Ti (6-10 Go) : il faut arrêter le serveur d'embeddings pour le démarrer (4 683 Mio libres relevés le 2026-12-21).

## Commandes Rapides

### Vérifier l'état
```bash
python scripts/genai-stack/genai.py docker status
python scripts/genai-stack/genai.py gpu
```

### Profils GPU par Série

#### Série Image (01-1 à 04-3)
```bash
# Démarrer les services Image
# comfyui-qwen sur la 3090 (GPU 1), forge-turbo sur la 3080 Ti (GPU 0) :
# ils peuvent tourner ensemble, mais forge exige la 3080 Ti libre
# (arrêter le serveur d'embeddings).
python scripts/genai-stack/genai.py docker start comfyui-qwen forge-turbo

# Vérifier
python scripts/genai-stack/genai.py docker status
```

#### Série Audio - API Only (01-1, 01-2, 01-3, 03-3)
```bash
# Pas de GPU requis, services inchangés
# Les notebooks utilisent OpenAI API
```

#### Série Audio - GPU Local (01-4, 01-5, 02-1 à 02-4)
```bash
# Libérer GPU 0 (RTX 3080 Ti) pour les kernels
python scripts/genai-stack/genai.py docker stop forge-turbo tts-api

# Libérer GPU 1 (RTX 3090) : comfyui-qwen et comfyui-video s'y trouvent
python scripts/genai-stack/genai.py docker stop comfyui-qwen comfyui-video
```

#### Série Video - API Only (01-1, 01-2, 04-3)
```bash
# Pas de GPU requis
# Les notebooks utilisent OpenAI API
```

#### Série Video - GPU Léger (01-4, 02-2, 02-3, 02-4)
```bash
# Libérer GPU 0 (3080 Ti) et GPU 1 (3090)
python scripts/genai-stack/genai.py docker stop forge-turbo tts-api
python scripts/genai-stack/genai.py docker stop comfyui-qwen comfyui-video

# LTX, Wan, SVD fonctionnent sur RTX 3080 Ti (8-10GB)
```

#### Série Video - GPU Lourd (01-3, 01-5, 02-1)
```bash
# Arrêter TOUS les services
python scripts/genai-stack/genai.py docker stop all

# HunyuanVideo, Qwen-VL, AnimateDiff nécessitent 18-24GB (RTX 3090, GPU 1)
```

#### Série Video - ComfyUI (03-3)
```bash
# Démarrer ComfyUI Video (GPU 1 - RTX 3090)
python scripts/genai-stack/genai.py docker start comfyui-video

# Arrêter comfyui-qwen : il partage la 3090, les deux sont exclusifs
python scripts/genai-stack/genai.py docker stop comfyui-qwen
```

## Matrice de Compatibilité GPU

| Série/Notebook | GPU 0 (3080 Ti 16 Go) | GPU 1 (3090 24 Go) | Services requis |
|----------------|----------------------|-------------------|-----------------|
| Image API      | -                    | -                 | Aucun           |
| Image ComfyUI  | forge-turbo          | comfyui-qwen      | comfyui-qwen    |
| Audio API      | -                    | -                 | Aucun           |
| Audio GPU      | kernel (10 Go)       | -                 | Aucun           |
| Video API      | -                    | -                 | Aucun           |
| Video Léger    | kernel (8-10 Go)     | -                 | Aucun           |
| Video Lourd    | -                    | kernel (18-24 Go) | Aucun           |
| Video ComfyUI  | -                    | comfyui-video     | comfyui-video   |

Les services API audio (whisper-api, demucs-api, musicgen-api, funasr-api) et
whisper-webui sont sur la 3090 ; tts-api est sur la 3080 Ti.

## En Cas de Problème

### Reset complet
```bash
python scripts/genai-stack/genai.py docker stop all
python scripts/genai-stack/genai.py gpu
# Vérifier que VRAM est libérée
```

### Redémarrer un service
```bash
python scripts/genai-stack/genai.py docker restart forge-turbo
```

### Vérifier les logs
```bash
docker logs forge-turbo --tail 50
docker logs comfyui-qwen --tail 50
docker logs comfyui-video --tail 50
```

## Dépendances Manquantes (à installer si besoin)

```bash
# Audio
pip install kokoro-onnx       # 01-5 Kokoro TTS
pip install audiocraft        # 02-3 MusicGen
pip install chatterbox-tts    # 02-1 Chatterbox
pip install TTS               # 02-2 XTTS
pip install demucs            # 02-4 Demucs

# Video
pip install moviepy           # 04-4 Audio-Video Sync
pip install realesrgan        # 01-4 ESRGAN (optionnel, fallback OK)

# System
# ffmpeg requis pour pydub/moviepy
```
