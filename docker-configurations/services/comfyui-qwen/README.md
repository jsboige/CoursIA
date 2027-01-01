# ComfyUI + Qwen Image-Edit Docker Configuration

Configuration Docker pour ComfyUI avec Qwen-Image-Edit-2511 (édition d'images) et Qwen-Image-Edit-2509 FP8 (génération texte→image des carnets). La carte se choisit par `GPU_PCI_INDEX` ; sa valeur par défaut est la RTX 3090 (GPU 1 du banc, index `nvidia-smi`) — décision d'arbitrage du 2026-12-21 sur #28423, choix (a).

## Architecture

```text
GPU 0 (RTX 3080 Ti 16GB): tts-api, serveur d'embeddings
GPU 1 (RTX 3090 24GB):    ComfyUI + Qwen Image-Edit (port 8188), comfyui-video, whisper-webui, whisper-api, demucs-api, tts-*, Forge
```

**Exclusivité sur la 3090.** `comfyui-video` (18-20 Go) et `comfyui-qwen` (6-8 Go au repos) ne tiennent pas ensemble dans 24 576 Mio : les deux services sont **exclusifs** l'un de l'autre sur la 3090. La levée du 2026-11-24 valait parce qu'ils étaient sur deux cartes différentes ; l'arbitrage du 2026-12-21 les a réunis sur la 3090 et l'exclusivité redevient effective.

### Mapping GPU

Le banc suit une seule convention (#28423) : `CUDA_DEVICE_ORDER=PCI_BUS_ID`, donc
l'index CUDA est celui de `nvidia-smi` — GPU0 = RTX 3080 Ti (16 Go),
GPU1 = RTX 3090 (24 Go).

```text
GPU 0 (nvidia-smi) = PyTorch GPU 0 = RTX 3080 Ti 16GB  <- tts-api, serveur d'embeddings
GPU 1 (nvidia-smi) = PyTorch GPU 1 = RTX 3090 24GB  <- utilisé par ComfyUI
```

Sans `CUDA_DEVICE_ORDER=PCI_BUS_ID`, l'index CUDA est l'inverse de `nvidia-smi`
sur ce banc : un masque `0` désignerait la 3090. Le compose fixe cet ordre et
dérive `device_ids`, `CUDA_VISIBLE_DEVICES` et `NVIDIA_VISIBLE_DEVICES` de
`GPU_PCI_INDEX` (défaut `1`).

## Prérequis

### 1. Workspace ComfyUI

Le workspace est le dossier `workspace/`, à côté de ce fichier (variable `COMFYUI_WORKSPACE_PATH`). Le conteneur y clone ComfyUI et y crée le venv au premier démarrage.

```text
workspace/
├── venv/                              # Virtual environment Python
├── models/                            # Monté depuis ../../shared/models
│   ├── diffusion_models/              # Édition 2511 (GGUF), génération 2509
│   ├── loras/                         # LoRA Lightning 4 étapes
│   ├── text_encoders/                 # Qwen2.5-VL 7B
│   └── vae/                           # VAE Qwen-Image, 16 canaux
├── custom_nodes/
│   ├── ComfyUI-GGUF/                  # Chargeur UnetLoaderGGUF
│   └── ComfyUI_QwenImageWanBridge/    # Custom node Qwen
└── main.py                            # Point d'entrée ComfyUI

**Note**: Avec la nouvelle structure, les modèles sont maintenant partagés via `../shared/models/`
```

### 2. Modèle Qwen Image-Edit

| Rôle | Fichier | Dossier sous `models/` | Taille |
|---|---|---|---|
| Édition | `qwen-image-edit-2511-Q4_K_M.gguf` | `diffusion_models/` | 12,34 Gio |
| LoRA 4 étapes | `Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors` | `loras/` | 0,79 Gio |
| Encodeur, commun | `qwen_2.5_vl_7b_fp8_scaled.safetensors` | `text_encoders/` | 8,74 Gio |
| VAE, commun | `qwen_image_vae.safetensors` | `vae/` | 0,24 Gio |
| Génération des carnets | `qwen_image_edit_2509_fp8_e4m3fn.safetensors` | `diffusion_models/` | 19,03 Gio |

Depuis la racine du dépôt :

```bash
python scripts/genai-stack/genai.py models download-qwen-edit-2511   # édition : quatre premiers fichiers
python scripts/genai-stack/genai.py models download-qwen             # génération : 2509, encodeur et VAE
```

Graphe, réglages et différences entre les deux usages : [genai-services.md](../../../docs/genai/genai-services.md#architecture-dédition-qwen-image-edit-2511).

### 3. Modèle Z-Image Turbo (Lumina-Next)

- **Nom**: Z-Image-Turbo (Architecture Lumina-Next-SFT)
- **Format**: Safetensors (Diffusers native)
- **Taille**: ~2.5GB (Modèle principal) + ~2.5GB (Text Encoder)
- **Emplacement**:
  - UNet/Transformer : `models/diffusers/z_image_turbo/` (ou structure Diffusers standard)
  - Text Encoder : `models/clip/gemma-2-2b-it.safetensors` (Gemma 2 2B)
- **Architecture**: Utilise un wrapper Diffusers spécialisé pour ComfyUI.

### 4. Custom Nodes

#### A. Qwen Image-Edit (Principal)
- **Nom**: ComfyUI_QwenImageWanBridge
- **Repository**: https://github.com/wanfuzhizun/ComfyUI_QwenImageWanBridge
- **Emplacement**: `custom_nodes/ComfyUI_QwenImageWanBridge/`

#### B. Z-Image Turbo (Nouveau - Phase 39)
- **Nom**: ComfyUI-Lumina-Next-SFT-DiffusersWrapper
- **Repository**: (Interne/Adapté) Wrapper autour de `diffusers`
- **Emplacement**: `custom_nodes/ComfyUI-Lumina-Next-SFT-DiffusersWrapper/`
- **Usage**: Support natif et optimisé de l'architecture Lumina-Next via la librairie Diffusers.

### 5. Docker avec GPU Support

```bash
# Vérifier support GPU Docker
docker run --rm --gpus all nvidia/cuda:12.4.0-base-ubuntu22.04 nvidia-smi
```

## Configuration

### 1. Copier .env.example vers .env

```bash
cp .env.example .env
```

### 2. Ajuster les variables dans .env

```bash
# GPU Configuration
# Index nvidia-smi sous CUDA_DEVICE_ORDER=PCI_BUS_ID : 0 = RTX 3080 Ti, 1 = RTX 3090 (cible).
# Le compose en derive device_ids, CUDA_VISIBLE_DEVICES et NVIDIA_VISIBLE_DEVICES.
GPU_PCI_INDEX=1

# Port ComfyUI
COMFYUI_PORT=8188

# Workspace ComfyUI
COMFYUI_WORKSPACE_PATH=./workspace

# Timezone
TZ=Europe/Paris
```

## Utilisation

### Démarrer le container

```bash
# Depuis le répertoire docker-configurations/services/comfyui-qwen/
docker-compose up -d
```

### Suivre les logs

```bash
docker-compose logs -f
```

### Logs au démarrage (normal)

```
=== ComfyUI + Qwen Image-Edit Container ===
Installing system dependencies...
Checking workspace...
Activating virtual environment...
Verifying PyTorch and CUDA...
PyTorch: 2.6.0+cu124
CUDA: True
GPU: NVIDIA GeForce RTX 3090
Verifying Qwen model...
Qwen model found: models/checkpoints/Qwen-Image-Edit-2509-FP8
Verifying custom node...
Qwen custom node found: custom_nodes/ComfyUI_QwenImageWanBridge
=== Starting ComfyUI on port 8188 ===
GPU: RTX 3090 (GPU_PCI_INDEX=1, CUDA_DEVICE_ORDER=PCI_BUS_ID)
URL: http://localhost:8188
======================================
Total VRAM 24576 MB, total RAM 31943 MB
To see the GUI go to: http://0.0.0.0:8188
```

### Accéder à ComfyUI

```bash
# Navigateur
http://localhost:8188

# Ou depuis PowerShell
Start-Process "http://localhost:8188"
```

### Arrêter le container

```bash
docker-compose down
```

### Redémarrer le container

```bash
docker-compose restart
```

## Monitoring

### Vérifier le statut

```bash
docker-compose ps
```

### Vérifier l'utilisation GPU

```bash
# Depuis Windows
nvidia-smi

# Depuis le container
docker exec comfyui-qwen nvidia-smi
```

### Health Check

Le container expose un endpoint de health check:

```bash
curl http://localhost:8188/system_stats
```

## Dépannage

### Le container ne démarre pas

1. **Vérifier que le venv existe** (depuis ce répertoire) :
```bash
ls -la workspace/venv
```

2. **Vérifier que le modèle Qwen est présent**:
```bash
ls -la ../../shared/models/diffusion_models/
```

3. **Vérifier les logs Docker**:
```bash
docker-compose logs
```

### GPU non détectée

1. **Vérifier le mapping GPU**:
```bash
docker exec comfyui-qwen nvidia-smi
# Attendu sous la convention #28423 : CUDA_DEVICE_ORDER=PCI_BUS_ID, CUDA_VISIBLE_DEVICES=1
docker exec comfyui-qwen printenv | grep -E 'CUDA_DEVICE_ORDER|CUDA_VISIBLE_DEVICES'
```

2. **Vérifier PyTorch**:
```bash
docker exec comfyui-qwen bash -c "source venv/bin/activate && python3 -c 'import torch; print(torch.cuda.is_available(), torch.cuda.get_device_name(0))'"
```

### Port 8188 déjà utilisé

Changer le port dans `.env`:
```bash
COMFYUI_PORT=8189  # Ou autre port disponible
```

Puis redémarrer:
```bash
docker-compose down && docker-compose up -d
```

### Modifier la configuration

Après modification du `.env`:
```bash
docker-compose down
docker-compose up -d
```

## Performance

### Métriques typiques

- **Temps démarrage**: ~10-15 secondes
- **VRAM idle**: ~1GB / 24GB (4%)
- **VRAM avec modèle chargé**: ~8-12GB / 24GB
- **RAM utilisée**: ~4-6GB

### Optimisations

Le container est configuré avec:
- `--use-split-cross-attention`: Réduit l'utilisation VRAM
- `--preview-method auto`: Optimise les previews
- Lazy loading: Modèles chargés à la demande

## Intégration Reverse Proxy

Pour exposer ComfyUI via IIS avec HTTPS:

1. **Créer site IIS** `qwen-image-edit.myia.io`
2. **Configurer reverse proxy** vers `http://localhost:8188`
3. **Ajouter certificat SSL** `*.myia.io`

Voir documentation Phase 11 pour détails.

## Workflows Qwen Image-Edit

### Fonctionnalités supportées

- **Image Generation**: Génération d'images depuis texte
- **Image-to-Image**: Transformation d'images existantes
- **Multi-image Editing**: Édition de 1-3 images simultanément
- **Pose Transfer**: Transfert de pose entre images
- **Style Transfer**: Application de styles

### Exemples de workflows

Voir `../../archive/2025-11-26/comfyui-workflows/` pour exemples de workflows Qwen.

## Maintenance

### Backup Configuration

```bash
# Backup du workspace (sans modèles ni identifiants), depuis ce répertoire
tar -czf ~/comfyui-backup.tar.gz \
  --exclude='workspace/models' \
  --exclude='workspace/venv' \
  --exclude='workspace/login' \
  --exclude='workspace/.secrets' \
  workspace
```

### Mise à jour ComfyUI

Les deux mises à jour ci-dessous demandent un premier démarrage du conteneur : avant lui, `workspace/` n'a pas de `.git` et `git` agirait sur le dépôt CoursIA. Sous Linux, les fichiers clonés appartiennent à l'uid 1000.

```bash
# Depuis ce répertoire
git -C workspace pull

# Redémarrer le container : il rejoue `pip install -r requirements.txt` dans le venv
docker-compose restart
```

### Mise à jour Custom Node

```bash
# Depuis ce répertoire
git -C workspace/custom_nodes/ComfyUI_QwenImageWanBridge pull

# Redémarrer container
docker-compose restart
```

## Architecture Technique

### Stack

- **Base Image**: nvidia/cuda:12.4.0-devel-ubuntu22.04
- **Python**: 3.12.3
- **PyTorch**: 2.6.0+cu124
- **CUDA**: 12.4
- **ComfyUI**: 0.3.664+

### Volumes

- **Type**: Bind mount (accès direct au workspace depuis l'hôte)
- **Source**: `workspace/` (variable `COMFYUI_WORKSPACE_PATH`)
- **Target**: `/workspace/ComfyUI` dans container
- **Avantages**: 
  - Modifications directes depuis l'hôte
  - Pas de duplication de données
  - Partage workspace entre standalone et Docker

### Network

- **Type**: Bridge network
- **Nom**: comfyui-network
- **Isolation**: Container isolé des autres services
- **Port Mapping**: 8188:8188 (host:container)

## Références

### Documentation

- [ComfyUI Official](https://github.com/comfyanonymous/ComfyUI)
- [Qwen-Image-Edit-2511](https://huggingface.co/Qwen/Qwen-Image-Edit-2511) (édition) et [Qwen-Image-Edit-2509](https://huggingface.co/Qwen/Qwen-Image-Edit-2509) (génération des carnets)

### Scripts Utiles

- `resolve-gpu-mapping.sh`: Test mapping GPU
- `launch-comfyui-standalone.sh`: Lancement standalone
- `test-comfyui-background.sh`: Test background avec validation

## Support

Pour questions ou problèmes:
1. Consulter les logs: `docker-compose logs`
2. Vérifier GPU: `docker exec comfyui-qwen nvidia-smi`
3. Tester ComfyUI hors Docker pour isoler le problème
4. Consulter checkpoints sémantiques pour configuration validée

---

**Dernière mise à jour**: 2025-11-26
**Version**: 2.0.0 (Migration vers volumes partagés)
**Statut**: Production Ready ✅

## Migration vers les volumes partagés

Ce service a été migré vers la nouvelle structure avec volumes partagés :
- Les modèles sont maintenant dans `../shared/models/`
- Le cache utilise `../shared/cache/`
- Les sorties sont dirigées vers `../shared/outputs/`

Cette migration permet :
- Partage des modèles entre plusieurs services
- Optimisation de l'espace disque
- Gestion centralisée des ressources