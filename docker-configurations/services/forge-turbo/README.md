# Forge Turbo - Stable Diffusion WebUI Forge

Service Docker pour Stable Diffusion WebUI Forge optimise pour SDXL Turbo.

## Configuration Materielle

| Parametre | Valeur |
|-----------|--------|
| GPU Cible | RTX 3080 Ti Laptop (16 GB) |
| GPU Device ID | `0` dans la configuration Compose de ce dépôt ; vérifier l’index avec `nvidia-smi` sur l’hôte |
| Port | 17861 (externe) -> 17860 (interne) |
| Image Base | ghcr.io/ai-dock/stable-diffusion-webui-forge:latest-cuda |

## Fichiers

```
forge-turbo/
├── docker-compose.yml    # Configuration Docker Compose
├── Dockerfile            # Image custom avec fix numpy
├── .env                  # Variables d'environnement
├── .env.example          # Template configuration
└── scripts/
    └── supervisor-forge.sh   # Script de demarrage interne
```

## Configuration

### Variables d'Environnement (.env)

```bash
# Port d'acces externe
FORGE_PORT=17861

# Authentification Gradio (Basic Auth)
FORGE_USER=admin
FORGE_PASSWORD=  # a renseigner avant demarrage : compose refuse une valeur vide
```

### Arguments CLI

[Docker Compose](docker-compose.yml) définit `FORGE_ARGS`, que le
[superviseur](scripts/supervisor-forge.sh) transmet à Forge. Il n’y a pas de
fichier de réglages d’interface à créer pour ce lancement.

| Argument | Description |
|----------|-------------|
| `--api` | Active l’API REST |
| `--api-log` | Journalise les appels API |
| `--listen` | Écoute sur toutes les interfaces du conteneur ; Compose publie le port sur `127.0.0.1` côté hôte |
| `--gradio-auth` | Protège l’interface Gradio, pas l’API REST |
| `--gpu-device-id 0` | Sélectionne le GPU visible dans le conteneur |
| `--xformers` | Accélère les calculs d’attention |
| `--skip-install` | Ne réinstalle pas les dépendances au démarrage |

## Demarrage

Avant le premier démarrage, si le fichier `.env` n'existe pas encore, créez-le à partir du modèle et renseignez `FORGE_PASSWORD` dedans : Compose refuse de démarrer sans lui.

```bash
# depuis la racine du dépôt
cp docker-configurations/services/forge-turbo/.env.example docker-configurations/services/forge-turbo/.env
```

```bash
# depuis la racine du dépôt
docker compose -f docker-configurations/services/forge-turbo/docker-compose.yml up -d

# Ou avec l'outil de la pile GenAI
pip install -r scripts/genai-stack/requirements.txt
python scripts/genai-stack/genai.py docker start forge-turbo
```

## Acces

- **URL**: http://localhost:17861
- **Interface Gradio** : utilisateur défini par `FORGE_USER` et mot de passe à renseigner dans `.env`.
- **API REST** : http://localhost:17861/sdapi/v1/. L’authentification de l’API n’est pas encore configurée (suivi : [#31690](https://github.com/jsboige/CoursIA/issues/31690)). Conserver la publication sur `127.0.0.1` ; ne pas exposer cette API sur le réseau.

## Dockerfile Custom

Le Dockerfile corrige un probleme de compatibilite numpy dans l'image de base:

```dockerfile
# Fix numpy binary incompatibility
RUN pip uninstall -y numpy opencv-python opencv-python-headless scikit-image Pillow && \
    pip install "numpy<2" opencv-python-headless scikit-image Pillow
```

**Probleme resolu**: Incompatibilite binaire entre numpy 2.x et les bibliotheques pre-compilees (opencv, scikit-image).

## Volumes

| Volume Host | Volume Container | Description |
|-------------|------------------|-------------|
| `../../shared/models/checkpoints` | `/opt/stable-diffusion-webui-forge/models/Stable-diffusion` | Modeles |
| `../../shared/models/loras` | `/opt/stable-diffusion-webui-forge/models/Lora` | Adaptateurs LoRA |
| `../../shared/models/vae` | `/opt/stable-diffusion-webui-forge/models/VAE` | VAE |
| `../../shared/outputs` | `/opt/stable-diffusion-webui-forge/outputs` | Images generees |

## Monitoring

```powershell
# Logs
docker logs forge-turbo --tail 100 -f

# Statut
docker ps --filter "name=forge-turbo"

# Utilisation GPU
nvidia-smi
```

## API Endpoints

| Endpoint | Methode | Description |
|----------|---------|-------------|
| `/sdapi/v1/txt2img` | POST | Generation texte vers image |
| `/sdapi/v1/img2img` | POST | Image vers image |
| `/sdapi/v1/sd-models` | GET | Liste des modeles |
| `/sdapi/v1/options` | GET/POST | Configuration |
| `/internal/ping` | GET | Health check |

### Exemple API

```python
import requests

url = "http://localhost:17861/sdapi/v1/txt2img"
payload = {
    "prompt": "a photo of a cat",
    "steps": 4,  # SDXL Turbo = 4 steps
    "width": 1024,
    "height": 1024,
    "cfg_scale": 1.0  # Turbo = cfg 1
}

response = requests.post(url, json=payload, timeout=60)
response.raise_for_status()
```

## Troubleshooting

### Le conteneur ne demarre pas

1. Verifier les logs:
```powershell
docker logs forge-turbo
```

2. Verifier que le GPU est disponible:
```powershell
docker run --rm --gpus all nvidia/cuda:12.4.0-base-ubuntu22.04 nvidia-smi
```

### Erreur numpy/opencv

Le Dockerfile devrait corriger ce probleme. Si l'erreur persiste:
```powershell
# Rebuild l'image
docker compose -f docker-configurations/services/forge-turbo/docker-compose.yml build --no-cache
```

### Port deja utilise

```powershell
# Verifier qui utilise le port
netstat -ano | findstr "17861"
# Linux : ss -ltnp | grep 17861 (macOS : lsof -i :17861)

# Modifier le port dans .env
FORGE_PORT=17862
```

### GPU non detectee

Verifier le mapping GPU:
```powershell
# Comparer les index de l’hôte à la réservation GPU dans docker-compose.yml.
nvidia-smi --query-gpu=index,name,uuid --format=csv
```

## Performance

| Modele | Steps | Resolution | Temps |
|--------|-------|------------|-------|
| SDXL Turbo | 4 | 1024x1024 | ~2s |
| SDXL Base | 20 | 1024x1024 | ~15s |
| SD 1.5 | 20 | 512x512 | ~5s |

## Integration avec ComfyUI

Forge et ComfyUI peuvent tourner simultanement sur des GPUs differents:

```
RTX 3080 Ti (GPU 0) -> Forge (port 17861)
RTX 3090 (GPU 1)    -> ComfyUI (port 8188)
```

Avec la configuration du dépôt, les deux services utilisent déjà deux GPU différents. Forge est fixé sur le GPU 0 dans son fichier Compose (`device_ids: ['0']`). `comfyui-qwen` lit la variable `GPU_PCI_INDEX`, qui vaut 1 par défaut. Sur une machine à deux cartes, conservez ces valeurs. Pour placer `comfyui-qwen` sur une autre carte, indiquez son index dans `GPU_PCI_INDEX` dans `docker-configurations/services/comfyui-qwen/.env` avant de démarrer les deux services. Pour mettre les deux services sur le GPU 0, écrivez `GPU_PCI_INDEX=0`, en tenant compte de la mémoire disponible. Avec une seule carte, démarrez-les l'un après l'autre.

Utiliser l'outil de la pile GenAI pour demarrer les deux :
```bash
# depuis la racine du dépôt
python scripts/genai-stack/genai.py docker start comfyui-qwen
python scripts/genai-stack/genai.py docker start forge-turbo
```

## Co-résidence GPU

**Règle : Forge (turbo) et le service de classe ne tournent PAS en même temps sur la même 3090.** Le pic Qwen du service de classe atteint ~23,6 Go sur 24,6 Go ; ajouter Forge (SDXL Turbo) sur le même GPU provoque un OOM. Image de 27,2 Go, reconstruction ~15 min.

- **Séquentiel, pas concurrent** : arrêter le service de classe avant de monter Forge (et inversement) sur le même GPU.
- **Ou des GPUs distincts** : un service par GPU quand deux GPUs sont disponibles (cf. *Integration avec ComfyUI* ci-dessus).
- Vérifier l'usage avant montage : `nvidia-smi --query-gpu=memory.used,memory.total --format=csv`.

---

**Derniere mise a jour**: 2025-01-19
**Version**: 1.0.0
**Image**: forge-turbo:custom-numpy-fix
