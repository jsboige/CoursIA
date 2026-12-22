# Models Directory - GenAI Ecosystem

Répertoire partagé pour tous les modèles GenAI utilisés par les différents services de l'écosystème.

## 📁 Structure Recommandée

```
models/
├── diffusion_models/        (modèles de diffusion, dont Qwen Image-Edit)
│   └── qwen_image_edit_2509_fp8_e4m3fn.safetensors
├── text_encoders/           (encodeurs de texte)
│   └── qwen_2.5_vl_7b_fp8_scaled.safetensors
├── vae/                     (VAE)
│   └── qwen_image_vae.safetensors
├── checkpoints/             (modèles complets, lus aussi par Forge)
└── loras/                   (adaptateurs LoRA, lus aussi par Forge)
```

## 🚀 Modèles Principaux

### Qwen Image-Edit 2509 FP8

**Modèle principal pour ComfyUI Qwen** :

- **Nom** : `Qwen-Image-Edit-2509-FP8`
- **Taille** : ~29 GB (quantifié FP8)
- **Architecture** : 3 composants séparés
- **Emplacement** : un dossier par composant (`diffusion_models/`, `text_encoders/`, `vae/`)

**Composants** :
- **UNET** : `qwen_image_edit_2509_fp8_e4m3fn.safetensors` (20GB)
- **CLIP** : `qwen_2.5_vl_7b_fp8_scaled.safetensors` (8.8GB)
- **VAE** : `qwen_image_vae.safetensors` (243MB)

### Installation Automatisée

La commande `models download-qwen` télécharge les trois composants Qwen dans ce répertoire :

```bash
# depuis la racine du dépôt
pip install -r scripts/genai-stack/requirements.txt
python scripts/genai-stack/genai.py models download-qwen
```

## 🔧 Configuration Docker

### Volumes dans Docker Compose

Le service `comfyui-qwen` monte ce répertoire, en lecture et écriture ([docker-compose.yml](../../services/comfyui-qwen/docker-compose.yml)) :

```yaml
- type: bind
  source: ../../shared/models
  target: /workspace/ComfyUI/models
```

Le service `forge-turbo` monte les sous-dossiers `checkpoints/`, `loras/` et `vae/`.

## 📊 Gestion des Modèles

### Téléchargement

```bash
# depuis la racine du dépôt
# Qwen Image-Edit FP8 (~29 GB)
python scripts/genai-stack/genai.py models download-qwen

# Variante quantifiée Nunchaku INT4 (liste des variantes, puis téléchargement)
python scripts/genai-stack/genai.py models download-nunchaku --list
python scripts/genai-stack/genai.py models download-nunchaku
```

### Validation

Les fichiers téléchargés se vérifient directement sur le disque :

```bash
# depuis la racine du dépôt
ls -lh docker-configurations/shared/models/diffusion_models docker-configurations/shared/models/text_encoders docker-configurations/shared/models/vae
```

Une fois le service `comfyui-qwen` démarré, la commande `validate` contrôle l'authentification, les nœuds et une génération d'image :

```bash
# depuis la racine du dépôt
python scripts/genai-stack/genai.py validate --full

# Checkpoints vus par ComfyUI (dossier checkpoints/ seulement)
python scripts/genai-stack/genai.py models list-checkpoints
```

## 💾 Stockage et Performance

### Espace Requis

- **Qwen Image-Edit FP8** : ~29 GB
- **Stable Diffusion 3.5** : ~12GB
- **FLUX.1-dev** : ~35GB
- **Total recommandé** : 200GB+

### Optimisations

- **Quantification FP8** : Réduction taille sans perte significative
- **Lazy loading** : Chargement à la demande dans ComfyUI
- **Cache GPU** : Optimisation VRAM avec modèles partagés

## 🔒 Sécurité

### Isolation

- **Permissions restreintes** : Accès uniquement aux services autorisés
- **Backup automatique** : Inclusion dans les sauvegardes système

### Tokens et Authentification

Les tokens pour les téléchargements sont gérés via :
- `.secrets/.env.huggingface` : Token HuggingFace
- `.secrets/.env.civitai` : Token CivitAI
- Variables d'environnement sécurisées

## 🚨 Dépannage

### Problèmes Communs

1. **Modèles non trouvés** :
   ```bash
   # depuis docker-configurations/shared/
   ls -lh models/diffusion_models models/text_encoders models/vae
   ```

2. **Espace insuffisant** :
   ```bash
   # depuis docker-configurations/shared/
   df -h models/
   du -sh models/*/
   ```
   Il n'y a pas de commande de nettoyage : arrêtez les services, puis supprimez à la main les fichiers de modèles que vous n'utilisez plus.

3. **Permissions incorrectes** :
   ```bash
   # depuis docker-configurations/shared/
   chmod -R 755 models/
   chown -R $USER:$USER models/
   ```

### Diagnostic Complet

```bash
# depuis la racine du dépôt
python scripts/genai-stack/genai.py docker status
python scripts/genai-stack/genai.py validate --full
```

## 📚 Références

### Documentation

- **Outil genai.py** : [scripts/genai-stack/README.md](../../../scripts/genai-stack/README.md)
- **Configuration ComfyUI** : [services/comfyui-qwen/README.md](../../services/comfyui-qwen/README.md)
- **Architecture GenAI** : [docs/genai/genai-services.md](../../../docs/genai/genai-services.md)

### Modèles Supportés

- **Qwen Image-Edit** : https://huggingface.co/Qwen/Qwen-Image-Edit-2509
- **Stable Diffusion 3.5** : https://huggingface.co/stabilityai/stable-diffusion-3.5-large
- **FLUX.1-dev** : https://huggingface.co/black-forest-labs/FLUX.1-dev

---

**Dernière mise à jour** : 2025-11-25  
**Version** : 2.0.0  
**Statut** : Production Ready ✅  