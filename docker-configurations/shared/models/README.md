# Models Directory - GenAI Ecosystem

Répertoire partagé pour tous les modèles GenAI utilisés par les différents services de l'écosystème.

## 📁 Structure Recommandée

```
models/
├── diffusion_models/        (modèles de diffusion chargés sans encodeur ni VAE)
│   ├── qwen-image-edit-2511-Q4_K_M.gguf
│   └── qwen_image_edit_2509_fp8_e4m3fn.safetensors
├── checkpoints/              (modèles complets - Stable Diffusion, etc.)
│   ├── stable-diffusion-3.5-large/
│   └── flux-1-dev/
├── vae/                     (VAE models)
│   ├── qwen_image_vae.safetensors
│   └── sdxl_vae.safetensors
├── unet/                    (UNET models, GGUF)
│   └── z_image_turbo-Q5_K_M.gguf
├── text_encoders/           (encodeurs de texte)
│   └── qwen_2.5_vl_7b_fp8_scaled.safetensors
├── loras/                   (LoRA adapters)
│   └── Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors
├── embeddings/              (textual embeddings)
├── controlnet/              (ControlNet models)
└── upscale/                 (upscaling models)
```

## 🚀 Modèles Principaux

### Qwen-Image-Edit : 2511 (édition) et 2509 (génération)

Les deux modèles partagent l'encodeur de texte et le VAE :

- **Édition d'images** : `diffusion_models/qwen-image-edit-2511-Q4_K_M.gguf` (12,34 Gio) et `loras/Qwen-Image-Edit-2511-Lightning-4steps-V1.0-bf16.safetensors` (0,79 Gio)
- **Génération des carnets** : `diffusion_models/qwen_image_edit_2509_fp8_e4m3fn.safetensors` (19,03 Gio)
- **Encodeur commun** : `text_encoders/qwen_2.5_vl_7b_fp8_scaled.safetensors` (8,74 Gio)
- **VAE commun** : `vae/qwen_image_vae.safetensors` (0,24 Gio)

### Installation Automatisée

Depuis la racine du dépôt :

```bash
pip install -r scripts/genai-stack/requirements.txt
python scripts/genai-stack/genai.py models download-qwen-edit-2511   # édition
python scripts/genai-stack/genai.py models download-qwen             # génération
```

## 🔧 Configuration Docker

### Volumes dans Docker Compose

Le service `comfyui-qwen` monte ce répertoire, en lecture et écriture ([docker-compose.yml](../../services/comfyui-qwen/docker-compose.yml)) :

```yaml
volumes:
  - type: bind
    source: ../../shared/models
    target: /workspace/ComfyUI/models
```

Dans `source`, le chemin est relatif au dossier du fichier Compose, soit `docker-configurations/services/comfyui-qwen/`.

Le service `forge-turbo` monte les sous-dossiers `checkpoints/`, `loras/` et `vae/`.

## 📊 Gestion des Modèles

### Téléchargement

**Via le CLI `genai.py`**, depuis la racine du dépôt :
```bash
# Modèle d'édition Qwen, sa LoRA, l'encodeur et le VAE
python scripts/genai-stack/genai.py models download-qwen-edit-2511

# Variante quantifiée Nunchaku INT4 (liste des variantes, puis téléchargement)
python scripts/genai-stack/genai.py models download-nunchaku --list
python scripts/genai-stack/genai.py models download-nunchaku
```

**Via HuggingFace CLI**, depuis ce répertoire :
```bash
# Téléchargement manuel du modèle d'édition, à la révision épinglée
hf download unsloth/Qwen-Image-Edit-2511-GGUF qwen-image-edit-2511-Q4_K_M.gguf --revision 0d33d9692b4b26212297240d87b0d4719aa4fd06 --local-dir diffusion_models
```

### Validation

Les fichiers téléchargés se vérifient directement sur le disque :

```bash
# depuis docker-configurations/shared/
ls -lh models/diffusion_models models/text_encoders models/vae models/loras
```

Une fois le service `comfyui-qwen` démarré, la commande `validate` contrôle l'authentification, les nœuds et une génération d'image :

```bash
# depuis la racine du dépôt
python scripts/genai-stack/genai.py validate --full

# Checkpoints vus par ComfyUI (dossier checkpoints/ seulement).
# Cette commande ne liste pas les fichiers GGUF : vérifiez-les avec `ls -lh` ci-dessus.
python scripts/genai-stack/genai.py models list-checkpoints
```

## 💾 Stockage et Performance

### Espace Requis

- **Qwen, édition et génération** : ~41 Gio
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
   # Repérer les fichiers les plus lourds avant toute suppression manuelle
   du -ah models/ | sort -rh | head -20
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
python scripts/genai-stack/genai.py gpu
python scripts/genai-stack/genai.py validate --full
```

## 📚 Références

### Documentation

- **Scripts GenAI** : [`scripts/genai-stack/README.md`](../../../scripts/genai-stack/README.md)
- **Configuration ComfyUI** : [`services/comfyui-qwen/README.md`](../../services/comfyui-qwen/README.md)
- **Architecture GenAI** : [`docs/genai/genai-services.md`](../../../docs/genai/genai-services.md)

### Modèles Supportés

- **Qwen-Image-Edit** : https://huggingface.co/Qwen/Qwen-Image-Edit-2511 (édition), https://huggingface.co/Qwen/Qwen-Image-Edit-2509 (génération)
- **Stable Diffusion 3.5** : https://huggingface.co/stabilityai/stable-diffusion-3.5-large
- **FLUX.1-dev** : https://huggingface.co/black-forest-labs/FLUX.1-dev

---

**Dernière mise à jour** : 2025-11-25  
**Version** : 2.0.0  
**Statut** : Production Ready ✅  
**Compatibilité** : scripts `genai-stack`
