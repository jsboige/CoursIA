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
python scripts/genai-stack/genai.py models download-qwen-edit-2511   # édition
python scripts/genai-stack/genai.py models download-qwen             # génération
```

## 🔧 Configuration Docker

### Volumes dans Docker Compose

Les modèles sont montés en lecture seule pour la sécurité :

```yaml
volumes:
  - genai-models:/app/models:ro
```

### Permissions

- **Lecture seule** : Les conteneurs ne peuvent pas modifier les modèles
- **Partage** : Accessible par tous les services GenAI
- **Backup** : Inclu dans les sauvegardes système

## 📊 Gestion des Modèles

### Téléchargement

**Via le CLI `genai.py`** :
```bash
# Modèle d'édition Qwen, sa LoRA, l'encodeur et le VAE
python scripts/genai-stack/genai.py models download-qwen-edit-2511

# Validation des services et des modèles
python scripts/genai-stack/genai.py validate --full
```

**Via HuggingFace CLI** :
```bash
# Téléchargement manuel du modèle d'édition, à la révision épinglée
hf download unsloth/Qwen-Image-Edit-2511-GGUF qwen-image-edit-2511-Q4_K_M.gguf --revision 0d33d9692b4b26212297240d87b0d4719aa4fd06 --local-dir diffusion_models
```

### Validation

**Vérification intégrité** :
```bash
# Validation complète
python scripts/genai-stack/genai.py validate --full

# Checkpoints vus par ComfyUI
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

- **Read-only mounts** : Protection contre les modifications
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
   # Vérifier la structure
   ls -la models/checkpoints/
   
   # Valider avec scripts
   python scripts/genai-stack/genai.py models list-checkpoints
   ```

2. **Espace insuffisant** :
   ```bash
   # Vérifier l'espace disponible
   df -h models/
   
   # Repérer les fichiers les plus lourds avant toute suppression manuelle
   du -ah models/ | sort -rh | head -20
   ```

3. **Permissions incorrectes** :
   ```bash
   # Corriger les permissions
   chmod -R 755 models/
   chown -R $USER:$USER models/
   ```

### Diagnostic Complet

```bash
# Validation complète du système
python scripts/genai-stack/genai.py validate --full

# Diagnostic détaillé
python scripts/genai-stack/genai.py gpu
python scripts/genai-stack/genai.py docker status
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