# GenAI - Guide de Démarrage Rapide

## Configuration en 2 minutes (Mode Remote - Étudiants)

> **Note** : Ce guide est pour le **mode REMOTE** - vous utilisez les services hébergés par l'enseignant via myia.io. Pas besoin de GPU local.

### Étape 1 : Copier la configuration

```bash
cd MyIA.AI.Notebooks/GenAI
cp .env.example .env
```

### Étape 2 : Configurer les tokens

Ouvrez le fichier `.env` et configurez :

```bash
# Mode Remote (par défaut) - NE PAS MODIFIER
LOCAL_MODE=false

# Token ComfyUI (fourni par l'enseignant) - format bcrypt $2b$12$...
COMFYUI_API_TOKEN=<token_fourni>
COMFYUI_AUTH_TOKEN=<token_fourni>
QWEN_API_TOKEN=<token_fourni>

# OpenRouter (gratuit - créer compte sur https://openrouter.ai)
OPENROUTER_API_KEY=<votre_cle_openrouter>
# OU utiliser la clé cours si fournie
OPENAI_API_KEY=<cle_cours_ou_openrouter>
OPENAI_BASE_URL=https://openrouter.ai/api/v1
```

### Étape 3 : Tester la connexion aux services

```bash
# Test rapide des services myia.io (curl)
curl -s -w "\n%{http_code}" "https://qwen-image-edit.myia.io/" | tail -1
curl -s -w "\n%{http_code}" "https://turbo.stable-diffusion-webui-forge.myia.io/sdapi/v1/options" | tail -1
curl -s -w "\n%{http_code}" "https://z-image.myia.io/health" | tail -1
# Réponse attendue : 200 (ou 401 pour ComfyUI si token requis)
```

**Note** : Les scripts `scripts/genai-stack/validate_*.py` sont conçus pour le mode LOCAL uniquement.

---

## Services Disponibles (Février 2026)

| Service | URL | Status | Notebooks |
| ------- | --- | ------ | --------- |
| **ComfyUI Qwen** | `https://qwen-image-edit.myia.io` | Actif | 01-5, 02-1 |
| **SD Forge Turbo** | `https://turbo.stable-diffusion-webui-forge.myia.io` | Actif | 01-4, 02-3 |
| **Z-Image Lumina** | `https://z-image.myia.io` | Actif | 02-4 |
| **OpenRouter** | `https://openrouter.ai/api/v1` | Actif | 01-1, 01-2, 01-3 |

### Test rapide des services

```bash
# ComfyUI Qwen
curl -s -w "%{http_code}" "https://qwen-image-edit.myia.io/system_stats" \
  -H "Authorization: Bearer <VOTRE_TOKEN>"

# SD Forge Turbo
curl -s -w "%{http_code}" "https://turbo.stable-diffusion-webui-forge.myia.io/sdapi/v1/options"

# Z-Image
curl -s -w "%{http_code}" "https://z-image.myia.io/health"
```

---

## Notebooks par Service

### OpenRouter (LLMs - gratuit)

- `Image-01-1-Generation-Image-Texte-API-Python.ipynb` - Génération d'images via API
- `Image-01-2-Generation-Image-API-Python.ipynb` - Vision multimodale
- `Image-01-3-Basic-Image-Operations-Python.ipynb` - Opérations de base

**Config requise :**

```bash
OPENAI_API_KEY=sk-or-v1-...
OPENAI_BASE_URL=https://openrouter.ai/api/v1
OPENAI_CHAT_MODEL_ID=meta-llama/llama-3.2-3b-instruct:free
```

### SD Forge Turbo (SDXL)

- `Image-01-4-Generation-Image-Locale-Forge-Python.ipynb` - Génération rapide SDXL
- `Image-02-3-Generation-Image-MMDiT-Python.ipynb` - SD avancé

**Config requise :**

```bash
FORGE_API_URL=https://turbo.stable-diffusion-webui-forge.myia.io
```

### ComfyUI Qwen (Édition d'images)

- `Image-01-5-Edition-Image-Prompt-Python.ipynb` - Introduction Qwen
- `Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb` - Édition avancée

**Config requise :**

```bash
COMFYUI_API_URL=https://qwen-image-edit.myia.io
COMFYUI_AUTH_TOKEN=<token_fourni>
```

### Z-Image Lumina (Text-to-Image)

- `Image-02-4-Z-Image-Lumina2-Python.ipynb` - Génération haute qualité

**Config requise :**

```bash
ZIMAGE_API_URL=https://z-image.myia.io
```

---

## Dépannage

### Erreur 401 Unauthorized (ComfyUI)

- Vérifiez que le token est correct dans `.env`
- Le token doit commencer par `$2b$12$...` (hash bcrypt)

### Erreur de connexion

- Vérifiez votre connexion internet
- Les services myia.io sont accessibles depuis l'extérieur

### Module not found

```bash
pip install python-dotenv requests pillow openai
```

### Variable d'environnement non trouvée

- Vérifiez que le fichier `.env` existe dans `MyIA.AI.Notebooks/GenAI/`
- Relancez le kernel Jupyter après modification du `.env`

---

## Mode Local (Déploiement Docker)

Si vous souhaitez déployer les services sur votre propre machine (GPU requis) :

1. Consultez le notebook `00-GenAI-Environment/GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb`
2. Configurez `LOCAL_MODE=true` dans `.env`
3. Les URLs basculent automatiquement vers localhost

**Prérequis mode local :**

- Docker Desktop avec support GPU NVIDIA
- GPU avec 8-20GB+ VRAM selon le service
- NVIDIA Driver >= 535.x

---

## Pour aller plus loin

- **Documentation complète** : [README.md](README.md)
- **Déploiement local** : `00-GenAI-Environment/GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb`
- **Validation stack locale** : `python scripts/genai-stack/validate_stack.py`

---

## Contact

En cas de problème persistant, contacter l'enseignant avec :

1. Le message d'erreur complet
2. Le notebook concerne
3. Le résultat des tests curl ci-dessus
