# 04-Applications - Cas d'usage production

[← Image Orchestration](../03-Orchestration/) | [↑ Image](../README.md) | [→ Audio](../../Audio/README.md)

Ce module présente des cas d'usage concrets et des workflows de production pour la génération d'images.

**Dans le cadre du fil rouge contenu visuel éducatif** : ce niveau met en oeuvre les workflows complets. [Image-04-1](Image-04-1-Educational-Content-Generation-Python.ipynb) automatise la création de visuels pédagogiques (brief texte vers images). [Image-04-2](Image-04-2-Creative-Workflows-Python.ipynb) gère les workflows créatifs. [Image-04-3](Image-04-3-Production-Integration-Python.ipynb) intègre le pipeline en production.

## Comment lire ce README

- Vous voulez **voir un pipeline complet du brief au visuel** : [Image-04-1](Image-04-1-Educational-Content-Generation-Python.ipynb) est le cas d'usage canonique (texte → GPT-5 brief → gpt-image-1 → post-processing), puis [Image-04-2](Image-04-2-Creative-Workflows-Python.ipynb) en variante créative multi-étapes.
- Vous voulez **passer en production** : [Image-04-3](Image-04-3-Production-Integration-Python.ipynb) ajoute batch, file d'attente, QC et monitoring (~10 GB de VRAM, services mixtes).
- Vous cherchez **un usage spécialisé** : [Image-04-4](Image-04-4-Cross-Stitch-Pattern-Maker-Legacy-Python.ipynb) (conversion en patrons de point de croix, legacy), [Image-04-5](Image-04-5-Generation-Image-Cloud-Python.ipynb) (API cloud Hailuo quand la licence des poids exclut l'auto-hébergement en UE), [Image-04-6](Image-04-6-AesCode-Visual-Documents-Python.ipynb) (posters et dashboards HTML/CSS générés par un VLM local, avec vérification mécanique du contenu) et [04-7](Image-04-7-Description-Ecart-Humain-Python.ipynb) (l'opération inverse : un modèle de vision décrit des images libres et l'écart à la légende humaine est mesuré) se lisent indépendamment.

Cette navigation par niveaux suit le principe des séries à plusieurs vitesses décrit dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Vue d'overview

| Statistique | Valeur |
|-------------|--------|
| Kernel | Python 3 |
| Durée estimée | ~4-6h |
| GPU requis | Selon le notebook (voir VRAM ci-dessous) |

## Notebooks

| # | Notebook | Contenu | Service | VRAM | Ce qu'on y apprend |
|---|----------|---------|---------|------ |--------------------|
| 1 | [Image-04-1-Educational-Content-Generation-Python](Image-04-1-Educational-Content-Generation-Python.ipynb) | Contenu éducatif | OpenAI API, OpenRouter | 0 | Automatiser un support pédagogique : brief texte par GPT-5, images par gpt-image-1, post-processing |
| 2 | [Image-04-2-Creative-Workflows-Python](Image-04-2-Creative-Workflows-Python.ipynb) | Workflows créatifs | OpenAI API, OpenRouter | 0 | Monter un workflow créatif multi-étapes (génération, édition, validation) |
| 3 | [Image-04-3-Production-Integration-Python](Image-04-3-Production-Integration-Python.ipynb) | Intégration production | Mixed | ~10GB | Intégrer la génération dans un pipeline de production (batch, file, QC, monitoring) |
| 4 | [Image-04-4-Cross-Stitch-Pattern-Maker-Legacy-Python](Image-04-4-Cross-Stitch-Pattern-Maker-Legacy-Python.ipynb) | Point de croix (legacy) | Forge (SDXL, API REST) | Variable | Convertir une image en patron de point de croix (img2img + algorithmes de conversion) |
| 5 | [Image-04-5-Generation-Image-Cloud-Python](Image-04-5-Generation-Image-Cloud-Python.ipynb) | Images par API cloud | MiniMax Hailuo | 0 | Générer par API cloud (texte vers image, image vers image) quand l'auto-hébergement UE est exclu |
| 6 | [Image-04-6-AesCode-Visual-Documents-Python](Image-04-6-AesCode-Visual-Documents-Python.ipynb) | Documents visuels générés comme code | vLLM local (AesCode-8B) | ~6 Go (INT4) / ~17 Go (bf16) | Produire des documents visuels HTML/CSS éditables par un VLM local, avec checklist de conformité mécanique |
| 7 | [Image-04-7-Description-Ecart-Humain-Python](Image-04-7-Description-Ecart-Humain-Python.ipynb) | Description d'images et écart mesuré | Vision auto-hébergée (claudish) | 0 | Mesurer l'écart entre la phrase d'un modèle de vision et la légende humaine, avec deux instruments et un contrôle négatif |

## Prérequis

### API Keys

Voir [`scripts/secrets/render_envs.py`](../../../../scripts/secrets/render_envs.py) + [`.claude/rules/secrets-hygiene.md`](../../../../.claude/rules/secrets-hygiene.md). Les clés sont centralisées dans `.secrets/master.env` (gitignored) et propagées via `python scripts/secrets/render_envs.py` vers `GenAI/.env`. **Jamais de littéraux inline** (`sk-...`, `Bearer ...`) ni dans ce README, ni dans le code, ni dans les cellules notebooks (cf incident 2026-05-14).

### Docker Services (optionnel)
```bash
cd docker-configurations/services/comfyui-qwen
docker-compose up -d
```
Accès : http://localhost:8188

### Dépendances
```bash
pip install -r requirements.txt
pip install -r requirements-comfyui.txt
```

## Cas d'usage

### 04-1 Génération de contenu pédagogique
- **Objectif** : Automatiser la création de contenu pédagogique
- **Technologies** : gpt-image-1 + GPT-5 (gpt-5-mini par défaut) via OpenAI ou OpenRouter + post-processing
- **Applications** : Cours, supports de formation, illustrations

### 04-2 Creative Workflows
- **Objectif** : Workflows créatifs automatisés
- **Technologies** : gpt-image-1 + GPT-5 via OpenAI ou OpenRouter, workflows multi-étapes
- **Applications** : Design graphique, art numérique, prototypes

### 04-3 Intégration en production
- **Objectif** : Intégration dans pipelines de production
- **Technologies** : API OpenAI/OpenRouter + ComfyUI (Qwen Image Edit) + batch processing + monitoring
- **Applications** : E-commerce, média, contenu à grande échelle

### 04-4 Cross-Stitch Pattern Maker
- **Objectif** : Conversion d'images en patrons de point de croix
- **Technologies** : SD Forge (SDXL, img2img via API REST) + PIL + algorithmes de conversion
- **Applications** : Artisanat, loisirs, design textile

### 04-5 MiniMax Hailuo — images par le service cloud
- **Objectif** : Générer des images par l'API cloud Hailuo (texte vers image, image vers image) quand la licence des poids exclut l'auto-hébergement en UE
- **Technologies** : API `image-01` via `urllib` + artefacts PNG et `metadata.json` commités
- **Applications** : Illustration à la demande, transfert de style, comparaison des voies cloud et locale

### 04-6 AesCode — documents visuels générés comme code
- **Objectif** : Produire posters et dashboards en HTML/CSS éditable via un VLM local (base Qwen3-VL-8B), avec boucle de vérification mécanique du contenu
- **Technologies** : vLLM local (conteneur `aescode_8b_server`, RTX 3090 ; checkpoint officiel bf16 sur carte dédiée, ou quantification AWQ INT4 sur carte partagée) + checklist de conformité parsant le HTML généré
- **Applications** : Supports de cours éditables, infographies vérifiables, itération spec → génération → contrôle → correction

## Workflows

### Éducation
```
Texte → GPT-5 (brief) → gpt-image-1 (images) → Post-processing → Support
```

### Création
```
Brief → gpt-image-1 (génération) → Édition → Validation → Livraison
```

### Production
```
Batch → Queue → Processing → QC → Output → Analytics
```

## Approfondissements

- **La voie cloud quand la licence ferme la voie locale** : [Image-04-5](Image-04-5-Generation-Image-Cloud-Python.ipynb) documente l'arbitrage (API Hailuo, artefacts PNG + `metadata.json` commités) et se lit en regard de la voie locale des carnets [02-Advanced](../02-Advanced/README.md).
- **Le VLM qui écrit du code plutôt que des pixels** : [Image-04-6](Image-04-6-AesCode-Visual-Documents-Python.ipynb) remplace la génération d'image par la génération de HTML/CSS éditable, avec une checklist de conformité qui vérifie le contenu produit — le contre-modèle des carnets de diffusion du niveau.
- **Le legacy assumé** : [Image-04-4](Image-04-4-Cross-Stitch-Pattern-Maker-Legacy-Python.ipynb) est conservé pour l'usage (conversion de patrons), pas comme modèle de pipeline ; les pipelines actuels passent par 04-1 à 04-3.

## Ressources

- [Documentation Image principale](../README.md)
- [Guide ComfyUI](../../00-GenAI-Environment/README.md)
- [GenAI Services](../../../../docs/genai/genai-services.md)
