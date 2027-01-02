# 01-Foundation - Modèles de base

[← Documentation Image](../README.md) | [↑ ..](../README.md) | [→ Image Advanced](../02-Advanced/)

Ce module couvre les fondamentaux de la génération d'images par IA : modèles cloud, ComfyUI, et opérations de base.

**Dans le cadre du fil rouge contenu visuel éducatif** : avant de produire des visuels, il faut savoir générer une image à partir d'un texte. [Image-01-1](Image-01-1-Generation-Image-Texte-API-Python.ipynb) et [Image-01-2](Image-01-2-Generation-Image-API-Python.ipynb) couvrent les API cloud (simples et immédiates). [Image-01-4](Image-01-4-Generation-Image-Locale-Forge-Python.ipynb) passe en local via Forge (SD XL Turbo) et [Image-01-5](Image-01-5-Edition-Image-Prompt-Python.ipynb) via ComfyUI, pour le contrôle fin. [Image-01-3](Image-01-3-Basic-Image-Operations-Python.ipynb) donne les bases de manipulation (PIL, OpenCV) utiles pour comprendre ce que font les modèles.

## Comment lire ce README

- Vous voulez **produire une image tout de suite** : commencez par [Image-01-1](Image-01-1-Generation-Image-Texte-API-Python.ipynb) (API cloud) ou par [Image-01-4](Image-01-4-Generation-Image-Locale-Forge-Python.ipynb) (local, SDXL Turbo en 4 steps au lieu des dizaines habituelles).
- Vous voulez **comprendre ce que manipulent les modèles** : [Image-01-3](Image-01-3-Basic-Image-Operations-Python.ipynb) pose les bases PIL/OpenCV avant d'éditer quoi que ce soit — c'est le préalable pour lire les sorties des carnets suivants.
- Vous voulez **éditer une image existante** : [Image-01-5](Image-01-5-Edition-Image-Prompt-Python.ipynb) et ses approfondissements [5b](Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb), [5c](Image-01-5c-Edition-Image-Prompt-Workflows-Python.ipynb) et [5d](Image-01-5d-Edition-Controlee-Masque-Description-References-Python.ipynb) (édition par prompt via ComfyUI, compte ~29 GB de VRAM et un service joignable).

Cette navigation par niveaux suit le principe des séries à plusieurs vitesses décrit dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Convention de titre

Le **nom d'un carnet nomme la technique, jamais le modèle** : le modèle est un paramètre d'exécution, pas une notion. Le modèle réellement utilisé reste traçable dans la prose du carnet et ses sorties commises, et son état de référence (OBS/CUR/PED) vit dans [docs/genai/model-mapping.md](../../../../docs/genai/model-mapping.md). Suivre le SOTA = mettre à jour la ligne du modèle et ré-exécuter, sans toucher au titre. Une présentation ciblée d'un nouveau modèle se range dans l'étage de gradation correspondant (fondations, approfondissements d'un palier, workflows). Un carnet peut nommer des modèles dans son titre quand son sujet **est** la comparaison (bake-off, onboarding d'un modèle précis).

Cette série applique la convention depuis #25845 : les carnets ci-dessus portent des titres de technique (« génération d'image par API », « édition d'image par prompt »), et les modèles exécutés (GPT-5, Qwen Image Edit) restent cités en prose, dans les paramètres et dans les sorties.

## Vue d'overview

| Statistique | Valeur |
|-------------|--------|
| Kernel | Python 3 |
| Durée estimée | ~3-4h |
| GPU requis | 0-29GB |

Le catalogue du dépôt (`COURSE_CATALOG.generated.md`) est la source des décomptes — ce README présente les carnets, il ne les compte pas.

## Notebooks

| # | Notebook | Contenu | Service | VRAM | Approfondir | Ce qu'on y apprend |
|---|----------|---------|---------|------ |--------------|--------------------|
| 1 | [Image-01-1-Generation-Image-Texte-API-Python](Image-01-1-Generation-Image-Texte-API-Python.ipynb) | Génération avec gpt-image-1 (DALL-E 3 retiré) | OpenAI API | 0 | — | Obtenir un visuel depuis un prompt en un appel d'API cloud, et mesurer sa latence |
| 2 | [Image-01-2-Generation-Image-API-Python](Image-01-2-Generation-Image-API-Python.ipynb) | Génération et analyse d'images via API (GPT-5) | OpenAI API | 0 | — | Générer puis analyser une image avec la même API multimodale |
| 3 | [Image-01-3-Basic-Image-Operations-Python](Image-01-3-Basic-Image-Operations-Python.ipynb) | Opérations de base | PIL/OpenCV | 0 | — | Manipuler une image en local (formats, redimensionnement) avant et après génération |
| 4 | [Image-01-4-Generation-Image-Locale-Forge-Python](Image-01-4-Generation-Image-Locale-Forge-Python.ipynb) | Stable Diffusion XL Turbo | Forge (API REST) | Variable | — | Faire tourner un modèle open source en local, en 4 steps, et fixer la seed pour reproduire |
| 5 | [Image-01-5-Edition-Image-Prompt-Python](Image-01-5-Edition-Image-Prompt-Python.ipynb) | Édition d'images par prompt (Qwen Image Edit) | ComfyUI | ~29GB | [Approfondissements du palier 5](#approfondissements-du-palier-5) | Éditer une image existante par prompt (image-to-image) dans un workflow ComfyUI |

### Approfondissements du palier 5

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 5b | [Image-01-5b-Edition-Image-Prompt-Iterations-Python](Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb) | Édition itérative par prompt (Qwen Image Edit 2509) | ComfyUI | ~29GB |
| 5c | [Image-01-5c-Edition-Image-Prompt-Workflows-Python](Image-01-5c-Edition-Image-Prompt-Workflows-Python.ipynb) | Workflows d'édition par prompt (Qwen-Image 2.1, nomadoor) sur instance hébergée | ComfyUI 0.37.2 (hébergée) | Hébergée (INT8, #17266) |
| 5d | [Image-01-5d-Edition-Controlee-Masque-Description-References-Python](Image-01-5d-Edition-Controlee-Masque-Description-References-Python.ipynb) | Édition contrôlée : masque, description, image de référence, et dérive cumulée | ComfyUI (hébergée) | Hébergée (Q4_K_M) |

**[Image-01-1](Image-01-1-Generation-Image-Texte-API-Python.ipynb) — API cloud.** Le point d'entrée le plus immédiat : un prompt, une clé, et gpt-image-1 renvoie un visuel en ~19 s :

<p align="center">
  <a href="Image-01-1-Generation-Image-Texte-API-Python.ipynb"><img src="assets/readme/img1-dalle3.webp" alt="Paysage urbain futuriste au coucher de soleil avec voitures volantes et lumières néon généré par gpt-image-1" width="380"/></a><br>
  <em>gpt-image-1 : ville futuriste au coucher de soleil, voitures volantes, néons reflétés sur les immeubles de verre (1024×1024 requis, redimensionné à 746×789).</em>
</p>

**[Image-01-4](Image-01-4-Generation-Image-Locale-Forge-Python.ipynb) — Génération locale via Forge.** Mêmes prompts, mais sur GPU auto-hébergé via Stable Diffusion XL Turbo : le mode 4-steps produit un rendu acceptable en ~18 s, et fixer la seed garantit la reproductibilité :

<p align="center">
  <a href="Image-01-4-Generation-Image-Locale-Forge-Python.ipynb"><img src="assets/readme/img1-forge-gen.webp" alt="Paysage de montagne serein au coucher de soleil (vallée herbeuse, chaînes de montagnes bleutées, éclairage golden hour), photoréaliste, généré par SDXL Turbo via Forge" width="320"/></a>
  <a href="Image-01-4-Generation-Image-Locale-Forge-Python.ipynb"><img src="assets/readme/img1-forge-gen2.webp" alt="Ville futuriste industrielle (ruelle verticale entre tours, fenêtres éclairées, brume cyan/orange) générée en 4 steps SDXL Turbo cfg=2.0" width="320"/></a><br>
  <em>SDXL Turbo : paysage de montagne « golden hour » (gauche) et ville futuriste industrielle en mode 4-steps cfg=2.0 (droite) — premier exemple de génération locale via Forge.</em>
</p>

<p align="center">
  <a href="Image-01-4-Generation-Image-Locale-Forge-Python.ipynb"><img src="assets/readme/img1-forge-gen3.webp" alt="Forêt brumeuse aux troncs verticaux et mousses orangées, générée avec seed fixe 42 pour reproductibilité" width="340"/></a><br>
  <em>SDXL Turbo : forêt brumeuse reproductible (seed fixe 42) — la seed garantit le même résultat à chaque exécution.</em>
</p>

**[Image-01-5](Image-01-5-Edition-Image-Prompt-Python.ipynb) — Édition via ComfyUI.** Qwen Image Edit (workflow Phase 29 : VAE 16 canaux + CLIP sd3 + UNET fp8 + ModelSamplingAuraFlow shift=3.0 + CFGNorm 1.0) : le hello-world atteste que le service est joignable (~277 s, ~29 GB VRAM), puis le workflow image-to-image édite un visuel existant (~170 s) :

<p align="center">
  <a href="Image-01-5-Edition-Image-Prompt-Python.ipynb"><img src="assets/readme/img1-qwen-edit.png" alt="Chat tigré domestique sur appui de fenêtre en bois — première génération hello-world du workflow ComfyUI Qwen Image Edit 2509 (~277 s, ~29 GB VRAM)" width="320"/></a>
  <a href="Image-01-5-Edition-Image-Prompt-Python.ipynb"><img src="assets/readme/img1-qwen-edit2.png" alt="Panneau avant/après Qwen Image Edit Phase 29 : à gauche le chat tigré original, à droite son édition watercolor (denoise=0.5, seed=42) — l'input pédagogique est maintenant une vraie photo, l'édition Qwen est visible" width="320"/></a><br>
  <em>Qwen Image Edit : hello-world chat tigré (gauche, ~277 s) puis workflow image-to-image Phase 29 (droite, ~277 s) — édition watercolor sur photo naturelle (denoise=0.5). L'input pédagogique a été enrichi : une vraie photo remplace l'ancien aplat bleu de test (cf. MANIFEST, issue #9344).</em>
</p>

> **Note (issue #14580, c.248)** : depuis la bascule `remote authentifié`, le notebook cible par défaut `https://qwen-image-edit.myia.io` (Bearer depuis `GenAI/.env → COMFYUI_API_TOKEN`). `LOCAL_MODE=True` sur `http://127.0.0.1:8188` reste disponible en override (`COMFYUI_API_URL` ou `QWEN_IMAGE_EDIT_URL`) pour les machines GPU qui hébergent leur propre ComfyUI. Les deux visuels ci-dessus ont été régénérés depuis un run Papermill distant (seed 42, denoise 0.5, prompt watercolor).

## Prérequis

### API Keys

Voir [`scripts/secrets/render_envs.py`](../../../../scripts/secrets/render_envs.py) + [`.claude/rules/secrets-hygiene.md`](../../../../.claude/rules/secrets-hygiene.md). Les clés sont centralisées dans `.secrets/master.env` (gitignored) et propagées via `python scripts/secrets/render_envs.py` vers `GenAI/.env`. **Jamais de littéraux inline** (`sk-...`, `Bearer ...`) ni dans ce README, ni dans le code, ni dans les cellules notebooks (cf incident 2026-05-14).

Les paramètres de rendu (`style`, `quality`, `size`, `response_format`) ne passent plus tous : `gpt-image-1` et `dall-e-3` les refusent au niveau de la forme de l'API (HTTP 400 `Unknown parameter`). La table mesurée [docs/genai/parametres-par-modele.md](../../../../docs/genai/parametres-par-modele.md) dit, par modèle d'image, ce que chaque paramètre devient (mesure datée, messages d'erreur cités).

### Docker Services (optionnel)
```bash
cd docker-configurations/services/comfyui-qwen
docker-compose up -d
```
Accès : http://localhost:8188

## Progression recommandée

1. **Image-01-1-Generation-Image-Texte-API-Python** - Introduction rapide à la génération d'images
2. **Image-01-2-Generation-Image-API-Python** - Génération et analyse d'images via API multimodale
3. **Image-01-3-Basic-Image-Operations-Python** - Manipulation d'images locale
4. **Image-01-4-Generation-Image-Locale-Forge-Python** - Modèle open source via Forge (SD XL Turbo)
5. **[Image-01-5-Edition-Image-Prompt-Python](Image-01-5-Edition-Image-Prompt-Python.ipynb)** - Édition d'images avancée ([approfondissements 5b et 5c](#approfondissements-du-palier-5))

## Points clés

- **Cloud vs Local** : OpenAI (facile, API) vs ComfyUI (puissant, local)
- **Formats** : PNG, JPEG, WebP supportés
- **Qualité** : gpt-image-1 > GPT-5 > SD-XL Turbo
- **Flexibilité** : SD-XL Turbo plus paramétrable que les modèles cloud

## Ressources

- [Documentation Image principale](../README.md)
- [Guide ComfyUI](../../00-GenAI-Environment/README.md)
