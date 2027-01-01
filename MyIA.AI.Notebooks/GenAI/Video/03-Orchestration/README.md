# 03-Orchestration — Multi-modèles & Workflows Vidéo

[← Video Advanced](../02-Advanced/) | [↑ Video](../README.md) | [→ Video Applications](../04-Applications/)

Cette sous-série orchestre plusieurs modèles vidéo : on les compare sur un même prompt, on assemble des pipelines text → image → vidéo et text → vidéo → post-traitement, puis on pilote ComfyUI par son API pour des workflows natifs. Elle s'adresse à un public à l'aise avec Python et un GPU serveur ; les briques de base viennent de la [série Video](../README.md). Dans le fil rouge pipeline vidéo pédagogique, c'est ici que les briques existantes sont assemblées : [03-1](Video-03-1-Multi-Model-Video-Comparison-Python.ipynb) compare les modèles pour choisir, [03-2](Video-03-2-Video-Workflow-Orchestration-Python.ipynb) construit le cœur du générateur, [03-3](Video-03-3-ComfyUI-Video-Workflows-Python.ipynb) passe par ComfyUI.

## Comment lire ce README — Découverte

Le dépôt propose plusieurs vitesses de lecture : [choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). La table ci-dessous résume chaque carnet et ce qu'on y apprend ; les approfondissements détaillent les pipelines et leurs sorties réelles ; passez à [Video Applications](../04-Applications/) pour les cas d'usage de production.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|-------------------|--------|------------------|
| 1 | [Video-03-1-Multi-Model-Video-Comparison-Python](Video-03-1-Multi-Model-Video-Comparison-Python.ipynb) | Benchmarker HunyuanVideo et Wan 2.1 sur un même prompt via l'API ComfyUI : temps, qualité, grille comparative et compromis coût/qualité. | Avancé | [Modèles](#comparaison-multi-modeles) |
| 2 | [Video-03-2-Video-Workflow-Orchestration-Python](Video-03-2-Video-Workflow-Orchestration-Python.ipynb) | Construire les pipelines text → image → vidéo (gpt-image-1/SDXL → SVD) et text → vidéo → upscale → interpolation, en batch, avec gestion du VRAM. | Avancé | [Pipelines](#orchestration-de-pipelines) |
| 3 | [Video-03-3-ComfyUI-Video-Workflows-Python](Video-03-3-ComfyUI-Video-Workflows-Python.ipynb) | Piloter ComfyUI par son API : soumettre un workflow AnimateDiff, utiliser les nodes VideoHelperSuite, suivre la progression et afficher la vidéo. | Avancé | [ComfyUI](#integration-comfyui) |

## Approfondissements — Pratique

### Comparaison multi-modèles

[03-1](Video-03-1-Multi-Model-Video-Comparison-Python.ipynb) met en place un framework de benchmark et orchestre la génération de plusieurs modèles via l'API ComfyUI. Le même prompt est soumis à chaque moteur (HunyuanVideo, LTX, Wan, SVD), et les métriques — temps de génération, cohérence temporelle, FPS, résolution, artefacts — sont lues dans une grille de frames côte à côte. Les critères comparés sont la qualité, le temps, les ressources et le contrôle ; la grille donne le compromis coût/qualité entre modèles.

### Orchestration de pipelines

[03-2](Video-03-2-Video-Workflow-Orchestration-Python.ipynb) construit réellement trois workflows ; les figures ci-dessous sont ses sorties, réduites en WebP pour l'affichage (provenance et poids natifs dans [`assets/readme/MANIFEST.md`](assets/readme/MANIFEST.md)). L'orchestration repose sur Python asyncio et le multiprocessing, avec caching et parallélisation pour exploiter un VRAM limité en charge séquentielle des modèles.

Le **pipeline 1 (text → image → vidéo)** découple la composition de l'animation : **gpt-image-1** génère d'abord une image source fidèle au prompt, puis Stable Video Diffusion (SVD) l'anime. L'image ci-dessous est cette source — un phare dressé sur une falaise rocheuse au coucher de soleil, sous un ciel nuageux, la mer calme au premier plan (prompt `pipeline1_prompt` du notebook : « a majestic lighthouse on a rocky cliff at sunset, dramatic clouds, golden light »).

<p align="center">
<img src="assets/readme/vid3-workflow1.webp" alt="Image source générée par gpt-image-1 : un phare sur une falaise rocheuse au coucher de soleil, ciel nuageux, mer calme" width="420"/><br/>
<sub><b>Image source gpt-image-1</b> — phare sur falaise, ciel nuageux, mer calme ; le point de départ du pipeline text → image → vidéo, que SVD anime ensuite</sub>
</p>

La planche-contact suivante montre le pipeline complet : la source gpt-image-1, puis les frames 1, 9, 17 et 25 de la vidéo générée — on y voit le sujet évoluer (et dériver) au fil de l'animation.

<p align="center">
<img src="assets/readme/vid3-workflow2.webp" alt="Planche-contact du pipeline text-image-vidéo : image source gpt-image-1 puis frames 1, 9, 17 et 25 de la vidéo générée" width="640"/><br/>
<sub><b>Pipeline text → image → vidéo</b> — planche-contact : source gpt-image-1 puis frames 1/9/17/25 de l'animation SVD</sub>
</p>

La **pipeline 2 (text → vidéo → upscale → interpolation)** part de LTX-Video (rapide, basse résolution) puis post-traite : upscale (Real-ESRGAN, repli bicubique) et interpolation de frames. La grille comparative oppose quatre frames brutes (1 à 25, en haut) aux frames finales (1 à 49, en bas) sur un plan de marguerite : l'interpolation double la cadence à contenu constant.

<p align="center">
<img src="assets/readme/vid3-frame1.webp" alt="Grille 2x4 comparant les frames brutes (1-25) et finales après upscale et interpolation (1-49) d'une vidéo de marguerite" width="640"/><br/>
<sub><b>Brut vs upscale + interpolation</b> — frames brutes LTX-Video (haut, 1-25) contre frames finales (bas, 1-49) : la cadence double, le contenu reste stable</sub>
</p>

Enfin, la **génération batch** charge le pipeline LTX-Video une seule fois pour produire plusieurs clips en série. Les trois prompts du batch — vagues océanes au crépuscule, flamme de torche, paysage de montagne nuageux — donnent chacun quatre frames.

<p align="center">
<img src="assets/readme/vid3-frame2.webp" alt="Grille 3x4 des frames de trois clips LTX-Video générés en batch : océan au crépuscule, flamme de torche, montagnes nuageuses" width="640"/><br/>
<sub><b>Batch LTX-Video</b> — trois clips générés en série sur un seul chargement de pipeline : océan au crépuscule, flamme de torche, montagnes (4 frames chacun)</sub>
</p>

### Intégration ComfyUI

[03-3](Video-03-3-ComfyUI-Video-Workflows-Python.ipynb) pilote ComfyUI par son API (soumission sur `/prompt`, puis polling de `/history`) pour exécuter un workflow AnimateDiff de bout en bout, en s'appuyant sur les nodes VideoHelperSuite pour l'entrée/sortie de frames. Ci-dessous, les huit premières frames (sur 16) générées pour le prompt « a serene lake at sunset, soft ripples on water » : les reflets dorés du couchant ondulent sur l'eau d'une frame à l'autre.

<p align="center">
<img src="assets/readme/vid3-comfyui.webp" alt="Grille 2x4 des frames 1 à 8 sur 16 d'une animation AnimateDiff : reflets dorés d'un coucher de soleil ondulant sur un lac bleu" width="640"/><br/>
<sub><b>ComfyUI AnimateDiff</b> — frames 1-8/16 du prompt « a serene lake at sunset, soft ripples on water » : les reflets du couchant ondulent sur le lac</sub>
</p>

L'approche ComfyUI s'oppose à diffusers : des nodes réutilisables, un workflow déclaratif en JSON, et une montée en charge (gestion de la mémoire) confiée au serveur plutôt qu'au script.

## Installation et limites — Pratique

### Docker Services
```bash
cd docker-configurations/services/comfyui-qwen
docker-compose up -d
```
Accès : http://localhost:8188

### Dépendances
```bash
# depuis MyIA.AI.Notebooks/GenAI/
pip install -r requirements.txt
pip install -r requirements-video.txt
```

Le carnet 03-1 délègue la génération au conteneur ComfyUI ; 03-2 et 03-3 demandent un GPU serveur (18-20 GB de VRAM) avec les custom nodes AnimateDiff-Evolved et VideoHelperSuite.

## Pour aller plus loin — Recherche

L'architecture d'ensemble — analyse, sélection de modèle, pipeline, validation — s'articule autour d'un routeur de modèles :

```
Input → Model Router → Processing → Output
    ↓         ↓          ↓         ↓
  Analysis  Selection   Pipeline  Validation
```

## Ressources — Référence

- [Documentation Video principale](../README.md)
- [Guide ComfyUI](../../00-GenAI-Environment/README.md)
- [GenAI Services](../../../../docs/genai/genai-services.md)

## Vérifier ce que les métriques laissent de côté

Les traces des carnets invitent à ne pas comparer les modèles sur un seul chiffre. En 03-1, à graine 42, résolution demandée 512 × 320 et 25 étapes, HunyuanVideo livre 17 images en 200,2 secondes, tandis que Wan 2.1 en produit 13 sur 16 demandées en 91,1 secondes — deux appels classés réussis, avec des livraisons différentes. Les critères de netteté (variance du laplacien) et de cohérence temporelle peuvent aussi récompenser un plan immobile et très détaillé : il faut relire la planche et la consigne avant de déclarer un vainqueur. En 03-2, l'interpolation de la fleur passe de 25 à 49 images (l'original de rang `k` devient le rang `2k-1`), et l'agrandissement annoncé à ×2 part de 512 × 320 pour aboutir, après alignement d'encodeur, à 2 080 × 1 312 — les dimensions à chaque étape méritent d'être relevées. En 03-3, l'inventaire initial ne trouve aucun nœud VideoHelperSuite parce que son filtre exige à la fois `video` et `helper` dans le nom, alors que `VHS_VideoCombine` est bien présent dans le graphe exécuté.
