# 02-Advanced - Modèles avancés

[← Image Foundation](../01-Foundation/) | [↑ Image](../README.md) | [→ Image Orchestration](../03-Orchestration/)

Ce module explore les modèles de pointe : Qwen Image Edit avancé, FLUX, SD 3.5, Z-Image/Lumina, la quantification extrême (Bonsai ternaire 1.58-bit) et les modèles *few-step* (IMM, TVM).

**Dans le cadre du fil rouge contenu visuel éducatif** : un visuel de qualité demande des outils précis. [01-5b](../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb) édite une image existante pour corriger ou enrichir un diagramme. [02-2](Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb) génère des images haute qualité. [02-4](Image-02-4-Z-Image-Lumina2-Python.ipynb) offre une génération rapide pour le prototypage itératif. [02-5](Image-02-5-Bonsai-Image-Ternary-Python.ipynb) aborde la quantification ternaire 1.58-bit : un modèle 4B dont le transformer ternaire pèse ~1.21 GB on-disk (0.74 GB en strict 1.58-bit) et se génère en ~2s, parfait pour déployer la génération d'images sur du matériel modeste (formation, demos) sans sacrifier la qualité. [02-6](Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python.ipynb) ferme le module par l'autre extrême de la contrainte : non plus réduire la précision ni le nombre de codes, mais **le nombre d'évaluations du réseau** — avec le code et les poids officiels de deux modèles *few-step* (IMM, TVM), et une mesure du compromis qualité / latence plutôt qu'une citation.

## Comment lire ce README

- Vous voulez **une image de haute qualité** : [02-2](Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb) (FLUX.1-schnell) et [02-3](Image-02-3-Generation-Image-MMDiT-Python.ipynb) (SD 3.5) sont les deux générateurs du module dont la qualité porte le propos.
- Vous voulez **itérer vite sur un prompt** : [02-4](Image-02-4-Z-Image-Lumina2-Python.ipynb) (Z-Image, ~10 GB) est le prototypage rapide ; [02-5](Image-02-5-Bonsai-Image-Ternary-Python.ipynb) descend à ~5 GB de VRAM pour du matériel modeste.
- Vous vous demandez **ce que la contrainte coûte en qualité** : lisez [02-5](Image-02-5-Bonsai-Image-Ternary-Python.ipynb) (quantification ternaire) puis [02-6](Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python.ipynb), qui mesure le compromis nombre d'évaluations / qualité / latence au lieu de le citer ; l'édition d'image reste chez [01-5b](../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb).

Cette navigation par niveaux suit le principe des séries à plusieurs vitesses décrit dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Vue d'overview

| Statistique | Valeur |
|-------------|--------|
| Kernel | Python 3 |
| Durée estimée | ~7-9h |
| GPU requis | ~4-29GB |

> Le décompte canonique des notebooks de la série réside dans `CATALOG-STATUS.json` du dépôt, pas dans cette page.

## Notebooks

| # | Notebook | Contenu | Service | VRAM | Ce qu'on y apprend |
|---|----------|---------|---------|------ |--------------------|
| 1 | [Image-01-5b-Edition-Image-Prompt-Iterations-Python](../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb) | Édition itérative par prompt (Qwen Image Edit 2509) | ComfyUI | ~29GB | Éditer une image par itérations successives (masque d'inpainting, batch de variantes thématiques) |
| 2 | [Image-02-2-Generation-Image-Haute-Qualite-Python](Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb) | Génération FLUX | ComfyUI | Variable | Générer une image haute qualité avec FLUX.1-schnell et comparer les ratios d'aspect |
| 3 | [Image-02-3-Generation-Image-MMDiT-Python](Image-02-3-Generation-Image-MMDiT-Python.ipynb) | SD 3.5 | ComfyUI | Variable | Contrôler finement une génération avec SD 3.5 |
| 4 | [Image-02-4-Z-Image-Lumina2-Python](Image-02-4-Z-Image-Lumina2-Python.ipynb) | Z-Image/Lumina | ComfyUI | ~10GB | Prototyper rapidement : itérer sur un prompt avec un modèle léger (~10 GB) |
| 5 | [Image-02-5-Bonsai-Image-Ternary-Python](Image-02-5-Bonsai-Image-Ternary-Python.ipynb) | Quantification ternaire 1.58-bit (BitNet), custom node | ComfyUI (custom node) | ~5GB | Déployer la génération sur matériel modeste : quantification ternaire ~5 GB, génération ~2 s |
| 6 | [Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python](Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python.ipynb) | Few-step : IMM (CIFAR-10) et TVM (ImageNet-256), compromis nombre d'évaluations / qualité / latence **mesuré** | Code officiel des dépôts clonés, poids officiels | ~4GB | Générer en 1 à 4 évaluations du réseau et **mesurer** le compromis qualité / latence |

## Prérequis

### Docker Services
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

Le notebook **02-6** a ses propres dépendances Python (`diffusers`, `transformers`, `jaxtyping`, `pyarrow`) et **télécharge au premier lancement** les dépôts officiels, leurs poids et le détecteur de métrique dans un cache utilisateur : prévoir une connexion réseau pour ce premier passage.

## Progression recommandée

1. **Image-01-5b-Edition-Image-Prompt-Iterations-Python** - Édition multimodale avancée
2. **Image-02-2-Generation-Image-Haute-Qualite-Python** - Génération de haute qualité
3. **02-3-Stable-Diffusion-3.5** - SD 3.5 pour contrôle fin
4. **Image-02-4-Z-Image-Lumina2-Python** - Modèle léger et rapide
5. **Image-02-5-Bonsai-Image-Ternary-Python** - Quantification extrême pour déploiement sobre en VRAM
6. **Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python** - Génération en une à quatre évaluations du réseau, compromis mesuré

## Technologies clés

### Qwen Image Edit 2509
- **Architecture** : Diffusion conditioned
- **Points forts** : Édition précise, texte dans l'image
- **VRAM** : ~29GB (VAE 16 canaux)

<p align="center">
  <a href="../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb"><img src="assets/readme/img2-qwen-edit.png" alt="Triptyque d'édition Qwen Image Edit — image originale d'intérieur de café (gauche), masque blanc flou (centre), zone d'édition marquée en rouge (droite)" width="460"/></a><br>
  <em>Sortie du notebook <a href="../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb">01-5b</a> (cellule 22) : triptyque d'édition Qwen Image Edit — image originale d'intérieur de café / masque blanc / zone d'édition marquée en rouge (workflow image-to-image avec masque d'inpainting).</em>
</p>

<p align="center">
  <a href="../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb"><img src="assets/readme/img2-qwen-edit2.webp" alt="Batch generation Qwen Image Edit — mosaïque 4 variations thématiques (cityscape futuriste au coucher de soleil / temple japonais en automne / récif corallien sous-marin / bibliothèque cosy avec chat)" width="320"/></a><br>
  <em>Sortie du notebook <a href="../01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb">01-5b</a> (cellule 30) : batch generation Qwen Image Edit — mosaïque 4 variations thématiques (cityscape / temple / récif / bibliothèque) sur 4 domaines visuels distincts.</em>
</p>

### FLUX 1
- **Architecture** : Transformer-based
- **Points forts** : Consistency, contrôle prompts
- **VRAM** : Variable

<p align="center">
  <a href="Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb"><img src="assets/readme/img2-flux-gen.webp" alt="Jardin zen japonais au coucher de soleil (cerisier en fleurs sakura, sable ratissé en motifs concentriques, mousses vert-vif, pierres plates) — génération FLUX.1-schnell en 4 steps" width="340"/></a>
  <a href="Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb"><img src="assets/readme/img2-flux-gen2.png" alt="Comparatif de ratios d'aspect FLUX-1 — même coucher de soleil sur palmiers rendu en 4 ratios (1:1 carré, 16:9 paysage, 9:16 portrait, 4:3 standard)" width="300"/></a><br>
  <em>Sorties du notebook <a href="Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb">02-2</a> : jardin zen japonais au coucher de soleil (gauche, FLUX.1-schnell 4 steps, cellule 13) et comparatif de ratios d'aspect sur coucher de soleil tropical (droite, cellule 21).</em>
</p>

### Stable Diffusion 3.5
- **Architecture** : Diffusion classique
- **Points forts** : Écosystème mature, contrôle contrôles
- **VRAM** : Variable

### Z-Image/Lumina
- **Architecture** : LuminaDiffusers
- **Points forts** : Vitesse, qualité légère
- **VRAM** : ~10GB

<p align="center">
  <a href="Image-02-4-Z-Image-Lumina2-Python.ipynb"><img src="assets/readme/img2-zimage-lumina.webp" alt="Samouraï robotique en armure traditionnelle japonaise (kabuto à cornes) debout dans une ruelle cyberpunk nocturne ruisselante de pluie, enseignes néon rose/magenta — rendu cinématographique Z-Image" width="320"/></a><br>
  <em>Sortie du notebook <a href="Image-02-4-Z-Image-Lumina2-Python.ipynb">02-4</a> (cellule 11) : samouraï robotique en armure traditionnelle dans ruelle cyberpunk aux néons rose/magenta (rendu cinématographique Z-Image, prototypage rapide pour itérer sur un prompt).</em>
</p>

### Bonsai-Image 4B (Ternary 1.58-bit)
- **Architecture** : Transformer 4B quantifié ternaire (BitNet b1.58), Gemlite INT2 + HQQ 4-bit text encoder
- **Points forts** : Transformer 4B ternaire ~1.21 GB on-disk (0.74 GB en strict 1.58-bit, vs 7.45 GB en FP16 pour les poids), génération ~2s en 4 steps, déploiable sur GPU d'entrée de gamme
- **VRAM** : ~5GB
- **Accès** : custom node ComfyUI `BonsaiTernaryNode` (modèle auto-téléchargé depuis HuggingFace au premier run)

<p align="center">
  <a href="Image-02-5-Bonsai-Image-Ternary-Python.ipynb"><img src="assets/readme/img2-bonsai-ternary.png" alt="Bonsai ternaire 1,58-bit — génération efficace" width="400"/></a><br>
  <em>Sortie du notebook <a href="Image-02-5-Bonsai-Image-Ternary-Python.ipynb">02-5</a> (cellule 7) : Bonsai ternaire 1,58-bit — génération en ~2 s sur ~5 GB de VRAM.</em>
</p>

### Few-step : IMM et TVM
- **Architecture** : IMM = SongUNet sur CIFAR-10 (32 px) ; TVM = DiT-XL/2 dans l'espace latent d'un VAE Stable Diffusion (ImageNet-256)
- **Points forts** : l'image est produite en une à quatre évaluations du réseau au lieu de dizaines — le poste dominant d'une diffusion disparaît ; le carnet **mesure** le compromis qualité / latence au lieu de le citer
- **VRAM** : ~4GB
- **Accès** : code et poids officiels (`lumalabs/imm`, `lumalabs/tvm`) clonés dans un cache utilisateur et importés à l'exécution — aucun code officiel n'est recopié dans le dépôt

## Comparatif

| Modèle | Spécialité | VRAM | Qualité | Vitesse |
|--------|------------|------|---------|--------|
| Qwen | Édition | ~29GB | Excellent | Lent |
| FLUX | Génération | Variable | Exceptionnel | Moyen |
| SD 3.5 | Polyvalent | Variable | Bon | Rapide |
| Z-Image | Léger | ~10GB | Bon | Très rapide |
| Bonsai | Quantifié (1.58-bit) | ~5GB | Bon | Très rapide |
| Few-step (IMM/TVM) | Génération en 1 à 4 évaluations | ~4GB | Excellent | Très rapide |

## Approfondissements

- **Réduire la précision plutôt que le modèle** : [02-5](Image-02-5-Bonsai-Image-Ternary-Python.ipynb) pousse la quantification jusqu'au ternaire 1.58-bit (~5 GB de VRAM, génération ~2 s) ; le comparatif ci-dessus le situe face à FLUX et SD 3.5.
- **Réduire le nombre d'évaluations** : [02-6](Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python.ipynb) fait l'axe orthogonal — une à quatre évaluations du réseau au lieu de dizaines, avec les poids officiels de `lumalabs/imm` et `lumalabs/tvm` et une mesure du compromis.
- **Prolonger vers l'orchestration** : les sorties de ce module alimentent [03-Orchestration](../03-Orchestration/README.md) (comparaison multi-modèles, workflows, performances) ; leur provenance et leurs paramètres de génération y sont relus, pas rejoués.

## Ressources

- [Documentation Image principale](../README.md)
- [Guide ComfyUI](../../00-GenAI-Environment/README.md)
- [Architecture ComfyUI](../../../../docs/genai/genai-services.md)
