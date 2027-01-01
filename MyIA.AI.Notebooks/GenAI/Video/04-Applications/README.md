# 04-Applications — Cas d'usage production Vidéo

[← Video Orchestration](../03-Orchestration/) | [↑ Video](../README.md) | [→ Texte](../../Texte/README.md)

Cette sous-série met en œuvre les workflows complets de la série Video sur des cas concrets : génération de contenu éducatif, workflows créatifs, génération cloud (Sora, Hailuo/MiniMax) et pipeline de production bout-en-bout. Elle s'adresse à un public qui a vu les briques dans [03-Orchestration](../03-Orchestration/) et veut des pipelines prêts à l'emploi. Dans le fil rouge pipeline vidéo pédagogique, ce niveau assemble : [Video-04-1](Video-04-1-Educational-Video-Generation-Python.ipynb) génère du contenu éducatif à partir d'un script, [04-3](Video-04-3-Generation-Video-Cloud-API-Python.ipynb) explore la génération cloud Sora, [Video-04-4](Video-04-4-Production-Video-Pipeline-Python.ipynb) assemble le pipeline bout-en-bout, [Video-04-5](Video-04-5-Video-Cloud-API-Python.ipynb) invoque le service cloud Hailuo (MiniMax H3) pour la vidéo HD/2K avec audio natif — la voie ouverte en UE que l'auto-hébergement des poids interdit (bifurcation juridique en [`Video-02-6`](../02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb)).

## Comment lire ce README — Découverte

Le dépôt propose plusieurs vitesses de lecture : [choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le parcours principal présente les étapes numérotées et ce qu'on y apprend ; les approfondissements détaillent chaque cas d'usage et ses sorties. L'approfondissement 04-5b prolonge spécifiquement 04-5 et décrit une variante cloud vidéo muette.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|-------------------|--------|------------------|
| 1 | [Video-04-1-Educational-Video-Generation-Python](Video-04-1-Educational-Video-Generation-Python.ipynb) | Générer automatiquement une vidéo pédagogique à partir d'un script : slides Pillow, transitions, overlays, chapitres. | Applications | [Éducation](#education-et-creation) |
| 2 | [Video-04-2-Creative-Workflows](Video-04-2-Creative-Video-Workflows-Python.ipynb) | Composer des workflows créatifs moviepy : transfert de style, clip sync sur beats, stop-motion, color grading, collages. | Applications | [Éducation](#education-et-creation) |
| 3 | [Video-04-3-Generation-Video-Cloud-API-Python](Video-04-3-Generation-Video-Cloud-API-Python.ipynb) | Générer une vidéo via l'API Sora d'OpenAI (text→video, image→video, édition), en simulation disciplinée. | Applications | [Cloud](#cloud) |
| 4 | [Video-04-4-Production-Video-Pipeline-Python](Video-04-4-Production-Video-Pipeline-Python.ipynb) | Assembler un pipeline de production bout-en-bout : script LLM, images, animation, narration TTS, sous-titres. | Applications | [Cloud](#cloud) |
| 5 | [Video-04-5-Video-Cloud-API-Python](Video-04-5-Video-Cloud-API-Python.ipynb) | Invoquer le service cloud Hailuo (MiniMax H3) : vidéo HD/2K + audio stéréo natif, key-gated et idempotent. | Applications | [04-5b](#04-5b--minimax-video-01-v1) |

## Approfondissements — Pratique

### Éducation et création

**[Video-04-1](Video-04-1-Educational-Video-Generation-Python.ipynb) — Contenu éducatif.** Le notebook génère automatiquement une vidéo pédagogique à partir d'un script textuel : le panorama de frames ci-dessous atteste que la chaîne (script → prompts → frames → vidéo) produit un rendu visuellement cohérent :

<p align="center">
  <a href="Video-04-1-Educational-Video-Generation-Python.ipynb"><img src="assets/readme/vid4-educational.png" alt="Panorama des 4 premiers slides d'un deck pédagogique « Introduction au Machine Learning » — Slide 1 (titre), Slide 2 (définition + 4 bullets), Slide 3 (types d'apprentissage supervisé/non-supervisé/renforcement), Slide 4 (pipeline typique ML en 4 étapes)" width="500"/></a><br>
  <em>Sortie du notebook <a href="Video-04-1-Educational-Video-Generation-Python.ipynb">04-1</a> : les 4 premiers slides du deck pédagogique « Introduction au Machine Learning » (titre/définition/types/pipeline) — la chaîne script → prompts → slides → vidéo a produit ce rendu visuellement cohérent à partir d'un script textuel.</em>
</p>

**[Video-04-2](Video-04-2-Creative-Video-Workflows-Python.ipynb) — Workflows créatifs (moviepy, diffusers).** Deux compositions illustrant la souplesse du workflow créatif : des effets audio-réactifs synchronisés sur les beats détectés du morceau, puis un collage comparant quatre styles visuels sur le même clip :

<p align="center">
  <a href="Video-04-2-Creative-Video-Workflows-Python.ipynb"><img src="assets/readme/vid4-creative.png" alt="Grille 2×3 « Effets synchronisés sur les beats détectés (vrai tempo 96 BPM) » — rangée du haut : frames originales aux beats 1/2/3 (frames 13/27/42) ; rangée du bas : mêmes frames avec effet audio-réactif (flash/zoom) appliqué à chaque beat détecté" width="460"/></a><br>
  <em>Sortie du notebook <a href="Video-04-2-Creative-Video-Workflows-Python.ipynb">04-2</a> (cellule 11) : effets audio-réactifs synchronisés sur les beats <strong>détectés</strong> — le tempo réel du morceau (96 BPM, période 0.625 s) diffère du témoin (120 BPM), et le pipeline numpy/moviepy applique un effet flash ou zoom à chaque beat détecté (frames 13/27/42).</em>
</p>

<p align="center">
  <a href="Video-04-2-Creative-Video-Workflows-Python.ipynb"><img src="assets/readme/vid4-creative2.png" alt="Collage vidéo 2×2 « Original / Aquarelle / Dessin / Teal & Orange » à 3 timestamps t=0/3/6s — comparaison de 4 styles visuels (Original bleu/violet, Aquarelle vert/olive pastel, Dessin simplifié sur fond clair, Teal & Orange grade cinématique)" width="460"/></a><br>
  <em>Sortie du notebook <a href="Video-04-2-Creative-Video-Workflows-Python.ipynb">04-2</a> (cellule 15) : mosaïque 2×2×3 comparant 4 styles visuels (Original / Aquarelle / Dessin / Teal & Orange) appliqués au même clip à 3 timestamps — illustre la flexibilité du pipeline moviepy pour explorer rapidement des directions artistiques différentes sur un même contenu.</em>
</p>

### Cloud

**[04-3](Video-04-3-Generation-Video-Cloud-API-Python.ipynb) — Workflow cloud Sora (en simulation).** Côté cloud cette fois : le notebook illustre le workflow de génération vidéo via l'API Sora d'OpenAI. L'accès Sora réel étant restreint (clé et quota côté utilisateur), il en produit une **simulation disciplinée** — deux séquences de frames synthétiques, chacune auto-étiquetée « Sora API - Simulation » dans l'image, représentant le rendu attendu. Aucun GPU ni accès API réel requis. Les figures README qui illustraient autrefois ce workflow ont été retirées (#24395) : aucune sortie committée du notebook 04-3 ne leur correspond plus — le notebook lui-même reste la référence visuelle.

**[Video-04-4](Video-04-4-Production-Video-Pipeline-Python.ipynb) — Pipeline de production.** Le notebook assemble la chaîne bout-en-bout (script → scènes → vidéo finale orchestrée) : génération d'un script par LLM, images par scène, animation (zoom, pan, moviepy), narration vocale OpenAI TTS, sous-titres synchronisés, puis assemblage vidéo + audio + sous-titres et évaluation de qualité. Ses sorties s'exécutent dans le notebook ; aucune figure README n'est committée pour ce pipeline (retrait #24395, même motif de provenance).

**[Video-04-5](Video-04-5-Video-Cloud-API-Python.ipynb) — Service cloud Hailuo (MiniMax H3), key-gated.** Ce notebook invoque le service cloud Hailuo pour produire de la vidéo HD/2K avec **audio stéréo natif synchronisé** — une capacité inaccessible en auto-hébergement UE (la *Community License* des poids exclut l'UE, voir [`Video-02-6`](../02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb)). Il distingue les deux instruments juridiques — licence des *poids* (UE exclue) et *Terms of Service* du service cloud (sans exclusion territoriale) — et contraste avec [`Video-02-2`](../02-Advanced/Video-02-2-Generation-Video-Legere-Python.ipynb) (LTX-Video, licence ouverte, local léger mais muet). Le loader est **idempotent** (`MINIMAX_SPEND_QUOTA=1` déclenche la génération, sinon l'artefact commité est chargé) pour ne jamais rebrûler le quota de 5 générations/jour. La sortie réelle est **key-gated** (`MINIMAX_GENAI_API_KEY`).

### 04-5b — MiniMax video-01 v1

Cet approfondissement est rattaché à [Video-04-5](Video-04-5-Video-Cloud-API-Python.ipynb) : il explore la voie Hailuo vidéo muette via `/v1/video_generation`, plan-couvert UE, avec une sonde non-brûlante. La ligne de clé API ci-dessous précise le budget partagé avec 04-5.

| Notebook | Contenu | Service | VRAM |
|----------|---------|---------|------|
| [Video-04-5b-Video-Cloud-API-v1-Python](Video-04-5b-Video-Cloud-API-v1-Python.ipynb) | Hailuo API v1, vidéo muette plan-couvert UE, key-gated + sonde non-brûlante | MiniMax API | 0 |

**Cas d'usage 04-5b — MiniMax video-01 v1 Cloud Video**
- **Objectif** : vidéo muette via le service cloud Hailuo `/v1/video_generation`, plan-couvert UE
- **Technologies** : MiniMax Hailuo API v1 + `video-01` + sonde POST non-brûlante + 3 exercices (`predict_verdict`, `daily_debit_count`, `build_cloud_video_comparison_table`)
- **Applications** : quand l'audio natif n'est pas requis (storyboards, prévisualisation, clips muets pédagogiques). Alternative immédiate à 04-5 quand la série H3 est bloquée 2013 TokenPlan.

## Installation et limites — Pratique

### API Keys
```bash
# Dans GenAI/.env
OPENAI_API_KEY=sk-...
MINIMAX_GENAI_API_KEY=...   # 04-5 (H3/v2 HD/2K + audio) et 04-5b (video-01/v1 muet) : même clé, services cloud Hailuo (5 générations HD/jour)
```

### Dépendances
```bash
# depuis MyIA.AI.Notebooks/GenAI/
pip install -r requirements.txt
pip install -r requirements-video.txt
```

Les carnets locaux (04-1, 04-2, 04-4) tournent sur 12-18 GB de VRAM, avec un repli CPU pour l'essentiel ; les carnets cloud (04-3, 04-5, 04-5b) n'exigent aucun GPU et appellent des **services** — leurs identifiants, leur disponibilité et leur quota doivent être vérifiés avant l'exécution.

## Workflows

### Éducation
```
Brief → script → Modèle vidéo → Post-production → Vidéo finale
```

### Création
```
Idée → génération → Édition (moviepy) → Validation → Livraison
```

### Production
```
Batch → Queue → Processing → QC → Distribution → Analytics
```

## Ressources — Référence

- [Documentation Video principale](../README.md)
- [Guide de l'environnement GenAI](../../00-GenAI-Environment/README.md)
- [GenAI Services](../../../../docs/genai/genai-services.md)
