> REFERENCE — vivante — dernière révision 2026-12-25

# GenAI Services - ComfyUI Image Generation

## Services disponibles

| Service | Hôte | Modèle | VRAM | Description |
|---------|------|--------|------|-------------|
| **Qwen Image Edit** | po-2023 | `qwen-image-edit-2511-Q4_K_M.gguf` + LoRA 4 étapes (édition) ; `qwen_image_edit_2509_fp8_e4m3fn` (génération texte→image des carnets) | 22,1 Gio de fichiers pour l'édition | Édition d'images par consigne, avec masque et images de référence facultatifs — voir [Architecture d'édition 2511](#architecture-dédition-qwen-image-edit-2511) |
| **Z-Image/Lumina** | po-2023 | Lumina-Next-SFT | ~10GB | Generation text-to-image haute qualite |
| **MiniMax H3 (Hailuo 3.0)** | non déployé (licence UE) | MiniMax-H3 (open-weights) | ~24+ GB | **VIDEO omni-modale + audio stereo natif (UE exclue par licence)** — voir [Architecture MiniMax H3](#architecture-minimax-h3-hailuo-30--video-avec-audio-natif) |

## Architecture Qwen (Phase 29)

Workflow ComfyUI **texte→image** des carnets, sur les poids Qwen Image Edit 2509 (aucune image source : il part d'un latent vide). Pour modifier une image existante, utiliser l'[architecture d'édition 2511](#architecture-dédition-qwen-image-edit-2511).

```
VAELoader (qwen_image_vae.safetensors, 16 channels)
    |
CLIPLoader (qwen_2.5_vl_7b_fp8_scaled.safetensors, type: sd3)
    |
UNETLoader (qwen_image_edit_2509_fp8_e4m3fn.safetensors)
    |
ModelSamplingAuraFlow (shift=3.0)
    |
CFGNorm (strength=1.0)
    |
TextEncodeQwenImageEdit (clip, prompt, vae)
    |
ConditioningZeroOut (negative)
    |
EmptySD3LatentImage (16 channels)
    |
KSampler (scheduler=beta, cfg=1.0, sampler=euler)
    |
VAEDecode
```

**Points critiques** :
- VAE 16 canaux (pas SDXL standard)
- `scheduler=beta` obligatoire
- `cfg=1.0` (pas de CFG classique, utilise CFGNorm)
- `ModelSamplingAuraFlow` avec shift=3.0

## Architecture d'édition Qwen-Image-Edit-2511

Le graphe part d'une image source. Il est versionné dans [`workflow_qwen_edit_2511.json`](../../scripts/genai-stack/workflows/workflow_qwen_edit_2511.json) et construit, avec ses options, par `ComfyUIClient.edit_image` ([`comfyui_client.py`](../../MyIA.AI.Notebooks/GenAI/shared/helpers/comfyui_client.py)) ; un test vérifie que les deux graphes sont identiques.

```mermaid
flowchart LR
    U["UnetLoaderGGUF<br/>2511 Q4_K_M"] --> LO["LoraLoaderModelOnly<br/>Lightning 4 étapes"] --> A["ModelSamplingAuraFlow<br/>shift 3.1"] --> N["CFGNorm 1.0"] --> K["KSampler<br/>euler, simple, 4 étapes, cfg 1"]
    I["LoadImage"] --> S["ImageScaleToTotalPixels<br/>1 Mpx, multiples de 16"]
    S --> E["TextEncodeQwenImageEditPlus<br/>consigne + 1 à 3 images"] --> R["FluxKontextMultiReferenceLatentMethod<br/>index_timestep_zero"] --> K
    S --> V["VAEEncode"] --> M["SetLatentNoiseMask<br/>(facultatif)"] --> K
    K --> D["VAEDecode"] --> O["SaveImage"]
```

| Paramètre | Édition 2511 | Génération 2509 (Phase 29) |
|---|---|---|
| Latent de départ | `VAEEncode` de l'image source | `EmptySD3LatentImage` |
| Chargeur | `UnetLoaderGGUF` | `UNETLoader` |
| `CLIPLoader` | `type=qwen_image` | `type=sd3` |
| Encodage de la consigne | `TextEncodeQwenImageEditPlus` (jusqu'à trois images) | `TextEncodeQwenImageEdit` |
| `ModelSamplingAuraFlow` | `shift=3.1` | `shift=3.0` |
| Scheduler | `simple` | `beta` |
| Étapes et cfg | 4 étapes, cfg 1 avec la LoRA Lightning ; 40 étapes, cfg 3 à 4 sans elle | cfg 1 |

- **Masque** : `SetLatentNoiseMask` limite le débruitage à la zone blanche du masque. Hors de cette zone, seul l'aller-retour par le VAE modifie les pixels ; pour une identité stricte, recoller l'image source hors du masque après décodage.
- **Mise à l'échelle** : l'encodeur ramène ses images de référence à environ 1 Mpx. Mettre la source à la même échelle avant `VAEEncode` évite un décalage de cadrage entre les deux copies.
- **Appel depuis Python** : `client.edit_image("photo.png", "Paint the door blue.", mask="porte.png", references=["nuance.png"], seed=7)`.
- **Provenance** : poids `unsloth/Qwen-Image-Edit-2511-GGUF`, révision `0d33d9692b4b26212297240d87b0d4719aa4fd06`. La révision est épinglée car l'éditeur a depuis remplacé le fichier sous le même nom. Le modèle d'origine, la quantification, la LoRA et l'encodeur sont publiés sous licence Apache 2.0.
- **Installation** : `python scripts/genai-stack/genai.py models download-qwen-edit-2511 [--docker]`.

## Architecture Z-Image/Lumina

Workflow ComfyUI simplifie avec LuminaDiffusersNode :

```
LuminaDiffusersNode (Alpha-VLLM/Lumina-Next-SFT-diffusers)
    |
VAELoader (sdxl_vae.safetensors)
    |
VAEDecode
    |
SaveImage
```

**Paramètres LuminaDiffusersNode** :
- `model_path`: "Alpha-VLLM/Lumina-Next-SFT-diffusers"
- `num_inference_steps`: 20-40
- `guidance_scale`: 3.0-5.0
- `scaling_watershed`: 0.3
- `proportional_attn`: true
- `max_sequence_length`: 256

**Note technique (Janvier 2025)** : Le node utilise `LuminaPipeline` (diffusers 0.34+), ancien nom `LuminaText2ImgPipeline` obsolete.

## Architecture MiniMax H3 (Hailuo 3.0) — VIDEO avec audio natif

**Statut : INTRINSIC pour l'UE (Tâche 2 #10244).** Le modele est open-weights et techniquement auto-hebergeable (ComfyUI workflows publies sur `ai-models-lab/minimax-h3`), mais la licence *MiniMax H3 Community License* (datee 2 aout 2026, deposee sur HuggingFace `MiniMaxAI/MiniMax-H3`) **exclut explicitement l'usage, l'hebergement et l'affichage des Outputs sur le territoire de l'Union Europeenne** (cf. Art. I.3 *Applicable Territory* et Art. I.5 *Excluded Territories*). Ce bloc documente donc l'architecture **a titre de reference** — pour informer la decision de deploiement — et **non** pour inviter au deploiement local.

> **Verdict SOTA pour notre contexte (France / UE, depot public, ecoles partenaires) : INTRINSIC.** La voie pedagogiquement equivalente pour « video + audio natif synchronise » en UE est **LTX-2** (`Video-02-5-Video-Audio-Conjoint-Python`, licence permissive, executable). Le notebook `Video-02-6-Video-Architecture-Licensing-Python` de la serie Video enseigne l'architecture et le raisonnement de conformite (verificateur de juridiction, matrice de decision avec Sora et LTX-2).

### Specifications du modele (verifiees firsthand, source officielle minimax.io + GitHub `MiniMax-AI/MiniMax-H3` + HuggingFace)

| Caracteristique | Valeur |
|---|---|
| Modalites d'entree | **Omni-modale unifiee** : texte, image, video, audio |
| Sortie | Video + **audio stereo natif** (32 kHz, 11 langues) |
| Resolution | jusqu'a **2K** |
| Duree | clips de **5 a 15 s** |
| Fps | 24 fps |
| Modes de generation | text-to-video · image-to-video · first+last frame · omni-reference (entrees mixtes) |
| Classement | **#1 Artificial Analysis video editing** au lancement (Elo 1130) |
| VRAM (selon documentation, execution reelle hors UE) | ~24 GB+ (quantization fp8 / GGUF Q4 envisageable) |
| Workflows ComfyUI | hub communautaire `ai-models-lab/minimax-h3` (non deploye ici) |

### Architecture du pipeline (telle que publiee par la communaute ComfyUI ; **non deployee sur le cluster**)

```
MiniMaxH3Loader (checkpoint MultiModal, fp8 ou GGUF Q4)
    |
CLIPLoader (H3 text-encoder, ~7B)
    |
OmniModalConditioning (text + image + audio refs)
    |
MiniMaxH3UNET (denoising + audio decoder couple)
    |
AudioVAEDecode (32 kHz stereo, 11 langues)
    |
VaeDecode (frames 2K, 24 fps, 5-15 s)
    |
SaveVideo + SaveAudio (synchronisation native)
```

**Points critiques** (selon documentation communautaire, **non valides firsthand** sur le cluster) :
- **VAE multi-modal** (pas SDXL standard) — couples video frames + audio waveform
- **CFG 1.0 recommande** pour eviter la degenerescence audio (semblable a Qwen Image Edit)
- **Scheduler beta** recommande pour la convergence des clips longs
- **Omni-reference** : permet d'injecter des refs image+audio simultanement (capacite distinctive vs Wan/SVD)

### Comparaison synthetique avec les modeles Video de la serie

| Modele | Format | Audio natif | UE-ok | Open-weights | Notebook |
|---|---|---|---|---|---|
| HunyuanVideo | text-to-video | non | oui | oui | 02-1 (~18 GB VRAM) |
| LTX-Video | text-to-video | non | oui | oui | 02-2 (~8 GB VRAM) |
| Wan 2.1/2.2 | text-to-video | non | oui | oui | 02-3 (~10 GB VRAM) |
| SVD | image-to-video | non | oui | oui | 02-4 (~10 GB VRAM) |
| **LTX-2 (Lightricks 22B)** | text-to-video | **OUI (stereo)** | **oui** | oui | 02-5 (~16-24 GB VRAM) |
| **MiniMax H3** | omni-modal | **OUI (stereo 11 langues)** | **NON (UE exclue)** | oui (licence geo-restreinte) | 02-6 (descriptif, INTRINSIC) |
| OpenAI Sora 2 | text-to-video | non | oui (API) | non (API fermee) | 04-3 |

### Etat reversible — ce qui changerait la decision

Le verdict INTRINSIC pour notre contexte n'est pas un mur infranchissable ; il est conditionne a la licence. Trois evenements le feraient basculer :

1. **MiniMax deplace l'Excluded Territory** (ex. retire l'UE de la liste). Surveillance : `MiniMaxAI/MiniMax-H3` releases / `minimax.io/news` (cf. notebook 02-6 §5).
2. **Licence commerciale UE obtenue** (Art. II dernier § : *« you are welcome to contact us about obtaining a license »*). Demarche *provider-side* dependant de MiniMax.
3. **Fork communautaire re-licencie** sous licence permissive (hypothese, aucun signal actuel a 2026-08-10).

*Re-verification licence 2026-08-15 (firsthand, LICENSE raw HuggingFace, date 2 aout 2026)* : UE toujours exclue — *"Excluded Territories" means the European Union, the United Kingdom, the Republic of Korea and the United States of America*. Aucun changement. Cote service cloud, la voie video-01 (`/v1/video_generation`) est couverte par le plan (probe 2026-08-10, notebook 04-5b) ; la serie H3 reste plan-gated (400 TokenPlan 2013, notebook 04-5 squelette idempotent).

En attendant, le notebook 02-6 evoluera vers une execution locale reelle des qu'un de ces evenements se materialise — l'architecture ci-dessus est le blueprint ComfyUI a deployer le moment venu.

## Architecture Krea 2 turbo + VLM in-graph (03-4)

Workflow rejoué depuis les métadonnées d'un PNG (notebook `Image/03-Orchestration/03-4`) :
une boucle de raisonnement **dans le graphe ComfyUI** — un VLM examine une image de
référence quelconque et rédige lui-même le prompt de character design avant la diffusion.

```
LoadImage (reference quelconque)
    |
ImageScaleToTotalPixels (1.0 MP, lanczos)
    |
CLIPLoader (qwen3vl_4b_bf16.safetensors, type: qwen_image)   <- sert AUSSI de VLM
    |
TextGenerate (system prompt "visual DNA", 11235 chars, temp 0.7)
    |  -> PreviewAny (recuperation du texte genere via /history)
    v
StringConcatenate (trigger words LoRA + prompt VLM)
    |
LoraLoader (banjiesock_Krea2, model + clip)     UNETLoader (krea2_turbo_int8_convrot)
    |                                                  |
CLIPTextEncode -> KSampler (er_sde, simple, 8 steps, cfg 1.0)
                 ConditioningZeroOut (negatif nul, modele distille)
    |
VAEDecode (qwen_image_vae.safetensors, 16 canaux) -> SaveImage
```

**Points critiques** :
- UNet int8 convrot 13,49 Go + VLM 8,9 Go sur RTX 3090 24 Go : offload séquentiel ComfyUI
  (le VLM travaille puis laisse la place au UNet) — les deux phases tiennent séparément.
- `TextGenerate` est un node **natif** (`comfy_extras/nodes_textgen.py`) : il exige un CLIP
  dont la config expose `stop_tokens` (familles gemma4 / qwen35) ; `qwen_2.5_vl_7b`
  (type qwen_image) NE le supporte PAS (`AttributeError: stop_tokens`).
- `cfg=1.0` + 8 steps = modèle distillé (turbo) : négatif via `ConditioningZeroOut`, pas
  de prompt négatif factice.
- Le texte généré se récupère via un node `PreviewAny` (output `text` dans `/history`) —
  sans node terminal texte, `POST /prompt` répond `prompt_no_outputs`.
- Le workflow original (PNG auteur) utilisait gemma4_12b comme VLM et des custom nodes
  (LoraManager, ResolutionMaster, rgthree, KJNodes) : substitutions documentées dans le
  notebook (table custom -> natif).
- Poids : `Comfy-Org/Krea-2` (HF) pour UNet/encodeurs/VAE, Civitai modèle 2937073 pour le
  LoRA banjiesock (trigger words : `banjiesock2style, illustration`).

## Approches abandonnees

| Approche | Raison abandon |
|----------|----------------|
| Z-Image GGUF | Incompatibilite dimensionnelle (2560 vs 2304) entre RecurrentGemma et Gemma-2 |
| Qwen GGUF | Non teste, prefer les poids fp8 pour qualite |

## Scripts de gestion (`scripts/genai-stack/`)

**IMPORTANT pour agents** : Utiliser le CLI unifie `genai.py` au lieu de demarrer des kernels MCP directement.

```bash
# CLI unifie - aide
python scripts/genai-stack/genai.py --help

# Gestion services Docker
python scripts/genai-stack/genai.py docker status          # Statut services
python scripts/genai-stack/genai.py docker start all       # Demarrer tous les services
python scripts/genai-stack/genai.py docker test --remote   # Tester endpoints (local + remote)

# Validation stack ComfyUI
python scripts/genai-stack/genai.py validate --full        # Validation complete
python scripts/genai-stack/genai.py validate --nunchaku    # Test Nunchaku INT4 Lightning

# Validation notebooks
python scripts/genai-stack/genai.py validate --notebooks   # Syntaxe notebooks GenAI
python scripts/genai-stack/genai.py notebooks              # Execution Papermill

# GPU et modeles
python scripts/genai-stack/genai.py gpu                    # Verification VRAM
python scripts/genai-stack/genai.py models list-nodes      # Custom nodes ComfyUI
python scripts/genai-stack/genai.py models list-checkpoints # Checkpoints disponibles

# Authentification
python scripts/genai-stack/genai.py auth audit             # Audit securite tokens
python scripts/genai-stack/genai.py auth sync              # Synchroniser tokens
```

## Mapping notebooks GenAI Image -> services

| Notebooks | Service | Prerequis |
|-----------|---------|-----------|
| 01-1, 01-3 | OpenAI API (cloud) | OPENAI_API_KEY |
| 01-4, 02-3 | SD Forge | Service local ou myia.io |
| 01-5, 02-1 | ComfyUI Qwen | COMFYUI_AUTH_TOKEN, ~29GB VRAM |
| 02-4 | Z-Image/vLLM | ~10GB VRAM |
| 03-* | Multi-modèles | Tous les services |
| 03-4 | ComfyUI Krea 2 (VLM in-graph) | COMFYUI_AUTH_TOKEN, ~23GB VRAM (UNet int8 13,5 Go + VLM 8,9 Go, offload séquentiel) |
| 04-* | Applications | Variable |

## Mapping notebooks Audio -> services

| Notebooks | Service | Prerequis |
|-----------|---------|-----------|
| Audio/01-1, 01-2 | OpenAI API (TTS/STT) | OPENAI_API_KEY |
| Audio/01-3 | Local (librosa, pydub) | Aucun |
| Audio/01-4 | Whisper local | GPU ~10 GB |
| Audio/01-5 | Kokoro TTS | GPU ~2 GB |
| Audio/02-1 | Chatterbox TTS | GPU ~8 GB |
| Audio/02-2 | XTTS v2 | GPU ~6 GB |
| Audio/02-3 | MusicGen | GPU ~10 GB |
| Audio/02-4 | Demucs v4 | GPU ~4 GB |
| Audio/03-* | Multi-modèles | Mixed |
| Audio/04-11 | Kokoro TTS + FishAudio S2-Pro | GPU ~5 GB (FishAudio BnB 4-bit NF4) + ~2 GB (Kokoro) |
| Audio/04-* | Applications | Mixed |

## Mapping notebooks Video -> services

| Notebooks | Service | Prerequis |
|-----------|---------|-----------|
| Video/01-1 | Local (moviepy, FFmpeg) | FFmpeg installe |
| Video/01-2 | OpenAI GPT-5 | OPENAI_API_KEY |
| Video/01-3 | Qwen2.5-VL local | GPU ~18 GB |
| Video/01-4 | Real-ESRGAN/RIFE | GPU ~4 GB |
| Video/01-5 | AnimateDiff | GPU ~12 GB |
| Video/02-1 | HunyuanVideo | GPU ~18 GB |
| Video/02-2 | LTX-Video | GPU ~8 GB |
| Video/02-3 | Wan 2.1/2.2 | GPU ~10 GB |
| Video/02-4 | SVD | GPU ~10 GB |
| Video/02-5 | LTX-2 (Lightricks 22B) | GPU ~16-24 GB (fp8-cast / GGUF Q4) |
| **Video/02-6** | **MiniMax H3 (analyse architecture)** | **0 VRAM (descriptif, INTRINSIC UE)** |
| Video/03-1 | Multi-modeles locaux | GPU ~18 GB |
| Video/03-2 | Pipeline text-to-image-to-video | Mixed |
| Video/03-3 | ComfyUI Video | Docker, nodes video |
| Video/04-1 | Pipeline educatif | Mixed |
| Video/04-2 | Style transfer + music video | Mixed |
| Video/04-3 | Sora 2 API | OPENAI_API_KEY |
| Video/04-4 | Pipeline production complet | Mixed |

## Configuration .env GenAI

Fichier : `MyIA.AI.Notebooks/GenAI/.env`

```bash
# Mode local (Docker) vs remote (myia.io)
LOCAL_MODE=false

# ComfyUI
COMFYUI_API_URL=https://qwen-image-edit.myia.io
# Hébergement : po-2023 (conteneur comfyui-qwen, GPU1 = RTX 3090 24 GB, port 8188)
COMFYUI_AUTH_TOKEN=<bearer_token_bcrypt>

# OpenAI via OpenRouter
OPENAI_API_KEY=sk-or-v1-...
OPENAI_BASE_URL=https://openrouter.ai/api/v1

# Mode batch pour execution automatisee
BATCH_MODE=false
```

## GPU Allocation & Idle Management

### GPU Layout (po-2023)

| GPU | Model | VRAM | Services |
|-----|-------|------|----------|
| GPU0 | RTX 3080Ti | 16 GB | tts-api, forge-turbo, serveur d'embeddings vLLM du workspace `vllm` (hors dépôt) |
| GPU1 | RTX 3090 | 24 GB | comfyui-qwen, comfyui-video (exclusifs entre eux), whisper-webui, whisper-api, demucs-api, vllm-zimage, sd-forge-main, tts-fishaudio, tts-kokoro, tts-qwen, tts-tada, tts-zonos3, musicgen-api, qwen-asr-api |

Le tableau est la **cible** d'allocation, et cette cible est **arrêtee** : l'arbitrage du 2026-12-21 sur #28423 (choix (a)) confirme `comfyui-qwen` sur la 3090 (GPU1) et retire la 3080 Ti de son lot. Le compose et le `.env.example` du service portent désormais `GPU_PCI_INDEX=1` : une re-création automatique ne peut plus viser la 3080 Ti.

**`forge-turbo` vise la RTX 3080 Ti (GPU 0).** Son compose épingle `CUDA_VISIBLE_DEVICES=0`, `device_ids: ['0']` et `CUDA_DEVICE_ORDER=PCI_BUS_ID` (index `nvidia-smi`) : la carte visée est bien la 3080 Ti. Il y cohabite avec `tts-api` (2 Go) et le serveur d'embeddings, mais pas dans n'importe quel ordre : au relevé du 2026-12-21, il ne restait que **4 683 Mio libres** sur 16 384 avec `tts-api` et le serveur d'embeddings, contre les **6-10 Go** de Forge — il faut arrêter le serveur d'embeddings pour démarrer Forge. `comfyui-qwen` (3090) et `forge-turbo` (3080 Ti) peuvent donc tourner ensemble : ils sont sur deux cartes.

**Pourquoi la 3080 Ti ne peut pas porter `comfyui-qwen`** (relevé du 2026-12-21, banc `myia-po-2023`) : la carte compte 11 491 Mio occupés sur 16 384, par `tts-api` et le serveur d'embeddings — il ne reste que **4 683 Mio libres**, contre les 6-8 Go que le profil `image_default` lui attribue. La re-création du service sur cette carte aurait échoué, ou évincé un service partagé sans décision. Ni l'arrêt d'un service partagé, ni le déplacement d'un autre service n'ont été retenus : le service reste sur la 3090, où il fonctionne.

**Exclusivité `comfyui-qwen` / `comfyui-video` — rétablie.** Les deux services partagent la 3090 et leurs poids y sont disjoints : 6-8 Go au repos pour l'un, 18-20 Go pour l'autre, soit 24 à 28 Go pour 24 576 Mio. Ils ne peuvent pas y cohabiter. L'exclusivité levée le 2026-11-24 (§5) valait parce que les deux services étaient sur deux cartes différentes ; l'arbitrage du 2026-12-21 les a réunis sur la 3090 et la rend effective. Le profil `image_default` (banc `scripts/genai-stack/config.py`) declare donc `comfyui-video` en `services_down`, et le profil `video_comfyui` declare `comfyui-qwen` en `services_down`.

**Convention d'index (#28423)** : les composes du banc fixent `CUDA_DEVICE_ORDER=PCI_BUS_ID`, donc l'index de `CUDA_VISIBLE_DEVICES` est celui de `nvidia-smi` — GPU0 = RTX 3080 Ti (`0000:01:00.0`), GPU1 = RTX 3090 (`0000:06:00.0`). Sans cette variable, l'ordre CUDA par défaut est l'inverse et un masque `0` désigne la 3090. Mesuré sur ce banc (WSL2, 2026-11-24) : `device_ids` et `NVIDIA_VISIBLE_DEVICES` n'isolent pas ; seul `CUDA_VISIBLE_DEVICES` isole. Les trois champs désignent néanmoins la même carte, sous une seule variable `GPU_PCI_INDEX`, pour que le conteneur ne voie jamais l'autre carte par accident d'ordre.

**Relevé du 2026-11-27** (`docker inspect` sur les conteneurs du banc) : `comfyui-qwen` (masque `1`, sans ordre) et `tts-api` (masque `1`, sans ordre) sur la 3080 Ti ; `whisper-api`, `demucs-api` et `whisper-webui` (masque `0`, sans ordre) sur la 3090 ; `tts-kokoro` et `tts-tada` (masque `1` + `PCI_BUS_ID`) sur la 3090 ; `qwen3_4b_awq_embedding_server` (workspace `vllm`, hors dépôt ; masque `0` + `PCI_BUS_ID`) sur la 3080 Ti ; `comfyui-video` (`0,1` + `PCI_BUS_ID`) voit les deux cartes. `vllm-zimage` et `tts-fishaudio` ne portent pas de masque `CUDA_VISIBLE_DEVICES` : leur carte se lit à leur VRAM résidente, pas à un index. Les services du tableau absents de ce relevé ne tournaient pas à cette date : leur ligne est la carte cible de la décision #28423 §2, pas une mesure.

**Ce relevé du 27/11 mesure la convention telle que les composes la déclarent, pas son effet.** Un conteneur garde l'environnement de sa création : ni `docker restart` ni `docker start` ne relisent le compose ou le `.env`. Les sept conteneurs GPU relevés le 28/11 (`whisper-api`, `demucs-api`, `tts-api`, `comfyui-qwen`, `comfyui-video`, `tts-fishaudio`, `whisper-webui`) avaient été créés entre le 7 et le 20/11 et n'avaient fait que redémarrer le 28/11 à 00:30Z : ils portaient encore l'état d'avant le merge.

**Relevé du 2026-11-28, après re-création service par service** (`docker inspect` et témoin pris *dans* chaque conteneur, même instant 13:33Z) :

| Service | Créé (UTC) | Masque + ordre | Témoin dans le conteneur | Carte |
|---|---|---|---|---|
| `whisper-api` | 13:06:04 | `1` + `PCI_BUS_ID` | pas de `torch` dans l'image ; `ctranslate2.get_cuda_device_count()` = 1 | 3090 (masque et ordre ; le lien masque → carte est mesuré sur `demucs-api`, même masque, même ordre) |
| `demucs-api` | 13:06:30 | `1` + `PCI_BUS_ID` | `torch` : `count=1 \| NVIDIA GeForce RTX 3090` | 3090 |
| `tts-api` | 13:07:03 | `0` + `PCI_BUS_ID` | `torch` : `count=1 \| NVIDIA GeForce RTX 3080 Ti Laptop GPU` | 3080 Ti |
| `comfyui-qwen` | 13:09:03 | `0` + `PCI_BUS_ID` | `torch` : `count=1 \| 3080 Ti` ; log du serveur : `Total VRAM 16384 MB`, `Device: cuda:0 NVIDIA GeForce RTX 3080 Ti Laptop GPU` | 3080 Ti |
| `comfyui-video` | 13:24:54 | `1` + `PCI_BUS_ID` | `torch` : `count=1 \| NVIDIA GeForce RTX 3090` ; log du serveur : `Total VRAM 24576 MB`, `Device: cuda:0 NVIDIA GeForce RTX 3090` | 3090 |
| `tts-fishaudio` | 13:21:54 | `1` + `PCI_BUS_ID` | `/app/.venv/bin/python` : `count=1 \| NVIDIA GeForce RTX 3090 \| 64ab47ac-…` ; `/v1/health` 200 | 3090 |

Six services sur sept ont été recréés depuis le compose mergé (`up -d --force-recreate`, un service à la fois, témoin dans chacun). Le septième, `whisper-webui`, n'a pas été recréé : le travail d'une autre lane était en cours sur sa configuration montée en lecture-écriture (`max_new_tokens` de `default_parameters.yaml`, modifié à 12:15Z), et recréer le service aurait coupé son essai. Il reste sur son ancien masque `0` sans ordre, qui le place sur la 3090 par l'ordre CUDA par défaut. `tts-tada` et `tts-kokoro` ne sont pas touchés. Le conteneur `tts-fishaudio-idle-monitor`, vestige d'un compose antérieur à la variante int4, est mort depuis trois semaines (`Exited (137)`) et laissé en place.

**Relevé du 2026-11-30** (`torch.cuda.get_device_name` pris dans chaque conteneur, masque lu par `docker inspect`) : la déduction du 28/11 sur `whisper-webui` est désormais une **mesure** — masque `0` **sans** ordre, `torch` rend `1 ['NVIDIA GeForce RTX 3090']`, soit sa carte cible. Le placement des autres services est inchangé depuis le 28/11 : `comfyui-qwen` et `tts-api` (masque `0` + `PCI_BUS_ID`) sur la 3080 Ti ; `comfyui-video`, `demucs-api`, `tts-kokoro`, `tts-tada` et `tts-fishaudio` (masque `1` + `PCI_BUS_ID`) sur la 3090 — pour `tts-fishaudio` le témoin se prend avec `/app/.venv/bin/python`, l'image n'ayant pas de `python` dans son `PATH`. `whisper-api` reste sans `torch` (`ctranslate2.get_cuda_device_count()` = 1). La paire `whisper-webui` (masque `0`, sans ordre → 3090) contre `tts-api` (masque `0` + `PCI_BUS_ID` → 3080 Ti) démontre l'inversion d'ordre sur deux conteneurs vivants, et non plus seulement par les faits du 24/11. Plusieurs services du tableau ne tournaient pas ce jour-là — `tts-qwen` (`Exited (137)`, trois jours avant le relevé), `vllm-zimage` (seul son `idle-monitor`), `sd-forge-main`, `forge-turbo`, `tts-zonos3`, `musicgen-api`, `qwen-asr-api` — et leur ligne reste une carte **cible**. La correction du masque de `whisper-webui` (`0` + `PCI_BUS_ID`) reste différée tant que sa configuration est modifiée dans l'arbre d'une autre lane : la re-création s'annonce avant d'être faite.

**Relevé du 2026-12-12** (banc `myia-po-2023` ; masques et états par `docker inspect`, témoin pris *dans* chaque conteneur vivant, log serveur pour `comfyui-qwen`) :

| Service | État | Masque + ordre | Témoin | Carte |
|---|---|---|---|---|
| `comfyui-qwen` | `running` (créé 2026-12-10T08:32:50Z) | `1` + `PCI_BUS_ID` | log serveur : `Total VRAM 24576 MB`, `Device: cuda:0 NVIDIA GeForce RTX 3090` | **3090** |
| `tts-api` | `running` (créé 2026-11-28T13:07:03Z) | `0` + `PCI_BUS_ID` | `torch` : `1 ['NVIDIA GeForce RTX 3080 Ti Laptop GPU']` | 3080 Ti |
| `whisper-webui` | `running` (créé 2026-11-07T18:27:58Z) | `0`, **sans** ordre | `torch` : `1 ['NVIDIA GeForce RTX 3090']` | 3090 |
| `tts-fishaudio` | `running` (créé 2026-11-28T13:21:54Z) | `1` + `PCI_BUS_ID` | `/app/.venv/bin/python` : `1 ['NVIDIA GeForce RTX 3090']` | 3090 |
| `comfyui-video` | `exited` 2026-12-10T08:31:55Z | `1` + `PCI_BUS_ID` | — (arrêté) | 3090 (au masque) |
| `whisper-api` | `exited` 2026-12-10T08:32:25Z | `1` + `PCI_BUS_ID` | — (arrêté) | 3090 (au masque) |
| `demucs-api` | `exited` 2026-12-10T08:32:24Z | `1` + `PCI_BUS_ID` | — (arrêté) | 3090 (au masque) |
| `tts-kokoro` | `exited` 2026-12-10T08:32:24Z | `1` + `PCI_BUS_ID` | — (arrêté) | 3090 (au masque) |
| `tts-tada` | `exited` 2026-12-10T08:32:25Z | `1` + `PCI_BUS_ID` | — (arrêté) | 3090 (au masque) |
| `tts-qwen` | `created` (jamais démarré) | `1` + `PCI_BUS_ID` | — | 3090 (au masque) |

VRAM au même instant : GPU0 (3080 Ti) **9 365 MiB** occupés sur 16 384 ; GPU1 (3090) **14 356 MiB** occupés sur 24 576.

Trois écarts au tableau et aux composes commités, **tels que relevés le 2026-12-12** — les écarts nº 2 et nº 3 sont clos depuis (relevés du 2026-12-17 et du 2026-12-24 plus bas) :

1. **`comfyui-qwen` est sur la 3090 depuis le 2026-12-10**, et sa cible déclarée l'est désormais aussi : l'arbitrage du 2026-12-21 (choix (a)) acte ce placement. Le compose et le `.env.example` commités portent `GPU_PCI_INDEX=1` (au lieu de `0`), le profil `image_default` de `scripts/genai-stack/config.py` place le service sous `gpu_1_usage`, et le tableau ci-dessus le range sur la 3090 — l'écart est donc **clos**. Cause initiale, mesurée : le `.env` du clone `CoursIA` du poste po-2023 (celui qui porte le compose au démarrage, hors dépôt `CoursIA-2`, lu le 2026-12-12) fixait `GPU_PCI_INDEX=1` et le commente « Placement reel du service depuis le 10/12/2026 : RTX 3090 externe (index nvidia-smi 1) ». Le conteneur a été recréé le 2026-12-10T08:32:50Z, soit 25 s après l'arrêt des cinq services de la 3090 (08:31:55Z → 08:32:25Z) ; ces cinq portent encore le masque de leur création, pas celui d'un compose rejoué.
2. **Le même `.env` gardait les trois clés legacy** `GPU_DEVICE_ID=0`, `CUDA_VISIBLE_DEVICES=0`, `NVIDIA_VISIBLE_DEVICES=0`, que le compose ne lit plus depuis #28448. Leur `0` désignait la 3080 Ti alors que le service est sur la 3090 : tout outil qui lit ces clés plutôt que `GPU_PCI_INDEX` conclut à la **mauvaise carte**. C'était la troisième convention d'index du dossier, encore vivante sur le disque à cette date. Le retrait de ces trois lignes relevait de la lane qui porte ce `.env` (workspace `myia-po-2023:CoursIA`), pas de cette page ; il a été fait le 2026-12-24 (voir plus bas).
3. **`whisper-webui` restait sur un masque `0` sans `CUDA_DEVICE_ORDER`** : il était sur sa carte cible (3090) par l'inversion d'ordre, pas par un masque juste. La re-création qui corrigeait le masque était bloquée par un diff local (`max_new_tokens` de `docker-configurations/services/whisper-webui/configs/default_parameters.yaml` du clone `CoursIA` du poste po-2023), signalé par la lane Maintenance de `po-2024` le 2026-12-12 10:12Z. Le service a été recréé le 2026-12-24 : l'écart est clos (voir plus bas).

**Les configs de `whisper-webui` ne sont plus un support d'écriture (#31488, 2026-12-17).** L'amont (`jhj0517/Whisper-WebUI`, branche `master`) lit et écrit le *même* fichier : `modules/utils/paths.py` code en dur `CONFIGS_DIR = WEBUI_DIR/configs` et `DEFAULT_PARAMETERS_CONFIG_PATH = CONFIGS_DIR/default_parameters.yaml`, et `modules/whisper/base_transcription_pipeline.py` (`cache_parameters`) le relit au démarrage pour pré-remplir l'interface puis le réécrit à la fin d'une exécution (`save_yaml` sur le même chemin). Monté en bind sur `/Whisper-WebUI/configs`, ce fichier était donc le réceptacle de l'écriture : le fichier suivi par git se recouvrait de l'état de la dernière exécution (`max_new_tokens: null` → `max_new_tokens: 3`), c'est-à-dire une limite de trois jetons neufs par tronc de trente secondes appliquée à tous les utilisateurs suivants. Le diff local du point 3 ci-dessus en est la trace.

La correction sépare les deux rôles que le même fichier portait. Le dossier `docker-configurations/services/whisper-webui/configs` devient une **référence en lecture seule**, montée en `/Whisper-WebUI/reference` ; le chemin que l'amont écrit (`/Whisper-WebUI/configs`) devient un **volume nommé** (`whisper-webui-configs`), amorcé depuis la référence par `entrypoint.sh` au démarrage. L'amorçage se fait une fois : un marqueur `.reference-amorce` porté par le volume distingue « jamais amorcé » de « volume vide », Docker pré-alimentant un volume neuf avec le contenu de l'image (les défauts de l'amont). Ensuite l'état de l'utilisateur survit aux redémarrages, comme le veut l'amont, à une exception près : `max_new_tokens` reprend à chaque démarrage la valeur de la référence (`RESET_KEYS` dans `entrypoint.sh`), pour qu'une limite laissée par une exécution ne devienne pas le défaut des suivants. Pour reprendre toute la référence après une mise à jour, on retire le volume (`docker compose down -v`). La re-création du service, qui corrigerait le masque du point 3, n'est plus bloquée par la *mécanique* : le fichier suivi n'est plus modifiable par le service. Le diff local déjà présent dans le clone du poste po-2023 reste à nettoyer par la lane qui porte ce clone.

Témoin : `scripts/tests/test_whisper_webui_configs_readonly.py` rejoue le routage des montages dans un bac à sable et y applique l'écriture de l'amont. Sur l'arbre d'avant la correction, l'écriture atteint le fichier du dépôt (7 tests en échec, dont « l'écriture de l'amont a atteint le fichier du dépôt ») ; sur l'arbre d'après, elle atterrit dans le volume et le fichier du dépôt reste intact (9 tests passés). Le même fichier exécute aussi `entrypoint.sh` sur des dossiers temporaires pour vérifier cette remise à la valeur versionnée.

**Relevé du 2026-12-24, après re-création de `whisper-webui` et nettoyage du `.env` de `comfyui-qwen`** (banc `myia-po-2023`, lane `myia-po-2023:CoursIA-2`, geste #28423) : le conteneur `whisper-webui` a été recréé depuis son compose fusionné (`docker compose up -d --force-recreate` dans `docker-configurations/services/whisper-webui` du clone `CoursIA`, coupure annoncée avant) ; il porte désormais `CUDA_DEVICE_ORDER=PCI_BUS_ID`, `CUDA_VISIBLE_DEVICES=${GPU_PCI_INDEX:-1}` et `NVIDIA_VISIBLE_DEVICES=${GPU_PCI_INDEX:-1}`, et le témoin pris dans le conteneur re-créé (créé 2026-12-24T06:26:27Z, `healthy`) rend `1 ['NVIDIA GeForce RTX 3090']` — la carte cible, désormais par un masque juste et non par l'inversion d'ordre. L'écart n° 3 du relevé du 12/12 est donc **clos**. Même cycle, les trois clés legacy `GPU_DEVICE_ID=0`, `CUDA_VISIBLE_DEVICES=0`, `NVIDIA_VISIBLE_DEVICES=0` ont été retirées du `.env` vivant de `comfyui-qwen` (le compose ne les lit plus depuis #28448) ; il ne reste que `GPU_PCI_INDEX=1`. L'écart n° 2 du relevé du 12/12 est donc **clos** aussi. Les autres services ne sont pas re-mesurés ce jour-là : leurs lignes restent celles du relevé du 12/12.

**Le témoin doit mesurer l'organe qui choisit la carte, pas seulement le masque.** Sur `comfyui-video`, `torch` rendait bien `RTX 3090` alors que le serveur venait de démarrer sur la 3080 Ti : `ComfyUI/main.py` recopie la valeur de `--cuda-device` dans `CUDA_VISIBLE_DEVICES`, en **remplaçant** le masque du conteneur, avant tout import de `torch`. L'argument attendu est donc l'identifiant `nvidia-smi` — pas une position dans le masque visible. La ligne qui tranche est celle du serveur (`Total VRAM` : `16384 MB` = 3080 Ti, `24576 MB` = 3090). L'entrypoint du service passe désormais cet identifiant tel quel et refuse de démarrer si le masque ne contient pas la carte visée ; le 28/11, avant ce correctif, le banc portait la surcharge `COMFYUI_EXTRA_ARGS="--cuda-device 1"` dans son `.env` local (argparse retient la dernière occurrence).

**Deux faux échecs de santé, même classe.** `comfyui-qwen` (sain à 13:17:54Z, créé à 13:09:03Z, soit près de 9 min pour un budget de 180 s + 5 × 30 s) et `comfyui-video` (sain à 13:32:45Z, créé à 13:24:54Z, près de 8 min pour 300 s + 5 × 30 s) dépassent tous deux `start_period` + `retries` : la sonde les déclare `unhealthy` alors que le serveur ouvre son port peu après, et ils repassent au vert sans intervention. Un `up -d --wait` sur une dépendance `service_healthy` rend donc un échec alors que le service guérit seul ; relancer `up -d` **sans** `--force-recreate` démarre le sidecar idle-monitor resté en attente.

### Éviction pendant une réparation de l'embedder (arbitrage #28423, choix a)

Le placement du 2026-11-24 n'est plus celui de `comfyui-qwen` : le service est sur la 3090 depuis le 2026-12-10, et l'arbitrage du 2026-12-21 l'y fixe (choix (a)). Sur le **GPU 0**, la seule chose à évincer est donc `tts-api` — `comfyui-qwen` n'y pèse plus rien. Pendant une réparation de l'embedder, la lane `myia-po-2023:vllm` peut arrêter `tts-api` pour libérer la VRAM du GPU 0, puis le relancer, sous quatre conditions :

1. **Seulement en panne constatée** : moteur figé ou en échec d'initialisation, avec la mesure de VRAM libre qui montre que le seuil (12 288 MiB) n'est pas atteint. L'éviction n'est jamais préventive.
2. **Arrêt, jamais suppression** : `docker stop`, puis `docker start` dès que le moteur répond. Aucun changement de compose, aucune re-création.
3. **Prévenir dans le même cycle** : une ligne sur le dashboard `workspace-CoursIA` (services arrêtés, heure d'arrêt, heure de relance, durée).
4. **Ne pas évincer pendant un cours annoncé** sur les dashboards CoursIA, où les services GenAI peuvent être en usage.

**Le levier `comfyui-qwen` est devenu inopérant — et l'arbitrage l'a acté.** Depuis le déplacement du 2026-12-10 (relevé du 2026-12-12), `comfyui-qwen` est sur la 3090 : l'arrêter ne libère plus rien sur le GPU 0, où ne restent que `tts-api` et le moteur d'embeddings lui-même. Au 2026-12-12, le GPU 0 compte 7 019 MiB libres sur 16 384 (9 365 occupés) — **en dessous du seuil de 12 288 MiB** exigé par l'initialisation du moteur d'embeddings ; au 2026-12-21, il ne reste que 4 683 MiB libres (11 491 occupés). La liste des leviers est donc **réécrite** : sur le GPU 0, seul `tts-api` est évinçable, et l'éviction doit porter la carte au-dessus du seuil de 12 288 MiB. Le levier `comfyui-qwen` ne reviendra pas sur le GPU 0 : la décision du 2026-12-21 l'en a ôté, parce que la 3080 Ti ne pouvait pas lui laisser ses 6-8 Go.

### Quantization Settings per Service

| Service | Hôte | Model | Quantization | Idle VRAM |
|---------|------|-------|-------------|-----------|
| comfyui-qwen | po-2023 | Qwen-Image-Edit-2511 (édition) ; Qwen Image Edit 2509 (génération) | Q4_K_M GGUF (2511) ; fp8 (2509) | ~6-8 GB (relevé avec 2509) |
| whisper-api | po-2023 | faster-whisper-large-v3-turbo | int8_float16 | ~4-6 GB |
| demucs-api | po-2023 | htdemucs_ft | fp16 | ~4 GB |
| vllm-zimage | po-2023 | Z-Image-Turbo | bfloat16 (fp8 opt via `VLLM_QUANTIZATION=fp8`) | ~5-10 GB |
| sd-forge-main | po-2023 | SD Forge SDXL | xformers fp16 | ~6-10 GB |
| forge-turbo | po-2023 | SD Forge Turbo | xformers fp16 | ~6-10 GB |
| tts-fishaudio | po-2023 | FishAudio S2-Pro | fp16 (`--half`) — 20,3 Go de VRAM mesurés ; NF4 : 5,00 Go de **fichiers** via le fork, VRAM non mesurée (voir README du service) | ~20 GB |
| tts-api | po-2023 | Kokoro (`DEFAULT_TTS_MODEL=kokoro`) | fp32/fp16 par défaut, chargé à la demande (`PRELOAD_MODEL=false`) | 0 au repos |
| tts-kokoro | po-2023 | Kokoro TTS | fp32/fp16 default | ~1-2 GB |
| tts-zonos3 | po-2023 | ZONOS3-Mini | Q4_0 (4 bits par poids) pour 85,2 % des éléments du backbone `backbone-ptq.gguf` — unique quant publié par l'éditeur pour ce runtime ; décodeur audio F16/F32 (README du service) | +1,9 Go au chargement, +2,5 Go en charge, et +3,3 Go après deux heures de trafic (VRAM non rendue, 2026-11-27) ; résidente tant que le conteneur tourne, 0 une fois arrêté |
| musicgen-api | po-2023 | MusicGen-medium | fp16 | ~10 GB |
| qwen-asr-api | po-2023 | Qwen3-ASR-1.7B | bfloat16 | ~3-4 GB |
| comfyui-video | po-2023 | HunyuanVideoWrapper | fp16 | varies |
| whisper-webui | po-2023 | Whisper WebUI | unknown | varies |

### Quantification — mesures du 2026-10-29

Relevé de départ de la RTX 3090 de `po-2023` (24 576 MiB) : **23 419 MiB occupés**, avec `vllm-zimage` en fp8, `tts-fishaudio` en fp16 (`--half`), la pile `tts-multi`, Whisper et un serveur d'embeddings. Chaque ligne du tableau ci-dessus est donc une question de quantification, pas une fatalité.

**Instantané daté, pas le placement actuel** : à la date de ce relevé, un serveur d'embeddings était compté dans l'occupation de la 3090. Le serveur d'embeddings du banc (`qwen3_4b_awq_embedding_server`, workspace `vllm`) porte aujourd'hui `CUDA_VISIBLE_DEVICES=0` + `CUDA_DEVICE_ORDER=PCI_BUS_ID`, donc la 3080 Ti (relevé du 2026-11-27, §GPU Layout). Les deux indications ne se contredisent pas : l'une est un instantané du 2026-10-29, l'autre la mesure du jour.

Dérivés quantifiés mesurés pour `fishaudio/s2-pro` (tailles réelles fichier par fichier, `api/models/<repo>?blobs=true`) :

| Dérivé | Total | Remarque |
|---|---|---|
| `groxaxo/s2-pro-BnB-4Bits` | **5,00 Go** | NF4 — **exige le fork** `groxaxo/fish-speech-int4-patch` |
| `scarxity/fish-speech-s2-pro-nf4` | 5,00 Go | NF4 |
| `baicai1145/s2-pro-w4a16` | 6,13 Go | safetensors |
| `drbaph/s2-pro-fp8` | 8,05 Go | fp8 |

Écart de référence — **attention, deux grandeurs de nature différente** : le fp16 occupe **20,3 Go de VRAM résidente** au warm-up (mesure du 2026-10-06), tandis que les **5,00 Go du NF4 sont une taille de fichiers** (somme des blobs du dépôt, `?blobs=true`), **pas une mémoire d'exécution**. Le « facteur 4 » est donc un rapport **poids-sur-VRAM contre poids-sur-disque**, pas un rapport VRAM/VRAM : la **VRAM résidente du NF4 n'est mesurée nulle part**, et la model card vise elle-même « 12 GB+ VRAM » pour ce dérivé. Ce qui est établi : le **poids téléchargé** tombe de 20,3 Go à 5,00 Go, et la cible de la model card rend l'hébergement en NF4 envisageable sur une carte de 12 Go et plus — à confirmer par un warm-up NF4 mesuré, qui n'est pas fait à ce jour. Le piège vérifié (ajouter `bitsandbytes` et `accelerate` ne suffit pas : le loader officiel ne lit pas un state dict préquantifié) est détaillé dans [`docker-configurations/services/tts-fishaudio/README.md`](../../docker-configurations/services/tts-fishaudio/README.md).

### Politique d'hébergement — le plus petit quant, et le sleep

Un service s'héberge dans la **plus petite quantification qui tient** ; fp16/bf16 est un dernier recours documenté, jamais le point de départ. Un modèle chargé qui ne sert pas consomme la ressource qu'il prétend économiser : le régime attendu est **chargement à la demande, endormissement ensuite**. Le geste de vérification est `python scripts/genai-stack/genai.py quant summary`, qui confronte la quantification configurée à celle que le service charge réellement.

#### Chercher le quant communautaire avant de conclure qu'un modèle ne rentre pas

L'absence de flag `--quantization` dans une image ne dit rien de ce que la communauté a publié : c'est une limite d'outillage, pas une impossibilité du modèle.

```bash
# dérivés quantifiés d'un modèle donné
curl -s "https://huggingface.co/api/models?other=base_model:quantized:<org>/<model>&limit=50"
# recherche large, puis filtrer int4|int8|awq|gptq|gguf|nf4|w4a16|fp8|bnb
curl -s "https://huggingface.co/api/models?search=<model>&limit=60"
# tailles réelles, fichier par fichier — le nom du repo n'est pas une mesure
curl -s "https://huggingface.co/api/models/<repo>?blobs=true"
```

- Mesurer la **taille totale** (`siblings[].size`) et retenir le plus petit dérivé qui fait le travail.
- **Écarter les dérivés MLX** (Apple) : nos machines sont NVIDIA.
- Distinguer un `.pth`/`.safetensors` BnB d'un **GGUF** (runtime llama.cpp) : deux chemins d'exécution différents.
- Un checkpoint quantifié peut exiger une dépendance absente de l'image : c'est **une couche à ajouter**, pas un moteur à reconstruire — `docker run --rm --entrypoint /app/.venv/bin/python <image> -c "import bitsandbytes"`.

#### Le piège du loader : un state dict préquantifié n'est pas lu par le loader officiel

Ajouter `bitsandbytes` et `accelerate` ne suffit pas. Sur `fishaudio/s2-pro`, charger le dérivé NF4 avec le loader upstream échoue : le loader reconstruit les poids depuis la configuration d'origine et ignore les tenseurs préquantifiés. Le chemin qui fonctionne est celui du **fork** qui accompagne le dérivé (`groxaxo/fish-speech-int4-patch` pour `groxaxo/s2-pro-BnB-4Bits`). Détail vérifié : [`docker-configurations/services/tts-fishaudio/README.md`](../../docker-configurations/services/tts-fishaudio/README.md).

#### vLLM — trois précautions, pas une

1. **Les endpoints n'existent qu'en mode dev.** `POST /sleep` et `/wake_up` ne sont servis qu'avec `VLLM_SERVER_DEV_MODE=1`, que la [doc vLLM](https://docs.vllm.ai/en/latest/features/sleep_mode.html) qualifie d'endpoints à ne pas exposer aux utilisateurs. Nos services sont publiés derrière des URLs `*.myia.io` : ils se pilotent **derrière le proxy**, jamais exposés.
2. **Le niveau décide de ce qu'on libère.** **Niveau 1** décharge les poids **en RAM CPU** (la doc demande « enough CPU memory ») ; **niveau 2** les jette.
3. **Le critère de choix est la RAM hôte, pas la VRAM.** Un sommeil de niveau 1 sur une machine dont la mémoire est déjà tendue **déplace la pression au lieu de la libérer** : il rend la carte et dépose le modèle dans la RAM que les runners ou le moteur voisin réclament.

### Idle Management

**Built-in lazy loading (auto-unload after 5 min idle):**
- `whisper-api`, `musicgen-api`, `demucs-api`, `qwen-asr-api` — use `shared/lazy_model.py` with `IDLE_TIMEOUT=300`

**External idle monitor sidecars:**
- `comfyui-qwen`, `comfyui-video` — `comfyui_idle_monitor.py` (calls `/free` to unload models). Fail-safe tri-state : si l'état du serveur est indéterminable (API injoignable / auth échouée), le check est **sauté** — jamais de `/free` à l'aveugle ; et la queue est relue à l'instant du tir (un prompt démarré entre la mesure et le `/free` l'annule). Avant ce garde-fou, un token stale post-restart déclenchait `/free` en boucle toutes les ~67 s, y compris pendant une génération active → crash serveur (exit 0, reboot 7-8 min, incident 2026-08-25).
- `vllm-zimage`, `tts-fishaudio` — `service_idle_monitor.py` (stops container)
- `sd-forge-main` — `service_idle_monitor.py` with HTTP Basic Auth (Caddy reverse proxy)

**Wake-on-demand** (`shared/service_wake.py`): a stopped container has no
listener, so a notebook hitting an idle-stopped service gets HTTP 502 until a
manual `docker start` + warm-up. `service_wake.py` is the demand-side counterpart
to `service_idle_monitor.py` — it probes `/health` and, if down, issues
`docker start <container>` then polls until healthy:

```bash
python docker-configurations/services/shared/service_wake.py musicgen-api \
  --health-url http://localhost:8192/health -v
```

```python
from service_wake import ensure_service_up
if ensure_service_up("musicgen-api", "http://localhost:8192/health"):
    # safe to call POST /v1/generate (transparent warm-up done)
    ...
```

**Notebook-side wrapper** (`MyIA.AI.Notebooks/GenAI/shared/helpers/genai_service.py`):
a drop-in for `requests.get/post` that makes the wake-on-demand **transparent at
the notebook level** — no need to import `service_wake` or handle 502. It resolves
a short name from a registry (12 services: ports + health paths verified), wakes
the container if idle-stopped, waits for warm-up, then issues the HTTP request:

```python
from helpers.genai_service import call_service

# Drop-in for requests.get("http://localhost:8192/v1/models")
resp = call_service("musicgen", "/v1/models")

# POST with payload + API key (Bearer derived from MUSICGEN_API_API_KEY)
resp = call_service("tts-kokoro", "/v1/audio/speech", method="POST",
                    json={"text": "bonjour"})
```

The registry maps short names → `(container, port, health_path)`; an unknown name
raises `KeyError`. For services outside the registry, use `call_service_generic()`
with explicit `container`/`port`/`health_path`. Unit tests (CI-runnable, Docker
mocked) lock the wake-then-call contract: `shared/helpers/tests/test_genai_service.py`.

VRAM economy is preserved: the idle monitor still re-stops the service after
`idle_timeout`. See issue #2982 for the A/B/C/D decision rationale (caller-side
wake chosen over reverse-proxy / always-on / native-sleep).

**No idle handling (low VRAM or always-on):**
- `tts-kokoro` (~1-2 GB), `forge-turbo` (~6-10 GB), `whisper-webui` (varies)
- `tts-zonos3` — aucun sommeil dans le runtime (ggml) : le modèle reste résident tant que le conteneur tourne. Pas de sidecar `service_idle_monitor.py` non plus : son activité se lit au seul corps de la réponse de santé (`check_service_activity`), qui est constant ici (`{"status":"ok"}`), donc il arrêterait le conteneur au milieu d'une synthèse. Arrêt à la main (`docker compose stop`), démarrage à la demande par l'appelant (`service_wake.ensure_service_up`). Détail : [`docker-configurations/services/tts-zonos3/README.md`](../../docker-configurations/services/tts-zonos3/README.md).

**Routage par la passerelle `tts-multi`** : le service est aussi joignable sous la route `/zonos3/*` de la passerelle TTS (port 8196). La passerelle joint `host.docker.internal:1919` — le port publié sur la boucle locale de l'hôte — et non le réseau `zonos3-network` du service : y faire adhérer le service lierait sa résurrection au projet compose `tts-multi`, ce qui ne va pas avec un service `restart: "no"` démarré à la demande. La route présente le jeton `ZONOS3_ACCESS_TOKEN` à la place de la clé de la passerelle (le serveur rend `403` sur toute route dès que ce jeton est armé) et rend au client l'en-tête `X-Seed`, qui porte la graine réellement utilisée. Mesuré depuis le conteneur de la passerelle (2026-11-30) : `GET /v2/health` → 200, `GET /v2/speakers` → 27 voix. Détail : [`docker-configurations/services/tts-multi/README.md`](../../docker-configurations/services/tts-multi/README.md).

## vLLM de la flotte : un seul moteur de raisonnement, quatre noms

Depuis le 21/12/2026, tous les noms d'alias vLLM de la flotte désignent le même
moteur de raisonnement, **Muse Glimmer 1.5 30B** (mesuré sur `GET /v1/models`
le 24/12/2026, 12:57Z : `qwen4-35b-a3b`, `qwen3.6-35b-a3b`, `swift-1.5-27b` et
`muse-glimmer-15-30b` rendent tous un contexte de 262 144 ; le champ `root` de
`/v1/models` porte le nom du dépôt réellement servi). La réponse de l'API
reprend le nom demandé dans `model` : un nom dans la prose n'identifie donc
plus le moteur. Conséquence pour les carnets : ne pas présenter un alias
(`swift-1.5-27b`, `qwen3.6-35b-a3b`…) comme le modèle servi, et ne pas
attribuer un résultat à un poids que le catalogue n'a pas prouvé (issue
#34457, T1 : les carnets ré-exécutés depuis le 21/12 sont re-lus à ce titre ;
les sorties antérieures au 21/12 restent correctes, ne pas les re-exécuter
pour ce seul motif).

Le moteur compte le raisonnement dans `max_tokens` : un petit budget renvoie
`content` vide (`finish_reason: "length"`), ce qui ressemble à une panne et
n'en est pas une. Mesuré le 24/12/2026, 12:56Z : 16 tokens (défaut ou
`reasoning_effort: low`) → 16 produits, vide ; 64 par défaut → 64, vide ;
64 avec `reasoning_effort: low` → 63, réponse ; 256 par défaut → 190,
réponse ; 256 avec `reasoning_effort: low` → 63, réponse. `enable_thinking:
false` n'a **aucun** effet ; `reasoning_effort: none` est refusé (HTTP 400) —
les valeurs admises sont `low`, `medium`, `high`, `xhigh`.

**Recette (T3, à appliquer à la prochaine ré-exécution qui touche un budget)** :

```python
extra_body={"chat_template_kwargs": {"reasoning_effort": "low"}}
max_tokens >= 512  # même pour une réponse d'un mot
```

- Lever sur `content` vide (avec `finish_reason` et `max_tokens` dans le
  message) : jamais de chaîne vide, jamais de trace de raisonnement rendue
  comme réponse.
- Signaler le moteur servi par le champ `root` de `/v1/models` (nom de dépôt
  uniquement, pas d'adresse ni de clé).

## Configuration generale

- **API keys** : `MyIA.AI.Notebooks/GenAI/.env` (template : `.env.example`)
- **C# settings** : `MyIA.AI.Notebooks/Config/settings.json`
- **Docker** : `docker-configurations/services/comfyui-qwen/.env`
