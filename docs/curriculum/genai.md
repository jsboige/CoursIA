<!--
  FICHIER GENERE — ne pas editer a la main.
  Cette page de parcours est derivee du catalogue de notebooks par
  scripts/notebook_tools/generate_parcours.py, puis regeneree chaque jour
  sur `main` par .github/workflows/catalog-cron.yml. Toute edition manuelle
  sera silencieusement ecrasee au prochain passage du cron. Pour corriger
  une derive (comptes, enumerations), corriger la SOURCE (le catalogue /
  les metadonnees de notebook) ou le generateur — jamais cette page.
  Cf .claude/rules/catalog-pr-hygiene.md (les artefacts generes
  appartiennent a l'automatisation).
-->

# GenAI Multimodale

**Génération d'images, audio, vidéo et texte**

Génération d'images (DALL-E, Stable Diffusion, Qwen, ComfyUI), synthèse vocale, génération musicale, vidéo, et orchestration de modèles. Inclut les workflows Vibe-Coding et les pipelines de production.

## Statistiques

| Métrique | Valeur |
|----------|--------|
| Notebooks | 376 |
| PRODUCTION | 0 |
| BETA | 348 |
| ALPHA | 28 |

## GenAI/00-GenAI-Environment (11 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [GenAI Environment Setup - CoursIA](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-1-Environment-Setup-Python.ipynb) | BETA | Non |
| 2 | [GenAI Environment 00-10 — Le job et son observabilité](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-10-Job-et-observabilite-CSharp.ipynb) | BETA | Non |
| 3 | [GenAI Environment 00-10 — Le job et son observabilité](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-10-Job-et-observabilite-Python.ipynb) | BETA | Non |
| 4 | [Docker Services Management - GenAI](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-2-Docker-Services-Management-Python.ipynb) | BETA | Non |
| 5 | [Configuration des API Endpoints](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-3-API-Endpoints-Configuration-Python.ipynb) | BETA | Non |
| 6 | [Environment Validation - GenAI](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-4-Environment-Validation-Python.ipynb) | BETA | Non |
| 7 | [00-5: ComfyUI Local - Test Rapide](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-5-ComfyUI-Local-Test-Python.ipynb) | BETA | Non |
| 8 | [Deploiement Docker Local des Services GenAI](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb) | BETA | Non |
| 9 | [GenAI Environment — Terminal pour les longs…](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-7-Terminal-Long-Runs-Python.ipynb) | BETA | Non |
| 10 | [GenAI Environment 00-8 — Admission : la charge de…](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-8-Admission-et-charge-partagee-Python.ipynb) | BETA | Non |
| 11 | [GenAI Environment 00-9 — La file de réservation et…](../../MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/GenAIEnv-00-9-File-de-reservation-et-equite-Python.ipynb) | BETA | Non |

## GenAI/3D (14 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [3D-01 — NeRF from scratch : représenter une scène 3D…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-01-NeRF-Depuis-Zero-Python.ipynb) | BETA | Non |
| 2 | [3D-02 — Critique de NeRF : cinq limitations mesurées](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-02-NeRF-Critique-Python.ipynb) | BETA | Non |
| 3 | [3D-03 — Gaussian Splats : la transition du volume…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-03-Gaussian-Splats-Concepts-Python.ipynb) | BETA | Non |
| 4 | [3D-04 — 3DGS avec gsplat : brancher le vrai moteur](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-04-3DGS-From-Scratch-with-gsplat-Python.ipynb) | BETA | Non |
| 5 | [3D-05 — Tradeoffs d'optimisation 3DGS : densification,…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-05-3DGS-Optimization-Tradeoffs-Python.ipynb) | BETA | Non |
| 6 | [3D-07 — Générer les niveaux d'une hiérarchie ensemble :…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-07-Flow-Matching-Voxel-Joint-Python.ipynb) | BETA | Non |
| 7 | [3D-08 — Rendu analytique contre radiance field : quand…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-08-Rendu-Analytique-vs-Radiance-Field-Python.ipynb) | ALPHA | Non |
| 8 | [3D-09 — Des photos au MNT : reconstruire et contrôler…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-09-Photogrammetrie-MNT-Python.ipynb) | BETA | Oui |
| 9 | [3D-10 — SIG web : couches, repères et niveaux de détail](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-10-SIG-3D-Tiles-Python.ipynb) | BETA | Oui |
| 10 | [3D-12 — Perte équilibrée : pourquoi la cross-entropy…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-12-Perte-Equilibree-Voxel-Python.ipynb) | BETA | Oui |
| 11 | [3D-13 — Le jouet 64³ sur GPU : l'effondrement mesuré,…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-13-Jouet-64-Voxels-GPU-Python.ipynb) | ALPHA | Non |
| 12 | [3D-14 — Dust et Sand3D : écrire un objet 3D comme un…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-14-Dust-Sand3D-Programme-3D-Python.ipynb) | BETA | Non |
| 13 | [3D-15 — OneCurve-GS : une courbe de tonalité partagée,…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-15-OneCurve-GS-Basse-Lumiere-Python.ipynb) | BETA | Non |
| 14 | [Gen3D-16 — Le checkpoint JoVox-64 exécuté : image…](../../MyIA.AI.Notebooks/GenAI/3D/Gen3D-16-JoVox-64-Checkpoint-Python.ipynb) | BETA | Non |

## GenAI/AgentFramework (2 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [AgentFramework-08-MCP : Model Context Protocol et…](../../MyIA.AI.Notebooks/GenAI/AgentFramework/AgentFramework-08-MCP-Python.ipynb) | BETA | Oui |
| 2 | [Jeu de devinette : Père Fouras vs Laurent Jalabert](../../MyIA.AI.Notebooks/GenAI/AgentFramework/AgentFramework-14-Fort-Boyard-Python.ipynb) | BETA | Non |

## GenAI/Audio (53 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [OpenAI TTS - Synthese Vocale par API](../../MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-1-TTS-Par-API-Intro-Python.ipynb) | BETA | Non |
| 2 | [OpenAI Whisper STT - Reconnaissance Vocale par API](../../MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-2-STT-Par-API-Python.ipynb) | BETA | Non |
| 3 | [Opérations de Base sur l'Audio](../../MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb) | BETA | Non |
| 4 | [Whisper Local - Transcription GPU avec faster-whisper](../../MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-4-STT-Local-GPU-Python.ipynb) | BETA | Non |
| 5 | [Kokoro TTS Local - Synthèse vocale légère](../../MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) | BETA | Non |
| 6 | [Chatterbox TTS - Synthese Vocale Expressive](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-01-TTS-Expressif-Controle-Emotion-Python.ipynb) | BETA | Non |
| 7 | [XTTS v2 - Clonage Vocal Zero-Shot](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb) | BETA | Non |
| 8 | [MusicGen - Generation Musicale par IA](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb) | BETA | Non |
| 9 | [Demucs v4 - Separation de Sources Audio](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-04-Separation-Sources-Audio-Python.ipynb) | BETA | Non |
| 10 | [Multi-Model TTS Gateway - Synthese Vocale Multi-Modèles](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-05-Multi-Model-TTS-Gateway-Python.ipynb) | BETA | Non |
| 11 | [Generation MIDI avec midi-model (SkyTNT)](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-06-MIDI-Generation-Python.ipynb) | BETA | Non |
| 12 | [Generation de Chansons Completes : YuE2](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-07-Generation-Chanson-Complete-Python.ipynb) | BETA | Non |
| 13 | [TTS Expressif : Fish S2 Pro et Modèles SOTA](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb) | BETA | Non |
| 14 | [Ace-Step v1.5 - Generation Musicale avec Paroles](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb) | BETA | Non |
| 15 | [AudioLDM2 - Generation d'effets sonores par le texte](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-10-Effets-Sonores-Diffusion-Latente-Python.ipynb) | BETA | Non |
| 16 | [AudioGen - Generation de Bruitages par IA](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-11-Text-to-Audio-Bruitages-Python.ipynb) | BETA | Non |
| 17 | [RVC v2 - Conversion de voix chantee (Singing Voice…](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-12-Conversion-Voix-Chantee-Python.ipynb) | BETA | Non |
| 18 | [LLM audio omni-modal - Qwen2-Audio](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-13-Dialogue-Audio-LLM-Python.ipynb) | BETA | Non |
| 19 | [Transcription audio - Qwen3-ASR](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-14-Transcription-Audio-ASR-Python.ipynb) | BETA | Non |
| 20 | [Comprehension audio omni-modale - Qwen3-Omni](../../MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-15-Comprehension-Audio-Omni-Modale-Python.ipynb) | BETA | Non |
| 21 | [MCP audio : exposer la transcription, la synthèse et…](../../MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-05-MCP-Audio-Python.ipynb) | BETA | Non |
| 22 | [Comparaison Multi-Modèles Audio](../../MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb) | BETA | Non |
| 23 | [Orchestration de Pipelines Audio](../../MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb) | BETA | Non |
| 24 | [OpenAI Realtime Voice API](../../MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-3-Realtime-Voice-API-Python.ipynb) | BETA | Non |
| 25 | [TTS streaming local avec pipecat et Kokoro-82M](../../MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb) | BETA | Oui |
| 26 | [Pipeline Audiobook Agentique](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) | BETA | Non |
| 27 | [Lecture Analytique pour Audiobook](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb) | BETA | Oui |
| 28 | [P3 - Annotation Prosodique pour TTS Agentique](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb) | BETA | Non |
| 29 | [Mesure syllabique de la prosodie](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-10b-Mesure-Syllabique-Python.ipynb) | BETA | Oui |
| 30 | [P4 — Generation TTS pour Audiobook](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb) | BETA | Non |
| 31 | [P5 — Compilation Audio pour Audiobook](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb) | BETA | Oui |
| 32 | [Audiobook agentique](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) | BETA | Non |
| 33 | [Compréhension musicale : embeddings et sondes linéaires](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-15-Comprehension-Musicale-Embeddings-Python.ipynb) | BETA | Non |
| 34 | [De l'audio à la partition](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-16-Audio-Vers-Partition-Python.ipynb) | BETA | Non |
| 35 | [Analyse musicale classique (MIR) : beat, tempo,…](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-17-MIR-Classique-Python.ipynb) | BETA | Oui |
| 36 | [Transcription Note a Note : basic-pitch](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb) | BETA | Oui |
| 37 | [Separation Avancee de Sources — Qualité Mesuree sur un…](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb) | BETA | Non |
| 38 | [SI-SDR — ce que la métrique mesure, et son point zéro](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb) | BETA | Non |
| 39 | [Synthèse de voix chantée (SVS) — le front-end F0 et la…](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-22-SVS-Synthese-Chant-Python.ipynb) | BETA | Oui |
| 40 | [Benchmark TTS : Comparaison des Modèles Vocaux pour…](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb) | BETA | Non |
| 41 | [Voice Casting : Attribution de voix TTS par personnage](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-09-Voice-Casting-Python.ipynb) | BETA | Non |
| 42 | [Évaluation subjective (MOS) : protocole d'écoute et…](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) | BETA | Oui |
| 43 | [Création de Contenu Audio Educatif](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb) | BETA | Non |
| 44 | [Pipeline de Transcription et Sous-titrage](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb) | BETA | Non |
| 45 | [Workflow de Composition Musicale](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb) | BETA | Non |
| 46 | [Synchronisation Audio-Video (Passerelle)](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb) | BETA | Non |
| 47 | [Live Coding Musical pilote par LLM](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-05-LiveCoding-LLM-Music-Python.ipynb) | BETA | Non |
| 48 | [Voice Leading Rendu GenAI — donner un spectre aux…](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) | BETA | Non |
| 49 | [05-1 — Diffusion latente audio depuis zéro](../../MyIA.AI.Notebooks/GenAI/Audio/05-Diffusion-from-scratch/Audio-05-1-AudioDiffusion-Latent-From-Scratch-Python.ipynb) | BETA | Non |
| 50 | [Vocodeur neuronal from scratch : un mini HiFi-GAN](../../MyIA.AI.Notebooks/GenAI/Audio/05-Diffusion-from-scratch/Audio-05-2-Vocoder-From-Scratch-Python.ipynb) | BETA | Non |
| 51 | [Le vocodeur pré-entraîné : le geste industriel](../../MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-2-Vocodeur-SOTA-Python.ipynb) | BETA | Non |
| 52 | [Comparaison Bloc A (from scratch) vs Bloc B (SOTA) —…](../../MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Python.ipynb) | ALPHA | Non |
| 53 | [Comparaison Bloc A (from scratch) vs Bloc B (SOTA) —…](../../MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Rust.ipynb) | ALPHA | Non |

## GenAI/CaseStudies (8 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Duel Verbal : Barbie vs l'Âne de Shrek](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Barbie-Schreck/CaseStudy-01-barbie-schreck-Python.ipynb) | BETA | Non |
| 2 | [Verbal Duel: Barbie vs Shrek's Donkey](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Barbie-Schreck/CaseStudy-01-barbie-schreck-Python_en.ipynb) | BETA | Non |
| 3 | [Vue d'ensemble : un duel d'agents Père Fouras vs…](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Fort-Boyard/CaseStudy-04-fort-boyard-Python.ipynb) | ALPHA | Non |
| 4 | [Overview: an agent duel between Père Fouras and Laurent…](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Fort-Boyard/CaseStudy-04-fort-boyard-Python_en.ipynb) | ALPHA | Non |
| 5 | [Docteur vs ChatGPT : Chatbot medical multi-agent](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot/CaseStudy-03-medical_chatbot-Python.ipynb) | BETA | Non |
| 6 | [Doctor vs ChatGPT: Multi-Agent Medical Chatbot](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot/CaseStudy-03-medical_chatbot-Python_en.ipynb) | ALPHA | Non |
| 7 | [Générateur de Recettes PDF](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Recipe-Maker/CaseStudy-02-receipe_maker-Python.ipynb) | BETA | Non |
| 8 | [PDF Recipe Generator](../../MyIA.AI.Notebooks/GenAI/CaseStudies/Recipe-Maker/CaseStudy-02-receipe_maker-Python_en.ipynb) | BETA | Non |

## GenAI/FallacyDetection (9 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [01 — Introduction : taxonomies de sophismes et terrain…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-01-taxonomy-intro-CSharp.ipynb) | BETA | Oui |
| 2 | [01 — Introduction : taxonomies de sophismes et terrain…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-01-taxonomy-intro-Python.ipynb) | BETA | Oui |
| 3 | [01 — Introduction : taxonomies de sophismes et terrain…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-01-taxonomy-intro-Rust.ipynb) | BETA | Oui |
| 4 | [02 — Paysage des datasets de détection de sophismes](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-02-fallacy-datasets-landscape-Python.ipynb) | BETA | Non |
| 5 | [03 — Écart de couverture taxonomique : académique vs…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-CSharp.ipynb) | BETA | Oui |
| 6 | [03 — Écart de couverture taxonomique : académique vs…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-Python.ipynb) | BETA | Oui |
| 7 | [03 — Écart de couverture taxonomique : académique vs…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-03-taxonomy-coverage-gap-Rust.ipynb) | BETA | Oui |
| 8 | [04 — Matrice de couverture cross-notebooks](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-04-coverage-matrix-Python.ipynb) | BETA | Oui |
| 9 | [05 — Constructeur du dataset de Phase 2 : produit…](../../MyIA.AI.Notebooks/GenAI/FallacyDetection/Fallacy-05-dataset-builder-Python.ipynb) | BETA | Oui |

## GenAI/FineTuning (22 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [FT-00a C# : LoRA from scratch — démonter l'adaptation…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00a-LoRA-from-scratch-CSharp.ipynb) | BETA | Oui |
| 2 | [FT-00a : LoRA from scratch — démonter l'adaptation…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00a-LoRA-from-scratch-Python.ipynb) | BETA | Non |
| 3 | [FT-00a: LoRA from scratch — taking the low-rank…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00a-LoRA-from-scratch-Python_en.ipynb) | BETA | Non |
| 4 | [FT-00b C# : LoRA hyperparams from scratch — ablation…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00b-LoRA-Hyperparams-from-scratch-CSharp.ipynb) | BETA | Oui |
| 5 | [FT-00b : LoRA hyperparams from scratch — ablation rang…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00b-LoRA-Hyperparams-from-scratch-Python.ipynb) | BETA | Non |
| 6 | [FT-00b: LoRA hyperparams from scratch — rank × alpha…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00b-LoRA-Hyperparams-from-scratch-Python_en.ipynb) | BETA | Non |
| 7 | [FT-00c : LoRA SOTA — la même adaptation, cette fois…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00c-LoRA-SOTA-Comparison-Python.ipynb) | BETA | Non |
| 8 | [FT-00c: LoRA SOTA — the same adaptation, this time with…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00c-LoRA-SOTA-Comparison-Python_en.ipynb) | BETA | Non |
| 9 | [FT-00d : LoRA + QLoRA SOTA Comparison](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00d-LoRA-QLoRA-SOTA-Comparison-Python.ipynb) | BETA | Non |
| 10 | [FT-01 : Introduction au Fine-Tuning](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-01-Introduction-FineTuning-Python.ipynb) | BETA | Non |
| 11 | [FT-01: Introduction to Fine-Tuning](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-01-Introduction-FineTuning-Python_en.ipynb) | BETA | Non |
| 12 | [FT-02 : QLoRA — Fine-Tuning avec Quantization](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-02-QLoRA-Quantization-Python.ipynb) | BETA | Non |
| 13 | [FT-02: QLoRA — Fine-Tuning with Quantization](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-02-QLoRA-Quantization-Python_en.ipynb) | BETA | Non |
| 14 | [FT-03 : Supervised Fine-Tuning (SFT) — Enseigner un…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-03-Supervised-FineTuning-SFT-Python.ipynb) | BETA | Non |
| 15 | [FT-03: Supervised Fine-Tuning (SFT) — Teaching a…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-03-Supervised-FineTuning-SFT-Python_en.ipynb) | BETA | Non |
| 16 | [FT-04 : RLHF et Alignement — Préférences Humaines et…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-04-RLHF-DPO-Python.ipynb) | BETA | Non |
| 17 | [FT-04: RLHF and Alignment — Human Preferences and DPO](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-04-RLHF-DPO-Python_en.ipynb) | BETA | Non |
| 18 | [FT-05 : Fusion et Routage de Modèles -- Combiner les…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-05-ModelMerging-Routing-Python.ipynb) | BETA | Non |
| 19 | [FT-05: Model Merging and Routing -- Combining…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-05-ModelMerging-Routing-Python_en.ipynb) | BETA | Non |
| 20 | [FT-06 : LoRA vision-langage — fine-tune du décodeur de…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-06-Vision-Language-LoRA-Python.ipynb) | BETA | Non |
| 21 | [FT-06: Vision-language LoRA — fine-tuning the decoder…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-06-Vision-Language-LoRA-Python_en.ipynb) | BETA | Non |
| 22 | [FT-07 — Anatomie mémoire d'un pas d'entraînement, et…](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-07-Anatomie-Memoire-Entrainement-Parallelismes-Python.ipynb) | BETA | Non |

## GenAI/HumorDetection (3 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [01 — Détection d'humour : le problème, binaire contre…](../../MyIA.AI.Notebooks/GenAI/HumorDetection/Humor-01-humor-intro-CSharp.ipynb) | BETA | Oui |
| 2 | [01 — Détection d'humour : le problème, binaire contre…](../../MyIA.AI.Notebooks/GenAI/HumorDetection/Humor-01-humor-intro-Python.ipynb) | BETA | Oui |
| 3 | [01 — Détection d'humour : le problème, binaire contre…](../../MyIA.AI.Notebooks/GenAI/HumorDetection/Humor-01-humor-intro-Rust.ipynb) | BETA | Oui |

## GenAI/Image (39 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Génération d'images texte-à-image par API](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-1-Generation-Image-Texte-API-Python.ipynb) | BETA | Non |
| 2 | [Text-to-Image Generation via API](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-1-Generation-Image-Texte-API-Python_en.ipynb) | BETA | Non |
| 3 | [Génération et analyse d'images par API multimodale](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-2-Generation-Image-API-Python.ipynb) | BETA | Non |
| 4 | [Image Generation and Analysis via Multimodal API](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-2-Generation-Image-API-Python_en.ipynb) | BETA | Non |
| 5 | [Opérations de Base sur les Images](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-3-Basic-Image-Operations-Python.ipynb) | BETA | Non |
| 6 | [Génération d'images locale via Forge](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-4-Generation-Image-Locale-Forge-Python.ipynb) | BETA | Non |
| 7 | [Qwen Image-Edit 2.5 - API ComfyUI](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-5-Edition-Image-Prompt-Python.ipynb) | BETA | Non |
| 8 | [Qwen Image Edit 2509 - Édition Avancée d'Images](../../MyIA.AI.Notebooks/GenAI/Image/01-Foundation/Image-01-5b-Edition-Image-Prompt-Iterations-Python.ipynb) | BETA | Non |
| 9 | [Génération d'images haute qualité](../../MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-2-Generation-Image-Haute-Qualite-Python.ipynb) | BETA | Non |
| 10 | [Génération d'images de pointe (MMDiT)](../../MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-3-Generation-Image-MMDiT-Python.ipynb) | BETA | Non |
| 11 | [Z-Image (Lumina-2) : Generation Avancee avec ComfyUI](../../MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-4-Z-Image-Lumina2-Python.ipynb) | BETA | Non |
| 12 | [Bonsai-Image : Generation Text-to-Image avec…](../../MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-5-Bonsai-Image-Ternary-Python.ipynb) | BETA | Non |
| 13 | [02-6 - Modèles generatifs few-step : IMM et TVM](../../MyIA.AI.Notebooks/GenAI/Image/02-Advanced/Image-02-6-Few-Step-Generative-Models-IMM-TVM-Python.ipynb) | BETA | Non |
| 14 | [Comparaison Multi-Modèles : SDXL Lightning-4step, Qwen…](../../MyIA.AI.Notebooks/GenAI/Image/03-Orchestration/Image-03-1-Multi-Model-Comparison-Python.ipynb) | BETA | Non |
| 15 | [Workflow Orchestration - Chaînage Multi-Modèles](../../MyIA.AI.Notebooks/GenAI/Image/03-Orchestration/Image-03-2-Workflow-Orchestration-Python.ipynb) | BETA | Non |
| 16 | [Performance Optimization pour la Génération d'Images](../../MyIA.AI.Notebooks/GenAI/Image/03-Orchestration/Image-03-3-Performance-Optimization-Python.ipynb) | BETA | Non |
| 17 | [Pipeline VLM in-graph : character design depuis une…](../../MyIA.AI.Notebooks/GenAI/Image/03-Orchestration/Image-03-4-VLM-Character-Design-Workflow-Python.ipynb) | BETA | Non |
| 18 | [Cache de caractéristiques : accélérer le débruitage…](../../MyIA.AI.Notebooks/GenAI/Image/03-Orchestration/Image-03-5-Cache-Features-LiteCa-Python.ipynb) | ALPHA | Non |
| 19 | [Educational Content Generation - GenAI](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-1-Educational-Content-Generation-Python.ipynb) | BETA | Non |
| 20 | [Creative Workflows - GenAI](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-2-Creative-Workflows-Python.ipynb) | BETA | Non |
| 21 | [Production Integration - GenAI](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-3-Production-Integration-Python.ipynb) | BETA | Non |
| 22 | [Génération d’un patron de point de croix à partir d’une…](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-4-Cross-Stitch-Pattern-Maker-Legacy-Python.ipynb) | ALPHA | Non |
| 23 | [MiniMax H3 (Hailuo) — Génération d'images par le…](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-5-Generation-Image-Cloud-Python.ipynb) | BETA | Non |
| 24 | [AesCode-8B — Documents visuels générés comme code](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-6-AesCode-Visual-Documents-Python.ipynb) | BETA | Non |
| 25 | [Décrire une image par une phrase : le modèle, la…](../../MyIA.AI.Notebooks/GenAI/Image/04-Applications/Image-04-7-Description-Ecart-Humain-Python.ipynb) | BETA | Non |
| 26 | [05-0 — Générateurs symboliques : l'art algorithmique…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0-Generateurs-Symboliques-Python.ipynb) | BETA | Oui |
| 27 | [05-0b — La démoscène : l'intro comme argument de…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0b-Demoscene-Intros-Procedurales-CSharp.ipynb) | BETA | Oui |
| 28 | [05-0b — La démoscène : l'intro comme argument de…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0b-Demoscene-Intros-Procedurales-Python.ipynb) | BETA | Non |
| 29 | [05-0c — Low-complexity art : la beauté comme…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0c-Low-Complexity-Art-CSharp.ipynb) | BETA | Oui |
| 30 | [05-0c — Low-complexity art : la beauté comme…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0c-Low-Complexity-Art-Python.ipynb) | BETA | Non |
| 31 | [05-0c — Low-complexity art : la beauté comme…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0c-Low-Complexity-Art-Rust.ipynb) | BETA | Non |
| 32 | [Les 7 groupes de frieze — art génératif de symétrie 1D](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0d-Groupes-De-Frise-Python.ipynb) | BETA | Oui |
| 33 | [05-0e — Une seule règle pour mesurer la longueur de…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0e-MDL-Mesure-Unique-CSharp.ipynb) | BETA | Oui |
| 34 | [05-0e — Une seule règle pour mesurer la longueur de…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0e-MDL-Mesure-Unique-Python.ipynb) | BETA | Oui |
| 35 | [Les 17 groupes de pavage — fermer un groupe, lire sa…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0f-Groupes-De-Pavage-Python.ipynb) | BETA | Oui |
| 36 | [05-0g — Groupes de rosace : ce que le plan autorise…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-0g-Groupes-De-Rosace-Python.ipynb) | BETA | Oui |
| 37 | [05-1 — GANs : des portraits adversariaux au moment NFT](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-1-GANs-Portraits-Moment-NFT-Python.ipynb) | BETA | Non |
| 38 | [05-2 — DiscoDiffusion : la CLIP-guided diffusion…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-2-DiscoDiffusion-CLIP-Guided-Diffusion-Python.ipynb) | BETA | Non |
| 39 | [05-3 — CLIPasso : le sketching sémantique par CLIP…](../../MyIA.AI.Notebooks/GenAI/Image/05-History/Image-05-3-CLIPasso-Semantic-Sketching-Python.ipynb) | BETA | Non |

## GenAI/Integrations-DotNet (18 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Aspire : orchestrer notre pile GenAI en C#](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-01-Orchestration-GenAi-CSharp.ipynb) | BETA | Non |
| 2 | [Aspire : orchestrer la pile GenAI réelle du cluster](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-02-GenAiStack-Reel-CSharp.ipynb) | BETA | Non |
| 3 | [Aspire 3 : Observabilite .NET moderne — Serilog,…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-03-Observabilite-CSharp.ipynb) | BETA | Non |
| 4 | [Aspire : un agent streaming en C# — Channels,…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-04-Streaming-Agent-CSharp.ipynb) | BETA | Non |
| 5 | [Aspire : des tests d'intégration modernes —…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-05-Tests-Integration-CSharp.ipynb) | BETA | Oui |
| 6 | [Aspire : garde-fous du code d'agent — l'analyseur…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-06-GardeFous-Roslyn-CSharp.ipynb) | BETA | Oui |
| 7 | [Aspire : le routeur MultiConnector — vetting en ligne,…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-07-SemanticFleet-MultiConnector-CSharp.ipynb) | BETA | Non |
| 8 | [Aspire : l'asynchrone aux frontières natives -…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-08-AsyncFFI-Dotnet-CSharp.ipynb) | BETA | Oui |
| 9 | [Aspire : le harness Copilot SDK — CopilotClient,…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-09-Harness-CopilotSdk-CSharp.ipynb) | BETA | Oui |
| 10 | [Aspire AppHost : orchestrer un frontend Vite/pnpm](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-10-AppHost-Frontend-CSharp.ipynb) | ALPHA | Oui |
| 11 | [Aspire AppHost : orchestrer un harness d'agent comme…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/Aspire-11-Copilot-Harness-AppHost-CSharp.ipynb) | BETA | Oui |
| 12 | [CSharpRepl attache a un process .NET vivant](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CSharpRepl/CSharpRepl-01-Live-Patching-CSharp.ipynb) | ALPHA | Oui |
| 13 | [GitHub Copilot SDK en C# : binding, streaming, Scrutor](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CopilotSDK/CopilotSDK-01-GitHub-Binding-CSharp.ipynb) | BETA | Non |
| 14 | [EF Core : des requêtes vérifiées à la compilation](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/EFCore-01-Requetes-Compilees-CSharp.ipynb) | BETA | Oui |
| 15 | [MarkItDown : convertir des documents en Markdown, et…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/MarkItDown-01-Conversion-Documents-CSharp.ipynb) | BETA | Non |
| 16 | [Orleans × Aspire : le silo orchestré, les identités…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Orleans/Orleans-02-Aspire-CoHost-CSharp.ipynb) | BETA | Oui |
| 17 | [Orleans × Aspire : un cluster de deux silos, l'état…](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Orleans/Orleans-04-Aspire-Cluster-Redis-CSharp.ipynb) | BETA | Non |
| 18 | [Scrutor et minimal API : des endpoints par convention](../../MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Scrutor/Scrutor-01-Endpoints-Par-Convention-CSharp.ipynb) | BETA | Non |

## GenAI/Plateformes-Conversationnelles (20 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Obtenir des données structurées — la case json, le…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-1-Chatbots/AIEngine-07-Obtenir-des-donnees-structurees-Python.ipynb) | BETA | Non |
| 2 | [L'assistant de l'editeur — la quatrieme face du plugin](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-1-Chatbots/AIEngine-09-Assistant-de-l-editeur-Python.ipynb) | BETA | Non |
| 3 | [Mesurer la dérive d'un copilot — le gate par étape ne…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-1-Chatbots/AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb) | BETA | Non |
| 4 | [Joindre un fichier au chatbot — ignore, annote, ou…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-1-Chatbots/AIEngine-11-Joindre-un-fichier-au-chatbot-Python.ipynb) | BETA | Non |
| 5 | [Ingestion RAG d'un corpus long structure](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-3-RAG-et-Embeddings/AIEngine-12-Ingestion-corpus-long-Python.ipynb) | BETA | Non |
| 6 | [Séparer les environnements de vecteurs](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-3-RAG-et-Embeddings/AIEngine-13-Separation-des-vecteurs-Python.ipynb) | BETA | Oui |
| 7 | [Auditer un serveur MCP qu'on n'a pas écrit](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-4-MCP-Server/AIEngine-04b-Auditer-un-serveur-MCP-Python.ipynb) | BETA | Non |
| 8 | [Consommer vs exposer le MCP — sur l'instance réelle](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-4-MCP-Server/AIEngine-08b-Consommer-vs-exposer-le-MCP-Python.ipynb) | BETA | Non |
| 9 | [Presenter AI Engine par son API — instance jetable…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb) | BETA | Non |
| 10 | [Choisir le modèle derrière son chatbot — une…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-5-Multi-Provider/AIEngine-05b-Eval-choisir-son-modele-Python.ipynb) | BETA | Non |
| 11 | [Parcours QA — ce que l'API ne voit pas](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/05-Playwright-AI-Engine/AIEngine-00-Parcours-QA-AI-Engine-Python.ipynb) | ALPHA | Non |
| 12 | [Auditer la conformité visuelle — ce que le smoke test…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/06-Securite-et-Methode/AIEngine-14-Auditer-la-conformite-visuelle-Python.ipynb) | ALPHA | Oui |
| 13 | [Module 01 — Découverte de Playwright & Open WebUI](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/01-decouverte/OWUI-01-Decouverte-QA-Python.ipynb) | BETA | Oui |
| 14 | [Module 02 — Navigation & Authentification](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/02-navigation-authentification/OWUI-02-Navigation-Auth-QA-Python.ipynb) | BETA | Oui |
| 15 | [Module 03 — Chat & Streaming LLM](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/03-chat-streaming/OWUI-03-Chat-Streaming-QA-Python.ipynb) | BETA | Oui |
| 16 | [Module 04 — RAG, Outils MCP & Fonctionnalités avancées](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/04-rag-tools-avances/OWUI-04-RAG-Tools-QA-Python.ipynb) | BETA | Oui |
| 17 | [Module 05 — Multi-tenant, API Testing & CI/CD](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/05-multi-tenant-ci/OWUI-05-Multi-Tenant-CI-QA-Python.ipynb) | BETA | Oui |
| 18 | [Module 06 — Tester les nouveautés v0.10 (« l'ère…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/06-nouveautes-v0.10/OWUI-06-Nouveautes-v0.10-QA-Python.ipynb) | BETA | Non |
| 19 | [Parcours QA-OWUI — Notebook chapeau de la mission](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/OWUI-00-Parcours-QA-Python.ipynb) | ALPHA | Oui |
| 20 | [Différencier plusieurs assistants — mesurer ce qu'un…](../../MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Plateformes-04-Differencier-les-assistants-Python.ipynb) | BETA | Non |

## GenAI/PostTraining (29 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [PT-01 — Introduction et vue d'ensemble](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-01-intro_post_training-Python.ipynb) | BETA | Non |
| 2 | [PT-02 — Supervised Fine-Tuning baseline (SFT)](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-02-sft_baseline-Python.ipynb) | BETA | Non |
| 3 | [PT-03 — Direct Préférence Optimization (DPO)](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-03-dpo_direct_preference-Python.ipynb) | ALPHA | Non |
| 4 | [PT-04 — Group Relative Policy Optimization (GRPO)](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-04-grpo-Python.ipynb) | ALPHA | Non |
| 5 | [PT-05 — Reinforcement Learning with Verifiable Rewards…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-05-rlvr_verifiable_rewards-Python.ipynb) | BETA | Non |
| 6 | [PT-06 — Evaluation Comparative du Post-Training](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-06-eval_comparative-Python.ipynb) | BETA | Non |
| 7 | [PT-07 — Détecter le reward hacking avec rewardspy](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-07-rewardspy_reward_hacking-Python.ipynb) | BETA | Oui |
| 8 | [PT-08 — GRPO from scratch : signal de récompense dans…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-08-grpo_from_scratch_toy_env-CSharp.ipynb) | BETA | Oui |
| 9 | [PT-08 — GRPO from scratch : la mécanique du signal de…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-08-grpo_from_scratch_toy_env-Python.ipynb) | BETA | Non |
| 10 | [PT-09 C# — RLOO (REINFORCE Leave-One-Out) from scratch…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-09-rloo_from_scratch_toy_env-CSharp.ipynb) | BETA | Oui |
| 11 | [PT-09 — RLOO (REINFORCE Leave-One-Out) from scratch :…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-09-rloo_from_scratch_toy_env-Python.ipynb) | BETA | Oui |
| 12 | [PT-10 C# — GAE from scratch : pourquoi un mini-critic ?…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-10-gae_from_scratch_toy_env-CSharp.ipynb) | BETA | Oui |
| 13 | [PT-10 — GAE from scratch : pourquoi un mini-critic ?…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-10-gae_from_scratch_toy_env-Python.ipynb) | BETA | Non |
| 14 | [PT-11a — GRPO + RLVR sur un vrai LLM : la série…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-11a-grpo_rlvr-Python.ipynb) | BETA | Non |
| 15 | [PT-11b — RLVR sur VRAI LLM + rewardspy.watch ONLINE +…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-11b-grpo_rlvr_on_verifiers-Python.ipynb) | BETA | Non |
| 16 | [PT-11c — RLVR à plus grande échelle (le cran au-dessus…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-11c-rlvr_model_scale-Python.ipynb) | ALPHA | Non |
| 17 | [PT-11d — RLVR multi-seed](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-11d-rlvr_multiseed-Python.ipynb) | ALPHA | Non |
| 18 | [PT-12 — Crédit différé multi-step : GAE-λ sur un…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-12-multistep_delayed_credit-Python.ipynb) | BETA | Oui |
| 19 | [PT-13 — Les trois biais du loss GRPO et leurs…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-13-dapo_drgrpo_corrections-Python.ipynb) | ALPHA | Oui |
| 20 | [PT-14 — Lois thermodynamiques de l'entraînement :…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-14-neural_thermodynamic_laws-Python.ipynb) | BETA | Oui |
| 21 | [PT-15 — Contrôle par interprétabilité : refusal…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-15-controle_interpretabilite-Python.ipynb) | BETA | Non |
| 22 | [PT-15b — Géométrie des features SAE : galaxy, atome,…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-15b-geometrie_features_sae-Python.ipynb) | BETA | Oui |
| 23 | [PT-15c — Crosscoder : diffuser deux modèles, distilled…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-15c-crosscoder_distillation-Python.ipynb) | BETA | Non |
| 24 | [PT-16 — Vericoding : la preuve formelle comme…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-16-vericoding_formal_verification-Python.ipynb) | BETA | Non |
| 25 | [PT-17 — laya : la règle de score propre comme…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-17-laya_proper_rewards_toy-Python.ipynb) | BETA | Non |
| 26 | [PT-18 — laya étage 2 : l'ablation à trois bras — ce que…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-18-laya_ablation_distillation-Python.ipynb) | BETA | Oui |
| 27 | [PT-19 — Stratification inter-tailles des expériences…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-19-stratification_inter_tailles-Python.ipynb) | BETA | Oui |
| 28 | [PT-20 — L'instrument change-t-il la géométrie ?…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-20-instrument_axe_douleur-Python.ipynb) | BETA | Non |
| 29 | [PT-21 — Onset/SAE Qwen3.5-9B-Base, agrégat de quatre…](../../MyIA.AI.Notebooks/GenAI/PostTraining/PT-21-onset_9b_agregat-Python.ipynb) | BETA | Oui |

## GenAI/RAG-et-Memoire-Semantique (18 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Hands-On Grounding — Qdrant en mémoire](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-01-Hands-On-Grounding-Python.ipynb) | BETA | Oui |
| 2 | [02 — Retrieval avancé : HyDE, reranking et évaluation](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-02-Retrieval-Avance-Python.ipynb) | BETA | Oui |
| 3 | [Embeddings from scratch — word2vec skip-gram, la…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-03-Embeddings-From-Scratch-Python.ipynb) | BETA | Oui |
| 4 | [Espace des embeddings — voir la géométrie : réduction…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-03b-Espace-Embeddings-Visualisation-Python.ipynb) | BETA | Oui |
| 5 | [Tokenisation from scratch — C#](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-04-Tokenisation-From-Scratch-CSharp.ipynb) | BETA | Oui |
| 6 | [Tokenisation from scratch — l'unité de compte de tout…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-04-Tokenisation-From-Scratch-Python.ipynb) | BETA | Oui |
| 7 | [Tokenisateurs comparés — WordPiece et Unigram, les deux…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-04b-Tokenisateurs-Compares-CSharp.ipynb) | BETA | Oui |
| 8 | [Tokenisateurs comparés — WordPiece et Unigram, les deux…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-04b-Tokenisateurs-Compares-Python.ipynb) | BETA | Oui |
| 9 | [Stockage vectoriel réel — persistance, index ANN et…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-05-Stockage-Vectoriel-CSharp.ipynb) | BETA | Non |
| 10 | [Stockage vectoriel réel — persistance, index ANN (HNSW)…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-05-Stockage-Vectoriel-Python.ipynb) | BETA | Oui |
| 11 | [RAG 05b — Stockage vectoriel : le serveur Qdrant et les…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb) | BETA | Non |
| 12 | [06 — Kernel Memory in-process : la couche d'abstraction…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-06-KernelMemory-InProcess-CSharp.ipynb) | BETA | Non |
| 13 | [RAG 07 — Kernel Memory Python : ingestion, recherche et…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-07-KernelMemory-Quickstart-Python.ipynb) | BETA | Non |
| 14 | [RAG 08 — Kernel Memory et la recherche hybride : BM25 +…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-08-KernelMemory-Hybrid-Search-Python.ipynb) | BETA | Non |
| 15 | [RAG 09 — Au-delà du texte : le plafond multimodal du…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-09-KernelMemory-Multimodal-Python.ipynb) | BETA | Non |
| 16 | [RAG 10 — Retrouver des pages par leur image :…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb) | BETA | Non |
| 17 | [RAG 11 — Les représentations convergent-elles ? Mesurer…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb) | BETA | Non |
| 18 | [RAG 12 — Rédiger un rapport avec citations : le…](../../MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-12-Redaction-Rapport-STORM-Python.ipynb) | BETA | Non |

## GenAI/Security (13 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Agent par capacités — séparer le plan des données](../../MyIA.AI.Notebooks/GenAI/Security/Capability/Security-12-Capability-Plan-Data-Separation-Python.ipynb) | BETA | Oui |
| 2 | [Contrôle par interprétabilité — direction du refus,…](../../MyIA.AI.Notebooks/GenAI/Security/Control/Security-08-Control-Refusal-Direction-Python.ipynb) | BETA | Non |
| 3 | [Oversight — Scaling Laws sur le jeu de Nim (R12,…](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb) | BETA | Non |
| 4 | [Security-02-Oversight-Scaling-Laws-Analytics-Python](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb) | BETA | Oui |
| 5 | [Security-03-Oversight-Scaling-Laws-Statistics-Python](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb) | BETA | Oui |
| 6 | [Security-04-Oversight-Scaling-Laws-Wargames-CSharp](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-04-Oversight-Scaling-Laws-Wargames-CSharp.ipynb) | BETA | Oui |
| 7 | [Security-04-Oversight-Scaling-Laws-Wargames-Python](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb) | BETA | Oui |
| 8 | [Backdoor Code — Houdini à trois étages contre un Guard…](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-05-Backdoor-Code-From-Scratch-Python.ipynb) | BETA | Oui |
| 9 | [Neurones dormants — reprogrammer un neurone endormi…](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-06-Backdoor-Dormant-Neurons-Python.ipynb) | BETA | Non |
| 10 | [Sécurité des modèles de texte — détecter une porte…](../../MyIA.AI.Notebooks/GenAI/Security/Oversight/Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb) | BETA | Non |
| 11 | [Red team au-delà de l'injection — jailbreaks,…](../../MyIA.AI.Notebooks/GenAI/Security/RedTeam/Security-11-RedTeam-Beyond-Injection-Python.ipynb) | BETA | Oui |
| 12 | [Surface d'attaque des outils MCP — le piège de la…](../../MyIA.AI.Notebooks/GenAI/Security/Tooling/Security-09-Tooling-MCP-Attack-Surface-Python.ipynb) | BETA | Non |
| 13 | [Auditer un serveur MCP public réel — data.gouv.fr](../../MyIA.AI.Notebooks/GenAI/Security/Tooling/Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) | BETA | Non |

## GenAI/SemanticKernel (26 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [SemanticKernel-00 — Préparer une configuration sans…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-00-Environnement-Python.ipynb) | ALPHA | Non |
| 2 | [SemanticKernel-00 — Préparer une configuration sans…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-00-Environnement-Rust.ipynb) | ALPHA | Non |
| 3 | [SemanticKernel-01-Intro : Introduction à Semantic…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-01-Intro-CSharp.ipynb) | BETA | Non |
| 4 | [SemanticKernel-01-Intro : Introduction a Semantic…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-01-Intro-Python.ipynb) | BETA | Non |
| 5 | [SemanticKernel-02-Functions-Advanced : Function…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-02-Functions-Advanced-Python.ipynb) | BETA | Non |
| 6 | [SemanticKernel-03-Agents : Agent Framework Semantic…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-03-Agents-Python.ipynb) | BETA | Non |
| 7 | [SemanticKernel-04-Filters-Observability : Filtres et…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-04-Filters-Observability-Python.ipynb) | BETA | Non |
| 8 | [SemanticKernel-05-VectorStores : RAG avec Qdrant](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-05-VectorStores-Python.ipynb) | BETA | Non |
| 9 | [SemanticKernel-06-ProcessFramework : Workflows et…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-06-ProcessFramework-Python.ipynb) | BETA | Non |
| 10 | [SemanticKernel-07-MultiModal : Images, Audio et Vision](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-07-MultiModal-Python.ipynb) | BETA | Non |
| 11 | [SemanticKernel-08-MCP : Model Context Protocol et…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-08-MCP-CSharp.ipynb) | BETA | Non |
| 12 | [SemanticKernel-08-MCP : Model Context Protocol et…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-08-MCP-Python.ipynb) | BETA | Non |
| 13 | [SemanticKernel-08a-MCP-Remote-HTTP : consommer un…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-08a-MCP-Remote-HTTP-Python.ipynb) | BETA | Oui |
| 14 | [SemanticKernel-09-Building-CLR : Interoperabilite…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-09-Building-CLR-Python.ipynb) | BETA | Non |
| 15 | [SemanticKernel-10-NotebookMaker : Système Multi-Agents…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-10-NotebookMaker-Python.ipynb) | BETA | Non |
| 16 | [SemanticKernel-10b-NotebookMaker-Batch-Parameterized :…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb) | BETA | Non |
| 17 | [SemanticKernel-11-A2A : le protocole Agent2Agent à côté…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-11-A2A-Python.ipynb) | BETA | Oui |
| 18 | [Notebook de conception de Notebook](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-12-AutoInteractive-CSharp.ipynb) | BETA | Non |
| 19 | [Projet Createur de Mail personnalise](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-13-Createur-Mail-Personnalise-Python.ipynb) | BETA | Non |
| 20 | [Jeu de devinette : Père Fouras vs Laurent Jalabert](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-14-Fort-Boyard-Python.ipynb) | BETA | Non |
| 21 | [Semantic-fleet : la couche de décision — choisir un…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-15-Fleet-Decision-CSharp.ipynb) | BETA | Oui |
| 22 | [Semantic-fleet : router les prompts par préfixe — le…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-16-Fleet-Radix-PromptMatcher-CSharp.ipynb) | BETA | Oui |
| 23 | [Semantic-fleet MultiConnector : router les prompts…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-17-Fleet-MultiConnector-Routing-CSharp.ipynb) | BETA | Non |
| 24 | [Semantic-fleet et claudish : une passerelle, plusieurs…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-18-Fleet-Claudish-Routing-CSharp.ipynb) | BETA | Non |
| 25 | [Semantic-fleet : capstone — faire travailler la flotte…](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-19-Fleet-Capstone-CSharp.ipynb) | BETA | Non |
| 26 | [Analyse et classification sur Titanic](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-99-Notebook-Generated-Python.ipynb) | BETA | Oui |

## GenAI/Texte (58 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [9b. Prompt Security & Red-Teaming sur notre stack…](../../MyIA.AI.Notebooks/GenAI/Texte/09b_Prompt_Security_RedTeam.ipynb) | BETA | Non |
| 2 | [1. Introduction a l'IA generative avec l'API OpenAI](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-01-OpenAI_Intro-Python.ipynb) | BETA | Non |
| 3 | [2. Prompt Engineering : Techniques Avancées](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-02-PromptEngineering-Python.ipynb) | ALPHA | Non |
| 4 | [3. Structured Outputs : Sorties JSON Garanties](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03-Structured_Outputs-Python.ipynb) | BETA | Non |
| 5 | [3b-Part1. Décisions typées « système 1 » — les six…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03b-Typed_Decisions_System1-Part1-MoteursExternes-Python.ipynb) | BETA | Non |
| 6 | [3b. Décisions typées « système 1 » : décider sans…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03b-Typed_Decisions_System1-Python.ipynb) | BETA | Non |
| 7 | [3c. Décodage contraint au niveau du token](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03c-Constrained_Decoding-Python.ipynb) | ALPHA | Non |
| 8 | [3d. Prédiction latente sans génération : DM-JEPA 1.7,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-03d-JEPA_PredictionLatente_System1-Python.ipynb) | BETA | Non |
| 9 | [Function Calling : Connecter les LLMs au Monde Réel](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-04-Function_Calling-Python.ipynb) | BETA | Non |
| 10 | [5. RAG Modern - Retrieval Augmented Generation](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-05-RAG_Modern-Python.ipynb) | BETA | Non |
| 11 | [PDF et Web Search : Sources Documentaires avec OpenAI](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-06-PDF_Web_Search-Python.ipynb) | BETA | Non |
| 12 | [Code Interpreter : faire exécuter du code par le modèle](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-07-Code_Interpreter-Python.ipynb) | BETA | Non |
| 13 | [8. Reasoning Models](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-08-Reasoning_Models-Python.ipynb) | BETA | Non |
| 14 | [9. Production Patterns](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-09-Production_Patterns-Python.ipynb) | BETA | Non |
| 15 | [9c. Routage et Repli : choisir le bon modèle, au bon…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-09c-Production_Routage_Repli-Python.ipynb) | BETA | Non |
| 16 | [9d. Production Caches : payer une fois, servir mille…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-09d-Production_Caches-Python.ipynb) | BETA | Non |
| 17 | [9f — Tatouage des textes générés : prouver l'origine…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-09f-Tatouage_Textes_Generes-Python.ipynb) | BETA | Oui |
| 18 | [10. Hébergement Local de Modèles Génératifs](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10-LocalLlama-Python.ipynb) | BETA | Non |
| 19 | [10b. Mécanique d'inférence LLM : construire et mesurer…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10b-Inference_Mechanics-Python.ipynb) | BETA | Non |
| 20 | [10c. Stratégies pour contextes longs — budget de…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10c-Long_Context_Strategies-Python.ipynb) | BETA | Non |
| 21 | [10d. Bake-off bindings .NET : pilote TensorSharp et…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10d-TensorSharp_DotNet_Inference-CSharp.ipynb) | BETA | Non |
| 22 | [10e. LLamaSharp : bake-off binding .NET de llama.cpp](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb) | ALPHA | Non |
| 23 | [10g — Décodage spéculatif : le draft qui vérifie](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10g-Speculative_Decoding-CSharp.ipynb) | BETA | Oui |
| 24 | [10g — Décodage spéculatif : le draft qui vérifie](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10g-Speculative_Decoding-Python.ipynb) | BETA | Oui |
| 25 | [10g — Décodage spéculatif : le draft qui vérifie](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10g-Speculative_Decoding-Rust.ipynb) | BETA | Oui |
| 26 | [10h — Toit mémoire et bande passante : pourquoi le…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10h-Roofline_Memory_Bandwidth-CSharp.ipynb) | BETA | Oui |
| 27 | [10h — Toit mémoire et bande passante : pourquoi le…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-10h-Roofline_Memory_Bandwidth-Python.ipynb) | BETA | Oui |
| 28 | [11. Quantization](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-11-Quantization-Python.ipynb) | BETA | Non |
| 29 | [11b. Matériel, coût, débit : ce que paie réellement un…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-11b-Materiel_Debit_Cout-Python.ipynb) | BETA | Non |
| 30 | [12. Test Time Scaling](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-12-Test_Time_Scaling-Python.ipynb) | BETA | Non |
| 31 | [13. Orchestration agentique du test-time scaling](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-13-Agentic_Orchestration-Python.ipynb) | BETA | Non |
| 32 | [13b — Évaluation d'agents : succès, coût, ablation et…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-13b-Agent_Evaluation-Python.ipynb) | BETA | Non |
| 33 | [13c — Gouverner une boucle d'outils : coupe-circuit,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-CSharp.ipynb) | BETA | Oui |
| 34 | [13c — Gouverner une boucle d'outils : coupe-circuit,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-Python.ipynb) | BETA | Oui |
| 35 | [13c — Gouverner une boucle d'outils : coupe-circuit,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-Rust.ipynb) | BETA | Oui |
| 36 | [14. Mémoire persistante pour le test-time scaling](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-14-Persistent_Memory-Python.ipynb) | BETA | Non |
| 37 | [14b — Mémoire paginée d’agent](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-14b-Paginated_Memory-CSharp.ipynb) | BETA | Oui |
| 38 | [14b. Mémoire paginee d'agent -- fenêtre glissante,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-14b-Paginated_Memory-Python.ipynb) | BETA | Oui |
| 39 | [14b. Mémoire paginee d'agent -- fenêtre glissante,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-14b-Paginated_Memory-Rust.ipynb) | BETA | Oui |
| 40 | [15. Tree-of-Thoughts sur de vrais problèmes de…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-15-Tree_of_Thoughts_Search-Python.ipynb) | BETA | Non |
| 41 | [16. Scaling du test-time compute (Snell 2024)](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-16-Scaling_Test_Time_Compute-Python.ipynb) | BETA | Non |
| 42 | [17. Modèles a raisonnement natif vs scaling du…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb) | BETA | Non |
| 43 | [18. Plugins Semantic Kernel pour le test-time scaling](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-18-Semantic_Kernel_Plugins-Python.ipynb) | BETA | Non |
| 44 | [19. Orchestration et tâches planifiées avec Open WebUI…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-19-OWUI_Orchestration-Python.ipynb) | BETA | Non |
| 45 | [20. OWUI Native API — introspection REST et surface…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-20-OWUI_Native_API-Python.ipynb) | BETA | Non |
| 46 | [22 — Évaluer les sorties générées : BLEU, ROUGE,…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-22-Evaluating_Generated_Text-Python.ipynb) | BETA | Non |
| 47 | [22b — Profil cognitif d'un LLM : batterie CHC, profil «…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-22b-Profil_Cognitif_CHC-Python.ipynb) | BETA | Non |
| 48 | [22c. DSPy — du prompt écrit au prompt compilé](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-22c-DSPy_Prompt_Compile-Python.ipynb) | BETA | Non |
| 49 | [23. Du notebook a l'application - servir le RAG de la…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-23-Du_Notebook_A_L_Application-Python.ipynb) | BETA | Non |
| 50 | [24 — Agents génératifs : mémoire, réflexion et…](../../MyIA.AI.Notebooks/GenAI/Texte/Texte-24-Generative_Agents_MiniMonde-Python.ipynb) | BETA | Non |
| 51 | [TV-00a C# — RoPE from scratch : coder la position par…](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-00a-RoPE-from-scratch-CSharp.ipynb) | BETA | Oui |
| 52 | [TV-00a — RoPE from scratch : coder la position par…](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-00a-RoPE-from-scratch-Python.ipynb) | BETA | Oui |
| 53 | [TV-00b C# — Variantes d’attention : MHA, MQA, GQA, SWA](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-00b-Attention-Variants-from-scratch-CSharp.ipynb) | BETA | Oui |
| 54 | [TV-00b — Variantes d’attention : MHA, MQA, GQA, SWA](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-00b-Attention-Variants-from-scratch-Python.ipynb) | BETA | Non |
| 55 | [TV-00d — Encodeur seul et encodeur-décodeur : les deux…](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-00d-Encodeurs-from-scratch-Python.ipynb) | BETA | Oui |
| 56 | [TV-01 — La boîte ouverte côté industrie : Mistral-7B…](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-01-Attention-Variants-SOTA-Python.ipynb) | BETA | Non |
| 57 | [TV-02 — MoE SOTA : le routage réel d’OLMoE-1B-7B](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-02-MoE-SOTA-Python.ipynb) | BETA | Non |
| 58 | [TV-04 — DiscoLoop : récurrence à deux canaux pour le…](../../MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants/TV-04-DiscoLoop-Python.ipynb) | ALPHA | Oui |

## GenAI/Vibe-Coding (8 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Claude CLI - Les Bases](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb) | BETA | Oui |
| 2 | [Claude CLI - Gestion des Sessions](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb) | BETA | Oui |
| 3 | [Claude CLI - References et Contexte](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-03-Claude-CLI-References-Python.ipynb) | BETA | Oui |
| 4 | [Claude CLI - Agents et Subagents](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) | BETA | Oui |
| 5 | [Claude CLI - Automatisation Avancee](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) | BETA | Non |
| 6 | [Claude Code via Claudish](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/notebooks/Vibe-01-claude-code-via-claudish-Python.ipynb) | BETA | Non |
| 7 | [Vibe-02 — Mesurer ce qu'un siège voit passer par le…](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/notebooks/Vibe-02-mesurer-le-trafic-claudish.ipynb) | BETA | Non |
| 8 | [Garde-fous Roslyn pour le code genere par agent](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/analyzers/Vibe-01-Roslyn-Code-Guardrails-CSharp.ipynb) | BETA | Oui |

## GenAI/Video (25 notebooks)

| # | Notebook | Maturité | Exécutable |
|---|----------|----------|------------|
| 1 | [Opérations de Base sur les Videos](../../MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-1-Video-Operations-Basics-Python.ipynb) | ALPHA | Non |
| 2 | [Bonus Slideshow Vidéo - Générateur de Slideshow…](../../MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-1b-Video-Slideshow-Bonus-Python.ipynb) | BETA | Oui |
| 3 | [Video Understanding par GPT-5 - Comprehension Video par…](../../MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-2-Comprehension-Video-API-Python.ipynb) | BETA | Non |
| 4 | [Qwen2.5-VL Video Analysis - Comprehension Video Locale](../../MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-3-Comprehension-Video-Locale-Python.ipynb) | BETA | Non |
| 5 | [Video Enhancement - Real-ESRGAN et Interpolation de…](../../MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-4-Video-Enhancement-Python.ipynb) | ALPHA | Non |
| 6 | [AnimateDiff - Introduction a la Generation…](../../MyIA.AI.Notebooks/GenAI/Video/01-Foundation/Video-01-5-Generation-Text-to-Video-Intro-Python.ipynb) | BETA | Non |
| 7 | [HunyuanVideo](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-1-Generation-Video-Locale-Python.ipynb) | BETA | Non |
| 8 | [LTX-Video - Generation Video Rapide et Legere](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-2-Generation-Video-Legere-Python.ipynb) | BETA | Non |
| 9 | [Generation Video Multilingue avec Wan 2.1/2.2](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-3-Generation-Video-Multilingue-Python.ipynb) | BETA | Non |
| 10 | [SVD - Stable Video Diffusion (Image-to-Video)](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-4-Image-to-Video-Diffusion-Python.ipynb) | BETA | Non |
| 11 | [Generation Audiovisuelle Conjointe avec LTX-2 (Video +…](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-5-Video-Audio-Conjoint-Python.ipynb) | BETA | Non |
| 12 | [MiniMax H3 (Hailuo 3.0) — Architecture, capacités… et…](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-CSharp.ipynb) | BETA | Non |
| 13 | [MiniMax H3 (Hailuo 3.0) — Architecture, capacités… et…](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Python.ipynb) | BETA | Non |
| 14 | [MiniMax H3 (Hailuo 3.0) — Architecture, capacités… et…](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-6-Video-Architecture-Licensing-Rust.ipynb) | BETA | Non |
| 15 | [CogVideoX - Génération Vidéo depuis Texte (Open…](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-7-Text-to-Video-Poids-Ouverts-Python.ipynb) | BETA | Non |
| 16 | [Modèle du monde et raisonnement simulatif avec PAN 2…](../../MyIA.AI.Notebooks/GenAI/Video/02-Advanced/Video-02-8-Modele-du-Monde-GLP-Python.ipynb) | BETA | Non |
| 17 | [Comparaison Multi-Modèles de Generation Video](../../MyIA.AI.Notebooks/GenAI/Video/03-Orchestration/Video-03-1-Multi-Model-Video-Comparison-Python.ipynb) | BETA | Non |
| 18 | [Orchestration de Pipelines Video](../../MyIA.AI.Notebooks/GenAI/Video/03-Orchestration/Video-03-2-Video-Workflow-Orchestration-Python.ipynb) | ALPHA | Non |
| 19 | [ComfyUI - Workflows Video via API](../../MyIA.AI.Notebooks/GenAI/Video/03-Orchestration/Video-03-3-ComfyUI-Video-Workflows-Python.ipynb) | BETA | Non |
| 20 | [Generation de Videos Educatives](../../MyIA.AI.Notebooks/GenAI/Video/04-Applications/Video-04-1-Educational-Video-Generation-Python.ipynb) | BETA | Non |
| 21 | [Workflows Video Creatifs](../../MyIA.AI.Notebooks/GenAI/Video/04-Applications/Video-04-2-Creative-Video-Workflows-Python.ipynb) | BETA | Non |
| 22 | [Sora API - Generation Video Cloud](../../MyIA.AI.Notebooks/GenAI/Video/04-Applications/Video-04-3-Generation-Video-Cloud-API-Python.ipynb) | BETA | Non |
| 23 | [Pipeline Video de Production](../../MyIA.AI.Notebooks/GenAI/Video/04-Applications/Video-04-4-Production-Video-Pipeline-Python.ipynb) | BETA | Non |
| 24 | [MiniMax H3 (Hailuo) — Génération vidéo par le service…](../../MyIA.AI.Notebooks/GenAI/Video/04-Applications/Video-04-5-Video-Cloud-API-Python.ipynb) | BETA | Non |
| 25 | [MiniMax video-01 (v1) — Génération vidéo par le service…](../../MyIA.AI.Notebooks/GenAI/Video/04-Applications/Video-04-5b-Video-Cloud-API-v1-Python.ipynb) | BETA | Non |
