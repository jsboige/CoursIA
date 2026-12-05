# 04-Applications - Cas d'usage production

[← Audio Orchestration](../03-Orchestration/) | [↑ Audio](../README.md) | [→ Video](../../Video/README.md)

Ce module présente des cas d'usage concrets et des workflows de production pour l'audio génératif.

**Fil rouge podcast** : [04-1](Audio-04-01-Educational-Audio-Content-Python.ipynb) automatise la narration de cours. [04-2](Audio-04-02-Transcription-Pipeline-Python.ipynb) gère la transcription batch avec sous-titres SRT. [04-3](Audio-04-03-Music-Composition-Workflow-Python.ipynb) compose des bandes sonores. [04-4](Audio-04-04-Audio-Video-Sync-Python.ipynb) synchronise l'audio avec la vidéo.

**Fil rouge audiobook (Epic #1028)** : [04-6](04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) a [04-12](04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb) forment un pipeline agentique 5-pass complet : benchmark des voix, analyse littéraire, casting vocal, annotation prosodique, génération TTS et compilation finale. [04-13](04-Audiobook/Audio-04-13-Audiobook-FishAudio-S2Pro-Python.ipynb) étend le pipeline avec FishAudio S2-Pro, 29 tags prosodiques officiels et validation WER.


## Trois sous-séries

Ce module se lit sur un axe — produire un audiobook — que trois métiers différents traversent. Le découpage physique suit ces métiers plutôt que le rang du carnet : un lecteur qui cherche « comment mesure-t-on une voix » n'a pas à trier tout le dossier de production pour trouver sa réponse.

| Sous-série | Ce qu'elle traite | Carnets |
|---|---|---|
| [`04-Audiobook/`](04-Audiobook/) | La chaîne de production : segmenter un texte, annoter la prosodie, générer la voix, compiler le résultat. Le fil va d'un texte littéraire à un MP3 final. | 04-6, 04-8, 04-10, 04-11, 04-12, 04-13 |
| [`04-Voix/`](04-Voix/) | La voix comme objet de mesure : comparer des modèles TTS, attribuer une voix à un personnage, noter subjectivement un rendu avec son protocole et son incertitude. | 04-7, 04-9, 04-19 |
| [`04-Musique/`](04-Musique/) | Le signal musical : embeddings, transcription symbole, MIR classique, transcription note à note, séparation de sources mesurée et l'étalonnage de sa métrique. | 04-15, 04-16, 04-17, 04-18, 04-20, 04-21 |

Les workflows généraux (04-1 à 04-5) et l'hommage Munkres (04-14) restent à la racine : ils ne relèvent d'aucun des trois métiers et servent de porte d'entrée au module.

**Le rang ne change pas.** `04-NN` reste l'ordre de lecture et l'identifiant stable du carnet ; un carnet continue de renvoyer à son `NN+1` où qu'il vive. Un carnet de `04-Voix/` qui cite un carnet de `04-Audiobook/` le fait par un lien relatif d'un cran (`../04-Audiobook/...`).

### Deux numérotations de phases dans `04-Audiobook/`

Les carnets de la chaîne se renvoient entre eux **par numéro de phase** (« contrat P1 canonique v1 », « passage à P3 », « contrat lu par P4 »). Deux vocabulaires y coexistent, nés dans le même commit le 2026-10-17 et jamais réconciliés : `04-6` décrit cinq passes `P1`–`P5`, `04-13` décrit huit phases `P0`–`P7`. Quatre des cinq étapes changent de numéro d'une table à l'autre.

| Étape | `04-6` (P1–P5) | `04-13` (P0–P7) |
|---|---|---|
| Analyse / contexte | P1 Lecture analytique | P0 `p0_narrative_research` + P2 `p2_segmentation` |
| Casting | P2 Voice casting | P1 `p1_voice_cloning` (+ P1.5 `p1_5_speaker_catalog`) |
| Annotation prosodique | **P3** | **P4** `p4_annotation` |
| Génération TTS | **P4** | **P5** `p5_tts` |
| Compilation | **P5** | **P6** `p6_compile` |
| Vérification | — | P7 `p7_verify` |

**Règle de lecture** : la table à cinq passes est la **vue grossière** — cinq étages, un par carnet `04-6`/`04-8`/`04-10`/`04-11`/`04-12`. Les huit phases en sont le **raffinement d'implémentation**, celui de `04-13` : elles séparent la recherche narrative de la segmentation, isolent le catalogue de locuteurs, et ajoutent la vérification finale. Un renvoi « P4 » se lit donc selon le carnet qui le porte — `04-10` (annotation) dans le vocabulaire à cinq passes, `p5_tts` (génération) dans celui à huit. Cette correspondance est la seule table d'équivalence ; il n'y en a pas d'autre dans le dossier.

## Vue d'ensemble

| Statistique | Valeur |
|-------------|--------|
| Kernel | Python 3 |
| Durée estimée | ~8-12h |
| GPU requis | 0-14GB |

Le catalogue du dépôt (`COURSE_CATALOG.generated.md`) est la source des décomptes — ce README présente les carnets, il ne les compte pas.

## Notebooks

Les sections de cet index sont **thématiques** : deux carnets peuvent y voisiner sans se suivre par le rang. La numérotation `04-NN` fixe l'**ordre de lecture**, et c'est elle que suit le fil de navigation — chaque carnet renvoie à son `NN+1`. L'écart est assumé : `04-18` (transcription note à note) est présenté dans la famille YuE2 dont il partage le service, avant `04-17` (MIR classique), qui vient ensuite comme le socle DSP de cette famille.

### Workflows généraux

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 1 | [Audio-04-01-Educational-Audio-Content-Python](Audio-04-01-Educational-Audio-Content-Python.ipynb) | Narration automatique de cours | Mixed | ~10 GB |
| 2 | [Audio-04-02-Transcription-Pipeline-Python](Audio-04-02-Transcription-Pipeline-Python.ipynb) | Batch transcription, sous-titres SRT | Mixed | ~12 GB |
| 3 | [Audio-04-03-Music-Composition-Workflow-Python](Audio-04-03-Music-Composition-Workflow-Python.ipynb) | Création musicale multi-étapes | Local GPU | ~14 GB |
| 4 | [Audio-04-04-Audio-Video-Sync-Python](Audio-04-04-Audio-Video-Sync-Python.ipynb) | Synchronisation audio-video | Mixed | ~10 GB |
| 5 | [Audio-04-05-LiveCoding-LLM-Music-Python](Audio-04-05-LiveCoding-LLM-Music-Python.ipynb) | Strudel.cc + LLM, live coding musical | OpenAI API | 0 |

### Pipeline Audiobook Agentique (Epic #1028)

Pipeline complet pour générer un audiobook à partir d'un texte littéraire, avec sélection de voix, annotation prosodique et compilation finale.

| # | Notebook | Pass | Contenu | Service | VRAM |
| --- | ---------- | ------ | --------- | --------- | ------ |
| 6 | [Audio-04-06-Audiobook-Pipeline-Python](04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) | P0 | Pipeline audiobook orchestrateur | Mixed | ~5 GB |
| 7 | [Audio-04-07-TTS-Voice-Benchmark-Python](04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb) | P0 | Benchmark comparatif des modèles TTS | Kokoro + Qwen3 TTS + OpenAI | ~2 GB |
| 8 | [Audio-04-08-Lecture-Analytique-Python](04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb) | P1 | Analyse littéraire, segmentation dialogues/narration | OpenAI API | 0 |
| 9 | [Audio-04-09-Voice-Casting-Python](04-Voix/Audio-04-09-Voice-Casting-Python.ipynb) | P2 | Attribution de voix par personnage, casting vocal | OpenAI API | 0 |
| 10 | [Audio-04-10-Annotation-Prosodique-Python](04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb) | P3 | Tags prosodiques FishAudio S2-Pro | OpenAI API | 0 |
| 11 | [Audio-04-11-Generation-TTS-Python](04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb) | P4 | Génération audio Kokoro multi-voix | Kokoro TTS | ~2 GB |
| 12 | [Audio-04-12-Compilation-Audio-Python](04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb) | P5 | Concaténation FFmpeg + normalisation loudness | FFmpeg | 0 |
| 13 | [Audio-04-13-Audiobook-FishAudio-S2Pro-Python](04-Audiobook/Audio-04-13-Audiobook-FishAudio-S2Pro-Python.ipynb) | Full | Pipeline v4 FishAudio S2-Pro, 29 tags prosodiques, validation WER | FishAudio + Whisper | ~6 GB |

### Hommage Munkres — musique et mathématiques

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 14 | [Audio-04-14-VoiceLeading-Rendu-GenAI-Python](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) | Rendu audio intelligent du voice leading App-21 : baseline téléphone vs MusicGen-melody (3 styles H1), spectrogrammes mesurés | MusicGen-melody (GPU local) | ~6 GB |

### Famille YuE2 — compréhension et transcription musicales

Trois satellites : la **compréhension** (MERT2, 04-15), la **génération** ([YuE2, 02-7](../02-Advanced/Audio-02-07-Generation-Chanson-Complete-Python.ipynb)) et la **transcription** (SheetSage2, 04-16).

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 15 | [Audio-04-15-MERT2-Music-Understanding-Python](04-Musique/Audio-04-15-MERT2-Music-Understanding-Python.ipynb) | Embeddings MERT2 (632 M, self-supervised, poids CC BY-NC 4.0) : corpus contrôlé 3 motifs × 4 timbres × 2 transpositions, similarité cosinus, retrieval contexte long FullSong (medley 120 s), sondes linéaires LOO motif vs timbre sur couches L1/L23/L24 | Local GPU (kernel `mert2-gpu`, pins torch 2.6.0 / transformers 4.53.2) | ~4 GB |
| 16 | [Audio-04-16-SheetSage2-Audio-To-Score-Python](04-Musique/Audio-04-16-SheetSage2-Audio-To-Score-Python.ipynb) | Transcription audio vers partition éditable : SheetSage2 (677 M, base MERT-v2-FullSong + adaptateurs), cinq têtes (mélodie, accords, temps forts, tonalité, structure), artefacts ABC/MIDI/événements horodatés, comparaison à vérité-terrain connue par construction, cycle symbolique→audio→symbolique mesuré | Local GPU (kernel `sheetsage2-gpu`) ; poids CC BY-NC 4.0 (usage commercial interdit) | ~8 GB |

### Transcription note à note — basic-pitch

Là où SheetSage2 (04-16) produit une partition symbolique globale, la **transcription note à note** cherche *quand* chaque note commence, *quelle* hauteur elle porte et *combien de temps* elle dure. basic-pitch (Spotify, ICASSP 2022) est le modèle de référence de cette tâche ; sa variante ONNX tourne sur CPU, ce qui rend le carnet re-exécutable partout.

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 18 | [Audio-04-18-Basic-Pitch-Transcription-Python](04-Musique/Audio-04-18-Basic-Pitch-Transcription-Python.ipynb) | Transcription note à note : basic-pitch (ICASSP 2022, ONNX) sur vérité terrain synthétique (11 notes à onsets exacts) et trois accords (9 notes superposées) ; rappel/précision/écart d'onset mesurés, piano-roll vérité vs détection, balayage des seuils du décodeur (onset et frame), trois exercices | CPU local (kernel `basicpitch-t4`, onnxruntime) | 0 (CPU) |

> **Note (consolidation #13741)** : un sibling pédagogique plus minimal (re-voicing CP-SAT + MIDI synthèse, version allégée du canonique) a été archivé sous [`MyIA.AI.Notebooks/GenAI/Audio/_archive/04-14-VoiceLeading-RenduGenAI.ipynb`](../_archive/04-14-VoiceLeading-RenduGenAI.ipynb) pour éliminer le doublon de slot 04-14. Le contenu reste préservé (re-voicing, synthèse MIDI, MusicGen, spectrogrammes, export WAV) ; ce notebook canonique `Rendu-GenAI` (version complète re-exécutée #13398) reste la référence.

### Analyse musicale classique (MIR)

Le socle DSP et statistique sous les approches neuronales de la famille YuE2 : les mêmes questions (tempo, tonalité, accords) traitées par descripteurs et modèles de connaissance compacts, sans entraînement.

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 17 | [Audio-04-17-MIR-Classique-Python](04-Musique/Audio-04-17-MIR-Classique-Python.ipynb) | MIR classique librosa : beat tracking + tempo (enveloppe d'onsets, dynamic programming), tonalité Krumhansl–Schmuckler sur chroma CQT, grille d'accords par templates triades — validés sur vérité terrain synthétique (100 BPM, Do majeur, C–Am–F–G) puis vraie musique (exemples librosa brahms/nutcracker), 3 exercices (tempo 140 BPM, tonalité en mode mineur, banque étendue aux accords de septième) | librosa (CPU local) | 0 |

**Flux du pipeline audiobook** :

```text
P0 Benchmark voix → P1 Analyse littéraire → P2 Casting vocal
    → P3 Annotation prosodique → P4 Génération TTS → P5 Compilation finale
```

### Évaluation subjective — protocole MOS

Un rating subjectif n'est interprétable qu'accompagné de son protocole : dans quel ordre présenter les échantillons, comment repérer un auditeur qui note à l'envers du groupe, et quelle incertitude attacher au score. Le carnet ci-dessous importe l'organe `scripts/tts_verification/mos_protocol.py`, lit la rubrique **depuis** `Audio-04-07-TTS-Voice-Benchmark-Python` (source de vérité unique), puis exerce l'agrégateur sur une campagne de notes **fictives** : la grille du `04-7` reste vide, c'est l'auditeur qui la remplit. Les proxies automatiques (SNR, SI-SDR, distance log-spectrale, STOI) sont mesurés sur une référence de laboratoire synthétique, pour montrer ce qu'ils capent — et ce qu'ils ne captent pas.

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 19 | [Audio-04-19-Evaluation-MOS-Python](04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) | Protocole d'écoute subjective (ITU-T P.800) et agrégateur (ITU-R P.808) : lecture de la rubrique depuis le `04-7`, liste d'essais rejouable, fiche de notation pré-remplie, MOS + IC 95 % + rejet des auditeurs aberrants, proxies (SNR, SI-SDR, LSD, STOI) sur référence source-filtre et dégradations maîtrisées, 3 exercices | CPU local (numpy, scipy, torchmetrics, pystoi) | 0 |

### Séparation avancée — qualité mesurée

Là où [02-4](../02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb) sépare un mélange synthétique (qualité évidente, non mesurée), ce carnet entre sur une **vraie chanson du corpus MUSDB18** avec ses **4 stems de référence studio** : le SDR par stem et par architecture devient une mesure. Trois modèles Demucs sur deux générations (v3 Hybrid Demucs, v4 Hybrid Transformer, v4 fine-tune par source) sont comparés à géométrie égale, avec témoin négatif (SDR effondré face à la référence d'une autre piste) et contrôle de cohérence d'énergie du remix.

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 20 | [Audio-04-20-Separation-Avancee-Qualite-Python](04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb) | Trois modèles Demucs sur deux générations (hdemucs_mmi v3, htdemucs v4, htdemucs_ft) comparés sur piste MUSDB18 avec stems de référence, puis BS-RoFormer (architecture 2024) mesuré face à htdemucs : SDR par stem, témoin négatif, cohérence d'énergie, mini-benchmark médian 3 pistes, 3 exercices | Local GPU (demucs 4.1.0 + audio-separator, HuggingFace streaming) | ~6 GB |

### Étalonner la métrique — SI-SDR à vérité exacte

[04-20](04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb) compare des moteurs face à une référence studio ; ce carnet pose la question en aval : **que vaut le zéro de la métrique elle-même ?** Le mélange est fabriqué depuis les stems (`0,62 × voix + 0,48 × accompagnement`), donc la vérité de chaque tige est exacte par construction — ce qui donne un lot de contrôle qu'aucune piste réelle ne fournit (le mélange rendu tel quel comme estimateur) et un levier qu'aucune piste réelle ne donne : déplacer le ratio d'énergie entre tiges et regarder le point zéro bouger.

| # | Notebook | Contenu | Service | VRAM |
|---|----------|---------|---------|------|
| 21 | [Audio-04-21-SI-SDR-Contre-Epreuve-Python](04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb) | SI-SDR à vérité exacte : mélange fabriqué depuis les stems MUSDB18, invariance d'échelle vérifiée, lot de contrôle (le mélange comme estimateur : +1,14 dB voix / −1,13 dB accompagnement sur l'extrait), balayage du ratio d'énergie (le point zéro parcourt ~24 dB), trois moteurs (htdemucs, MDX23C, BS-RoFormer) replacés en écart au zéro avec durées mesurées, classement transposé aux leaderboards publics, 3 exercices | Local GPU (demucs 4.1.0 + audio-separator, HuggingFace streaming) | ~6 GB |

## Prérequis

### API Keys
```bash
# Dans GenAI/.env
OPENAI_API_KEY=sk-...
```

### Dépendances
```bash
pip install -r requirements.txt
pip install -r requirements-audio.txt
pip install moviepy  # Pour synchronisation A/V
pip install strudel  # Pour live coding musical
pip install pydub    # Pour manipulation audio
# FFmpeg requis pour 04-12 (compilation audio)
```

## Workflows

### Education

```text
Contenu texte -> GPT-4o (structuration) -> TTS Narration -> Sous-titres -> Export
```

### Production Podcast

```text
Audio brut -> STT -> Correction -> Enhance -> TTS -> Podcast final
```

### Musique

```text
Texte -> MusicGen -> Édition MIDI -> Voice leading optimal ([App-21 Search](../../../Search/Part3-Cas-pratiques/App-21-VoiceLeading-Python.ipynb)) -> Rendu audio intelligent ([04-14](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb)) -> Post-production -> Export
```

### Audiobook Agentique (Epic #1028)

```text
Texte littéraire -> Benchmark voix (P0)
    -> Segmentation dialogue/narration (P1)
    -> Casting vocal par personnage (P2)
    -> Annotation prosodique [whisper][shout][cold] (P3)
    -> Génération TTS multi-voix Kokoro (P4)
    -> FFmpeg concat + loudnorm (P5)
    -> Audiobook final MP3
```

## Ressources

- [Documentation Audio principale](../README.md)
- [Live Coding Guide](Audio-04-05-LiveCoding-LLM-Music-Python.ipynb)
- [GenAI Services Documentation](../../../../docs/genai/genai-services.md)

