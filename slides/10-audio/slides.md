---
theme: ../theme-ia101
title: "Audio IA - Voix, musique et sons"
info: IA 101 - Panorama de la serie GenAI/Audio
paginate: true
drawings:
  persist: false
transition: slide-left
mdc: true
layout: cover
---

# Audio IA — Voix, musique et sons

<p v-click="1">Panorama de la série <code>GenAI/Audio</code></p>

<p v-click="2"><strong>52 carnets, six sous-séries, de la forme d'onde au podcast</strong></p>

<v-clicks at="3">

- Comprendre le signal : échantillonnage, spectre, MFCC
- Parler et comprendre : TTS et STT, du cloud au local
- Produire : voix expressive, clonage, musique, effets sonores
- Orchestrer : pipelines, temps réel, outils d'agent
- Mesurer : séparation, transcription, évaluation subjective
- Comprendre : la même chaîne écrite à la main, puis comparée au SOTA

</v-clicks>

---

# Plan du cours

<v-clicks at="1">

- I. Le signal
- II. Fondations : parler et comprendre
- III. Voix, musique et effets sonores
- IV. Les modèles qui écoutent
- V. Orchestration et temps réel
- VI. Applications
- VII. Audiobook : du texte à la voix
- VIII. Voix et musique mesurées
- IX. Du scratch au SOTA
- X. Synthèse

</v-clicks>

---

# Sommaire

## Objectifs pédagogiques

- Comprendre la **chaîne audio** : signal continu, spectrogramme, MFCC, prosodie
- Distinguer les deux faces de la parole : **STT** (reconnaissance) et **TTS** (synthèse)
- Choisir un **moteur** selon le budget : qualité, VRAM, coût, temps réel
- Orchestrer un **pipeline** STT → LLM → TTS, en local comme en API
- Évaluer une **qualité audio** : séparation (SDR), transcription (WER), écoute (MOS)
- Lire une **implémentation** de diffusion audio et la comparer à un moteur pré-entraîné

## Prérequis

- Python 3.10+ et les carnets de la série `GenAI/Audio` (GPU local de 4 à 24 Go selon le carnet)
- Une clé `OPENAI_API_KEY` pour les carnets cloud (les carnets locaux s'en passent)
- `FFmpeg` installé pour la compilation audio (04-12, 04-13)

---

# Durée et ressources

## Durée estimée

**~30 à 40 h** sur les 52 carnets hors `_archive` — une estimation, pas une mesure : la durée réelle dépend de la machine et du téléchargement des modèles.

## Où trouver le détail

- La **page de série** `MyIA.AI.Notebooks/GenAI/Audio/README.md` fait foi : contenu, VRAM, statut et parcours de chaque carnet
- Chaque carnet porte **ses propres sorties mesurées** : les chiffres de ce deck en sont issus, pas l'inverse
- Ce deck donne le **parcours** ; le détail est dans les 52 carnets

---
layout: section
---

# I. Le signal

---

# L'audio n'est pas du texte

L'image et le texte sont **discrets** : un pixel, un token. L'audio est **continu** : des dizaines de milliers d'échantillons par seconde, qu'il faut produire en même temps qu'on les consomme.

```mermaid
flowchart LR
    S["Signal<br/>échantillonné à 44,1 kHz"] --> F["Fenêtrage<br/>2048 échantillons"]
    F --> W["Spectrogramme<br/>temps x fréquence"]
    W --> M["MFCC<br/>13 coefficients"]
    M --> C["Vecteur de coefficients<br/>MFCC, deltas, delta-deltas"]
```

## Ce que l'analyse du signal doit répondre

- **Où** sont les phonèmes dans le temps ? (segmentation)
- **Quelles** sont les fréquences porteuses ? (spectre)
- **Quel** est le timbre, indépendamment du contenu ? (MFCC, cepstre)
- **Combien** d'énergie, et à quelle vitesse elle change ? (RMS, deltas)

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb` — `librosa`, spectrogrammes, MFCC, `pydub`

---

# Les deux faces de la parole

```mermaid
flowchart LR
    A["Audio"] -->|STT| T["Texte"]
    T -->|LLM| T2["Texte enrichi"]
    T2 -->|TTS| A2["Audio"]
    A -.->|ASR de contrôle| V["Vérification : WER, MOS"]
```

| | STT (reconnaissance) | TTS (synthèse) |
|---|---|---|
| **Entrée** | un fichier ou un flux audio | un texte |
| **Sortie** | du texte, avec ou sans horodatage | un fichier ou un flux audio |
| **Notebooks** | 01-2, 01-4, 02-14 | 01-1, 01-5, 02-8 |
| **Erreur typique** | hallucination sur audio muet | voix plate, prosodie absente |
| **Contre-mesure** | langue forcée, `condition_on_previous_text=False` | tags prosodiques, choix de moteur |

> **Notebooks** : `Audio-01-1-OpenAI-TTS-Intro-Python.ipynb` (TTS cloud) · `Audio-01-2-OpenAI-Whisper-STT-Python.ipynb` (STT cloud) · `Audio-01-4-Whisper-Local-Python.ipynb` (STT local)

---
layout: section
---

# II. Fondations : parler et comprendre

---

# 01-1 — TTS par API : la voie rapide

- L'API OpenAI expose **6 voix** et plusieurs formats de sortie ; le débit se règle par un paramètre de vitesse
- Zéro VRAM : le coût est en API, pas en matériel
- Le premier réflexe pédagogique : vérifier ce que l'API accepte réellement (longueur, ponctuation, chiffres, accents)

## Ce que le carnet apprend

- La forme d'une requête TTS : texte, voix, format, vitesse
- Comment mesurer ce que produit l'API : durée du fichier, fréquence d'échantillonnage
- Pourquoi une même phrase sonne différemment selon la ponctuation

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-1-OpenAI-TTS-Intro-Python.ipynb` — service `OpenAI API`, VRAM 0

---

# 01-2 — Whisper par API : reconnaître et dater

- L'API Whisper rend un texte **et** les segments horodatés : c'est la base de toute transcription à sous-titres
- `GPT-4o-Transcribe` sert de second témoin pour les cas difficiles
- Mesurer la latence, c'est mesurer le temps entre l'envoi et le premier segment

## Erreur classique à éviter

Sur un audio silencieux ou très bruité, Whisper **hallucine** : il invente du texte plausible. La parade est en amont (normaliser le volume, couper les silences avec `pydub`, cf. 01-3) et en paramètre (`condition_on_previous_text=False`, réglage du Whisper local présenté en 01-4).

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb` — service `OpenAI API`, VRAM 0

---

# 01-4 — Whisper local : autonomie et lots

- `large-v3-turbo` tourne **localement** pour ~6 Go de VRAM (~5 Go en `medium`, ~10 Go en `large-v3`)
- Le carnet traite le **batch** : transcrire un corpus entier, pas un fichier isolé
- Le passage local/cloud change trois choses : le coût, la confidentialité, la latence

## Quand choisir local

- Le corpus ne peut pas sortir de la machine
- Le débit doit rester stable sur un lot long
- Le modèle doit être ajusté (fine-tuning) plutôt que prompted

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-4-Whisper-Local-Python.ipynb` — local GPU, ~6 Go (`large-v3-turbo`)

---

# 01-5 — Kokoro : la TTS locale légère

- Un modèle de **82 M paramètres**, ~2 Go de VRAM : le repli quand la GPU est petite
- ONNX : inférence rapide, déploiement CPU possible
- Un bon premier contact avec la synthèse locale, parce que le modèle se télécharge et tourne en quelques secondes

## Ce qu'on en retient

Le choix d'un moteur n'est pas « le meilleur », c'est « le plus petit qui tienne dans ton budget » : Kokoro (2 Go) → Whisper `medium` (5 Go) → XTTS (6 Go) → MusicGen `large` (20 Go) → YuE2 (24 Go).

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb` — local GPU, ~2 Go

---

# Choisir son moteur TTS

| Moteur | Qualité | VRAM | Coût | Cas d'usage |
|---|---|---|---|---|
| **Kokoro** (01-5) | Bonne, rapide | ~2 Go | Gratuit (local) | Production légère, voix off |
| **OpenAI TTS** (01-1) | Excellente | 0 (API) | ~0,015 $ / 1 000 caractères | Qualité maximale, 6 voix |
| **FishAudio S2-Pro** (02-8, 04-13) | Haute + tags expressifs | ~6 Go | Gratuit (local) | Prosodie fine, émotion, narration |
| **Chatterbox Turbo** (02-1) | Bonne + émotion | ~8 Go | Gratuit (local) | Émotions extrêmes, humour |
| **XTTS v2** (02-2) | Variable (clonage) | ~6 Go | Gratuit (local) | Clonage vocal zero-shot |

## Règle de gestion de la mémoire

Les modèles audio saturent vite la VRAM : vider le cache entre deux cellules lourdes (`torch.cuda.empty_cache()`) et surveiller `nvidia-smi` vaut mieux qu'un redémarrage de noyau.

> **Notebooks** : 01-1, 01-5, 02-1, 02-2, 02-8, 04-13 — le comparatif de référence est tenu par 04-07

---
layout: section
---

# III. Voix, musique et effets sonores

---

# 02-01 — Expressivité et émotion : Chatterbox Turbo

- Un TTS local (~8 Go) qui pilote l'**émotion** : le même texte, plusieurs intentions
- La prosodie (intonation, rythme, émotion) est ce qui distingue une voix naturelle d'une voix d'ordinateur
- Chatterbox Turbo vise les cas « émotionnels » : humour, colère, surprise

## Ce que le carnet mesure

Le texte ne suffit pas à décrire une intention : il faut l'associer à une prosodie explicite, et c'est ce que les tags expressifs formalisent (cf. 02-8).

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-01-TTS-Expressif-Controle-Emotion-Python.ipynb` — local GPU, ~8 Go

---

# 02-02 — Clonage vocal zero-shot : XTTS v2

- Reprendre l'identité vocale d'un locuteur à partir d'un **court échantillon**, sans entraînement
- L'usage : un narrateur cohérent sur plusieurs heures de texte
- C'est la brique qui rend possible l'audiobook multi-personnages

## Les questions que le carnet pose

- Quelle qualité d'échantillon faut-il pour cloner ?
- Le timbre survit-il à une phrase plus longue ?
- Que se passe-t-il sur une voix chantée (cf. 02-12, qui répond par la conversion plutôt que par le clonage) ?

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-02-Clonage-Vocal-Zero-Shot-Python.ipynb` — local GPU, ~6 Go

---

# 02-08 — TTS expressif par tags : Fish S2 Pro et Dia

- Le TTS expressif reçoit des **tags** : `angry`, `whisper`, `laughing`… — une grammaire d'intention au lieu d'une description en prose
- Fish Audio S2-Pro est le moteur retenu pour l'audiobook : ses tags sont officiels et documentés
- Dia TTS complète la comparaison

## Tags et mesure

Un tag ne se « ressent » pas, il se **mesure** — mais pas ici. Le carnet 02-08 ne rapporte que des grandeurs objectives : durée de synthèse et RTF (Fish S2 Pro quantifié, RTF 8,19 sur 5 échantillons ; Dia TTS local, RTF 3,66 sur 3 échantillons). La qualité perçue des tags est **documentée, pas mesurée**. La mesure de la prosodie fait l'objet du carnet 04-10b — et même là elle porte sur des signaux synthétiques, pas sur une voix générée.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb` — local GPU, 6 à 18 Go

---

# 02-03 — Générer de la musique : MusicGen

- Générer de la **musique** à partir d'une description : MusicGen (Meta)
- Modèle autoregressif sur des tokens audio compressés (codec EnCodec)
- Le carnet compare les variantes (`small` ~4 Go, `medium` ~10 Go, `large` ~20 Go) et le coût en temps de génération

## Ce que le carnet expose

`MusicGen.generate(...)` renvoie de l'audio sans rien montrer du mécanisme. C'est précisément ce que le bloc 05 réécrit à la main (cf. IX).

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-03-Generation-Musicale-Autoregressive-Python.ipynb` — local GPU, de ~4 Go (`small`) à ~20 Go (`large`)

---

# 02-09 — Text-to-song multilingue : ACE-Step v1.5

- Générer une chanson complète, **paroles et musique**, à partir d'un texte
- Le carnet mesure le comportement multilingue : mêmes mots, langues différentes, résultats comparés
- Moins de 4 Go de VRAM : un des rapports qualité/mémoire les plus favorables de la série

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb` — local GPU, < 4 Go

---

# 02-10 — Effets sonores : AudioLDM2

- Générer un **effet** (impact, pluie, verre brisé) à partir d'une description, pas une musique
- Le carnet **distingue** les deux par des descripteurs mesurés : flatness spectrale, centroïde, attaques
- Un effet sonore et une musique ont des signatures spectrales différentes — c'est mesurable, pas une impression

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-10-Effets-Sonores-Diffusion-Latente-Python.ipynb` — local GPU, < 3 Go

---

# 02-11 — Bruitages et scènes sonores : AudioGen

- `audiocraft` fournit AudioGen : génération **autorégressive en tokens audio**, texte → effet sonore
- Complémentaire d'AudioLDM2 : deux familles de modèles pour le même besoin, deux signatures de sortie
- Attention à l'installation : le pin `torch==2.1.0` d'`audiocraft` n'a pas de roue pour Python 3.13

## Ce que la série assume

Le carnet documente la contrainte d'installation et la façon d'y répondre proprement (`--no-deps` + dépendances explicites, `xformers` obligatoire à l'import), plutôt que de masquer l'échec.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-11-Text-to-Audio-Bruitages-Python.ipynb` — local GPU, ~6 Go

---

# 02-06 — Génération symbolique : le MIDI

- Écrire de la musique, pas la jouer : un **MIDI** est une partition, pas du son
- `midi-model` (SkyTNT) génère la partition ; `FluidSynth` la rend
- Le carnet montre pourquoi la génération symbolique est plus petite et plus contrôlable qu'une génération de waveforms

## Deux phases (la piste ≠ le rendu)

Une piste MIDI ne contient aucun son : elle contient des notes, des durées, des vélocités. Le rendu (FluidSynth, puis un vocodeur) est une étape séparée — la même séparation qui structure la série.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-06-MIDI-Generation-Python.ipynb` — local GPU, 2 à 4 Go, FluidSynth

---

# 02-07 — Chanson complète : YuE2

- Générer une chanson **complète** : zero-shot, reprise (cover), édition agentique
- Le carnet exige **24 Go de VRAM** en BF16 sous Linux (pic mesuré ~11,2 GiB sur RTX 4090) : le routage est documenté, pas subi
- Ce n'est **pas** le plus gros modèle de la série : Qwen3-Omni-30B-A3B (02-15) expose 35,26 Md de paramètres et pèse 65,68 Gio en `bfloat16`, là où YuE2-3B en expose 3,59 Md
- Le carnet montre l'édition *agentique* : un LLM qui modifie un morceau déjà généré

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-07-Generation-Chanson-Complete-Python.ipynb` — GPU 24 Go (routage Linux)

---

# 02-04 — Séparation de sources : Demucs v4

- Décomposer un mix stéréo en quatre stems : **batterie, basse, autre, voix**
- Le carnet mesure l'énergie RMS de chaque stem : la voix ressort faible dans un mix dense, la basse porte l'énergie
- Séparer n'est pas générer : on isole, on ne synthétise pas — la sortie reste un enregistrement

```mermaid
flowchart LR
    M["Mix stéréo"] --> D["Demucs v4"] --> S["DRUMS · BASS · OTHER · VOCALS"]
```

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-04-Separation-Sources-Audio-Python.ipynb` — local GPU, ~4 Go

---

# 02-12 — Conversion de voix chantée : RVC v2

- Remplacer le **timbre** d'un chant enregistré en préservant la mélodie
- RVC v2 tourne sur CPU, via un kernel WSL dédié : pas de GPU, donc pas de conflit avec les autres notebooks
- La mesure se fait **note par note** : on compare le rendu au chant source, pas « à l'oreille »

## Séparation contre conversion

| | Séparation (02-04) | Conversion (02-12) |
|---|---|---|
| Entrée | un mix | une voix chantée seule |
| Sortie | des stems | le même chant, autre timbre |
| Métrique | SDR par stem | écart note par note |

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-12-Conversion-Voix-Chantee-Python.ipynb` — kernel WSL CPU

---

# 02-05 — La passerelle multi-TTS

- Un service unique (`tts-api.myia.io`) qui sert plusieurs moteurs : Kokoro, TADA, Qwen3
- Le carnet montre pourquoi une passerelle change l'architecture : le pipeline choisit un moteur par contrainte (latence, expressivité, indisponibilité)
- ~12 Go de VRAM côté service : le coût d'agrégation est mutualisé

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-05-Multi-Model-TTS-Gateway-Python.ipynb` — service `tts-api.myia.io`

---
layout: section
---

# IV. Les modèles qui écoutent

---

# 02-13 — Qwen2-Audio : un LLM qui écoute

- Un modèle unique qui prend de l'audio **en entrée** et répond **en texte** : le dialogue porte sur ce qui a été dit
- Qwen2-Audio-7B-Instruct, en int8 à la volée, ~9,5 Go de VRAM
- Le carnet mesure la **stabilité du contenu** à travers une conversion de timbre RVC : changer la voix ne doit pas changer les mots

## Audio LLM contre transcription

| | ASR (02-14) | Audio LLM (02-13) |
|---|---|---|
| Sortie | la transcription | une réponse en langage naturel |
| Question | « qu'est-ce qui a été dit ? » | « qu'est-ce que cet enregistrement dit, et qu'est-ce que cela implique ? » |

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-13-Dialogue-Audio-LLM-Python.ipynb` — local GPU int8, ~9,5 Go

---

# 02-14 — Qwen3-ASR : transcription et identification de langue

- Transcription et **identification de langue** sur 52 langues
- Le carnet confronte Qwen3-ASR à un témoin : `faster-whisper` sur les deux extraits du dépôt
- Un témoin, c'est un second avis sur la même donnée : sans lui, un score isolé ne prouve rien

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-14-Transcription-Audio-ASR-Python.ipynb` — local GPU, ~4 Go, package `qwen-asr`

---

# 02-15 — Qwen3-Omni : la compréhension omni-modale

- Qwen3-Omni-30B-A3B écoute et répond en texte, depuis le checkpoint officiel quantifié **NF4**
- Le carnet **mesure** la conversion : empreinte du modèle, taille, prix de la quantification
- ~17,6 Go de VRAM en 4 bits : la quantification n'est pas un détail, c'est la condition d'accès

## La question que le bloc pose

Comprendre un enregistrement n'est pas transcrire : c'est le traiter comme une entrée multimodale dans une même conversation. Le carnet compare cette capacité à celle d'un ASR dédié.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-15-Comprehension-Audio-Omni-Modale-Python.ipynb` — local GPU 4 bits, ~17,6 Go

---
layout: section
---

# V. Orchestration et temps réel

---

# 03-1 — Benchmark STT et TTS

- Comparer les moteurs TTS disponibles sur la **latence**, la **qualité**, le **coût** et la **VRAM**, sur un même texte de test
- Résultat mesuré (run CUDA du 16/10, moyenne de 3 runs) : l'axe latence discrimine nettement — `openai-tts-1` **1,79 s**, `kokoro-82m` **4,72 s**, `chatterbox` **14,27 s**
- Un critère qui ne discrimine pas est aussi un résultat : ici l'axe taille n'est mesuré que pour le cloud (449,5 KB), il ne départage donc rien

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb` — ~12 Go

---

# 03-2 — Le pipeline STT → LLM → TTS

```mermaid
flowchart LR
    A["Audio source"] -->|STT| T["Texte"]
    T -->|LLM| E["Texte enrichi<br/>(résumé, questions, traduction)"]
    E -->|TTS| P["Podcast"]
```

- Le carnet réalise **explicitement** un pipeline de podcast : c'est la recette fil rouge de la série
- Chaque brique vient d'un carnet précédent : on peut remplacer le TTS sans toucher au reste
- Le pipeline est aussi l'unité de mesure de l'orchestration : latence cumulée, points de reprise, gestion d'erreur

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb` — ~14 Go

---

# 03-3 — Temps réel : l'API Realtime

- L'API Realtime d'OpenAI tient une session **bidirectionnelle** en WebSocket
- On ne transcrit plus par lots : on parle, le modèle répond, la parole est synthétisée pendant l'échange
- La contrainte devient l'informatique : le flux audio doit être tenu en temps réel, sans file d'attente

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-3-Realtime-Voice-API-Python.ipynb` — service `OpenAI API`, VRAM 0

---

# 03-4 — TTS streaming local : pipecat + Kokoro

- La même expérience **sans dépendance cloud** : Kokoro servi par le framework `pipecat`, en local
- Deux métriques suffisent à juger un TTS temps réel :
  - **RTF** (real-time factor) : durée de la synthèse rapportée à la durée de l'audio produit — en dessous de 1, le moteur suit le temps réel
  - **TTFA** (time to first audio) : le délai avant les **premiers** samples audibles — c'est lui qu'un humain perçoit
- Coût : CPU local, modèles mis en cache au premier run

## Ce que le carnet corrige

Un TTS rapide en RTF peut rester insupportable si le TTFA est long : l'utilisateur attend le début, pas la fin.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb` — local (Kokoro ONNX), CPU

---

# 03-05 — L'audio devient un outil d'agent

- Un **serveur MCP** expose trois capacités : transcription, synthèse, analyse
- Le carnet ne se contente pas de publier les outils : il mesure **le choix d'outils** d'un agent réel sur une tâche
- C'est le pont entre la série Audio et l'EPIC MCP du dépôt : l'audio cesse d'être un script et devient un outil appelable

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration/Audio-03-05-MCP-Audio-Python.ipynb` — local (CPU)

---
layout: section
---

# VI. Applications

---

# 04-01 — Narrer un cours

- Le cas d'usage le plus direct : un cours devient une version audio
- Chaîne complète : TTS par sections, voix par section, compilation
- C'est l'application qui justifie toute la série : le livrable est audible, pas un tableau de nombres

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb` — ~10 Go

---

# 04-02 — Transcrire un corpus et en tirer des sous-titres

- Transcription **batch** : un épisode, un cours, un fonds entier
- Sortie SRT : le format de sous-titres, avec ses contraintes de segmentation (longueur par ligne, durée par caption)
- Le carnet traite le passage à l'échelle : découpe, lot, reprise sur erreur

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb` — ~12 Go

---

# 04-03 — Écrire une musique, étape par étape

- Un **workflow** de composition en plusieurs étapes : thème, variations, mixage
- La différence avec 02-03 : ce n'est pas une génération, c'est un processus itératif où l'humain tranche entre les versions
- Chaque étape est un point de contrôle : on garde ce qui marche

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb` — local GPU, ~14 Go

---

# 04-04 — Synchroniser l'audio et la vidéo

- Le pont naturel vers la série `Video` : une piste audio doit suivre une image
- La contrainte est une contrainte de **temps** : dérive, offset, resynchronisation
- C'est le rappel que l'audio n'est pas un cas particulier du texte, mais un cas particulier du signal

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb` — ~10 Go

---

# 04-05 — Live coding musical : Strudel et LLM

- Écrire de la musique **en direct** : `Strudel.cc` pour l'exécution, un LLM pour la proposition
- Latence interactive : la boucle doit rester jouable, donc few-shot court, sortie contrainte, rejeu immédiat
- Le carnet montre le régime « live coding » : le code est la partition, et il est modifié sous les yeux du public

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-05-LiveCoding-LLM-Music-Python.ipynb` — service `OpenAI API`, VRAM 0

---
layout: section
---

# VII. Audiobook : du texte à la voix

---

# La chaîne agentique de l'audiobook

```mermaid
flowchart LR
    T["Texte"] --> A["04-8 Analyse"]
    A --> B["04-9 Casting"]
    B --> C["04-10 Prosodie"]
    C --> D["04-11 TTS"]
    D --> E["04-12 Compilation"]
    E --> G["Audiobook"]
    C -.->|"variante 29 tags"| F["04-13 S2-Pro"]
```

Le pipeline est **ordonné** : chaque étape consomme la précédente. Le carnet 04-06 en est l'orchestrateur ; 04-07 (comparaison des voix) s'y insère avant la génération.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb` (orchestrateur) — la chaîne 04-8 → 04-13 se trouve dans le même dossier

---

# 04-08 — Analyse littéraire et segmentation

- Découper un texte en segments **narratifs**, pas seulement en phrases
- Repérer les personnages : c'est ce qui conditionne le casting
- Le carnet travaille sur des structures de récit (chapitres, répliques) — l'audiobook a une dramaturgie

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb` — service `OpenAI API`, VRAM 0

---

# 04-09 — Casting vocal : une voix par personnage

- Le casting est une **affectation** : chaque personnage reçoit une voix, cohérente d'un bout à l'autre de l'ouvrage
- Contrainte : la palette de voix disponible est limitée (Kokoro en a quelques-unes) — le casting arbitre entre contrainte de production et intention de jeu
- L'audiobook **contraint** le narrateur et les personnages à coexister sur la même piste

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-09-Voice-Casting-Python.ipynb` — service `OpenAI API`, VRAM 0

---

# 04-10 — Annotation prosodique et mesure

- Produire les **tags prosodiques** que le TTS expressif consommera (FishAudio S2-Pro)
- Le carnet va plus loin que l'annotation : il montre la **mesure** de la prosodie par partition syllabique — une note par syllabe, puis le verdict de l'instrument. Le traitement complet (les deux axes de verdict, le seuil d'abstention, les exercices) est dans l'accrétion [04-10b](#04-10b--mesure-syllabique)
- **Portée de la mesure** : les démonstrations de mesure tournent sur des **signaux synthétiques au grain syllabique**, construits par l'instrument lui-même. L'effet des annotations sur une voix TTS réelle n'y est pas encore mesuré : c'est une démonstration, pas un instrument appliqué à un signal réel

## Mesurer ce qu'un tag promet

Un tag est une promesse ; la mesure la confronte au signal. C'est la même exigence que pour les métriques de séparation (04-20) et de transcription (04-18).

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb` — FishAudio via OpenRouter ou serveur local, `faster-whisper` (CPU)

---

# 04-10b — Mesure syllabique

- Mesurer la prosodie que la voix produit : une **note par syllabe**, puis deux axes de verdict — l'axe **local** (pas moyen entre syllabes, fraction de transitions plates) et l'axe **structurel** (notes effectives, concentration sur les trois notes dominantes, motifs de trois notes répétés)
- L'axe local seul laisse passer un bourdon qui alterne deux notes voisines : l'axe structurel l'attrape (notes effectives < 7, top-3 ≥ 65 %, motifs ≥ 60 %)
- L'instrument sait **s'abstenir** : sous 60 syllabes, il rend `INSUFFICIENT` plutôt qu'un feu vert non mérité — la proportion n'a plus de sens sur un échantillon court
- Trois exercices : robustesse au bruit, ambitus, débit syllabique

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-10b-Mesure-Syllabique-Python.ipynb` — `librosa` (CPU), signaux synthétiques, aucun appel réseau

---

# 04-07 — Benchmark des voix

- Comparer les moteurs TTS disponibles sur des textes représentatifs : voix off, dialogue, narration
- Le carnet produit une **grille** de décision, pas un classement unique : la bonne voix dépend de l'usage
- Il ferme la question laissée ouverte par le casting (04-9) et par la génération (04-11)

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb` — Kokoro + OpenAI, ~2 Go

---

# 04-11 — Génération TTS multi-voix

- Synthétiser **chaque segment** avec la voix de son personnage, et les garder alignés sur le texte source
- Le carnet traite le passage à l'échelle : des centaines de segments, une voix par personnage, une reprise possible
- Kokoro en local (~2 Go) : le carnet audiobook peut tourner sur une machine modeste

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb` — Kokoro TTS, ~2 Go

---

# 04-12 — Compilation audio

- Assembler les segments en un seul fichier : `FFmpeg` concat, puis **normalisation** de volume
- La normalisation n'est pas cosmétique : sans elle, les voix se suivent sans niveaux, et l'audiobook s'écoute par à-coups
- Le carnet produit l'audiobook final et mesure sa **durée totale** face au texte source

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb` — FFmpeg requis

---

# 04-13 — Audiobook agentique : 8 phases et 29 balises

- Un pipeline audiobook **agentique** en 8 phases (P0 recherche narrative → P7 validation WER), plus une phase P1,5 de catalogue des locuteurs, chacune dans un module dédié (recherche, clonage vocal, segmentation, contexte dramatique, annotation, TTS, compilation, contrôle WER)
- Les **29 balises** de prosodie officielles de FishAudio S2-Pro (respiration, sons vocaux, rythme, style vocal, émotion) s'écrivent entre crochets ; max 3 par segment
- La phase P7 **mesure** : Whisper large-v3-turbo retranscrit le TTS, le WER est comparé mot à mot au texte de référence, seuil de conformité 15 %

## Ce que la validation WER apporte

Le retour mesuré est net : sur l'échantillon commité, **3 segments, WER moyen 36,90 %, 0 % de conformité** au seuil de 15 %. Le carnet avance un mécanisme plausible — une direction de jeu libre vocalisée mot à mot — sans pouvoir l'attribuer quantitativement. Un tag hors liste n'est pas une nuance de style : il *serait* du texte parasite dans la piste, si le lien était établi.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb` — local GPU

---
layout: section
---

# VIII. Voix et musique mesurées

---

# 04-19 — Évaluation subjective : le MOS

- Le MOS (Mean Opinion Score) est la note moyenne d'un jury humain sur la qualité d'une synthèse
- Une échelle de 1 à 5, une grille, des conditions de diffusion contrôlées
- Le carnet pose la méthode : un jury, une grille, un protocole — sinon la note n'est pas comparable

## Le MOS face aux métriques objectives

| | MOS | métrique objective |
|---|---|---|
| Ce qu'elle capte | la qualité perçue | une distance entre signaux |
| Subjectivité | forte | faible |
| Coût | élevé (jury) | faible |
| Question | « est-ce bon ? » | « est-ce proche de la référence ? » |

Une métrique objective ne remplace pas le MOS : elle répond à une autre question.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb`

---

# 04-15 — Comprendre la musique : MERT2

- Un modèle d'**embedding** entraîné sur de l'audio (~2,5 Go de checkpoint, 632 M de paramètres en fp32) qui produit un vecteur de représentation de 1024 dimensions
- Le carnet explore la structure de cet espace : ce qui est proche est-ce ce qui est de même genre ?
- Outil de mesure objective, dans la lignée de 04-19 mais à l'opposé du MOS

## Ce qu'on en tire

Un embedding audio sert de **descripteur** : pour classer, pour comparer, pour chercher dans un fonds. Il ne dit pas ce que la musique est — il dit à quoi elle ressemble.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-15-Comprehension-Musicale-Embeddings-Python.ipynb` — ~4 Go de VRAM (2,36 Go alloués mesurés)

---

# 04-16 — De l'audio à la partition : SheetSage2

- Reconstituer une **partition** (MIDI) à partir d'un enregistrement audio
- Le carnet analyse le rendu de façon systématique : tempo, gamme, structure — puis compare à la partition de référence
- Un pont entre le monde audio et le monde symbolique, dans la lignée de 02-06 (MIDI généré) et 04-18 (transcription note à note)

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-16-Audio-Vers-Partition-Python.ipynb`

---

# 04-17 — MIR classique : le socle théorique

- Music Information Retrieval : les descripteurs de base (tempo, tonalité, chroma, MFCC)
- Ce que la **chroma** apporte : l'énergie par classe de hauteur (12 classes), **indépendamment de l'octave** — un chromagramme se lit comme une partition réduite à douze lignes
- Le carnet sert de référence : tout modèle appris se juge contre ces descripteurs classiques

## Pourquoi commencer par le classique

Un modèle appris n'est pas supérieur par défaut : il est supérieur **sur une métrique**. Les descripteurs classiques sont cette métrique de contrôle.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-17-MIR-Classique-Python.ipynb`

---

# 04-18 — Transcription note à note : basic-pitch

- Transformer un signal audio en **notes** (MIDI) : du son à la partition
- Le carnet compare le résultat à la partition de référence, note à note : rappel de 100 %, précision de 79 %, écart d'onset moyen de 5,5 ms
- Complète la famille symbolique : 02-06 génère, 04-16 reconstruit, 04-18 transcrit

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb`

---

# 04-20 — Séparation avancée et mesurée

- Séparation de sources avec mesure : le carnet calcule un **SDR par énergie** (forme `bss_eval`, 10·log10(‖t‖²/‖t − s_opt‖²), l'estimation projetée sur la référence) — il ne calcule **ni SIR ni SAR**
- Il compare plusieurs méthodes sur le même mix et le même jeu de mesures, et publie une **cohérence de remix** (10·log10 du rapport RMS résiduel/mélange)
- La métrique d'étalonnage, **SI-SDR**, est l'objet du carnet 04-21 (cf. ci-dessous)
- Sans métrique, « la séparation marche » n'est pas une information

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb` — local GPU

---

# 04-21 — Contre-épreuve de la métrique SI-SDR

- La **SI-SDR** est-elle une métrique fiable ? Le carnet **teste la métrique** elle-même : on injecte des perturbations contrôlées et on vérifie que le score réagit comme il le doit
- **Invariance d'échelle** : multiplier l'estimation par 3,7 ou par 0,001 laisse le score au-delà de 100 dB ; un bruit de 10 % d'amplitude le fait chuter à **20 dB** — la métrique voit une erreur de direction, pas de niveau
- **Lot de contrôle et moteurs** : le mélange non séparé comme estimation vaut +1,14 dB sur la voix et −1,13 dB sur l'accompagnement (le zéro parcourt ~24 dB quand on balance le ratio d'énergie) ; htdemucs 21,49 dB, MDX23C-8KFFT 24,54 dB, BS-RoFormer-1297 27,29 dB
- Une mesure non testée est une convention ; une mesure testée est un instrument

## Ce que l'EPIC gagne

La famille mesure est complète : séparation (04-20), transcription (04-18), évaluation subjective (04-19), et la **contre-épreuve** de l'instrument de mesure (04-21).

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb`

---

# 04-14 — Le voice leading rendu en audio GenAI

- L'harmonie classique et sa **conduction de voix** : la règle qui relie les accords par mouvement minimal
- Le carnet met cette règle à l'épreuve d'un modèle génératif : la logique musicale survit-elle à l'échantillonnage stochastique ?
- Un test de cohérence musicale qui ne dépend pas de l'oreille

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb`

---
layout: section
---

# IX. Du scratch au SOTA

---

# 05-1 — Réécrire la chaîne, de la main

- Reprendre l'architecture audio **depuis zéro** : encodeur, représentation latente, U-Net, débruitage par diffusion (DDPM)
- Le carnet implémente chaque brique en NumPy/PyTorch, avec les équations dans le texte
- But pédagogique : voir ce qu'un modèle pré-entraîné **cache** — ici, rien n'est caché

```mermaid
flowchart LR
    W["Onde"] -->|"encodeur (Mel)"| Z["Latent z"]
    Z -->|"U-Net + DDPM"| Z2["Latent z estimé"]
    Z2 -->|"décodeur (vocodeur)"| W2["Onde"]
```

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/05-Diffusion-from-scratch/Audio-05-1-AudioDiffusion-Latent-From-Scratch-Python.ipynb` — local GPU

---

# 05-2 — Le vocodeur : du mel à l'onde

- Le maillon final : de la représentation mel-spectrogram à l'onde échantillonnée — la compression est **temporelle** (66 150 échantillons deviennent 259 trames, soit **255,4 échantillons par trame**) mais ne vaut que **3,19** en nombre de valeurs (20 720 contre 66 150)
- Le carnet implémente un vocodeur (HiFi-GAN) et mesure ce que la compression coûte
- C'est l'étape que les API cloud cachent le mieux — et celle qui explique la latence

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/05-Diffusion-from-scratch/Audio-05-2-Vocoder-From-Scratch-Python.ipynb` — local GPU

---

# 06-1 — AudioLDM

- Un modèle de diffusion **latente** pour la génération audio à partir de texte
- Le carnet l'exécute, en compare les sorties, et en discute les limites
- Le lien avec 05-1 : même famille d'architecture, pré-entraînée plutôt que réécrite

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-1-AudioLDM-SOTA-Comparison-Python.ipynb` — local GPU

---

# 06-2 — HiFi-GAN

- Le carnet ne compare pas GAN et diffusion : il oppose le **vocodeur HiFi-GAN pré-entraîné** à celui du 05-2 (from scratch), sur les mêmes témoins et la même métrique (MCD)
- **Griffin-Lim** (64 itérations) est le plancher non neuronal, recalculé sur place : 32,32 dB de MCD, 0,14 s par clip
- Le pré-entraîné, entraîné sur les ~24 h de LJ Speech, atteint **8,93 dB** de MCD ; le from scratch du 05-2 plafonne à 15,05 dB
- La décision tient à la donnée, pas à l'architecture : le pré-entraîné a **moins** de paramètres (13,94 M contre 30,76 M) et fait deux fois mieux en MCD
- En régime établi : 25 ms par inférence (122,3x le temps réel), 0,11 GiB de VRAM

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-2-HiFiGAN-SOTA-Comparison-Python.ipynb` — local GPU

---

# 06-3 — A contre B : le verdict mesuré

- Le carnet oppose le **bloc A (réécriture à la main)** au **bloc B (SOTA pré-entraîné)** et publie un tableau comparatif : lignes de code cœur, paramètres, MCD, latence, VRAM, dépendances — pour deux chaînes (texte → audio, puis mel → waveform)
- Sur la qualité pure, **le Bloc B gagne partout où la mesure est comparable** : MCD du vocodeur pré-entraîné 8,93 dB contre 71,58 dB pour le générateur from scratch non entraîné
- La latence du bloc B est mesurée (25 ms par inférence, 122,3x le temps réel, 0,11 GiB de VRAM) ; celle du bloc A ne l'est pas : une cellule non mesurée ne vaut pas une mesure
- Un A/B n'est pas un avis : c'est un protocole, avec des mesures et un verdict écrit

## Ce que le deck défend

Le bloc A mesure la **compréhension** (chaque couche lisible et modifiable), le bloc B la **production** (qualité native, latence, déterminisme industriel). Le passage de A à B est un **progrès de productivité**, pas un progrès de compréhension : on cache du code qu'on ne comprend plus forcément, mais on gagne en qualité et en rapidité.

> **Notebook** : `MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Python.ipynb` — local GPU

---
layout: section
---

# X. Synthèse

---

# Le parcours en un coup d'œil

```mermaid
flowchart LR
    S["Le signal"] --> F["Fondations"]
    F --> A["Voix et musique"]
    A --> L["Modèles qui écoutent"]
    L --> O["Orchestration"]
    O --> P["Applications"]
    P --> B["Audiobook"]
    B --> M["Mesures"]
    M --> C["Du scratch au SOTA"]
```

---

# Choisir son point d'entrée

| Si vous voulez… | Commencez par | Service | VRAM |
|---|---|---|---|
| **entendre** de la synthèse tout de suite | 01-1, 01-5 | API ou Kokoro local | 0 à 2 Go |
| **transcrire** un fonds | 01-2, 01-4, 02-14 | API ou Whisper local | 0 à 10 Go |
| **cloner une voix** | 02-2, puis 04-09 | local | ~6 Go |
| **composer une musique** | 02-03, 04-03, 02-09 | local | 4 à 20 Go |
| **créer un effet sonore** | 02-10, 02-11 | local | 3 à 6 Go |
| **mesurer** une qualité | 04-19, 04-20, 04-21 | CPU | faible |
| **comprendre** l'architecture | 05-1, 05-2, 06-3 | local GPU | moyen à élevé |

---

# Les limites et les pièges

- **VRAM** : les modèles audio saturent vite ; vider le cache entre deux cellules lourdes et surveiller `nvidia-smi`
- **Hallucination** : sur un audio silencieux ou bruité, Whisper invente du texte plausible — parade : normaliser, couper les silences, `condition_on_previous_text=False`
- **Installation** : `audiocraft` exige un `torch==2.1.0` sans roue pour Python 3.13 — le contournement est documenté dans 02-11, pas caché
- **Latence** : un TTS peut avoir un bon RTF et un TTFA insupportable (03-4)
- **Durée** : YuE2 (24 Go) et MusicGen `large` (20 Go) ne tiennent pas sur une petite GPU — l'alternative est la **passerelle multi-TTS** (02-05), pas l'absence de sortie
- **Comparaison** : un modèle SOTA téléchargeable sans GPU local passe par une API ou un service interne

---

# Pour aller plus loin

- La **page de série** `MyIA.AI.Notebooks/GenAI/Audio/README.md` fait foi : contenu, VRAM, statuts, parcours
- Chaque carnet porte ses propres sorties mesurées : les chiffres de ce deck en sont issus, pas l'inverse
- Les **diapositives** de ce deck sont un panorama ; le détail est dans les 52 carnets

---

# Ce qu'il faut retenir

1. L'audio est un **signal**, pas du texte : la représentation conditionne tout le reste
2. STT et TTS sont **deux faces** du même problème, avec deux familles d'erreurs distinctes
3. Le choix d'un moteur est un choix de **budget** (VRAM, latence, coût), pas un classement
4. La **mesure** est la discipline de la série : SDR, WER, MOS, RTF, TTFA
5. Une chaîne **orchestrée** (STT → LLM → TTS) est l'unité de production réelle — l'audiobook en est la démonstration complète
6. Réécrire la chaîne à la main (bloc 05) est ce qui rend les modèles pré-entraînés **lisibles**

> **Série complète** : `MyIA.AI.Notebooks/GenAI/Audio/` — 52 carnets, six sous-séries.
