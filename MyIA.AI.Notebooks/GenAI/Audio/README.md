# Audio - Speech, Voix & Musique par IA

<!-- CATALOG-STATUS
series: GenAI-Audio
pedagogical_count: 51
breakdown: Audio=51
maturity: BETA=49, ALPHA=1, DRAFT=1
-->

[← Documentation GenAI](../README.md) | [↑ ..](../README.md) | [→ Video Workflows](../Video/README.md)

Le traitement audio est souvent le parent pauvre de l'IA générative, éclipsé par les images et le texte. Pourtant, la voix et la musique sont les modalités les plus naturelles de l'interaction humaine. Cette série couvre l'ensemble de la chaîne audio IA : reconnaissance vocale, synthèse, clonage, génération musicale, et orchestration de pipelines.

Les notebooks de cette série sont répartis sur 4 niveaux progressifs, des bases STT/TTS aux applications de production. Le niveau Applications abrite un pipeline audiobook complet — un orchestrateur agentique qui enchaîne analyse littéraire, casting vocal, annotation prosodique, synthèse et compilation — étendu par une variante FishAudio S2-Pro pilotable par 29 tags prosodiques officiels et évaluée par taux d'erreur (WER).

Deux blocs de diffusion audio s'ajoutent à ces quatre niveaux, et se lisent l'un contre l'autre : le bloc **05** réécrit la chaîne à la main (diffusion latente et vocodeur adversarial, sans bibliothèque de diffusion), le bloc **06** pose les mêmes questions aux moteurs pré-entraînés ; le dernier carnet de la série les compare mesure par mesure.

## Pourquoi cette série

Les cas d'usage qui motivent cette série sont concrets et variés : rendre un cours accessible en version audio narrée ([04-1](04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb)), transcrire un épisode ou un corpus entier ([04-2](04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb)), produire un jingle ou une bande sonore ([04-3](04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb)), cloner une voix pour obtenir un narrateur cohérent, ou assembler un podcast ou un livre audio de bout en bout. Chaque niveau répond à un de ces besoins.

Spécificité technique : l'audio est un signal continu — échantillonnage, spectre, coefficients cepstraux (MFCC, voir [01-3](01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb)) — très différent du texte et de l'image discrets. La reconnaissance (STT) et la synthèse (TTS) en sont les deux faces symétriques, que les niveaux Foundation et Advanced déclinent. Le contrôle fin de l'identité (clonage vocal) et de l'émotion (prosodie) s'ajoute ensuite, puis l'orchestration assemble ces briques en pipelines, jusqu'au temps réel avec l'OpenAI Realtime API ([03-3](03-Orchestration/Audio-03-3-Realtime-Voice-API-Python.ipynb)) et au TTS streaming local servi par pipecat ([03-4](03-Orchestration/Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb)).

Là où les séries Texte et Image traitent des signaux discrets (tokens, pixels), l'audio impose une contrainte de flux et de temps : il faut produire des dizaines de milliers d'échantillons par seconde, synchronisables avec une piste vidéo. C'est cette contrainte temporelle qui justifie l'accent sur l'orchestration et les pipelines dans les niveaux 3 et 4, ainsi que le pont naturel avec la série Video (synchronisation audio-vidéo, [04-4](04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb)).

## Comment lire ce README — enregistrer, transcrire et mettre en scène une voix

Pour commencer, prenez deux phrases que vous connaissez, dont une avec un nom propre ou un nombre. Synthétisez la parole et faites-la [retranscrire par Whisper](01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb). Vous disposez alors de trois objets à comparer. Si le texte d’arrivée diffère, écoutez le mot dans le fichier intermédiaire. A-t-il été mal prononcé, mal découpé ou mal reconnu ? Un sous-titre lisible peut encore arriver trop tôt. Le [calage de la voix sur la vidéo](04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb) donne un contrôle temporel indépendant de l’exactitude des mots.

Le passage d’un extrait à un chapitre de livre ajoute une contrainte de continuité. Qui parle ? À qui se rapporte le pronom de l’incise ? Quelle émotion se poursuit après la coupure du dialogue ? Dans [l’annotation prosodique](04-Applications/04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb), suivez le chemin du texte à la partition destinée aux voix. En remontant du fichier compilé à une réplique mal placée, vous pourrez distinguer une erreur de distribution des rôles d’une erreur de synthèse.

Pour la musique, changez de point de départ. Conservez une voix et son accompagnement avant de les mélanger. Ces pistes séparées vous donnent une référence pour juger ensuite ce que le système de séparation parvient à retrouver.

## Fil rouge : construire un podcast automatisé

L'objectif fil rouge de cette série est de construire un podcast entièrement généré par IA. Chaque niveau apporte une brique supplémentaire : TTS pour donner une voix au contenu (niveau 1), clonage vocal et musique pour l'identité sonore (niveau 2), pipelines STT vers LLM vers TTS pour l'assemblage (niveau 3), et workflows de production pour le déploiement (niveau 4).

> **Note d'audit c.529 (2026-07-16, #5780).** Les notes d'audit c.481 et c.490 (retirées ici) avaient interverti le contenu de `audio2` et `audio4` dans leur propre lecture, puis conclu à tort que 5/6 figures étaient « invérifiables / probablement externes ». Une relecture vision firsthand des 6 PNG, croisée avec l'historique git par-blob et un scan `nbformat` des notebooks sources, établit que **les 6 figures sont de vraies sorties de notebook** : l'écart de taille et de MD5 avec les cellules brutes vient de l'optimisation PIL de `extract_readme_figures.py` (downscale ≤ 1200 px + recompression, ratio 0,62–0,97), et non d'une source externe. L'attribution corrigée et le détail par-blob (cellule source, MD5, ratio) sont dans [`assets/readme/MANIFEST.md`](assets/readme/MANIFEST.md) ; les légendes inline ci-dessous sont désormais fidèles au contenu réel de chaque figure.

## Structure

```
Audio/
├── 01-Foundation/     # STT, TTS, bases audio
├── 02-Advanced/       # Voice cloning, musique, MIDI, chansons, TTS expressif
├── 03-Orchestration/  # Multi-modèles, temps réel
├── 04-Applications/   # Éducation, production, sync A/V, live coding, audiobook
├── 05-Diffusion-from-scratch/ # Diffusion latente et vocodeur écrits à la main
└── 06-Diffusion-SOTA/ # AudioLDM et HiFi-GAN pré-entraînés, comparaison A/B
```

Chaque dossier de niveau a sa page de présentation (`README.md`), qui présente ses carnets un par un et remonte vers cette page. Celle-ci garde la vue d'ensemble de la série ; la page du dossier développe ce que les tableaux de la section suivante ne peuvent que résumer — prérequis propres au niveau, progression conseillée, concepts clés — ou bien, pour le niveau 02, les sous-séries d'Applications et les blocs 05 et 06, propose un parcours de lecture en trois étages : Découverte, Pratique, Recherche.

| Dossier | Page de présentation | Ce qu'elle développe |
|---------|----------------------|----------------------|
| 01-Foundation | [Bases Speech & Audio](01-Foundation/README.md) | Prérequis du niveau, progression recommandée, points clés |
| 02-Advanced | [Audio avancé : voix, musique, effets sonores et séparation](02-Advanced/README.md) | Parcours par famille (voix, musique, effets sonores, séparation, bruitages, compréhension), installation et limites |
| 03-Orchestration | [Multi-modèles & Temps réel](03-Orchestration/README.md) | Concepts clés et architecture des pipelines |
| 04-Applications | [Cas d'usage production](04-Applications/README.md) | Les trois sous-séries et la correspondance entre les deux numérotations de phases de l'audiobook |
| 04-Audiobook | [Audiobook : du texte à la voix](04-Applications/04-Audiobook/README.md) | La fabrication d'un audiobook, de la lecture du texte à l'assemblage |
| 04-Voix | [Voix : comparer, distribuer et évaluer](04-Applications/04-Voix/README.md) | Comparaison des moteurs TTS, choix d'une voix par personnage, évaluation de l'écoute |
| 04-Musique | [Musique : comprendre, transcrire et séparer](04-Applications/04-Musique/README.md) | Représentations et transcription symbolique, méthodes classiques, séparation des sources et étalonnage de sa mesure |
| 05-Diffusion-from-scratch | [Diffusion audio — construire les briques](05-Diffusion-from-scratch/README.md) | La représentation latente, le processus de débruitage et le rôle du vocodeur |
| 06-Diffusion-SOTA | [Diffusion audio — comparer les modèles SOTA](06-Diffusion-SOTA/README.md) | AudioLDM, HiFi-GAN et leur comparaison, à la suite des implémentations du bloc 05 |

## Progression par niveau

### 01-Foundation - Bases Speech & Audio

Avant de produire un podcast, il faut maîtriser les deux briques de base : la synthèse vocale (TTS) pour générer de la parole, et la reconnaissance vocale (STT) pour transcrire des fichiers audio existants. Ce niveau commence par les API cloud (simples et immédiates), puis passe en local GPU pour l'autonomie et le contrôle fin. À la fin de ce niveau, vous savez faire parler une machine et comprendre de la parole. Prérequis, progression recommandée et points clés de ce niveau : [01-Foundation/README.md](01-Foundation/README.md).

La première brique est le signal lui-même : un tableau d'amplitudes échantillonné dans le temps. Le notebook [01-3](01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb) charge un échantillon avec `librosa` et en trace la forme d'onde, révélant la structure alternée de silence et de parole :

<p align="center">
  <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/audio1-waveform.png" width="320" alt="Courbe matplotlib unique « Forme d'onde - Echantillon de test » — axe Y Amplitude (-0,4 à 0,4), axe X Temps (0 à 12 s) ; signal bleu dense révélant 3 groupes de parole (0–3 s, 4,5–6,5 s, 7,5–10,5 s) séparés par silences quasi-nuls, suivi d'une traîne décroissante jusqu'à ~11,5 s."></a><br>
  <em>Sortie du notebook <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : forme d'onde d'un échantillon de parole — l'amplitude (±0,4) fluctue entre silences et phonèmes sur ~12 s.</em>
</p>

Une fois la forme d'onde acquise, on passe à la décomposition temps-fréquence : les coefficients cepstraux Mel (MFCC) résument l'enveloppe spectrale du signal en quelques nombres par fenêtre d'analyse, base de la reconnaissance vocale. Le notebook [01-3](01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb) calcule trois variantes — MFCC bruts, deltas (dérivées premières, vitesse de variation) et delta-deltas (dérivées secondes, accélération) — qui captent la dynamique de l'enveloppe spectrale :

<p align="center">
  <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/audio2-spectrogram.png" width="360" alt="Trois heatmaps empilées « MFCC / Delta MFCC / Delta-Delta MFCC » — axe Y coefficients cepstraux 0-12 (ordonnée), axe X Temps 0-12 s, échelle de couleur bleu (négatif) → blanc (zéro) → rouge (positif) ; motifs cohérents avec les 3 segments de parole révélés par la forme d'onde audio1 (silences entre 3-4,5 s, 6,5-7,5 s) ; le delta capture les transitions et le delta-delta les accélérations de l'enveloppe spectrale."></a><br>
  <em>Sortie du notebook <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> (provenance détaillée dans <a href="assets/readme/MANIFEST.md">MANIFEST</a>) : 3 heatmaps MFCC empilées — coefficients cepstraux Mel, deltas (dérivées premières) et delta-deltas (dérivées secondes), axe temps 0-12 s identique à la forme d'onde audio1, échelle de couleur révélant la décomposition temps-fréquence du signal pour la reconnaissance vocale.</em>
</p>

| Notebook | Contenu | Service | VRAM |
|----------|---------|---------|------|
| [Audio-01-1-OpenAI-TTS-Intro-Python](01-Foundation/Audio-01-1-OpenAI-TTS-Intro-Python.ipynb) | API TTS (6 voix, formats, vitesse) | OpenAI API | 0 |
| [Audio-01-2-OpenAI-Whisper-STT-Python](01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb) | Whisper API + GPT-4o-Transcribe | OpenAI API | 0 |
| [Audio-01-3-Basic-Audio-Operations-Python](01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb) | librosa, spectrogrammes, MFCC, pydub | Local | 0 |
| [Audio-01-4-Whisper-Local-Python](01-Foundation/Audio-01-4-Whisper-Local-Python.ipynb) | Whisper V3 Turbo local, batch | Local GPU | ~10 GB |
| [Audio-01-5-TTS-Local-ONNX-Python](01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) | Kokoro 82M, TTS légère | Local GPU | ~2 GB |

Une fois le signal compris, les deux briques opérationnelles sont la transcription (STT) et la synthèse (TTS). Le panneau ci-dessous montre le volet STT validé — Whisper `large-v3-turbo` restituant le texte en 0,47 s — mais les trois sous-figures TTS portent la mention « Pas de resultats TTS » dans l'environnement de test ayant produit l'image ; ce volet reste à re-exécuter :

<p align="center">
  <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/audio3-stt-tts.png" width="340" alt="Grille 2×2 « Latence STT par modele / Analyse des couts » — panneau haut-gauche barplot validé Whisper large-v3-turbo à 0,47 s (barre d'erreur), panneau haut-droite blanc avec texte « Pas de resultats TTS », panneau bas-gauche barplot ne portant que les libellés « large-v3-turbo » et « Gratuit » sans barres visibles (axe X Coût par heure -0,04 à 0,04 USD), panneau bas-droite radar 0–360° vide « Pas de resultats TTS » — seuls les volets STT et coûts-libellés ont produit des données."></a><br>
  <em>Figure STT/TTS dont la cellule source n’est pas identifiée dans les carnets versionnés (<a href="assets/readme/MANIFEST.md">provenance</a>). Pour les opérations audio de base, voir <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : grille 2×2 de 4 panneaux — panneau haut-gauche « Latence STT par modèle » validé (Whisper <code>large-v3-turbo</code> à 0,47 s), panneau haut-droite « Pas de résultats TTS » vide, panneau bas-gauche « Analyse des coûts (USD/heure) » ne portant que les libellés <code>large-v3-turbo</code> et <code>Gratuit</code> sans barres, panneau bas-droite radar « Pas de résultats TTS » vide. Seul le volet STT (haut-gauche) présente une mesure chiffrée. Les libellés de coûts sont visibles et les deux volets TTS restent à mesurer.</em>
</p>

Au-delà du spectrogramme et des MFCC, le notebook [01-3](01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb) extrait quatre caractéristiques audio agrégées par fenêtre — centroïde spectral (position du « centre de masse » du spectre), largeur spectrale (étalement autour de ce centre), énergie RMS (puissance du signal) et taux de passage par zéro (proxy de la brillance / du contenu haute fréquence) — qui résument le signal sur l'axe temps sans reconstruire la phase :

<p align="center">
  <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/audio5-multimodel.png" width="360" alt="Quatre sous-panneaux empilés « Caractéristiques audio extraites » — panneau haut Spectral Centroid en bleu (axe Y ~0–8000 Hz, axe X 0–12 s) avec crêtes pendant les segments de parole ; panneau 2 Spectral Bandwidth en vert (axe Y ~0–4000 Hz) suivant la même envelope ; panneau 3 RMS Energy en rouge (axe Y ~0–0,2) avec maxima sur les phonèmes ; panneau 4 Zero-Crossing Rate en violet (axe Y ~0–0,4) plus dense sur les fricatives. L'axe temps partagé 0–12 s s'aligne sur la forme d'onde audio1 et les MFCC audio2."></a><br>
  <em>Sortie du notebook <a href="01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> (provenance détaillée dans <a href="assets/readme/MANIFEST.md">MANIFEST</a>) : panneau de caractéristiques audio extraites par librosa — 4 signaux empilés (centroïde spectral, largeur spectrale, énergie RMS, taux de passage par zéro), axe temps 0–12 s identique à la forme d'onde audio1 et aux MFCC audio2, palette saturée spectral/energy révélant l'enveloppe technique du signal.</em>
</p>

> **Note d'audit — filename/content mismatch (doctrine #5780, familles C672-L1/L2 ★/★★).** Le nom de fichier `audio5-multimodel.png` et l'ancien alt-text « comparaison de modèles audio » décrivaient à tort une comparaison STT/TTS : le contenu réel est un panneau de features librosa mono-fichier (centroïde spectral, largeur spectrale, énergie RMS, taux de passage par zéro) extrait du même échantillon 01-3 que les MFCC et la forme d'onde. Slot renommé virtuellement `audio5-features-librosa.png` pour cohérence, mais le nom de fichier physique reste `audio5-multimodel.png` pour traçabilité git.

### 02-Advanced - Voix, Musique & Séparation

Un podcast de qualité demande une voix naturelle et une identité sonore distincte. Ce niveau couvre le clonage vocal (créer un narrateur unique à partir d'un échantillon), la génération musicale (jingle et fond sonore), la séparation de sources (isoler la voix d'un mix existant), et les modèles TTS expressifs (varier le ton et l'émotion). Deux parcours possibles : voix ou musique, selon l'objectif. Les trois derniers carnets du niveau changent de question : après la voix et la musique produites ou transformées, 02-13, 02-14 et 02-15 mesurent des modèles qui **écoutent** — un LLM omni-modal qui répond en texte sur ce qu'il entend (02-13), puis sa déclinaison Qwen3 en transcription dédiée (02-14) et en omni-modal quantifié (02-15). Guide de lecture par sous-série : [02-Advanced/README.md](02-Advanced/README.md).

| Notebook | Contenu | Service | VRAM |
|----------|---------|---------|------|
| [Audio-02-01-TTS-Expressif-Controle-Emotion-Python](02-Advanced/Audio-02-01-TTS-Expressif-Controle-Emotion-Python.ipynb) | Chatterbox Turbo, émotions, prosodie | Local GPU | ~8 GB |
| [Audio-02-02-XTTS-Voice-Cloning-Python](02-Advanced/Audio-02-02-XTTS-Voice-Cloning-Python.ipynb) | XTTS v2, clonage vocal zero-shot | Local GPU | ~6 GB |
| [Audio-02-03-MusicGen-Generation-Python](02-Advanced/Audio-02-03-MusicGen-Generation-Python.ipynb) | Meta MusicGen, text-to-music | Local GPU | ~10 GB |
| [Audio-02-04-Demucs-Source-Separation-Python](02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb) | Demucs v4, extraction stems | Local GPU | ~4 GB |
| [Audio-02-05-Multi-Model-TTS-Gateway-Python](02-Advanced/Audio-02-05-Multi-Model-TTS-Gateway-Python.ipynb) | Gateway multi-TTS (Kokoro, TADA, Qwen3) | tts-api.myia.io | ~12 GB |
| [Audio-02-06-MIDI-Generation-Python](02-Advanced/Audio-02-06-MIDI-Generation-Python.ipynb) | midi-model (SkyTNT), génération symbolique | Local GPU | ~2-4 GB |
| [Audio-02-07-Generation-Chanson-Complete-Python](02-Advanced/Audio-02-07-Generation-Chanson-Complete-Python.ipynb) | YuE2-3B : zero-shot, cover, édition agentique | Routée GPU 24 GB (Linux) | ~24 GB |
| [Audio-02-08-Expressive-TTS-Python](02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb) | Fish S2 Pro, Dia TTS, tags expressifs | Local GPU | 6-18 GB |
| [Audio-02-09-Text-to-Song-Multilingue-Python](02-Advanced/Audio-02-09-Text-to-Song-Multilingue-Python.ipynb) | ACE-Step v1.5, text-to-song multilingue | Local GPU | <4 GB |
| [Audio-02-10-Effets-Sonores-Diffusion-Latente-Python](02-Advanced/Audio-02-10-Effets-Sonores-Diffusion-Latente-Python.ipynb) | AudioLDM2, text-to-SFX, descripteurs mesurés | Local GPU | <3 GB |
| [Audio-02-11-Text-to-Audio-Bruitages-Python](02-Advanced/Audio-02-11-Text-to-Audio-Bruitages-Python.ipynb) | AudioGen (`audiocraft`), text-to-audio autoregressif en tokens, bruitages et scènes sonores | Local GPU | ~6 GB |
| [Audio-02-12-Conversion-Voix-Chantee-Python](02-Advanced/Audio-02-12-Conversion-Voix-Chantee-Python.ipynb) | RVC v2, conversion de voix chantée sur CPU | Kernel WSL (CPU) | — |
| [Audio-02-13-Dialogue-Audio-LLM-Python](02-Advanced/Audio-02-13-Dialogue-Audio-LLM-Python.ipynb) | Qwen2-Audio-7B-Instruct : un LLM qui écoute — dialogue sur le contenu de la parole, stabilité du contenu à travers une conversion de timbre RVC, Audio Flamingo lu en regard | Local GPU (int8 à la volée) | ~9,5 Go |
| [Audio-02-14-Transcription-Audio-ASR-Python](02-Advanced/Audio-02-14-Transcription-Audio-ASR-Python.ipynb) | Qwen3-ASR-1.7B : transcription et identification de langue (52 langues), sur les deux extraits du dépôt, contre témoin faster-whisper | Local GPU (`qwen-asr`) | ~4 Go |
| [Audio-02-15-Comprehension-Audio-Omni-Modale-Python](02-Advanced/Audio-02-15-Comprehension-Audio-Omni-Modale-Python.ipynb) | Qwen3-Omni-30B-A3B : écouter et répondre en texte avec le checkpoint officiel quantifié NF4 — empreinte et prix de la conversion mesurés | Local GPU (4 bits) | ~17,6 Go |

La séparation de sources en est l'exemple le plus visuel : plutôt que de régénérer, Demucs ([02-4](02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb)) décompose un mix stéréo en quatre stems (batterie, basse, autre, voix) et en mesure l'énergie RMS :

<p align="center">
  <a href="02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb"><img src="assets/readme/audio4-demucs.png" width="360" alt="Cinq panneaux verticaux (axe X Temps 0–9 s, axe Y Amplitude ±0,4) — Mix original gris dense sur 9 s, DRUMS (rouge, RMS 0,0307) montrant 14 hits rythmés discrets, BASS (vert, RMS 0,1626) ondulations continues serrées, OTHER (bleu, RMS 0,1524) dense et étalé, VOCALS (orange, RMS 0,0117) faible et quasi-absent sauf une salve concentrée entre 1,5–3 s."></a><br>
  <em>Sortie du notebook <a href="02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb">02-4</a> : 5 panneaux — le mix original puis les stems DRUMS, BASS, OTHER et VOCALS isolés, avec le RMS mesuré pour chacun (voix ≈ 0,012, basse ≈ 0,163).</em>
</p>

### 03-Orchestration - Multi-modèles & Temps réel

Les composants existent, il faut les assembler. Ce niveau construit les pipelines qui transforment un audio en texte (STT), l'enrichissent via un LLM, puis le reconvertissent en parole (TTS). Le notebook 03-2 réalise explicitement un pipeline de podcast. L'API Realtime d'OpenAI (03-3) montre la version temps réel pour les interactions live. Le TTS streaming local (03-4) ajoute la brique sans dépendance cloud : le moteur Kokoro servi par le framework pipecat, mesuré en débit (RTF) et en latence premier audio (TTFA). Le notebook 03-5 expose la transcription, la synthèse et l'analyse comme outils du protocole MCP, et mesure le choix d'outils d'un agent réel.

Concepts clés et architecture des pipelines : [03-Orchestration/README.md](03-Orchestration/README.md).

| Notebook | Contenu | Service | VRAM |
|----------|---------|---------|------|
| [Audio-03-1-Multi-Model-Audio-Comparison-Python](03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb) | Benchmark STT et TTS | Mixed | ~12 GB |
| [Audio-03-2-Audio-Pipeline-Orchestration-Python](03-Orchestration/Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb) | Pipelines STT->LLM->TTS, podcast | Mixed | ~14 GB |
| [Audio-03-3-Realtime-Voice-API-Python](03-Orchestration/Audio-03-3-Realtime-Voice-API-Python.ipynb) | OpenAI Realtime API, WebSocket | OpenAI API | 0 |
| [Audio-03-4-TTS-Streaming-Local-Pipecat-Python](03-Orchestration/Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb) | TTS streaming local Kokoro via pipecat, RTF et TTFA | Local (Kokoro ONNX) | 0 |
| [Audio-03-05-MCP-Audio-Python](03-Orchestration/Audio-03-05-MCP-Audio-Python.ipynb) | Serveur MCP audio (transcription, synthèse, analyse) et choix d'outils par un agent | Local (CPU) | 0 |

### 04-Applications - Cas d'usage production

Application directe : les notebooks de ce niveau mettent en œuvre des workflows complets. 04-1 à 04-5 couvrent la narration de cours, la transcription batch, la composition musicale, la synchronisation audio-vidéo et le live coding. 04-6 à 04-12 forment un pipeline audiobook agentique complet : benchmark des voix, analyse littéraire, casting vocal, annotation prosodique, génération TTS et compilation finale. 04-13 étend le pipeline avec FishAudio S2-Pro et 29 tags prosodiques officiels. 04-14 rend le voice leading en audio GenAI, et 04-15 ouvre la voie compréhension musicale de la famille YuE2 avec les embeddings MERT2. 04-16 ouvre un axe différent : la **transcription** audio vers partition ABC éditable (SheetSage2), comparée à une vérité-terrain construite puis rebouclée vers l'audio par resynthèse. 04-18 prolonge cette transcription au niveau de la **note** : basic-pitch (Spotify, ICASSP 2022, export ONNX) détecte onset, hauteur et durée de chaque note, avec rappel/précision mesurés sur vérité-terrain synthétique, sur CPU seul. 04-17 pose le socle **classique** du MIR — beat tracking, tempo, tonalité Krumhansl–Schmuckler, accords par templates, avec librosa — le signal et les statistiques qui ont précédé les modèles neuronaux de 04-15 et 04-16. 04-19 referme la boucle d'**évaluation** subjective : le protocole d'écoute (ITU-T P.800) et l'agrégateur MOS que la grille de 04-7 laissaient ouverts. 04-20 ferme la série en **mesurant** la séparation de sources : trois générations de Demucs (v3, v4, v4 fine-tuné par source) comparées sur une piste MUSDB18 à stems de référence — SDR par stem, témoin négatif et cohérence d'énergie. 04-21 en fait la **contre-épreuve** : au lieu de demander quel modèle sépare le mieux, il mesure le point zéro de la métrique SI-SDR sur un mélange dont la vérité est exacte par construction (deux stems studio additionnés à gains choisis), avec le mélange lui-même comme lot de contrôle et le ratio d'énergie comme levier.

Le dossier est rangé en trois sous-séries — [`04-Audiobook/`](04-Applications/04-Audiobook/) pour la chaîne de production, [`04-Voix/`](04-Applications/04-Voix/) pour la voix mesurée, [`04-Musique/`](04-Applications/04-Musique/) pour le signal musical ; les workflows généraux et le rendu voice-leading restent à sa racine. Les carnets ci-dessous gardent leur numéro : c'est le sous-répertoire qui porte le regroupement. Structure et table de correspondance des phases : [04-Applications/README.md](04-Applications/README.md).

Chaque sous-série a de plus sa propre page, en parcours à trois étages (Découverte, Pratique, Recherche) : [Audiobook — du texte à la voix](04-Applications/04-Audiobook/README.md) pour la chaîne de production, [Voix — comparer, distribuer et évaluer](04-Applications/04-Voix/README.md) pour la voix mesurée, [Musique — comprendre, transcrire et séparer](04-Applications/04-Musique/README.md) pour le signal musical.

| Notebook | Contenu | Service | VRAM |
|----------|---------|---------|------|
| [Audio-04-01-Educational-Audio-Content-Python](04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb) | Narration automatique de cours | Mixed | ~10 GB |
| [Audio-04-02-Transcription-Pipeline-Python](04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb) | Batch transcription, sous-titres SRT | Mixed | ~12 GB |
| [Audio-04-03-Music-Composition-Workflow-Python](04-Applications/Audio-04-03-Music-Composition-Workflow-Python.ipynb) | Création musicale multi-étapes | Local GPU | ~14 GB |
| [Audio-04-04-Audio-Video-Sync-Python](04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb) | Synchronisation audio-vidéo | Mixed | ~10 GB |
| [Audio-04-05-LiveCoding-LLM-Music-Python](04-Applications/Audio-04-05-LiveCoding-LLM-Music-Python.ipynb) | Strudel.cc + LLM, live coding musical | OpenAI API | 0 |
| [Audio-04-06-Audiobook-Pipeline-Python](04-Applications/04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) | Pipeline audiobook orchestrateur | Mixed | ~10 GB |
| [Audio-04-07-TTS-Voice-Benchmark-Python](04-Applications/04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb) | Benchmark comparatif TTS | Kokoro + OpenAI | ~2 GB |
| [Audio-04-08-Lecture-Analytique-Python](04-Applications/04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb) | Analyse littéraire, segmentation | OpenAI API | 0 |
| [Audio-04-09-Voice-Casting-Python](04-Applications/04-Voix/Audio-04-09-Voice-Casting-Python.ipynb) | Attribution voix par personnage | OpenAI API | 0 |
| [Audio-04-10-Annotation-Prosodique-Python](04-Applications/04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb) | Tags prosodiques FishAudio S2-Pro ; mesure de la prosodie par partition syllabique (pyin, verdict bourdon/mélodie, seuil 60 syllabes) | OpenAI API + local | 0 |
| [Audio-04-11-Generation-TTS-Python](04-Applications/04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb) | Génération TTS multi-voix Kokoro | Kokoro TTS | ~2 GB |
| [Audio-04-12-Compilation-Audio-Python](04-Applications/04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb) | FFmpeg concat + normalisation | FFmpeg | 0 |
| [Audio-04-13-Audiobook-Agentique-Python](04-Applications/04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) | Pipeline v4 FishAudio S2-Pro, 29 tags prosodiques, validation WER | FishAudio + Whisper | ~2 GB |
| [Audio-04-14-VoiceLeading-Rendu-GenAI-Python](04-Applications/Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) | Rendu audio intelligent du voice leading App-21 : baseline téléphone vs MusicGen-melody (3 styles H1), spectrogrammes mesurés | MusicGen-melody (GPU local) | ~6 GB |
| [Audio-04-15-Comprehension-Musicale-Embeddings-Python](04-Applications/04-Musique/Audio-04-15-Comprehension-Musicale-Embeddings-Python.ipynb) | Embeddings MERT2 (632 M, self-supervised, poids CC BY-NC 4.0) : similarité cosinus, retrieval contexte long FullSong, sondes linéaires motif vs timbre | Local GPU (kernel `mert2-gpu`) | ~4 GB |
| [Audio-04-16-Audio-Vers-Partition-Python](04-Applications/04-Musique/Audio-04-16-Audio-Vers-Partition-Python.ipynb) | Transcription audio → partition ABC éditable, comparaison à une vérité-terrain, boucle symbole ↔ audio | SheetSage2 (local) | ~3,5 GB |
| [Audio-04-17-MIR-Classique-Python](04-Applications/04-Musique/Audio-04-17-MIR-Classique-Python.ipynb) | MIR classique : beat tracking et tempo, tonalité Krumhansl–Schmuckler, accords par templates — validés sur vérité-terrain synthétique puis vraie musique | librosa (CPU local) | 0 |
| [Audio-04-18-Transcription-Note-a-Note-Python](04-Applications/04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb) | Transcription note à note (onset, hauteur, durée), rappel/précision sur vérité-terrain synthétique, piano-roll, balayage des seuils du décodeur | basic-pitch (ONNX, CPU local) | 0 |
| [Audio-04-19-Evaluation-MOS-Python](04-Applications/04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) | Évaluation subjective : protocole d'écoute ITU-T P.800, MOS + IC 95 %, rejet des auditeurs aberrants, proxies objectifs (SNR, SI-SDR, STOI) | CPU local | 0 |
| [Audio-04-20-Separation-Avancee-Qualite-Python](04-Applications/04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb) | Séparation de sources mesurée : trois générations de Demucs (hdemucs_mmi v3, htdemucs v4, htdemucs_ft) sur une piste MUSDB18 à stems de référence — SDR par stem, témoin négatif, cohérence d'énergie | Demucs 4.1.0 (GPU local, HF streaming) | ~6 GB |
| [Audio-04-21-SI-SDR-Contre-Epreuve-Python](04-Applications/04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb) | Contre-épreuve de la métrique : SI-SDR et son invariance d'échelle, point zéro mesuré par lot de contrôle (le mélange comme estimateur) et balayage du ratio d'énergie, trois moteurs (Demucs, MDX23C, BS-RoFormer) | GPU local (`torch` + CUDA, `audio-separator`) | — |

Le notebook [03-1](03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb) compare la latence et la taille audio des modèles kokoro vs openai/tts-1 selon le type de texte (dialogue, monologue, narration) — l'axe log-latence ms discrimine Kokoro (~3·10³ ms) d'openai/tts-1 (~3,5–4·10³ ms), tandis que l'axe taille audio KB (0–350) reste dominé par openai/tts-1 sur tous les types de texte :

<p align="center">
  <a href="03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb"><img src="assets/readme/audio6-tts-benchmark.png" width="340" alt="Deux barplots côte-à-côte « Latence / Taille audio par modele et type de texte » — gauche échelle log-ms (kokoro ~2,5–3,2·10³ ms, openai/tts-1 ~3,5–4,5·10³ ms) ; droite KB 0–350 (kokoro 245–335, openai/tts-1 230–370) ; légende Type couleur (dialogue bleu, monologue orange, narration vert) — kokoro plus rapide mais tailles comparables, monologue toujours plus volumineux que narration ou dialogue."></a><br>
  <em>Sortie du notebook <a href="03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb">03-1</a> (cellule 29 ; provenance détaillée dans <a href="assets/readme/MANIFEST.md">MANIFEST</a>) : 2 barplots Latence/Taille audio kokoro vs openai/tts-1 — discrimination nette sur latence, taille cohérente openai &gt; kokoro.</em>
</p>

### 05-Diffusion-from-scratch - La chaîne écrite à la main

Ce bloc existe pour une raison précise : dans [02-3](02-Advanced/Audio-02-03-MusicGen-Generation-Python.ipynb), on écrit `MusicGen.generate(...)` et on obtient de la musique — sans voir ce qui se passe. Ici, la même famille de modèles est réécrite à la main, sans `diffusers`, sans `TTS`, sans `audiocraft` : la diffusion latente d'un côté, le vocodeur adversarial de l'autre.

Parcours de lecture de ce bloc, de la représentation latente au vocodeur : [05-Diffusion-from-scratch/README.md](05-Diffusion-from-scratch/README.md).

| Notebook | Contenu | Moteur |
|----------|---------|--------|
| [Audio-05-1-AudioDiffusion-Latent-From-Scratch-Python](05-Diffusion-from-scratch/Audio-05-1-AudioDiffusion-Latent-From-Scratch-Python.ipynb) | Encodeur latent, U-Net audio à auto-attention temporelle, ordonnanceur DDPM appliqué aux latents, décodeur — la pile complète en ~62 000 paramètres entraînés en 40 s sur CPU, avec deux frontières annoncées plutôt que tues | PyTorch + torchaudio, CPU ou GPU local |
| [Audio-05-2-Vocoder-From-Scratch-Python](05-Diffusion-from-scratch/Audio-05-2-Vocoder-From-Scratch-Python.ipynb) | Vocodeur `mel -> onde` dans l'esprit de HiFi-GAN : générateur à sur-échantillonnage ×256, discriminateurs multi-périodes et multi-échelles, trois pertes, plancher non neuronal Griffin-Lim et métrique de distorsion cépstrale mel (MCD) | PyTorch + torchaudio, LJ Speech local |

### 06-Diffusion-SOTA - Le pendant industriel, et la comparaison

Le deuxième bloc pose aux mêmes problèmes les moteurs pré-entraînés, et mesure ce que l'abstraction achète — puis ce qu'elle cache. Les témoins et la métrique sont ceux du bloc 05, sans quoi l'écart mesuré ne voudrait rien dire.

Parcours de lecture de ce bloc, qui fait suite aux implémentations du bloc 05 : [06-Diffusion-SOTA/README.md](06-Diffusion-SOTA/README.md).

| Notebook | Contenu | Moteur |
|----------|---------|--------|
| [Audio-06-1-AudioLDM-SOTA-Comparison-Python](06-Diffusion-SOTA/Audio-06-1-AudioLDM-SOTA-Comparison-Python.ipynb) | `diffusers.AudioLDMPipeline` (`cvssp/audioldm-s-full-v2`, ~400 M paramètres) : anatomie de l'appel, latence froide et chaude, effet du `guidance scale`, comparaison spectrale contre de vrais enregistrements ESC-50 sur trois classes et quatre graines | diffusers, GPU 24 Go |
| [Audio-06-2-HiFiGAN-SOTA-Comparison-Python](06-Diffusion-SOTA/Audio-06-2-HiFiGAN-SOTA-Comparison-Python.ipynb) | Le vocodeur HiFi-GAN pré-entraîné sur l'intégralité de LJ Speech, confronté au 05-2 sur les mêmes témoins et la même métrique (MCD, plus RMSE de F0) ; l'inférence chaude y est mesurée à 25 ms | HiFi-GAN pré-entraîné, GPU CUDA |
| [Audio-06-3-Diffusion-Comparison-A-vs-B-Python](06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Python.ipynb) | Le tableau croisé Bloc A (from scratch) contre Bloc B (SOTA) : qualité, latence, paramètres, lignes de code, dépendances — ce que le from scratch explique, et ce que le SOTA achète en production | — |

Le carnet [06-3](06-Diffusion-SOTA/Audio-06-3-Diffusion-Comparison-A-vs-B-Python.ipynb) est la sortie du bloc : il ne réexécute rien, il rassemble les mesures des quatre carnets précédents et tranche le *pourquoi* du from scratch contre le *quand* du SOTA.

## Approfondissements — entendre ce que mesure le score

Dans [la contre-épreuve de séparation](04-Applications/04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb), on présente le mélange intact comme s’il s’agissait de chacune des deux pistes estimées. Le score SI-SDR donne environ +1,14 dB pour la voix et −1,13 dB pour l’accompagnement. La moyenne voisine de zéro masque que l’on écoute deux fois exactement le même fichier. Commencez toute comparaison par ce témoin, puis écoutez ce qu’il reste de l’autre source dans chacune des sorties.

Dans le laboratoire de prosodie, le [relevé de VoxCPM2](04-Applications/v4/prosody_lab/bakeoff_large/results/voxcpm2/bake_results.json) donne des taux d’erreur de mots de 0,358 et 0,211 sur deux extraits. Les appréciations d’expressivité coexistent avec un avertissement sur les deux essais. Pour confronter les traces de [CosyVoice3](04-Applications/v4/prosody_lab/bakeoff_large/results/cosyvoice3/bake_results.json) et de [Qwen3 CustomVoice](04-Applications/v4/prosody_lab/bakeoff_large/results/qwen3_tts_customvoice/bake_results.json), commencez par relever les conditions de synthèse, le texte de référence et le protocole de transcription. Une préférence d’écoute, une omission de mots et un temps de calcul décrivent trois dimensions de la décision.

## Technologies

| Technologie | Notebooks | Prérequis |
|-------------|-----------|-----------|
| **OpenAI TTS/STT** | 01-1, 01-2 | `OPENAI_API_KEY` |
| **Whisper V3 Turbo** | 01-4 | GPU ~10 GB VRAM |
| **Kokoro TTS** | 01-5, 04-11 | GPU ~2 GB VRAM |
| **Chatterbox Turbo** | 02-1 | GPU ~8 GB VRAM |
| **XTTS v2** | 02-2 | GPU ~6 GB VRAM |
| **MusicGen (Meta)** | 02-3 | GPU ~10 GB VRAM |
| **Demucs v4 (Meta)** | 02-4 | GPU ~4 GB VRAM |
| **Multi-TTS Gateway** | 02-5 | `TTS_API_URL` (tts-api.myia.io) |
| **midi-model (SkyTNT)** | 02-6 | GPU ~2 GB VRAM, FluidSynth |
| **YuE / SongGeneration 2** | 02-7 | GPU 10-24 GB VRAM |
| **Fish S2 Pro / Dia TTS** | 02-8 | GPU 6-18 GB VRAM |
| **AudioLDM2 (cvssp)** | 02-10 | GPU ~2,5 GB VRAM |
| **RVC v2 (checkpoint DaFeiYu)** | 02-12 | Kernel WSL `rvc-wsl` (CPU) |
| **Qwen2-Audio 7B (int8)** | 02-13 | GPU ~9,5 Go VRAM |
| **Qwen3-ASR 1.7B** | 02-14 | GPU ~4 Go VRAM, package `qwen-asr` |
| **Qwen3-Omni 30B (NF4)** | 02-15 | GPU ~17,6 Go VRAM |
| **OpenAI Realtime API** | 03-3 | `OPENAI_API_KEY` |
| **pipecat + Kokoro ONNX** | 03-4 | CPU local, modèles mis en cache au premier run |
| **FFmpeg** | 04-12 | Installé système |

## Concepts clés

- **STT (Speech-to-Text)** — reconnaître la parole pour la transcrire en texte. Cœur des notebooks [01-2](01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb) (API cloud) et [01-4](01-Foundation/Audio-01-4-Whisper-Local-Python.ipynb) (Whisper local).
- **TTS (Text-to-Speech)** — synthétiser de la parole à partir de texte. Cœur des notebooks [01-1](01-Foundation/Audio-01-1-OpenAI-TTS-Intro-Python.ipynb) (OpenAI) et [01-5](01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) (Kokoro local).
- **Voice cloning** — reproduire l'identité vocale d'un locuteur à partir d'un court échantillon, pour un narrateur cohérent. Notebook [02-2](02-Advanced/Audio-02-02-XTTS-Voice-Cloning-Python.ipynb) (XTTS v2).
- **Singing voice conversion (SVC)** — remplacer le timbre d'un chant enregistré en préservant la mélodie, mesurée note par note. Notebook [02-12](02-Advanced/Audio-02-12-Conversion-Voix-Chantee-Python.ipynb) (RVC v2, CPU).
- **LLM audio omni-modal** — un modèle unique qui écoute de l'audio (parole, mais aussi son non verbal) et répond en texte, dans le même tour de conversation qu'un chat textuel ; la génération Qwen3 sépare cette capacité de la transcription dédiée (Qwen3-ASR). Notebooks [02-13](02-Advanced/Audio-02-13-Dialogue-Audio-LLM-Python.ipynb) (Qwen2-Audio), [02-14](02-Advanced/Audio-02-14-Transcription-Audio-ASR-Python.ipynb) (Qwen3-ASR) et [02-15](02-Advanced/Audio-02-15-Comprehension-Audio-Omni-Modale-Python.ipynb) (Qwen3-Omni).
- **Prosodie** — l'intonation, le rythme et l'émotion qui rendent une voix naturelle ; pilotable par tags expressifs, et mesurable objectivement par partition syllabique (notes effectives, recouvrement top-3, motifs répétés — [04-10, section 10](04-Applications/04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb)). Notebooks [02-8](02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb), [04-10](04-Applications/04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb) (tags + mesure) et [04-13](04-Applications/04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) (FishAudio S2-Pro, 29 tags).
- **Source separation** — isoler les composantes d'un mix (voix, batterie, basse...). Notebook [02-4](02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb) (Demucs v4).
- **Text-to-SFX (effets sonores)** — générer un effet sonore (impact, pluie, verre brisé) à partir d'une description, et le distinguer d'une musique par des descripteurs mesurés (flatness, centroïde, attaques). Notebook [02-10](02-Advanced/Audio-02-10-Effets-Sonores-Diffusion-Latente-Python.ipynb) (AudioLDM2).
- **Spectrogramme / MFCC** — représentations temps-fréquence du signal audio, base de l'analyse. Notebook [01-3](01-Foundation/Audio-01-3-Basic-Audio-Operations-Python.ipynb).

## Prérequis

### API Keys

```bash
# Dans GenAI/.env
OPENAI_API_KEY=sk-...
```

### Dépendances Python

```bash
pip install -r requirements.txt
pip install -r requirements-audio.txt
```

`audiocraft` (MusicGen, AudioGen, EnCodec) s'installe à part, sans ses
dépendances : son pin `torch==2.1.0` n'a pas de roue pour Python 3.13, le kernel
canon de la série. Sous 3.13, les fichiers `requirements.txt` et
`requirements-audio.txt` le **sautent** (marqueur `python_version < "3.13"`) ;
sous 3.12 ou moins, il s'installe normalement avec ses dépendances.

```bash
pip install --no-deps -r requirements-audio-audiocraft.txt
pip install av einops flashy hydra-core hydra_colorlog julius num2words \
            sentencepiece "spacy>=3.6.1" "transformers>=4.31.0" encodec \
            torchmetrics gradio protobuf tqdm huggingface_hub xformers
```

`xformers` n'est pas optionnel : `audiocraft.modules.transformer` fait
`from xformers import ops` au moment de l'import. La version installable sur
le kernel canon est `xformers 0.0.36` (roue `py3-none-any`, `torch>=2.10`).
Après cette installation, `from audiocraft.models import AudioGen, MusicGen`
réussit.

### GPU (pour notebooks locaux)

- Minimum : 4 GB VRAM (Demucs, Kokoro)
- Recommandé : 10+ GB VRAM (Whisper, MusicGen)
- Optimal : 24 GB VRAM (tous les notebooks)

## Parcours recommandé

```
01-Foundation (bases STT/TTS)
    |
02-Advanced (voix, musique)
    |
03-Orchestration (pipelines, temps réel)
    |
04-Applications (production)
    |
05-Diffusion-from-scratch (diffusion et vocodeur écrits à la main)
    |
06-Diffusion-SOTA (mêmes questions, moteurs pré-entraînés, comparaison A/B)
    |
Video/ (série complémentaire)
```

| Objectif | Notebooks |
|----------|-----------|
| Découverte rapide | 01-1, 01-2, 01-3 |
| Speech complet | 01-1 à 02-2, puis 02-13 à 02-15 pour les modèles qui écoutent |
| Musique | 02-3, 02-6, 02-7, 02-4, 04-3 |
| Diffusion audio | 05-1, 05-2, 06-1, 06-2, puis 06-3 pour la comparaison |
| Production | Tous + 03 + 04 |

## Recette : construire un podcast automatisé

Le fil rouge de cette série est la création d'un podcast généré par IA. Voici comment les niveaux s'articulent pour y parvenir :

1. **01-Foundation** (TTS + STT) : [01-1](01-Foundation/Audio-01-1-OpenAI-TTS-Intro-Python.ipynb) et [01-5](01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) vous donnent les bases de la synthèse vocale. [01-2](01-Foundation/Audio-01-2-OpenAI-Whisper-STT-Python.ipynb) et [01-4](01-Foundation/Audio-01-4-Whisper-Local-Python.ipynb) couvrent la reconnaissance vocale. À la fin de ce niveau, vous savez transformer du texte en audio et inversement.

2. **02-Advanced** (voix + musique + effets) : [02-2](02-Advanced/Audio-02-02-XTTS-Voice-Cloning-Python.ipynb) clone une voix pour créer un narrateur cohérent. [02-3](02-Advanced/Audio-02-03-MusicGen-Generation-Python.ipynb) génère le jingle et le fond sonore. [02-4](02-Advanced/Audio-02-04-Demucs-Source-Separation-Python.ipynb) isole les pistes si besoin, et [02-8](02-Advanced/Audio-02-08-Expressive-TTS-Python.ipynb) ajoute de l'expressivité. Pour l'habillage, [02-10](02-Advanced/Audio-02-10-Effets-Sonores-Diffusion-Latente-Python.ipynb) peut fournir les effets sonores décrits par le texte.

3. **03-Orchestration** (assemblage) : [03-1](03-Orchestration/Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb) compare les modèles pour choisir le meilleur STT/TTS selon le budget. [03-2](03-Orchestration/Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb) assemble le pipeline STT vers LLM vers TTS qui constitue le cœur du podcast automatisé. [03-4](03-Orchestration/Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb) mesure la brique TTS en local : débit et latence premier audio, sans dépendance cloud.

4. **04-Applications** (production) : [04-1](04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb) applique le pipeline à la narration de cours. [04-2](04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb) gère la transcription batch pour les épisodes longs. [04-4](04-Applications/Audio-04-04-Audio-Video-Sync-Python.ipynb) synchronise avec la piste vidéo si le podcast a une composante visuelle.

Le schéma ci-dessous résume comment les niveaux s'articulent pour construire un podcast automatisé : de la synthèse et reconnaissance vocales one-shot (niveau 1) au pipeline STT→LLM→TTS assemblé puis déployé en production (niveaux 3-4), en passant par le clonage vocal et l'identité sonore (niveau 2).

```mermaid
flowchart TD
    subgraph N1["1 · Parler & comprendre — 01-Foundation"]
        A1["01-1 OpenAI TTS : API cloud"]
        A2["01-5 Kokoro : TTS local léger"]
        A3["01-2 Whisper STT : API cloud"]
        A4["01-4 Whisper : transcription locale"]
    end
    subgraph N2["2 · Voix & musique — 02-Advanced"]
        B1["02-2 XTTS : clonage vocal"]
        B2["02-3 MusicGen : jingle & fond sonore"]
        B3["02-4 Demucs : séparation de sources"]
        B4["02-8 FishAudio : TTS expressif"]
    end
    subgraph N3["3 · Orchestrer — 03-Orchestration"]
        C1["03-1 : benchmark STT / TTS"]
        C2["03-2 : pipeline STT→LLM→TTS"]
        C3["03-3 : Realtime Voice API"]
        C4["03-4 : TTS streaming local (pipecat)"]
    end
    subgraph N4["4 · Produire — 04-Applications"]
        D1["04-1 : narration de cours"]
        D2["04-2 : transcription batch"]
        D3["04-4 : sync audio-vidéo"]
    end
    N1 --> N2 --> N3 --> N4
```

## FAQ

### GPU OOM pendant un notebook TTS/STT local

La plupart des modèles audio locaux (Whisper, MusicGen, XTTS) saturent rapidement la VRAM. Stratégies :

- **Kokoro TTS** (01-5) : seulement ~2 GB, bon fallback si GPU limité.
- **Whisper V3 Turbo** (01-4) : ~10 GB en `large-v3-turbo`, ~4 GB en `medium`. Utiliser `model="medium"` si OOM.
- **XTTS v2** (02-2) : ~6 GB. Fermer les autres notebooks GPU avant le clonage.
- **MusicGen** (02-3) : ~10 GB en `large`, ~4 GB en `small`. Réduire `duration` si OOM.
- Pattern général : `torch.cuda.empty_cache()` entre les cellules lourdes, et vérifier avec `!nvidia-smi`.

### Whisper retourne du texte vide ou hallucine

Whisper peut produire des hallucinations (répétitions, texte inventé) sur l'audio silencieux ou très bruité. Mitigation :

- Utiliser `condition_on_previous_text=False` pour les segments longs.
- Spécifier `language="fr"` pour forcer la langue et éviter les transcriptions mélangées.
- Appliquer un pré-traitement `pydub` pour normaliser le volume et couper le silence (notebook 01-3).
- Le modèle `large-v3-turbo` (notebook 01-4) est plus robuste que `medium` ou `small`.

### ComfyUI / services Docker audio injoignables

Les services audio locaux (Whisper STT port 8190, Kokoro TTS port 8191, MusicGen port 8192) tournent dans des conteneurs Docker. S'ils répondent en 401 ou 502 :

```bash
# Vérifier les conteneurs actifs
docker ps | grep -E "whisper|kokoro|musicgen"

# Redémarrer un service spécifique
cd docker-configurations && docker compose restart whisper-api kokoro-tts

# Vérifier le bearer token (drift bcrypt) — COMFYUI_API_TOKEN (principal), COMFYUI_AUTH_TOKEN (alias)
grep -E '^(COMFYUI_API_TOKEN|COMFYUI_AUTH_TOKEN)=' GenAI/.env
```

Les notebooks ont une **graceful degradation** : sans token, ils basculent vers les APIs cloud (OpenAI TTS/Whisper).

### FFmpeg non trouvé par Pydub / AudioSegment

FFmpeg est requis pour les notebooks de compilation audio (04-12, 04-13). S'il manque :

```bash
# Windows (conda)
conda install -c conda-forge ffmpeg

# Linux/Mac
sudo apt install ffmpeg   # ou brew install ffmpeg

# Vérifier
ffmpeg -version
```

Pydub utilise `AudioSegment.converter` pour trouver FFmpeg. Si installé dans un chemin non-standard :

```python
from pydub import AudioSegment
AudioSegment.converter = "/chemin/vers/ffmpeg"
```

### Différence entre les voix TTS (Kokoro, OpenAI, FishAudio, Chatterbox)

| Moteur | Qualité | VRAM | Coût | Use case |
|--------|---------|------|------|----------|
| **Kokoro** (01-5) | Bonne, rapide | ~2 GB | Gratuit (local) | Production légère, lecture voix-off |
| **OpenAI TTS** (01-1) | Excellente | 0 (API) | $0.015/1K chars | Qualité maximale, 6 voix |
| **FishAudio S2-Pro** (02-8, 04-13) | Haute + tags expressifs | ~6 GB | Gratuit (local) | Prosodie fine, émotion, narration |
| **Chatterbox Turbo** (02-1) | Bonne + émotion | ~8 GB | Gratuit (local) | Émotions extrêmes, humour |
| **XTTS v2** (02-2) | Variable (clonage) | ~6 GB | Gratuit (local) | Clonage vocal zero-shot |

Pour le pipeline audiobook, la combinaison recommandée est **FishAudio S2-Pro** pour l'expressivité (notebook 04-13).

### Le pipeline audiobook (04-6 à 04-13) — par où commencer ?

Les notebooks 04-6 à 04-13 forment un pipeline séquentiel qui transforme un texte en audiobook complet. L'ordre recommandé :

1. **04-8 Lecture Analytique** : analyse littéraire du texte (personnages, structure).
2. **04-9 Voice Casting** : attribution d'une voix par personnage.
3. **04-10 Annotation Prosodique** : génération des tags expressifs FishAudio.
4. **04-7 TTS Voice Benchmark** : comparaison des voix disponibles (optionnel mais recommandé).
5. **04-11 Génération TTS** : synthèse audio de chaque segment.
6. **04-12 Compilation Audio** : assemblage final via FFmpeg.
7. **04-13 FishAudio S2-Pro** : variante avec 29 tags prosodiques officiels (meilleure qualité).

Les notebooks 04-6 (pipeline orchestrateur) et 04-1 (narration éducative) sont des entrées plus simples pour découvrir le workflow.

La page de la sous-série donne à chaque carnet sa place dans ce parcours : [Audiobook — du texte à la voix](04-Applications/04-Audiobook/README.md).

## Renumérotation narrative (audit #5081 → [#7597](https://github.com/jsboige/CoursIA/issues/7597) — verdict **NO-RENUMBER**)

L'EPIC #5081 demande un *arc pédagogique cohérent, pas une numérotation d'opportunité*. L'audit phase-1 de la série GenAI/Audio (juillet 2026, par `po-2026`) conclut à l'**absence de renumérotation** : la structure actuelle est déjà canonique, et toute renumérotation casserait le récit au lieu de l'améliorer.

**Arc 4-niveaux vérifié** : `01-Foundation` (STT/TTS bases) → `02-Advanced` (voix, musique, séparation) → `03-Orchestration` (multi-modèles, temps réel) → `04-Applications` (production, audiobook, sync A/V). Ce squelette est cohérent avec les autres séries GenAI (`Image`, `Texte`, `Video`).

**Sub-arc audiobook** dans `04-Applications` : les notebooks **04-6 → 04-13** forment un pipeline orchestrateur agentique (analyse littéraire → casting vocal → annotation prosodique → TTS → compilation → variante FishAudio S2-Pro). La numérotation reflète l'ordre du pipeline ; la renommer en `04-13 → 04-21` ou en zero-paddant tous les niveaux (`01-01..04-13`) créerait une **incohérence cross-niveaux** plus perturbante que l'écart de tri lexicographique `04-10 < 04-2` (cosmétique, compensé par les liens numériques du README).

**Tri lexicographique** : seul écart visible, `04-10`..`04-13` trient avant `04-2`..`04-9` dans un listing filesystem, mais les étudiants naviguent via les **liens README** (ordre numérique correct).

**Conclusion** : la famille GenAI/Audio est désormais couverte par l'EPIC #5081 (sœur « no renumber » au même titre que Probas/Infer, PyMC, Planners, Search, Texte, Video). Aucune action de renommage.

## Licence

Voir la licence du repository principal.
