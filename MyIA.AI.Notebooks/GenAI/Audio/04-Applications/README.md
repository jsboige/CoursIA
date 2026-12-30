# Applications audio - Narrer, produire un audiobook, mesurer la musique

[← Audio Orchestration](../03-Orchestration/) | [↑ Audio](../README.md) | [→ Video](../../Video/README.md)

Ce module réunit les cas d'usage de production de l'audio génératif : transformer un texte de cours en narration, transcrire un enregistrement et le sous-titrer, construire un audiobook à voix multiples, analyser et séparer la musique, puis mesurer la qualité de ce qui est produit. Les carnets reprennent les briques introduites dans les modules précédents et les assemblent en chaînes complètes, chacune avec ses contrôles.

## Comment lire ce README — Découverte

Le dossier se lit dans l'ordre des identifiants `04-NN`, mais il est rangé par métier. Les workflows généraux restent à la racine ; trois sous-dossiers portent les chaînes longues : [`04-Audiobook/`](04-Audiobook/), [`04-Voix/`](04-Voix/) et [`04-Musique/`](04-Musique/). Chaque sous-dossier a son propre README, qui détaille ses carnets : cette page donne la carte d'ensemble et ce qu'apprend chaque carnet.

Trois entrées selon votre but :

- **Produire un cours narré** : [04-1](Audio-04-01-Educational-Audio-Content-Python.ipynb) pour la narration, [04-2](Audio-04-02-Transcription-Pipeline-Python.ipynb) pour la transcription et les sous-titres, [04-4](Audio-04-04-Audio-Video-Sync-Python.ipynb) · [jumeau C#](Audio-04-04-Audio-Video-Sync-CSharp.ipynb) pour l'assemblage avec la vidéo.
- **Construire un audiobook** : [04-6](04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) pour la vue d'ensemble, puis [04-7](04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb), [04-8](04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb), [04-9](04-Voix/Audio-04-09-Voice-Casting-Python.ipynb), [04-10](04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb), son accrétion [04-10b](04-Audiobook/Audio-04-10b-Mesure-Syllabique-Python.ipynb), [04-11](04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb) et [04-12](04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb). [04-13](04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) rejoue la chaîne entière sur un autre service.
- **Travailler la musique** : [04-3](Audio-04-03-Music-Composition-Workflow-Python.ipynb) pour générer et remixer, puis la sous-série [`04-Musique/`](04-Musique/) — comprendre avec [04-15](04-Musique/Audio-04-15-Comprehension-Musicale-Embeddings-Python.ipynb), transcrire avec [04-16](04-Musique/Audio-04-16-Audio-Vers-Partition-Python.ipynb) et [04-18](04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb), analyser avec [04-17](04-Musique/Audio-04-17-MIR-Classique-Python.ipynb), séparer et mesurer avec [04-20](04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb) et [04-21](04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb).

Deux carnets restent à part et se lisent quand leur question se pose : [04-5](Audio-04-05-LiveCoding-LLM-Music-Python.ipynb) fait écrire du code musical par un modèle, [04-14](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) rend audible une progression d'accords optimisée ailleurs dans le dépôt.

## Parcours principal — Découverte

### Workflows généraux

| Notebook | Ce qu'on y apprend | Place dans le parcours |
|---|---|---|
| [04-1 — Contenu audio éducatif](Audio-04-01-Educational-Audio-Content-Python.ipynb) | Transformer un texte de cours en script de narration, donner une voix différente à chaque section, assembler un cours narré et en vérifier la qualité par un aller-retour de transcription. | Porte d'entrée : la plus petite chaîne complète, du texte à la voix. |
| [04-2 — Transcription et sous-titrage](Audio-04-02-Transcription-Pipeline-Python.ipynb) | Transcrire avec horodatage, traiter un lot de fichiers, identifier les locuteurs et produire des sous-titres synchronisés. | Le pendant « écoute » du module ; sert aussi à contrôler une synthèse. |
| [04-3 — Composition musicale](Audio-04-03-Music-Composition-Workflow-Python.ipynb) | Générer de la musique depuis une description, séparer les stems, remixer et exporter une production avec ses métadonnées. | Chaîne musicale complète, avant les carnets de mesure. |
| [04-4 — Synchronisation audio-vidéo](Audio-04-04-Audio-Video-Sync-Python.ipynb) | Extraire la piste audio d'une vidéo, caler une narration sur la timeline, superposer musique de fond et sous-titres. | Passerelle vers la série Video. |
| [04-5 — Live coding piloté par un modèle](Audio-04-05-LiveCoding-LLM-Music-Python.ipynb) | Faire écrire du code Strudel par un modèle de langage, le jouer dans le navigateur et itérer sur des motifs. | Un autre rapport à la génération musicale : le code comme partition. |

### Chaîne audiobook

| Notebook | Ce qu'on y apprend | Place dans le parcours |
|---|---|---|
| [04-6 — Pipeline audiobook](04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) | Extraire personnages et dialogues d'un texte, écrire un script multi-voix, synthétiser une voix par personnage et assembler un chapitre. | Vue d'ensemble de la chaîne, en cinq passes. |
| [04-8 — Lecture analytique](04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb) | Découper un texte en chapitres et paragraphes, séparer narration et dialogues, préparer les répliques à annoter. | Le texte, avant toute voix. |
| [04-10 — Annotation prosodique](04-Audiobook/Audio-04-10-Annotation-Prosodique-Python.ipynb) | Annoter les répliques avec des balises expressives avant la synthèse, pour piloter l'émotion et le rythme de chaque personnage. | L'intention de jeu, entre le texte et la voix. |
| [04-10b — Mesure syllabique](04-Audiobook/Audio-04-10b-Mesure-Syllabique-Python.ipynb) | Mesurer la prosodie que la voix produit : transcrire un clip en une note par syllabe, opposer l'axe local à l'axe structurel, savoir s'abstenir sous 60 syllabes. | Accrétion de 04-10 : le contrôle, après l'intention. |
| [04-11 — Génération TTS](04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb) | Transformer les annotations et la configuration vocale en fichiers audio, avec leurs métadonnées de génération. | La voix, avec deux moteurs selon la cible de production. |
| [04-12 — Compilation audio](04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb) | Concaténer les segments avec transitions, normaliser le volume, contrôler durée et saturation, exporter l'audiobook et son manifeste. | Le fichier final et ses contrôles. |
| [04-13 — Audiobook avec FishAudio S2-Pro](04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) | Parcourir l'architecture en huit phases, employer les balises de prosodie officielles du service et valider le rendu par le taux d'erreur sur les mots. | La chaîne entière sur un autre service, jusqu'à sa vérification. |

### Voix

| Notebook | Ce qu'on y apprend | Place dans le parcours |
|---|---|---|
| [04-7 — Comparaison des moteurs TTS](04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb) | Comparer des services de synthèse sur la latence, la qualité audio, l'expressivité, le français et les ressources consommées. | Choisir le moteur, en amont de la distribution des voix. |
| [04-9 — Distribution des voix](04-Voix/Audio-04-09-Voice-Casting-Python.ipynb) | Passer des personnages détectés à une distribution de voix, avec une tirade d'essai par personnage à écouter et à valider. | Attribuer une voix à chaque personnage. |
| [04-19 — Évaluation subjective](04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) | Construire un protocole d'écoute : essais, intervalle de confiance, rejet des auditeurs aberrants, et comparaison aux mesures automatiques. | Noter un rendu quand aucun indice automatique ne suffit. |

### Musique

| Notebook | Ce qu'on y apprend | Place dans le parcours |
|---|---|---|
| [04-15 — Compréhension musicale par MERT2](04-Musique/Audio-04-15-Comprehension-Musicale-Embeddings-Python.ipynb) | Interroger des embeddings musicaux : similarité entre extraits, recherche sur un contexte long, sondes linéaires qui testent ce que les couches retiennent. | Point de départ côté représentation. |
| [04-16 — De l'audio à la partition](04-Musique/Audio-04-16-Audio-Vers-Partition-Python.ipynb) | Convertir un enregistrement en informations symboliques — mélodie, accords, temps forts, tonalité, structure — et confronter la sortie à une référence connue par construction. | Transcription globale vers une partition exploitable. |
| [04-17 — Analyse musicale classique](04-Musique/Audio-04-17-MIR-Classique-Python.ipynb) | Estimer tempo, tonalité et grille d'accords par des descripteurs du signal et un peu de statistique, sur une vérité terrain synthétique puis sur de vraies œuvres. | Socle de traitement du signal, en regard des modèles appris. |
| [04-18 — Transcription note à note](04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb) | Détecter les notes une à une — instant, hauteur, durée —, mesurer rappel et précision contre une vérité terrain, et balayer les seuils du décodeur. | Transcription à la note, exécutable sur CPU. |
| [04-20 — Séparation et qualité mesurée](04-Musique/Audio-04-20-Separation-Avancee-Qualite-Python.ipynb) | Comparer des modèles de séparation sur une piste accompagnée de ses stems de référence, lire le rapport signal-sur-distorsion par source et repérer ce qui échoue. | Évaluation de moteurs sur un enregistrement réel. |
| [04-21 — Contre-épreuve SI-SDR](04-Musique/Audio-04-21-SI-SDR-Contre-Epreuve-Python.ipynb) | Étalonner la métrique elle-même : mélange fabriqué depuis les stems, invariance d'échelle, lot de contrôle et effet du ratio d'énergie sur le point zéro. | Interpréter le zéro de la mesure avant de classer les modèles. |

### Rendu sonore d'une progression d'accords

| Notebook | Ce qu'on y apprend | Place dans le parcours |
|---|---|---|
| [04-14 — Rendu du voice leading](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) | Rendre audible une progression d'accords optimisée par ailleurs : synthèse minimale face à un modèle génératif, spectrogrammes comparés. | Maillon sonore entre la composition musicale et l'optimisation d'accords de la série Search. |

## Vue d'ensemble — repères d'exécution

| Repère | Valeur |
|---|---|
| Kernel | Python 3 |
| GPU | de 0 à ~14 GB selon le carnet ; les carnets d'analyse classique, de transcription note à note et d'évaluation subjective tournent sur CPU |
| Durée estimée | ~8 à 12 h pour le parcours principal, exercices compris |
| Services | OpenAI (chat, synthèse, transcription), Kokoro en local, FishAudio S2-Pro, MusicGen, Demucs, FFmpeg |

Le catalogue du dépôt (`COURSE_CATALOG.generated.md`) est la source des décomptes — ce README présente les carnets, il ne les compte pas.

## Approfondissements — Pratique

### Trois sous-séries, trois métiers

Le module se lit sur un axe — produire un audiobook — que trois métiers traversent. Le découpage suit ces métiers plutôt que le rang du carnet : un lecteur qui cherche « comment mesure-t-on une voix » n'a pas à trier tout le dossier de production.

| Sous-série | Ce qu'elle traite | Carnets |
|---|---|---|
| [`04-Audiobook/`](04-Audiobook/) | La chaîne de production : segmenter un texte, annoter la prosodie, générer la voix, compiler le résultat. | 04-6, 04-8, 04-10, 04-11, 04-12, 04-13 |
| [`04-Voix/`](04-Voix/) | La voix comme objet de mesure : comparer des modèles, attribuer une voix à un personnage, noter subjectivement un rendu avec son protocole et son incertitude. | 04-7, 04-9, 04-19 |
| [`04-Musique/`](04-Musique/) | Le signal musical : embeddings, transcription symbolique, analyse classique, détection des notes, séparation mesurée et étalonnage de sa métrique. | 04-15, 04-16, 04-17, 04-18, 04-20, 04-21 |

**Le rang ne change pas.** `04-NN` reste l'ordre de lecture et l'identifiant stable du carnet ; un carnet continue de renvoyer à son `NN+1` où qu'il vive. Un carnet de `04-Voix/` qui cite un carnet de `04-Audiobook/` le fait par un lien relatif d'un cran (`../04-Audiobook/...`).

### Deux numérotations de phases dans la chaîne audiobook

Les carnets de la chaîne se renvoient entre eux **par numéro de phase** (« contrat P1 », « passage à P3 »). Deux vocabulaires y coexistent : [04-6](04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) décrit cinq passes `P1`–`P5`, [04-13](04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) décrit huit phases `P0`–`P7`. Quatre des cinq étapes changent de numéro d'une table à l'autre.

| Étape | `04-6` (P1–P5) | `04-13` (P0–P7) |
|---|---|---|
| Analyse et contexte | P1 Lecture analytique | P0 `p0_narrative_research` + P2 `p2_segmentation` |
| Casting | P2 Voice casting | P1 `p1_voice_cloning` (+ P1.5 `p1_5_speaker_catalog`) |
| Annotation prosodique | **P3** | **P4** `p4_annotation` |
| Génération TTS | **P4** | **P5** `p5_tts` |
| Compilation | **P5** | **P6** `p6_compile` |
| Vérification | — | P7 `p7_verify` |

**Règle de lecture** : la table à cinq passes est la **vue grossière** — cinq étages, un par carnet de la chaîne. Les huit phases en sont le **raffinement d'implémentation**, celui de `04-13` : elles séparent la recherche narrative de la segmentation, isolent le catalogue de locuteurs et ajoutent la vérification finale. Un renvoi « P4 » se lit donc selon le carnet qui le porte — l'annotation dans le vocabulaire à cinq passes, la génération dans celui à huit. Cette correspondance est la seule table d'équivalence du dossier.

### Lancer les huit phases en ligne de commande

Le carnet [04-13](04-Audiobook/Audio-04-13-Audiobook-Agentique-Python.ipynb) exécute les phases P4, P5 et P7 sur un extrait. La chaîne entière, de la recherche narrative (P0) à la vérification (P7), traite le texte intégral [`boule_de_suif_full.txt`](boule_de_suif_full.txt) avec le paquet [`v4/`](v4/), depuis ce dossier :

```bash
python -m v4.run_pipeline --phase all          # P0 à P7 (avec P1.5), dans l'ordre
python -m v4.run_pipeline --phase p5 --force   # une phase, sorties en cache ignorées
```

Les sorties de chaque phase s'écrivent dans `v4/outputs/` et servent d'entrée à la suivante. Il faut un modèle de langage (service local ou clé OpenAI, lus dans `GenAI/.env`), une instance SearXNG pour P0, FishAudio S2-Pro (port 8197), Whisper (port 8190) et FFmpeg. La génération vocale du texte entier est longue : commencer par le carnet.

### Chaînes de référence

Les schémas ci-dessous résument chaque chaîne ; le détail des appels et des contrôles est dans les carnets.

Cours narré, dans [04-1](Audio-04-01-Educational-Audio-Content-Python.ipynb) et [04-2](Audio-04-02-Transcription-Pipeline-Python.ipynb) :

```text
Contenu texte -> structuration par un modele de langage -> narration -> sous-titres -> export
Audio brut -> transcription -> correction -> synthese -> podcast final
```

Audiobook, de [04-6](04-Audiobook/Audio-04-06-Audiobook-Pipeline-Python.ipynb) à [04-12](04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb) :

```text
Texte litteraire -> comparaison des voix (P0)
    -> segmentation dialogue/narration (P1)
    -> distribution des voix par personnage (P2)
    -> annotation prosodique (P3)
    -> generation multi-voix (P4)
    -> concatenation et normalisation du volume (P5)
    -> audiobook final
```

Musique, de la composition au rendu :

```text
Texte -> MusicGen -> edition MIDI
    -> voice leading optimal ([App-21](../../../Search/Part3-Cas-pratiques/App-21-VoiceLeading-Python.ipynb))
    -> rendu audio ([04-14](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb)) -> post-production -> export
```

### Poids, corpus et licences

Les carnets de musique s'appuient sur des corpus publics — MUSDB18 pour la séparation — et sur des poids pré-entraînés. Les poids de MERT2 et de SheetSage2 sont publiés sous licence CC BY-NC 4.0 : vérifiez les conditions de réutilisation avant tout usage hors apprentissage. Leur téléchargement demande un GPU ; [04-17](04-Musique/Audio-04-17-MIR-Classique-Python.ipynb) et [04-18](04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb) décrivent une voie CPU.

Une version allégée du carnet de rendu du voice leading — réécriture des voix et synthèse MIDI, sans le modèle génératif — est conservée sous [`../_archive/`](../_archive/). Le carnet [04-14](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) de ce dossier reste la référence.

## Installation — pratique, tous niveaux

### Clés d'API

```bash
# Dans GenAI/.env
OPENAI_API_KEY=sk-...
```

### Dépendances

```bash
pip install -r requirements.txt
pip install -r requirements-audio.txt
pip install moviepy  # synchronisation audio-video (04-4)
pip install pydub    # manipulation audio
# FFmpeg requis pour la compilation (04-12) et la synchronisation (04-4)
```

### Noyaux dédiés

La plupart des carnets tournent sur le noyau `python3`. Ceux de la sous-série musique qui chargent un modèle demandent le leur : [04-15](04-Musique/Audio-04-15-Comprehension-Musicale-Embeddings-Python.ipynb) sur `mert2-gpu`, [04-16](04-Musique/Audio-04-16-Audio-Vers-Partition-Python.ipynb) sur `sheetsage2-gpu` et [04-18](04-Musique/Audio-04-18-Transcription-Note-a-Note-Python.ipynb) sur `basicpitch-t4`, qui tourne sur CPU. Les versions des bibliothèques de chaque noyau sont celles de son environnement, pas de cette page.

## Pour aller plus loin — Recherche

- [Audio](../README.md) — la famille complète et sa progression, du fondement à la diffusion.
- [Audio avancé](../02-Advanced/README.md) — génération de chansons, MIDI et séparation introductive.
- [Orchestration audio](../03-Orchestration/README.md) — comparaison et assemblage de modèles audio.
- [Video](../../Video/README.md) — la série voisine, pour la synchronisation.
- [App-21 VoiceLeading](../../../Search/Part3-Cas-pratiques/App-21-VoiceLeading-Python.ipynb) — l'optimisation d'accords que [04-14](Audio-04-14-VoiceLeading-Rendu-GenAI-Python.ipynb) rend audible.
- [Services GenAI](../../../../docs/genai/genai-services.md) — services auto-hébergés, quantification et allocation GPU.

## Ressources — tous niveaux

- Les README des sous-séries : [Audiobook](04-Audiobook/README.md), [Voix](04-Voix/README.md), [Musique](04-Musique/README.md).
- Modèles et corpus cités dans les carnets : FishAudio S2-Pro et ses balises de prosodie ; basic-pitch (Spotify, ICASSP 2022) ; MERT2 et SheetSage2 ; Demucs, BS-RoFormer et le corpus MUSDB18 ; Kokoro.
- Évaluation de la voix : les recommandations ITU-T P.800 pour l'écoute subjective et ITU-R P.808 pour l'agrégation des notes, mises en œuvre dans [04-19](04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb).
- Live coding : Strudel.cc et TidalCycles, présentés dans [04-5](Audio-04-05-LiveCoding-LLM-Music-Python.ipynb).
- [Documentation Audio principale](../README.md).
