# Bases de l'audio - Faire parler la machine, l'écouter, lire le signal

[↑ Audio](../README.md) | [→ Audio avancé](../02-Advanced/README.md) | [Environnement GenAI](../../00-GenAI-Environment/README.md)

Ce module pose les deux briques de l'audio génératif : la synthèse vocale, qui produit une parole à partir d'un texte, et la reconnaissance vocale, qui retrouve le texte d'un enregistrement. Chacune est d'abord abordée par l'API d'OpenAI, rapide à mettre en œuvre, puis en local, avec un modèle chargé sur sa propre machine. Entre les deux, un carnet apprend à lire le signal lui-même. C'est le premier niveau du [fil rouge podcast](../README.md) de la série : avant de produire un épisode, il faut savoir faire parler la machine et comprendre la parole humaine.

## Comment lire ce README — Découverte

Les carnets se lisent dans l'ordre de leurs identifiants `01-1` à `01-5`. Trois entrées selon votre but :

- **Commencer par l'API** : [01-1](Audio-01-1-TTS-Par-API-Intro-Python.ipynb) pour la synthèse vocale, [01-2](Audio-01-2-STT-Par-API-Python.ipynb) pour la reconnaissance. Deux clés suffisent, aucune carte graphique n'est nécessaire.
- **Comprendre ce que manipulent les modèles** : [01-3](Audio-01-3-Basic-Audio-Operations-Python.ipynb) déroule les représentations du signal, de la forme d'onde aux coefficients MFCC. Il tourne sur CPU et ne demande une clé que pour générer l'échantillon de test.
- **Passer en local** : [01-4](Audio-01-4-STT-Local-GPU-Python.ipynb) charge Whisper sur un GPU avec faster-whisper ; [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb) fait tourner Kokoro sur CPU. Chacun compare ensuite local et API.

## Parcours principal — Découverte

| Notebook | Ce qu'on y apprend | Place dans le parcours |
|---|---|---|
| [01-1 — Synthèse vocale par API](Audio-01-1-TTS-Par-API-Intro-Python.ipynb) | Appeler l'API de synthèse vocale d'OpenAI : choisir une voix, un modèle (`tts-1` ou `tts-1-hd`), un format de sortie et une vitesse de lecture, comparer ces réglages et estimer le coût d'une narration. | Premier contact avec la synthèse vocale. |
| [01-2 — Reconnaissance vocale par API](Audio-01-2-STT-Par-API-Python.ipynb) | Transcrire un enregistrement avec l'API Whisper, lire les horodatages au niveau du mot, écrire des sous-titres lisibles, traduire vers l'anglais et mesurer la fidélité d'une transcription par son taux d'erreur par mot. | Le pendant « écoute » de 01-1 ; il fabrique ses échantillons par synthèse vocale. |
| [01-3 — Opérations de base sur l'audio](Audio-01-3-Basic-Audio-Operations-Python.ipynb) | Lire un signal audio avant tout modèle : forme d'onde, spectrogrammes, coefficients MFCC, découpe et conversion avec pydub, descripteurs tels que le tempo, l'énergie ou le centroïde spectral. | Les représentations que manipulent les modèles de parole. |
| [01-4 — Whisper en local](Audio-01-4-STT-Local-GPU-Python.ipynb) | Charger un modèle Whisper sur sa propre machine avec faster-whisper, choisir sa taille et son type de calcul, transcrire par lot, filtrer les segments peu fiables et comparer local et API. | Premier passage en local ; demande un GPU NVIDIA. |
| [01-5 — Kokoro en local](Audio-01-5-TTS-Local-ONNX-Python.ipynb) | Faire tourner un modèle de synthèse léger sur CPU : plusieurs voix en anglais et en français, effet de la vitesse sur la durée et l'intelligibilité, latence, coût du local contre celui de l'API. | Le pendant local de 01-1, sans GPU obligatoire. |

## Quatre lectures du même signal — sorties de 01-3

Le carnet [01-3](Audio-01-3-Basic-Audio-Operations-Python.ipynb) déroule la chaîne de transformations qui rend lisible un signal audio, du domaine temporel brut jusqu'aux caractéristiques qu'utilisent les modèles. Les figures ci-dessous sont ses sorties sur l'échantillon de test.

**Forme d'onde.** Le point de départ : l'amplitude du signal échantillonnée dans le temps. On y lit directement la structure alternée de silence et de parole.

<p align="center">
  <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/aud1-waveform.png" alt="Forme d'onde d'un échantillon audio — courbe matplotlib unique 'Forme d'onde - Echantillon de test' (axe Y amplitude ±0,4, axe X temps 0-12 s) ; sept alternances parole/silence révélant la structure du signal échantillonné." width="480"/></a><br>
  <em>Sortie du carnet <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : forme d'onde — l'amplitude en fonction du temps.</em>
</p>

**Spectrogrammes.** Une transformée temps-fréquence décompose ce signal en ses composantes spectrales : l'axe vertical devient la fréquence, l'intensité code l'énergie. Le carnet montre le compromis entre résolution temporelle et résolution fréquentielle, puis compare trois lectures du même extrait :

<p align="center">
  <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/aud1-spectrogram.webp" alt="Analyse spectrale de l'échantillon audio — 3 panneaux empilés : Spectrogramme STFT (échelle linéaire 0-10000 Hz, magnitude dB -80→0), Spectrogramme Mel (échelle perceptuelle log 0-8192 Hz, dB -80→0) et Chromagramme (pitch class B-A-G-F-E-D-C, activation 0-1)." width="420"/></a><br>
  <em>Sortie du carnet <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : spectrogramme STFT, spectrogramme mel et chromagramme du même signal.</em>
</p>

**Coefficients MFCC.** Les coefficients cepstraux dans l'échelle mel (MFCC) condensent le spectrogramme en un petit nombre de coefficients qui décrivent le timbre perceptuel. Le carnet détaille leur calcul et le rôle de la transformée en cosinus discrète :

<p align="center">
  <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/aud1-mfcc.png" alt="Heatmap MFCC — matplotlib 'MFCC - Echantillon de test' (axe Y Coefficient MFCC, axe X Time 0-12 s, colorbar -500 à 200) ; coefficients bas = énergie rouge/orange concentrée (formants), coefficients élevés = bleus négatifs — révèle l'enveloppe spectrale du signal." width="460"/></a><br>
  <em>Sortie du carnet <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : coefficients MFCC — l'enveloppe spectrale du signal, coefficient par coefficient.</em>
</p>

<p align="center">
  <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/aud1-mfcc2.png" alt="Dynamiques cepstrales — 3 panneaux empilés : MFCC statique (-500→+200) + Delta MFCC vitesse (-40→+40) + Delta-Delta MFCC accélération (-40→+40), illustrant l'évolution temporelle des coefficients cepstraux mel." width="460"/></a><br>
  <em>Sortie du carnet <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : les mêmes coefficients, puis leurs dérivées première et seconde — la trajectoire temporelle.</em>
</p>

**Descripteurs.** Les descripteurs extraits par librosa se lisent ensemble : sur l'échantillon, une chute d'énergie et un centroïde spectral qui descend marquent le même silence.

<p align="center">
  <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb"><img src="assets/readme/aud1-features.png" alt="Caractéristiques audio extraites (librosa) — 4 panneaux empilés : Spectral Centroid (Hz 0-8000, bleu), Spectral Bandwidth (Hz 1000-3500, vert), RMS Energy (Amplitude 0-0,15, rouge) et Zero-Crossing Rate (Rate 0-0,6, violet), sur 12 secondes d'échantillon." width="480"/></a><br>
  <em>Sortie du carnet <a href="Audio-01-3-Basic-Audio-Operations-Python.ipynb">01-3</a> : centroïde spectral, largeur de bande, énergie et taux de passage par zéro.</em>
</p>

## Vue d'ensemble — repères d'exécution

| Repère | Valeur |
|---|---|
| Kernel | Python 3 |
| GPU | aucun, sauf pour [01-4](Audio-01-4-STT-Local-GPU-Python.ipynb) ; pour [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb), il est facultatif |
| Durée estimée | de 30 à 45 minutes de lecture par carnet, hors exécution |
| Services | API OpenAI (synthèse et transcription) dans 01-1 et 01-2 ; modèles chargés localement dans 01-4 et 01-5 |

Le catalogue du dépôt (`COURSE_CATALOG.generated.md`) est la source des décomptes — ce README présente les carnets, il ne les compte pas.

## Approfondissements — Pratique

### Local ou API : le même arbitrage, deux fois

Le module pose la question pour la transcription, dans [01-4](Audio-01-4-STT-Local-GPU-Python.ipynb), puis pour la synthèse, dans [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb). Dans les deux carnets, une section est consacrée à ce choix. Chacun porte son outil de décision : un estimateur de coût de transcription pour un volume mensuel donné dans 01-4, un arbre de décision local contre cloud dans 01-5. Les valeurs mesurées sont dans leurs sorties ; la grille tarifaire citée par un carnet est celle relevée à sa date d'exécution.

### Du mot au sous-titre lisible

Une transcription horodatée mot à mot ne fait pas un sous-titre. [01-2](Audio-01-2-STT-Par-API-Python.ipynb) construit d'abord un fichier SRT à partir des horodatages, puis regroupe les mots sur les pauses et borne la durée de chaque bloc ; un exercice prolonge dans la pause suivante les sous-titres qui défilent trop vite. [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb) retrouve la contrainte pour une voix synthétique, avec une largeur de bloc bornée et une vitesse de lecture à contrôler.

### Mesurer une transcription

Le taux d'erreur par mot ramène la distance d'édition entre une transcription et son texte de référence à la longueur de cette référence. [01-2](Audio-01-2-STT-Par-API-Python.ipynb) montre ce que change la normalisation du texte avant la mesure. [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb) s'en sert pour juger l'intelligibilité d'une synthèse selon la vitesse, avec Whisper pour reconnaisseur, puis demande si le verdict change avec un autre reconnaisseur : la mesure dépend elle aussi d'un modèle.

### Parties facultatives de 01-5

Le parcours principal de [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb) ne demande aucune clé. Les parties longues ou payantes ont chacun leur interrupteur, réglé en tête du carnet : `run_protocole_elargi` et `run_plan_factoriel` pour les protocoles élargis, `run_cloud_comparison` pour la comparaison avec l'API OpenAI, qui n'a lieu que s'il vaut `True` **et** qu'une clé est disponible, `run_inflect_nano` pour la section de comparaison avec un modèle plus léger encore. Une cellule de synthèse, en fin de carnet, résume quelles parties ont réellement été exécutées.

### Bonnes pratiques et défis

Trois carnets proposent un défi bonus : narration multi-voix dans [01-1](Audio-01-1-TTS-Par-API-Intro-Python.ipynb), sous-titrage automatique dans [01-2](Audio-01-2-STT-Par-API-Python.ipynb), analyse et transformation conditionnelle dans [01-3](Audio-01-3-Basic-Audio-Operations-Python.ipynb). [01-4](Audio-01-4-STT-Local-GPU-Python.ipynb) propose en exemple guidé un pipeline de transcription avec segmentation. Chaque carnet apporte aussi ses bonnes pratiques : choix du modèle et du format, optimisation des performances, arbitrage coût et qualité.

## Installation — pratique, tous niveaux

### Clés d'API

```bash
# Dans GenAI/.env
OPENAI_DIRECT_API_KEY=sk-...   # 01-1 : l'API de synthèse vocale d'OpenAI ne passe pas par OpenRouter ; à défaut, le carnet lit OPENAI_API_KEY
OPENAI_API_KEY=sk-...          # 01-2 ; en option pour 01-3 (générer l'échantillon), 01-4 (comparer avec l'API) et 01-5 (si run_cloud_comparison = True)
```

### Dépendances

```bash
pip install -r requirements.txt
pip install -r requirements-audio.txt
```

[01-4](Audio-01-4-STT-Local-GPU-Python.ipynb) utilise `faster-whisper`, à installer dans l'environnement du carnet. [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb) installe lui-même ses dépendances, aux versions figées, par une cellule prévue à cet effet ; un environnement déjà pourvu ne déclenche aucune installation.

### Matériel

[01-1](Audio-01-1-TTS-Par-API-Intro-Python.ipynb), [01-2](Audio-01-2-STT-Par-API-Python.ipynb) et [01-3](Audio-01-3-Basic-Audio-Operations-Python.ipynb) tournent sur CPU. [01-4](Audio-01-4-STT-Local-GPU-Python.ipynb) demande un GPU NVIDIA et le toolkit CUDA ; la mémoire nécessaire dépend de la taille du modèle choisi. [01-5](Audio-01-5-TTS-Local-ONNX-Python.ipynb) est prévu pour CPU, avec un GPU facultatif.

## Pour aller plus loin — Recherche

- [Audio avancé](../02-Advanced/README.md) — clonage vocal, musique, séparation.
- [Orchestration audio](../03-Orchestration/README.md) — comparer et assembler les modèles.
- [Applications audio](../04-Applications/README.md) — les cas d'usage de production, dont le cours narré et l'audiobook.
- [Pipeline de transcription](../04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb) et [évaluation subjective](../04-Applications/04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) — prolonger 01-2.
- [Environnement GenAI](../../00-GenAI-Environment/README.md) — mise en place du dossier `GenAI` et de son fichier `.env`.
- [Services GenAI](../../../../docs/genai/genai-services.md) — services auto-hébergés, quantification et allocation GPU.

### Lire les mesures avant de choisir un moteur

Les sorties enregistrées donnent des points de comparaison concrets, pas un classement universel. Dans 01-1, la même phrase synthétisée avec `tts-1` prend 1,68 s contre 3,11 s avec `tts-1-hd`, pour des fichiers de 316,5 et 325,9 Ko : le temps de réponse varie davantage que la taille. Dans 01-2, une ligne SRT de 40 caractères affichée 1,88 s atteint 21,3 caractères par seconde, au-dessus du seuil de 17 retenu par le carnet. Dans 01-4, le chargement du modèle local (8,6 s) compte presque autant que la transcription de 11,3 s de parole (2,40 s) : l'amortir sur un lot change l'arbitrage. Enfin, 01-5 montre que le WER dépend aussi du reconnaisseur choisi. Ces valeurs décrivent les sorties présentes ; pour comparer d'autres machines ou versions, relancez les mêmes essais et gardez le texte, les réglages et le modèle constants.

## Ressources — tous niveaux

- [Documentation Audio principale](../README.md) — la série complète et sa progression.
- [Guide d'installation des dépendances](../../00-GenAI-Environment/README.md).
- Modèles et projets cités dans les carnets : Whisper et GPT-4o-Transcribe (OpenAI), faster-whisper et CTranslate2, Kokoro-82M (Apache-2.0) et kokoro-onnx (MIT), librosa, pydub.
