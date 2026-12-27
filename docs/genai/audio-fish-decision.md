> REFERENCE — vivante — dernière révision 2026-12-25

# Décision Fish Audio S2 Pro — voie API vs voie locale (issue #19694)

> **Cadrage** : issue [#19694](https://github.com/jsboige/CoursIA/issues/19694) — évaluer l'adoption de **Fish Audio S2 Pro** pour la voix du pipeline audiobook. Le fil porte **deux voies** : l'API Fish (le service `tts-fishaudio:8197`, **auto-hébergé sur la flotte**) et la voie locale (le modèle S2 Pro en GGUF servi par `audio.cpp` sur le GPU de la flotte). **Ce document est l'artefact du critère 5** du grain : il consolide l'évidence déjà mesurée dans le fil et pose la recommandation argumentée. **Il ne tranche pas** — la décision finale (basculer / hybride / garder l'API) appartient au coordinateur ou à l'user, et la jambe d'intégration (critère 4) n'exécute qu'après elle.

## L'évidence mesurée

### Licence (critère 3) — **tenu**

Vérifiée firsthand par `myia-po-2023:CoursIA` (2026-10-17/18) à partir des sources du modèle : le S2 Pro est **compatible** sous la clause **Non-Commercial Purpose** du dépôt. Le pipeline audiobook de la flotte est d'usage non-commercial — le critère licence est satisfait pour la voie locale.

### Voie locale `audio.cpp` (critères 1-2) — **mesurée**

Deux mesures distinctes, toutes deux de `myia-po-2023:CoursIA`.

**2026-11-09 — fonctionnel.** `audio.cpp` v0.9.4 + S2 Pro **GGUF Q8_0** (6,32 Go), `t1/t2/t3` **RC 0** :

| Métrique | Valeur mesurée |
|---|---|
| RTF (real-time factor) | **2,839** (t2 : 104,81 s d'audio en 297,6 s) |
| WER (Whisper `large-v3-turbo` local) | **6,4 %** |
| WER baseline narrateur (#19454) | **9,7 %** |

**2026-11-28 — empreinte mémoire.** Rendu du segment 19 de *Boule de Suif* sur GPU1, `nvidia-smi` échantillonné toutes les 0,5 s :

| Métrique | Valeur mesurée |
|---|---|
| VRAM résidente ajoutée | **+6 083 MiB** (pour 6 025 MiB de poids) |
| Pic VRAM ajouté | **+7 243 MiB** (22 731 MiB occupés sur 24 576) |
| VRAM après arrêt | 15 488 MiB — rendue |
| RTF moteur (avec / sans balises) | 0,603 / 0,563 sur 9,845 / 10,263 s d'audio |
| WER des deux jambes | 0,0 |
| Voisinage | six conteneurs `healthy` avant et après ; GPU0 inchangée (12 130 MiB) |

> **Correction du 2026-11-30 — le « pic 9 712 MiB » n'est pas l'empreinte d'audio.cpp.** Ce chiffre, repris dans ce document jusqu'ici, vient de la mesure du 09/11 : son script (`measure_19694.py`, lignes 15 et 45) posait `CUDA_VISIBLE_DEVICES="0"` en croyant viser la 3080 Ti et lisait l'index 0 de `nvidia-smi`. Or les journaux moteur des trois tests ouvrent sur `found 1 CUDA devices (Total VRAM: 24575 MiB): Device 0: NVIDIA GeForce RTX 3090` : sur cette machine, CUDA numérote la 3090 en premier et `nvidia-smi` la 3080 Ti en premier (re-mesuré le 2026-11-30 — `torch.cuda` : `0 = RTX 3090 (24,0 Go)`, `1 = RTX 3080 Ti Laptop (16,0 Go)` ; `nvidia-smi` : `0 = RTX 3080 Ti`, `1 = RTX 3090`). La figure mesure donc l'occupation de la 3080 Ti, où le moteur ne tournait pas.
>
> **Ce qui reste non établi** : aucune exécution d'`audio.cpp` n'a été mesurée **sur la 3080 Ti 16 Go**. L'empreinte mesurée (pic +7 243 MiB) tient arithmétiquement dans 16 Go, mais la tenue sur cette carte n'est pas mesurée.

La voie locale est **fonctionnelle et de qualité au-dessus de la baseline narrateur** (WER 6,4 % < 9,7 %), pour une empreinte de **+7 243 MiB de pic** mesurée sur une 3090 24 Go.

### Voie Fish — service auto-hébergé (état courant)

Le pipeline audiobook consomme actuellement le service Fish **auto-hébergé sur la flotte** (`tts-fishaudio:8197`) — c'est un endpoint interne, **pas un SaaS externe à quota**. Sur les **turns dramatiques** (interactivité, registre expressif), la voie Fish est mesurée à **WER 0,000** — une mesure de fidélité sur ce sous-ensemble, faite sans la voie locale en regard. Le face-à-face du 2026-12-25, plus bas, comble cette limite sur cinq segments.

> **Limite de comparabilité des deux premières mesures** : le WER local (6,4 %) est mesuré sur la **narration batch**, le WER Fish (0,000) sur les **turns dramatiques** — ce sont deux sous-ensembles distincts, pas une mesure tête-à-tête sur le même corpus. Ces deux chiffres ne classent donc pas les deux voies, et le face-à-face du 2026-12-25 ne les départage pas non plus : le WER n'évalue que la fidélité de transcription, pas l'expressivité. L'attribution du chemin expressif à l'API est un **choix de conception** du routage (les turns dramatiques / interactifs y sont envoyés aujourd'hui), pas un résultat mesuré.

### Face-à-face 5 segments dramatiques (2026-12-25) — **mesuré sur le même corpus**

Le premier banc tête-à-tête, par `myia-po-2023:CoursIA-2` : les **mêmes 5 segments dramatiques** de *Boule de Suif* (corpus `annotated_v4.json`, indices 72, 97, 105, 115, 171 ; tensions 3, 7, 8, 7, 9, températures 0,62 / 0,78 / 0,82 / 0,78 / 0,86, `seed` 42, `top_p` 0,9) rendus par les deux voies — service Fish (`tts-fishaudio:8197`) et local (`audio.cpp`, `fish-audio-s2-pro-q8_0.gguf`, backend CUDA) — puis transcrits par Whisper `large-v3-turbo` (whisper-api 8190). Les échantillons de voix, en MP3 dans le gisement, ont été convertis en WAV mono 44,1 kHz avant le rendu local (le CLI refuse le MP3). VRAM mesurée sur la 3090 (index 1 de `nvidia-smi`, ligne de base 16 492–16 494 MiB avant chaque rendu — d'autres résidents étaient présents) :

| Segment | Voix | Local : WER | Local : RTF | Fish : WER | Fish : RTF |
|---|---|---|---|---|---|
| 72 (comte) | `v4_comte_onctuous` | 0,0 % | 4,424 | 0,0 % | 2,752 |
| 97 (officier) | `v4_officier_german` | 0,0 % | 3,014 | 0,0 % | 3,117 |
| 105 (Élisabeth Rousset) | `v4_boule_warm_distressed` | 0,0 % | 5,583 | 0,0 % | 3,448 |
| 115 (madame Follenvie) | `v4_mme_loiseau_shrew` | 0,0 % | 2,173 | 0,0 % | 2,742 |
| 171 (Follenvie) | `v4_loiseau_vulgar` | 11,1 % | 2,221 | 11,1 % | 2,574 |

- **Fidélité de transcription identique des deux côtés sur les 5 segments** (WER moyen 2,2 % ; les deux moteurs font la même erreur sur le segment 171, « Mlle Elisabeth Rousset » transcrite « Malélisabeth Rousset »). Le WER ne départage donc pas les deux voies sur ce corpus : il ne mesure que la fidélité, pas l'expressivité ni la voix.
- **RTF local 2,17–5,58 (médiane 3,01) contre Fish 2,57–3,45 (médiane 2,75)** : pas de séparation nette sur cinq segments ; le local est plus rapide sur 97, 115 et 171, plus lent sur 72 et 105.
- **Empreinte locale** : delta de VRAM +6 065 à +6 095 MiB sur la 3090 (pic absolu ~22,6 Go, dont ~16,5 Go de résidents préexistants) — cohérent avec la mesure du 2026-11-28 (+6 083 MiB résidente) ; aucune mesure sur la 3080 Ti 16 Go n'est fournie par ce banc.
- **Reste ouvert** : l'écoute (expressivité, timbre, respect des balises `[pause]` / `[shouting]` / `[sad]`) n'a pas été faite par ce banc — elle revient au mainteneur. Le critère 2 n'est donc pas tenu par cette mesure seule (voir « État »).

L'historique de mesure est conservé hors dépôt : `D:\Dev\audiocpp-bin\out19694\faceaface\results.json` (25/12/2026T05:32:55Z), script `D:\Dev\audiocpp-bin\faceaface_19694.py`.

## Les trois options

| Option | Qualité narration | Qualité dramatique | Coût par appel | Coût GPU | Dépendance |
|---|---|---|---|---|---|
| **Garder le service Fish** (auto-hébergé `tts-fishaudio:8197`) | non mesurée en narration | WER moyen 2,2 % sur 5 segments dramatiques : 0,0 % sur quatre, 11,1 % sur le 171 (face-à-face 25/12, égal au local) | 0 (auto-hébergé, sans facturation par appel) | GPU du service Fish (sur la flotte) | interne à la flotte |
| **Basculer 100 % local** (`audio.cpp`) | WER 6,4 % (narration) | WER moyen 2,2 % sur les mêmes 5 segments dramatiques (face-à-face 25/12) | 0 | pic +7 243 MiB, mesuré sur une 3090 24 Go (non mesuré sur 16 Go) | aucune |
| **Hybride** (recommandation) | WER 6,4 %, en local | WER moyen 2,2 %, égal des deux côtés (face-à-face 25/12 ; écoute non faite) | 0 | les deux chemins (batch local + expressif Fish) | interne au chemin expressif |

## Recommandation argumentée

La recommandation portée par le fil est l'**hybride**, **à la condition** que le routage expressif vers le service Fish soit retenu (prémisse de conception, non une qualité mesurée) : **narration batch en local** (`audio.cpp` + S2 Pro Q8_0) + **chemin expressif/interactif sur le service Fish**.

- La narration, qui est le gros du volume d'un audiobook, passe en local : qualité au-dessus de la baseline (WER 6,4 % < 9,7 %) et **zéro dépendance externe** sur le chemin majoritaire. L'absence de **facturation par appel** n'est pas un coût nul : le coût réel du chemin local est le **GPU** (pic +7 243 MiB VRAM) plus l'électricité et l'exploitation.
- Le chemin expressif (turns dramatiques, interactivité) passe sur le service Fish. Sur les cinq segments du face-à-face, son WER est égal à celui de la voie locale ; ce routage reste donc la **prémisse** du choix hybride, et seule l'écoute, encore à faire, peut dire laquelle des deux voies est la plus expressive.
- L'hybride n'occupe le GPU sur le batch (narration, pic +7 243 MiB) **et** sur le chemin expressif (service Fish auto-hébergé) ; il n'y a **aucune dépendance externe** — les deux chemins tournent sur la flotte.

Ce document pose l'évidence et la recommandation ; **il n'engage pas la décision**.

## Ce que chaque décision implique

- **Garder le service Fish** : ce document suffit (critère 5) — le statu quo est documenté.
- **Basculer / hybride** : l'intégration **critère 4** était due — serveur **OpenAI-compatible** devant `audio.cpp`, routage `_synthesize_fishaudio_path` → `audiocpp_fish_audio` dans `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/v4/p5_tts.py`, et **tests hérmétiques**. C'est le changement **conséquentiel** de route TTS du pipeline ; elle a exécuté après la décision (voir « État »).

## État

- **Critère 5 (ce document)** : **livré** — `docs/genai/audio-fish-decision.md`.
- **Décision** : le coordinateur retient la voie **hybride** le 2026-11-24 (fil #19694).
- **Critère 4 (intégration)** : **livré** — le routage hybride est fusionné (`_fishaudio_route` / `audiocpp_fish_audio` dans `v4/p5_tts.py`, PR #28961, 2026-11-29). La narration part sur `audio.cpp` quand le drapeau de routage est actif et qu'aucun moteur narrateur n'est sélectionné ; les turns dramatiques restent sur le service Fish. Le repli vers Fish (service indisponible, rendu dégradé) est **compté** et consigné, jamais silencieux (`audiocpp_fallbacks`).
- **Attribution du moteur par segment** : chaque `TTSResult` porte désormais le champ `engine` (`qwen_voicedesign`, `cosyvoice3`, `customvoice`, `zonos3`, `audiocpp`, `fishaudio`), y compris sur un segment en échec où il nomme le dernier moteur essayé. Un rapport de run se lit donc sans rejouer le dispatch ; sans ce champ, un repli et un rendu nominal étaient indiscernables dans `tts_results.json`.
- **Durée d'un MP3** : la durée est calculée **par trame** (bitrate lu dans l'en-tête de chaque trame MPEG-1/2/2.5, couche I/II/III), et non plus supposée à 192 kbit/s. L'hypothèse **sous-estimait** la durée des rendus du service Fish : elle annonçait 4,548 s pour un segment de 10,31 s (facteur ~2,3 trop court, le service rendant à débit variable, ~85 kbit/s) et l'aurait sous-estimée d'un facteur ~6 pour un flux à 32 kbit/s.
  - **Contre-test du 2026-11-30** (les `.mp3` de `v4/outputs`, `ffprobe` comme référence) : **99 %** sont des flux MP3, tous analysés par trames, avec un écart médian de **46 ms**, un p95 de **69 ms** et un maximum de **70 ms** ; sur les mêmes fichiers, l'estimation remplacée s'écarte de **1,98 s** en médiane et de **12,9 s** en p95. **47 %** des fichiers analysés sont entre 70 et 100 kbit/s — la bande du service Fish —, où l'hypothèse à 192 kbit/s sous-estime la durée d'un facteur 1,9 à 2,7.
  - **Limites mesurées** : trois fichiers de l'archive (`_archive/2026-07/prosody_lab/`) sont des charges utiles WAV malgré l'extension `.mp3` ; ils replient sur l'estimation, qui n'est pas exacte pour eux (deux fois trop longue sur ces trois cas). Une trame isolée dans des données étrangères ne compte plus comme un flux : avant ce contre-test, l'un de ces trois fichiers répondait 8 ms pour 23,16 s. L'estimation historique reste le repli documenté quand aucune trame n'est analysable.
- **Critères 1, 3** : **tenus** (mesure locale 2026-11-09 ; licence 2026-10-17/18) — voir le fil #19694.
- **Critère 2** : **partie mesurée livrée le 2026-12-25** — le face-à-face 5 segments dramatiques est mesuré sur le même corpus (WER identique des deux côtés, RTF et delta VRAM relevés) ; **non déclaré tenu** tant que l'**écoute** n'a pas été faite par le mainteneur — la fidélité de transcription ne tranche pas l'expressivité.
