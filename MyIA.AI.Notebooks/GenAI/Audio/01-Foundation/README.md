# Audio · Du texte à la voix et de la voix au sous-titre

[↑ Audio](../README.md) · [Audio avancé →](../02-Advanced/README.md)

« Cette technologie utilise des réseaux de » disparaît de l’écran au moment où « neurones profonds pour analyser le signal » apparaît. Le logiciel de sous-titrage a respecté la longueur des lignes, la durée maximale et les pauses. Pourtant, il a coupé « réseaux de neurones » en deux et il faut lire les deux blocs à plus de vingt caractères par seconde.

Pour préparer un cours narré ou un podcast accessible, il faut pouvoir remonter d’une gêne à sa cause. Vous allez faire parler une machine, lui redonner sa propre voix à transcrire, puis examiner le signal entre les deux. Quand vous saurez repérer une pause, vous pourrez choisir où couper, ce que vous voulez mesurer et quels traitements garder sur votre machine.

Des bases de Python suffisent pour lire les expériences. Le carnet central introduit les tableaux d’échantillons et les représentations du son. Les extraits et les figures enregistrés permettent de commencer à l’oreille, sans installer de modèle.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Écoutez les voix de 01, puis essayez de lire les sous-titres de 02 à leur vitesse d’affichage.
- **Licence** — Suivez le parcours principal. Ouvrez les figures de 03 côte à côte pour retrouver la même pause.
- **Recherche** — Passez de la mesure de l’intelligibilité en 05 au protocole d’écoute proposé en fin de page.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Synthèse vocale par API](Audio-01-1-OpenAI-TTS-Intro-Python.ipynb) | Choisir une voix, une vitesse et un format de diffusion. | Initiation | [Narration](#narration) |
| 02 | [Transcription par API](Audio-01-2-OpenAI-Whisper-STT-Python.ipynb) | Du mot horodaté au sous-titre, repérer ce qui rend une ligne difficile à lire. | Licence | [Sous-titrage](#sous-titrage) |
| 03 | [Opérations sur le signal](Audio-01-3-Basic-Audio-Operations-Python.ipynb) | Interpréter une onde et son spectre, détecter des silences et découper le son. | Licence | [Signal](#signal) |
| 04 | [Whisper en local](Audio-01-4-Whisper-Local-Python.ipynb) | Transcrire un lot, examiner les segments et mesurer le temps de calcul. | Licence avancée | [Transcription locale](#transcription-locale) |
| 05 | [Synthèse locale avec Kokoro et ONNX](Audio-01-5-TTS-Local-ONNX-Python.ipynb) | Relier débit, erreurs de transcription et synchronisation des répliques. | Licence avancée | [Dialogue](#dialogue) |

## Approfondissements — Licence avancée

### Narration

Faites entendre la même phrase à deux personnes et demandez-leur de choisir une voix pour un cours entier. Invitez-les à indiquer le mot ou la respiration qui a emporté leur décision. Le carnet garde le texte constant pour comparer les voix, puis fait varier le modèle et le format du fichier. Sur le texte de comparaison, le temps de réponse passe de 1,68 seconde avec `tts-1` à 3,11 secondes avec `tts-1-hd`. La taille passe seulement de 316,5 à 325,9 Ko. Le producteur attend presque deux fois plus longtemps pour un fichier à peine plus lourd à transmettre.

Pour préparer la narration à plusieurs voix proposée en exercice, gardez une version de travail sans perte. Comparez les encodages de diffusion sur une consonne brève et sur une voyelle tenue.

### Sous-titrage

En 02, les voix française et anglaise ont elles-mêmes été synthétisées. Le texte d’origine permet de vérifier les mots reconnus. Pour écrire le fichier SRT, on utilise les instants de début et de fin que Whisper estime pour chaque mot. On peut ensuite comparer la transcription à sa traduction anglaise.

Le regroupement sur les pauses élimine les violations de durée et de longueur relevées par le premier découpage. Reprenons pourtant la première ligne de cette page. Ses 40 caractères restent visibles de 4,62 à 6,50 secondes. Cela donne $40/1{,}88$, soit 21,3 caractères par seconde. La ligne suivante atteint 20,3. Au seuil de 17 retenu par le carnet, la première aurait besoin d’environ 0,47 seconde de plus. Or la seconde commence aussitôt. Avant de prolonger l’affichage dans une pause, comme le propose l’exercice, cherchez quelle pause est disponible et quels mots gagneraient à rester ensemble.

### Signal

En 03, le fichier `sample_fr.wav` fournit 263 498 valeurs à 22 050 échantillons par seconde, soit près de douze secondes. Entre 3,5 et 4,3 secondes, la forme d’onde se resserre jusqu’à former un trait.

![Amplitude de la parole au cours du temps, avec une longue interruption autour de la quatrième seconde.](assets/readme/aud1-waveform.png)

Retrouvez cet intervalle dans les deux spectrogrammes. La transformée de Fourier à court terme décompose le son fenêtre par fenêtre. L’échelle mel regroupe ensuite les fréquences selon une échelle perceptive. Plus bas, le chromagramme rassemble les hauteurs par classes de notes. Des couleurs subsistent dans la pause. Pour décider où couper, il faut savoir aussi combien d’énergie portait le son.

<img src="assets/readme/aud1-spectrogram.webp" width="610" alt="Spectrogrammes linéaire et mel, puis chromagramme. Une bande sombre verticale traverse les deux premiers panneaux autour de quatre secondes.">

Les coefficients cepstraux sur l’échelle mel, ou MFCC, condensent la forme du spectre. Dans la carte suivante, une colonne décrit une courte fenêtre. Suivez la ligne du bas à l’entrée de la pause.

![Carte des MFCC. Le coefficient inférieur prend une teinte bleu foncé dans la pause et en fin d’extrait.](assets/readme/aud1-mfcc.png)

Que se passe-t-il quand la voix reprend ? Les différences premières et secondes font ressortir les variations rapides des coefficients, utiles pour repérer les transitions entre sons.

<img src="assets/readme/aud1-mfcc2.png" width="620" alt="Coefficients cepstraux, puis variations de premier et second ordre, alignés sur le même axe temporel.">

Le carnet classe une fenêtre comme silencieuse lorsque son amplitude efficace (RMS) descend sous un cinquième de la moyenne des amplitudes efficaces. Il trouve quinze intervalles, soit 1,97 seconde sur cet extrait. Autour de quatre secondes, la courbe rouge touche presque zéro alors que le centre de gravité du spectre, en bleu, continue de varier. Pour éprouver ce seuil, écoutez les segments les plus faibles avant de les supprimer.

<img src="assets/readme/aud1-features.png" width="620" alt="Centroïde spectral, largeur de bande, amplitude efficace et taux de passage par zéro. La courbe rouge reste presque nulle pendant la pause.">

### Transcription locale

Avec `faster-whisper`, le chargement du modèle prend ici 8,6 secondes. Une fois le modèle chargé, 11,3 secondes de parole sont transcrites en 2,40 secondes. Pour un seul extrait, le chargement compte presque autant que la durée du son. Pour un lot, on peut le répartir entre les fichiers. Le compteur de mémoire qui affiche zéro ne suffit pas à mesurer les allocations du moteur CTranslate2.

Écoutez les fragments très courts de l’exemple de segmentation et rapprochez-les des mots reconnus. Une coupure apparemment nette peut priver le reconnaisseur du contexte nécessaire. Pour comparer le traitement local et le service distant, conservez exactement les mêmes extraits et annotez les erreurs en plus des temps de réponse.

### Dialogue

En 05, Kokoro produit sur processeur 9,5 secondes de parole en 2,19 secondes. Le signal sort à 24 kHz. Whisper attend 16 kHz. Avec le chemin du fichier WAV, `faster-whisper` rééchantillonne automatiquement le son. Si vous lui donnez directement les 24 000 valeurs d’une seconde dans un tableau NumPy, il y entend une seconde et demie. Le carnet mesure l’effet de cette erreur puis rééchantillonne le signal avant la transcription.

Le taux d’erreur par mot (WER) rapporte le nombre minimal d’insertions, de suppressions et de substitutions au nombre de mots de référence. Sur la phrase simple à vitesse 1,5, le WER passe de 11,8 % à 17,6 % après correction. Le bon réglage rend la comparaison interprétable, même quand le score se dégrade. Le protocole élargi reprend la mesure sur d’autres phrases. Un plan factoriel sépare ensuite les effets de la voix, de la langue et des accents écrits.

Revenez enfin au sous-titrage. Dans le dialogue, on connaît la longueur de chaque réplique en échantillons et celle du silence ajouté entre deux interventions. On peut retrouver chaque réplique à sa place dans le signal assemblé. Reste à vérifier, texte à l’écran, que les spectateurs auront le temps de la lire.

## Installation — tous niveaux

Préparez un noyau Python selon le [guide GenAI](../../00-GenAI-Environment/README.md), avec les [dépendances communes](../../requirements.txt), les [bibliothèques audio](../../requirements-audio.txt) et FFmpeg pour les conversions.

- **01 et 02** — Dans `GenAI/.env`, 01 consulte d’abord `OPENAI_DIRECT_API_KEY` puis `OPENAI_API_KEY`. Le second carnet utilise `OPENAI_API_KEY`. Ces appels peuvent être facturés.
- **03 et 04** — Fournissez vos propres échantillons pour éviter une synthèse distante. En 04, vérifiez aussi `compare_with_api` avant exécution. La configuration enregistrée de `faster-whisper` utilise CUDA.
- **05** — Prévoyez les poids, les voix et les dépendances indiquées dans le carnet, dont `espeak-ng`. Le parcours Kokoro fonctionne sur processeur. Vérifiez `run_protocole_elargi`, `run_plan_factoriel` et `run_inflect_nano` avant de lancer les calculs facultatifs. La comparaison distante demande une clé et `run_cloud_comparison` activé. Des résultats de cette comparaison restent visibles alors que le réglage fourni est désactivé.

## Pour aller plus loin — Recherche

À partir du dialogue, préparez plusieurs débits de parole et faites transcrire les mêmes répliques par deux reconnaisseurs et par des auditeurs qui n’ont pas lu le texte. Les erreurs surviennent-elles aux mêmes endroits ? Distinguez la restitution des mots du confort d’écoute, puis ajoutez les sous-titres pour isoler leur contribution. Le [parcours d’évaluation subjective](../04-Applications/04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) aide à construire ce second jugement.

## Ressources — tous niveaux

- [Provenance des figures du signal](assets/readme/MANIFEST.md) et [documentation de librosa](https://librosa.org/doc/latest/).
- [Audio avancé](../02-Advanced/README.md) et [orchestration audio](../03-Orchestration/README.md) pour élargir le choix des modèles.
- [Chaîne de transcription](../04-Applications/Audio-04-02-Transcription-Pipeline-Python.ipynb) et [applications audio](../04-Applications/README.md) pour passer de l’extrait à l’épisode complet.
