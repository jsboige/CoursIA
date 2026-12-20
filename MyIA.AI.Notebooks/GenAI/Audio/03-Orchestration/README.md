# Orchestration audio · Combien de temps avant le premier mot ?

[← Audio avancé](../02-Advanced/README.md) · [↑ Audio](../README.md) · [Applications →](../04-Applications/README.md)

Le moteur met 16,98 secondes à fabriquer 22,68 secondes de parole. Il va donc plus vite que la voix. Pourtant, dans l’essai en flux sur la même phrase, la personne qui attend la réponse reste plus de vingt secondes sans rien entendre. Comment ces deux observations peuvent-elles être vraies à la fois ?

Pour monter un podcast, vous voulez savoir quand l’épisode sera prêt. Pour converser, vous guettez le moment où la réponse commence. Cette différence va guider le choix des moteurs, la façon de les assembler et jusqu’à l’endroit où vous déclencherez le chronomètre. Vous suivrez aussi le trajet d’une demande quand un agent doit d’abord décider quel outil appeler.

Une première pratique de Python, de la [transcription locale](../01-Foundation/Audio-01-4-Whisper-Local-Python.ipynb) et de la [synthèse sur processeur](../01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) prépare aux manipulations. Les enregistrements et les mesures se consultent sans compte de service.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Écoutez les [extraits de 04](#premier-son) et comparez la durée des voix au temps de calcul.
- **Licence** — Suivez le parcours principal. Le choix économique de 01 prend un sens différent une fois les étapes de 02 chronométrées.
- **Recherche** — Étudiez la décomposition des délais de 05, puis construisez une mesure qui tienne compte des interruptions.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Comparer les moteurs audio](Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb) | Distinguer une latence mesurée, une qualité estimée et un coût calculé. | Licence | [Choix du moteur](#choix-du-moteur) |
| 02 | [Assembler une chaîne de traitement](Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb) | Repérer l’étape qui ralentit une réponse, une traduction ou un podcast. | Licence | [Profilage](#profilage) |
| 03 | [Établir une conversation en temps réel](Audio-03-3-Realtime-Voice-API-Python.ipynb) | Localiser un refus de session et déterminer ce qu’on peut encore tester. | Licence avancée | [Session](#session) |
| 04 | [Synthétiser en flux avec Pipecat](Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb) | Mesurer le délai avant le premier fragment et le débit de synthèse. | Licence avancée | [Premier son](#premier-son) |
| 05 | [Confier les outils audio à un agent](Audio-03-05-MCP-Audio-Python.ipynb) | Contrôler le choix de l’outil, son résultat et le délai de la réponse complète. | Licence avancée | [Outils MCP](#outils-mcp) |

## Approfondissements — Licence avancée

### Choix du moteur

En 01, les deux transcriptions du même extrait ont un taux d’erreur par mot nul. La moyenne de trois passages distingue leurs temps de réponse, mais il faudra un extrait plus difficile pour départager les transcriptions. Essayez une phrase avec un nom propre, une date et un bruit de fond. Gardez une référence écrite avant de lancer les moteurs.

Pour la synthèse, les notes de qualité du graphique sont données par le programme. Remplacez-les par une [écoute à l’aveugle](../04-Applications/04-Voix/README.md) avant de les utiliser pour décider. Le calcul du budget pose une autre question. À trois heures d’appels par jour pendant vingt-deux jours, avec 800 caractères par minute, le service traite 3 960 minutes et 3 168 000 caractères. Aux coûts unitaires choisis dans le carnet, associer `faster-whisper` à Kokoro ou à Chatterbox donne la même estimation mensuelle de 7,92 dollars. Le classement du tableau ne suffit donc pas à choisir entre ces deux voix.

### Profilage

En 02, sur les 61,77 secondes nécessaires pour produire une réponse complète, la transcription en occupe 56,55. Même en supprimant tout le temps de calcul du modèle de langage, on ne gagnerait que 2,85 secondes. Pour le podcast, la dépense de temps se déplace. Sur 16,16 secondes, la synthèse des différentes voix en prend 12,84. La traduction du français vers l’anglais fournit un troisième cas à décomposer.

Les trois chaînes aboutissent dans les sorties enregistrées. Pour le travail sur les pannes, choisissez une étape, provoquez une indisponibilité contrôlée et consignez ce que chaque nouvelle tentative oblige à refaire. En cas d’échec sur la dernière voix du podcast, pourriez-vous conserver le texte et les voix déjà produites ? L’exercice sur le repli local prend alors une dimension très concrète.

### Session

Le programme de 03 prépare la connexion WebSocket, les événements de conversation et les outils. Le serveur refuse l’initialisation avec `beta_api_shape_disabled`. Le message indique que la variante bêta a été retirée. Il reste à adapter la session et ses événements à l’[interface Realtime actuelle](https://platform.openai.com/docs/api-reference/realtime) avant de mesurer une réponse vocale.

La préparation locale de deux secondes de son en dix fragments PCM se vérifie indépendamment. Le calcul de coût par volume d’usage reste lui aussi accessible. Pour mesurer la latence, il manque encore le premier fragment reçu du serveur.

### Premier son

Le facteur temps réel divise le temps de calcul par la durée du son produit. Pour le [texte court en une passe](audio/buffer_rtf.wav), on obtient $16{,}98/22{,}68 \simeq 0{,}75$. La synthèse en flux du même texte de 57 mots ne livre qu’un seul fragment, après 22,02 secondes. La lecture peut commencer au moment où le calcul se termine.

Sur le [texte long](audio/streaming_ttfa.wav), les 181 mots donnent trois fragments. Le premier est disponible après 24,74 secondes, sur 61,52 secondes de calcul. La suite peut se préparer pendant l’écoute. Le fichier WAV conserve le son assemblé. Pour retrouver les temps d’attente, il faut revenir aux événements chronométrés dans le carnet.

Le [rendu par le service Pipecat](audio/service_pipecat.wav) reprend le texte court. Le service fournit son unique fragment après 20,44 secondes, soit 1,58 seconde de moins que l’appel en flux au moteur seul. Il faudrait alterner les deux modes sur plusieurs passages pour estimer le coût propre du service.

### Outils MCP

Le [serveur audio](serveur_mcp_audio.py) expose `transcrire_audio`, `synthetiser_voix` et `analyser_audio` par le protocole MCP. Commencez par l’analyse, qui se prête à une vérification indépendante. En 05, l’outil mesure 8,725 secondes à 24 kHz sur le fichier de travail. Essayez ensuite avec le [fichier court de 04](audio/buffer_rtf.wav). Il contient 544 256 échantillons à 24 kHz. Divisez le premier nombre par le second pour retrouver les 22,68 secondes. Le champ `taux_parole` compte la proportion d’échantillons au-dessus d’un seuil d’amplitude. Un bruit assez fort y contribuerait lui aussi.

Le carnet mesure ensuite le choix de l’outil. Les sept consignes présentées deux fois donnent quatorze choix corrects. Sur l’exemple de transcription, on ne retrouve pourtant que 13 des 19 mots de référence. Ce rappel lexical laisse de côté les mots ajoutés. Il répond à une autre question que le taux d’erreur par mot de 01.

Enfin, pour l’analyse seule, le client mesure 7,2 millisecondes d’aller-retour médian et le moteur annonce 1 milliseconde. L’écart englobe aussi le traitement de la requête et de la réponse. Quand il faut interpréter la consigne et formuler une réponse, le délai médian de bout en bout atteint 11,38 secondes sur la batterie d’essais. C’est cette dernière durée que perçoit la personne qui interroge l’agent.

## Installation — tous niveaux

Préparez l’[environnement GenAI](../../00-GenAI-Environment/README.md) avec les [dépendances communes](../../requirements.txt) et les [outils audio](../../requirements-audio.txt). Le [gabarit de configuration](../../.env.example) indique où renseigner les accès dans le fichier local `GenAI/.env`.

- **01 et 02** — Les configurations des carnets prévoient respectivement 12 et 14 Go de mémoire graphique. Vérifiez la disponibilité des poids et des paquets de synthèse avant les essais. Les appels distants de 01 à 03 utilisent `OPENAI_API_KEY` et peuvent être facturés.
- **03 et 04** — Le client WebSocket de 03 fonctionne sur processeur. Pour 04, utilisez le noyau `pipecat-kokoro` avec ONNX Runtime, `espeak-ng` et les fichiers locaux du modèle et des voix.
- **05** — Le serveur utilise `mcp`, `soundfile` et NumPy. Il charge `faster-whisper` et `kokoro-onnx` à la demande. Pour tester la sélection automatique, prévoyez un service de dialogue capable d’appeler des outils et vérifiez `VLLM_BASE_URL` et `VLLM_API_KEY`.

## Pour aller plus loin — Recherche

Reprenez les textes court et long. Pour chaque longueur, alternez synthèse en une passe et synthèse en flux, moteur froid puis déjà chargé. Notez le premier fragment disponible, le premier son effectivement joué et les interruptions jusqu’à la fin. Un moteur qui commence tôt mais impose une pause au milieu d’un mot sera-t-il préféré à celui qui attend un peu plus longtemps ? Comparez les mesures à une écoute où le mode de synthèse reste caché.

## Ressources — tous niveaux

- [Pipecat](https://docs.pipecat.ai/) et [Kokoro ONNX](https://github.com/thewh1teagle/kokoro-onnx) pour étudier la production des fragments.
- [Audio avancé](../02-Advanced/README.md) pour explorer une interface commune à plusieurs voix.
- [Applications audio](../04-Applications/README.md) et [parcours du podcast](../README.md) pour suivre une production complète.
