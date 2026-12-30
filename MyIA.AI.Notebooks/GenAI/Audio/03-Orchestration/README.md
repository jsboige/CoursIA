# 03-Orchestration - Multi-modèles & Temps réel

[← Audio Advanced](../02-Advanced/) | [↑ Audio](../README.md) | [→ Audio Applications](../04-Applications/)

Cette sous-série apprend à assembler plusieurs modèles audio dans une même application : mesurer des moteurs de transcription et de synthèse sur les mêmes critères pour choisir selon un budget, enchaîner transcription, modèle de langage et synthèse dans un pipeline qui survit à une panne, dialoguer en audio avec un modèle en temps réel, et exposer ces moteurs à un agent comme des outils.

Dans le fil rouge podcast de la série Audio — section « Fil rouge » du [README de la série](../README.md) — c'est l'étape où les briques des niveaux précédents deviennent un système : les carnets comparent les moteurs, assemblent la chaîne voix, texte, voix, puis mesurent ce que chaque assemblage coûte en temps, en argent et en ressources.

Elle s'adresse à un lecteur qui a déjà fait tourner une transcription et une synthèse locales — les carnets [01-4](../01-Foundation/Audio-01-4-STT-Local-GPU-Python.ipynb) (Whisper local) et [01-5](../01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) (TTS local sous ONNX) — et qui veut apprendre à les combiner. Les carnets 1 et 2 demandent un GPU NVIDIA ; les carnets 3, 4 et 5 tournent sur un CPU, avec ou sans clé d'API.

## Comment lire ce README

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal des relectures détaillées.

- **Vous découvrez l'orchestration audio** : suivez le parcours principal dans l'ordre des numéros. Chaque carnet se suffit à lui-même et annonce ses prérequis.
- **Vous creusez un carnet** : la section « Approfondissements » reprend chacun d'eux — ce qu'il mesure, ce qu'il ne mesure pas, et comment lire ses sorties.
- **Vous cherchez la suite** : « Pour aller plus loin » indique les carnets voisins qui prolongent chaque mise en œuvre, et « Ressources » rassemble les documentations externes.

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 1 | [Audio-03-1-Multi-Model-Audio-Comparison-Python](Audio-03-1-Multi-Model-Audio-Comparison-Python.ipynb) | Mesurer deux moteurs de transcription et trois moteurs de synthèse sur les mêmes critères (latence, qualité, coût, mémoire), puis choisir une combinaison selon le budget et l'usage | GPU NVIDIA, clé OpenAI | Comparer les moteurs |
| 2 | [Audio-03-2-Audio-Pipeline-Orchestration-Python](Audio-03-2-Audio-Pipeline-Orchestration-Python.ipynb) | Enchaîner transcription, modèle de langage et synthèse en étapes chronométrées et interchangeables, avec nouvelle tentative et repli local en cas d'échec | GPU NVIDIA, clé OpenAI | Orchestrer un pipeline |
| 3 | [Audio-03-3-Realtime-Voice-API-Python](Audio-03-3-Realtime-Voice-API-Python.ipynb) · [jumeau C#](Audio-03-3-Realtime-Voice-API-CSharp.ipynb) | Dialoguer en audio avec un modèle par une session WebSocket temps réel, et lire honnêtement une exécution dont la session n'a pas pu démarrer | Clé OpenAI, CPU | Parler en temps réel |
| 4 | [Audio-03-4-TTS-Streaming-Local-Pipecat-Python](Audio-03-4-TTS-Streaming-Local-Pipecat-Python.ipynb) | Mesurer, sur un moteur de synthèse local piloté par pipecat, le facteur temps réel et le temps avant le premier son, en une passe puis en streaming | CPU seul | Synthétiser en streaming |
| 5 | [Audio-03-05-MCP-Audio-Python](Audio-03-05-MCP-Audio-Python.ipynb) | Exposer transcription, synthèse et analyse audio comme outils du protocole MCP, puis mesurer quel outil un modèle de langage choisit sur une consigne en français | CPU seul, moteur de chat local | Exposer des outils d'agent |

Les carnets se lisent dans l'ordre : le carnet 2 annonce le carnet 1 comme prérequis, et le carnet 4 reprend Kokoro-82M, l'un des moteurs que le carnet 1 évalue. Les carnets 3 et 5 sont autonomes.

## Approfondissements

Aucun carnet de cette sous-série ne porte de niveau lettré : la progression se lit dans le numéro. Les montants cités sont calculés à partir de tarifs publiés et des hypothèses de chaque carnet : ils se recalculent à volonté. Les choix d'outil, eux, se lisent dans les sorties de chaque carnet ; ils dépendent de la machine, du réseau et des versions qui les ont produits, et se re-mesurent en relançant le carnet.

### Comparer les moteurs (carnet 1)

Le carnet mesure chaque moteur sur le même extrait audio et le même texte, avec trois exécutions par moteur pour moyenner. Deux moteurs de transcription sont comparés : `whisper-1`, appelé par l'API d'OpenAI, et `large-v3-turbo`, exécuté en local avec faster-whisper. Trois moteurs de synthèse : `openai-tts-1` par API, `chatterbox` et `kokoro-82m` en local.

Ce que les sorties mesurent, et ce qu'elles ne mesurent pas :

- la latence moyenne par moteur est mesurée, sur trois exécutions par moteur ;
- la qualité de transcription est un taux d'erreur sur les mots, calculé contre une référence : nul pour les deux moteurs sur l'extrait de test, qui ne les départage donc pas ;
- la qualité de synthèse n'est pas mesurée : les notes 4,5, 4,2 et 4,0 sont des estimations saisies dans le code, à remplacer par votre propre écoute.

La seconde partie estime le coût mensuel d'un scénario donné — un service client téléphonique, avec trois heures d'appels par jour, vingt-deux jours par mois et huit cents caractères par minute — pour chaque combinaison de moteurs. Sur ces hypothèses, la combinaison la moins chère est faster-whisper + Kokoro à 7,92 $ par mois — à égalité avec faster-whisper + Chatterbox, les deux modèles locaux ayant le même prix unitaire à la minute — contre 71,28 $ pour Whisper API + OpenAI TTS. Le carnet fournit ensuite un arbre de décision (budget, qualité, temps réel, hors-ligne, émotions, clonage de voix, grande échelle) et quatre exercices : évaluer la précision de la transcription sur ses propres données, estimer le coût d'un cas d'usage réel, calculer un point mort, analyser le rapport coût-qualité.

Prérequis annoncés par le carnet : GPU NVIDIA avec au moins 12 Go de VRAM, `OPENAI_API_KEY` dans `GenAI/.env`, et `pip install faster-whisper chatterbox-tts kokoro soundfile matplotlib`.

### Orchestrer un pipeline (carnet 2)

Le carnet définit un cadre de pipeline dont chaque étape — transcription, modèle de langage, synthèse — est un service interchangeable, chronométré et remplaçable. Trois pipelines sont exécutés : voix, texte, réponse, voix ; traduction du français vers l'anglais ; génération d'un podcast à plusieurs voix.

Dans l'exécution enregistrée, les trois aboutissent. Le temps de chaque étape est affiché, et la durée d'un pipeline est la somme de ses étapes : dans le premier pipeline, la transcription occupe l'essentiel du temps ; dans le troisième, c'est la synthèse multi-voix. C'est l'enseignement central du carnet : une chaîne de services se pilote en mesurant ses étapes, pas seulement son total.

Le carnet présente ensuite les patterns de fiabilité — nouvelle tentative avec délai exponentiel, repli sur un service local, disjoncteur, file des erreurs non récupérables — et laisse quatre exercices : un pipeline de traduction bidirectionnel, l'évaluation d'un podcast multi-voix, un pipeline robuste qui bascule sur un service de repli, le profilage de la fiabilité d'un enchaînement.

Prérequis annoncés par le carnet : carnet 1 recommandé, GPU NVIDIA avec au moins 14 Go de VRAM, `OPENAI_API_KEY`, et `pip install faster-whisper openai soundfile kokoro`.

### Parler en temps réel (carnet 3)

Le carnet ouvre une session WebSocket avec l'API Realtime d'OpenAI : il configure la session (voix, détection d'activité vocale, outils appelables par le modèle), envoie un événement de conversation, puis lit les événements audio et texte en flux.

État à connaître avant de l'ouvrir : dans l'exécution enregistrée, la session n'a pas démarré. Le serveur a refusé l'initialisation avec le code `beta_api_shape_disabled`, en indiquant que l'API Realtime bêta n'est plus prise en charge et qu'il faut utiliser `v1/realtime`. Le carnet documente ce refus au lieu de publier des chiffres : aucune latence de session n'y est mesurée. Ce que l'exécution établit malgré tout : la bibliothèque `websockets` fonctionne, la clé est acceptée et le message de session est bien formé, puisque le serveur le lit avant de répondre. La migration vers l'API générale est nommée comme la prochaine étape du carnet.

La partie coût ne dépend pas de la session : elle calcule, à partir de tarifs publiés, le coût mensuel de trois architectures pour trois volumes d'usage — par exemple, pour dix minutes par jour, 2,70 $ par mois pour un pipeline, 90,00 $ pour l'API Realtime et 0,30 $ pour un tout-local. C'est un calcul, pas une mesure. Trois exercices sont proposés : un convertisseur de format audio, une architecture hybride cloud-local, un assistant vocal avec appel d'outils.

Prérequis annoncés par le carnet : pas de GPU, `OPENAI_API_KEY`, et `pip install websockets openai`.

### Synthétiser en streaming (carnet 4)

Un assistant vocal qui attend la fin d'une phrase pour parler donne l'impression de ne rien faire. Le carnet rend cette attente mesurable, localement, avec un moteur de synthèse compact : Kokoro-82M exécuté par ONNX Runtime et piloté par pipecat, le framework d'orchestration vocale. Trois démonstrations suivent le même fil : le texte court en une passe, le même texte en streaming, puis le service `KokoroTTSService` de pipecat sur le même texte.

Deux grandeurs sont mesurées : le facteur temps réel, c'est-à-dire les secondes de calcul pour une seconde d'audio produite, et le temps avant le premier son.

- En une passe, le facteur temps réel est inférieur à 1 : le moteur calcule plus vite que la lecture.
- Sur le texte court, le streaming ne gagne rien : le texte tient dans un seul lot de phonèmes, le premier son arrive à la fin de la synthèse.
- Sur un texte long, le premier son arrive bien avant la fin de la synthèse : c'est là que le streaming paie.
- À travers pipecat, le temps avant le premier son reste du même ordre que celui du moteur brut : le service délègue au même moteur, et l'écart constaté tient au bruit de mesure du CPU.

Les rendus audio des trois démonstrations sont enregistrés avec le carnet, dans son dossier `audio/` : ils s'écoutent, ils ne se lisent pas. Le carnet discute enfin les compromis — voix plus naturelle en anglais, français porté par espeak-ng avec un accent plus marqué, tout en local sans clé d'API, et bénéfice du streaming réservé aux réponses longues.

Prérequis annoncés par le carnet : CPU seul, pas de GPU, et le kernel `pipecat-kokoro`.

### Exposer des outils d'agent (carnet 5)

Le carnet écrit un serveur MCP avec FastMCP — le fichier [serveur_mcp_audio.py](serveur_mcp_audio.py), livré à côté des carnets — qui expose trois outils : `transcrire_audio` (faster-whisper), `synthetiser_voix` (Kokoro ONNX) et `analyser_audio` (soundfile et numpy). Il l'interroge depuis un client réel : initialisation, liste des outils, appel d'outil avec confrontation à une référence. Puis il laisse un modèle de langage choisir l'outil à partir d'une consigne en langue naturelle.

Trois mesures, chacune avec sa limite :

- le coût de l'aller-retour, mesuré sur l'outil le moins coûteux : le transport MCP pèse plus que le calcul de l'outil ;
- le même moteur de transcription appelé directement puis par l'outil donne des temps du même ordre : l'écart observé est une variation du moteur, pas un coût du protocole ;
- le choix d'outil par le modèle : il choisit le bon outil sur les quatorze consignes de l'essai. L'intervalle de confiance se déduit de ce nombre d'essais, qui reste un paramètre du carnet ; quatorze essais ne prouvent pas un taux parfait.

Le temps de bout en bout est très supérieur au temps de l'outil : à cette échelle, c'est le modèle de langage qui domine le temps, pas le moteur audio — d'où l'intérêt de mesurer les deux séparément. Le carnet termine par trois exercices : un routeur qui associe une consigne à un outil, un calcul de taux de bon choix avec son intervalle de confiance, et un enchaînement de deux outils qui transcrit puis résume un audio.

Prérequis annoncés par le carnet : les carnets [01-4](../01-Foundation/Audio-01-4-STT-Local-GPU-Python.ipynb) et [01-5](../01-Foundation/Audio-01-5-TTS-Local-ONNX-Python.ipynb) — les moteurs sont réutilisés, pas réécrits — un moteur de chat compatible OpenAI avec appel d'outils (le carnet utilise le vLLM local du cluster, avec la variable `VLLM_API_KEY` dans `GenAI/.env`), aucun GPU, et `pip install mcp faster-whisper kokoro-onnx openai`.

## Installation

Les carnets utilisent l'environnement de la série Audio, et chacun rappelle dans son en-tête les paquets dont il a besoin.

- **Clés** : `OPENAI_API_KEY` pour les carnets 1, 2 et 3 ; `VLLM_API_KEY` pour le carnet 5 quand le modèle de langage est servi par le vLLM local. Ces variables vivent dans `GenAI/.env`, qui n'est jamais committé ; [`.env.example`](../../.env.example) sert de modèle pour le constituer.
- **Dépendances** : [`requirements.txt`](../../requirements.txt) pose la base, puis [`requirements-audio.txt`](../../requirements-audio.txt) ajoute le traitement audio, faster-whisper et `websockets`. Les moteurs de synthèse (`kokoro`, `chatterbox-tts`) et le framework pipecat s'installent séparément : les commandes exactes figurent dans l'en-tête de chaque carnet et sont rappelées dans « Approfondissements ».
- **Matériel** : un GPU NVIDIA est annoncé pour les carnets 1 et 2 ; les carnets 3, 4 et 5 tournent sur un CPU.

Pour préparer une machine complète — environnement Python, services Docker, endpoints — voir le module [00-GenAI-Environment](../../00-GenAI-Environment/README.md). Pour un inventaire à jour des carnets, consultez le [catalogue du dépôt](../../../../COURSE_CATALOG.generated.md).

## Pour aller plus loin

- [Audio-02-05-Multi-Model-TTS-Gateway-Python](../02-Advanced/Audio-02-05-Multi-Model-TTS-Gateway-Python.ipynb) expose plusieurs moteurs de synthèse derrière une même interface : la même logique que le carnet 5, appliquée au seul TTS.
- [Audio-04-01-Educational-Audio-Content-Python](../04-Applications/Audio-04-01-Educational-Audio-Content-Python.ipynb) produit du contenu éducatif audio de façon automatisée.
- La section « Recette : construire un podcast automatisé » du [README de la série](../README.md) assemble les briques de la série en un podcast complet.
- Le carnet [03-3](Audio-03-3-Realtime-Voice-API-Python.ipynb) nomme sa propre suite : la session temps réel est à porter vers l'API générale `v1/realtime`, et la structure du code à adapter aux événements de cette API.

## Ressources

- [README de la série Audio](../README.md) — fil rouge, prérequis de la série, FAQ des pannes fréquentes.
- [Guide de l'API OpenAI Realtime](https://platform.openai.com/docs/api-reference/realtime) — documentation de l'API vers laquelle le carnet 3 doit migrer.
- [pipecat - framework d'agents vocaux temps réel](https://docs.pipecat.ai/)
- [Kokoro ONNX - modèle et voix](https://github.com/thewh1teagle/kokoro-onnx)

### Interpréter les mesures sans sur-vendre le résultat

Le carnet 1 ne départage pas les deux moteurs de transcription sur l'extrait de test : leur WER est nul, et trois passages ne suffisent pas à généraliser. Les notes de qualité de synthèse sont saisies dans le code, pas issues d'une écoute; remplacez-les par une évaluation à l'aveugle avant de choisir une voix. Dans le carnet 2, la transcription occupe 56,55 s sur 61,77 s pour la réponse complète, tandis que la synthèse multi-voix domine le pipeline podcast (12,84 s sur 16,16 s). Le carnet 3 n'a pas mesuré de session vocale : le serveur a refusé la variante bêta. Le carnet 4 montre enfin que le streaming n'avance le premier son que si le texte produit plusieurs fragments. Ces mesures décrivent les sorties enregistrées, non des garanties de performance sur une autre machine.
