# 00-GenAI-Environment - Setup et Configuration

<!-- CATALOG-STATUS
series: GenAI-00-GenAI-Environment
pedagogical_count: 7
breakdown: 00-GenAI-Environment=7
maturity: BETA=7
-->

[← GenAI](../README.md) | [↑ ..](../README.md) | [→ Image](../Image/README.md)

Ce module configure l'environnement technique avant toute exploration GenAI. Les notebooks couvrent le setup Python, la gestion des conteneurs Docker (ComfyUI, Ollama, Jupyter, Redis, PostgreSQL), la configuration des endpoints API, et un test complet de validation.

## Objectifs d'apprentissage

À l'issue de ce module, vous serez capable de :

1. **Configurer** un environnement Python complet pour le développement GenAI (dépendances, variables d'environnement, services Docker)
2. **Gérer** des services Docker conteneurisés (ComfyUI, modèles de langue) avec démarrage, arrêt et monitoring
3. **Paramétrer** les endpoints API pour les services IA (OpenAI, Anthropic, OpenRouter, services locaux)
4. **Valider** que chaque composant fonctionne correctement via les scripts de diagnostic
5. **Déployer** localement l'infrastructure GenAI complète sur un poste de travail

## Comment lire ce README

Ce module se lit à plusieurs vitesses, et le choix vous appartient.

- **Vous voulez savoir si votre poste est prêt** : les carnets 00-1 puis 00-4 suffisent. Le premier pose l'environnement, le second passe chaque composant au diagnostic.
- **Vous montez l'infrastructure complète** : suivez le parcours principal dans l'ordre, du premier carnet au dernier. Chacun suppose le précédent exécuté.
- **Vous cherchez une réponse précise** : la FAQ en fin de page couvre les pannes les plus fréquentes — clé manquante, Docker muet, validation en échec, API cloud contre services locaux, exécution sans Docker.

Le principe général — les vitesses de lecture et comment les reconnaître dans un README de série — est exposé dans [Choisir sa vitesse de lecture](../../../README.md#choisir-sa-vitesse-de-lecture).

### Du premier appel à une séance entière

La configuration est prête pour votre exercice quand vous pouvez expliquer quel programme va traiter une demande, avec quel modèle, et où retrouver le résultat. Commencez par un appel court. Dans [le carnet de validation](GenAIEnv-00-4-Environment-Validation-Python.ipynb), distinguez une authentification refusée, un intermédiaire incapable de joindre son service et une adresse pour laquelle rien n’est disponible. Un essai réussi depuis le terminal renseigne sur ce terminal. Reprenez-le dans le noyau du carnet qui devra utiliser le service.

Pour un atelier collectif, cette vérification est nécessaire à chaque poste, mais la question devient ensuite commune. Si tous les groupes lancent leur génération en même temps, où iront les calculs et qui pourra les terminer ? Les derniers carnets vous placent du côté de la personne qui prépare les ressources.

## Parcours principal

| # | Notebook | Ce qu'on y apprend |
|---|----------|--------------------|
| 1 | [GenAIEnv-00-1-Environment-Setup-Python](GenAIEnv-00-1-Environment-Setup-Python.ipynb) | Poser l'environnement Python, le fichier `.env` et les variables que tous les autres carnets consomment |
| 2 | [GenAIEnv-00-2-Docker-Services-Management-Python](GenAIEnv-00-2-Docker-Services-Management-Python.ipynb) | Démarrer, arrêter et surveiller les conteneurs — ComfyUI, Ollama, Jupyter, Redis, PostgreSQL — et lire leur état |
| 3 | [GenAIEnv-00-3-API-Endpoints-Configuration-Python](GenAIEnv-00-3-API-Endpoints-Configuration-Python.ipynb) | Renseigner et tester les endpoints des fournisseurs : OpenAI, Anthropic, OpenRouter et les services locaux |
| 4 | [GenAIEnv-00-4-Environment-Validation-Python](GenAIEnv-00-4-Environment-Validation-Python.ipynb) | Passer chaque composant au diagnostic et interpréter un échec : 401, 502, service absent |
| 5 | [GenAIEnv-00-5-ComfyUI-Local-Test-Python](GenAIEnv-00-5-ComfyUI-Local-Test-Python.ipynb) | Vérifier que le service ComfyUI local répond, et ce qu'un silence côté serveur signifie |
| 6 | [GenAIEnv-00-6-Local-Docker-Deployment-Python](GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb) | Déployer l'infrastructure GenAI complète sur un poste de travail, GPU compris |
| 7 | [GenAIEnv-00-7-Terminal-Long-Runs-Python](GenAIEnv-00-7-Terminal-Long-Runs-Python.ipynb) | Tenir un job long dans tmux et joindre une machine distante par tunnel SSH sans le perdre au délog |
| 8 | [GenAIEnv-00-8-Admission-et-charge-partagee-Python](GenAIEnv-00-8-Admission-et-charge-partagee-Python.ipynb) | Admettre ou refuser un job sur un poste partagé : la charge de commit de l'hôte, la marge qui reste, et la trace du refus |
| 9 | [GenAIEnv-00-9-File-de-reservation-et-equite-Python](GenAIEnv-00-9-File-de-reservation-et-equite-Python.ipynb) | Partager une carte GPU entre plusieurs agents : l'ordre de service de la file, le verdict de la porte et le routage vers une autre machine |
| 10 | [GenAIEnv-00-10-Job-et-observabilite-Python](GenAIEnv-00-10-Job-et-observabilite-Python.ipynb) | Lancer un job sous les plafonds du lanceur et lire ce qu'il laisse : verdict d'admission, journal, code de retour |

Trois carnets de la série couvrent le **partage d'une carte GPU entre plusieurs agents** : le carnet 00-8 pose la porte d'admission, le carnet 00-9 la file de réservation, le carnet 00-10 le lancement et son observabilité. Ils ne sont pas nécessaires à des essais individuels hors régie partagée, mais ils sont le mode d'emploi de la régie : la porte, la file, puis la trace.

## Approfondissements

Aucun carnet de ce module ne porte de palier lettré : toutes les entrées du parcours principal sont des numéros nus, et cette table les couvre toutes. Ce qui vient en plus du parcours tient en deux fiches d'appui, à ouvrir au moment où elles servent plutôt qu'en lecture suivie :

| Document | Ce qu'il ajoute |
|----------|-----------------|
| [QUICKSTART.md](QUICKSTART.md) | La configuration en mode distant, quand les services sont hébergés et qu'aucun GPU local n'est nécessaire |
| [SWITCH_COMMANDS.md](SWITCH_COMMANDS.md) | Les commandes de bascule entre configurations de services, avec l'état attendu de chacun |

Le module porte enfin deux outils d'exploitation, que les carnets de ce dossier n'invoquent pas : `validate_auth.py` contrôle le jeton d'accès ComfyUI auprès du service, et `param_guard.py` consulte la matrice mesurée `param_matrix.json` pour signaler les paramètres qu'un modèle refuse ou ignore, au lieu de laisser passer un 400 ou un silence.

### Pourquoi une machine joignable peut-elle refuser un travail ?

[L’admission](GenAIEnv-00-8-Admission-et-charge-partagee-Python.ipynb) confronte la demande à la charge mémoire engagée sur l’hôte et à la marge disponible au moment du contrôle. Rejouez les cas juste en dessous, au seuil et juste au-dessus. [La réservation](GenAIEnv-00-9-File-de-reservation-et-equite-Python.ipynb) ajoute la dimension du temps. La tête de file, la détention d’un créneau et la possibilité d’exécuter ailleurs sont trois renseignements différents.

Dans [le suivi d’un travail](GenAIEnv-00-10-Job-et-observabilite-Python.ipynb), un refus avant la création du processus enfant donne le code 5. Le second scénario lance le processus, récupère sa trace et se termine avec le code 0. Retrouvez ensuite l’occupation mesurée et comparez-la à l’état déclaré. À la fin de la séance, chaque groupe devrait pouvoir relier sa demande à un calcul observé et au fichier produit. Ces exercices permettent de raisonner sur les cas documentés sans lancer collectivement une charge réelle.

## Prérequis & environnement

| Besoin | Détail |
|--------|--------|
| Python | 3.10+ avec dépendances (`pip install -r requirements.txt`) |
| Docker Desktop | v29.5+ recommandé pour les notebooks GPU |
| Clés API | `.env` dans `GenAI/` : `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `COMFYUI_API_TOKEN` |
| GPU | Optionnel pour ce module, requis pour les sous-domaines Image/Audio/Video |

## FAQ

### Les notebooks échouent avec "OPENAI_API_KEY not found" ou variable manquante

Le notebook [GenAIEnv-00-1-Environment-Setup-Python](GenAIEnv-00-1-Environment-Setup-Python.ipynb) configure les variables d'environnement, mais il faut les créer au préalable dans le fichier `.env` du répertoire `GenAI/` :

```bash
# Template .env (voir .env.example pour la liste complète)
OPENAI_API_KEY=sk-...
ANTHROPIC_API_KEY=sk-ant-...
OPENROUTER_API_KEY=sk-or-v1-...
COMFYUI_API_TOKEN=...
# COMFYUI_AUTH_TOKEN est un alias synchronisé : même valeur que COMFYUI_API_TOKEN.
```

Points fréquents :

- Le fichier `.env` doit être dans `MyIA.AI.Notebooks/GenAI/`, pas dans le sous-répertoire `00-GenAI-Environment/`.
- `OPENAI_API_KEY` et `OPENROUTER_API_KEY` sont deux clés différentes. OpenAI pour les modeaux OpenAI directs, OpenRouter pour l'accès multi-fournisseurs.
- Le script de validation (`python scripts/genai-stack/genai.py validate --full`) détecte les clés manquantes avant l'exécution.

### Docker Desktop ne démarre pas ou les conteneurs échouent

Les notebooks [00-2](GenAIEnv-00-2-Docker-Services-Management-Python.ipynb) et [00-6](GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb) requièrent Docker Desktop (v29.5.2+ recommandé). Si erreur :

```bash
# Vérifier Docker
docker --version
docker compose version

# Vérifier que Docker Desktop est actif
docker ps
# Si erreur "Cannot connect to the Docker daemon", lancer Docker Desktop

# Vérifier les ressources GPU (si applicable)
nvidia-smi
docker run --gpus all nvidia/cuda:12.4.0-base-ubuntu22.04 nvidia-smi
```

Pour les services ComfyUI (notebooks [00-5](GenAIEnv-00-5-ComfyUI-Local-Test-Python.ipynb)), le conteneur doit avoir accès au GPU. Sur Windows : Docker Desktop > Settings > Resources > cocher "Enable GPU". Sur Linux : installer `nvidia-container-toolkit`.

### Le script de validation échoue sur certains services

Le notebook [GenAIEnv-00-4-Environment-Validation-Python](GenAIEnv-00-4-Environment-Validation-Python.ipynb) teste chaque service individuellement. Si certains échouent :

- **ComfyUI (401/502)** : le bearer token dans `.env` peut drift par rapport au token réel du conteneur. Récupérer le token actuel : `docker exec <container> cat login/PASSWORD` et mettre à jour `.env`.
- **vLLM/Z-Image** : le service peut être DOWN si le GPU est insuffisant (16 GB VRAM minimum). Ce n'est pas bloquant pour les autres notebooks.
- **Reverse proxies (IIS)** : certains proxies (whisper, tts) peuvent retourner 404. Les endpoints directs fonctionnent (ports 8190+).

Le script `genai.py docker status` montre l'état de chaque conteneur. Les services non critiques (vLLM, reverse proxies) peuvent être ignorés pour les notebooks de base.

### Quelle différence entre les endpoints API et les services Docker ?

| Approche | Notebooks | Avantage | Inconvénient |
|----------|-----------|----------|--------------|
| **API cloud** (OpenAI, Anthropic) | [00-3](GenAIEnv-00-3-API-Endpoints-Configuration-Python.ipynb) | Aucun setup local | Coût par appel |
| **Docker local** (ComfyUI, Forge, Z-Image) | [00-5](GenAIEnv-00-5-ComfyUI-Local-Test-Python.ipynb), [00-6](GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb) | Gratuit, contrôle total | GPU requise, setup lourd |
| **OpenRouter** | [00-3](GenAIEnv-00-3-API-Endpoints-Configuration-Python.ipynb) | Multi-modèles, une clé | Dépend d'OpenRouter |

Les notebooks GenAI utilisent un mélange : APIs cloud pour les modeaux de langage (GPT, Claude), Docker local pour les modeaux d'image/audio (ComfyUI, Whisper). Le notebook [00-1](GenAIEnv-00-1-Environment-Setup-Python.ipynb) configure les deux.

### Peut-on exécuter les notebooks GenAI sans Docker ?

Partiellement. Les notebooks qui utilisent uniquement des APIs cloud (OpenAI, Anthropic, OpenRouter) fonctionnent sans Docker. C'est le cas de la plupart des notebooks Texte, PostTraining et FineTuning. En revanche :

- **Image** (ComfyUI, Qwen) : Docker requis
- **Audio** (Whisper, Kokoro, MusicGen) : Docker requis
- **Video** (ComfyUI Video) : Docker requis
- **SemanticKernel** : API cloud uniquement, Docker non requis

Le notebook [00-6](GenAIEnv-00-6-Local-Docker-Deployment-Python.ipynb) détaille le déploiement Docker complet. Si vous n'avez pas de GPU, utiliser Google Colab pour les notebooks GPU-intensifs.

## Utilisation

1. Configurer l'environnement selon 00-GenAI-Environment
2. Exécuter les notebooks dans l'ordre numérique
3. Vérifier les outputs dans /outputs/
