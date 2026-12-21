---
pagetitle: "GenAI - Écosystème IA Générative"
---

# IA générative — modèles, médias et agents

Cette série présente les modèles qui produisent du texte, des images, de la parole, de la musique et de la vidéo, puis les applications qui les relient à des documents et à des outils. Vous apprendrez à comparer leurs sorties, à orchestrer des agents et à déployer une application dont vous pouvez tester le comportement. Les parcours Image, Audio et Video vont des fondations aux pipelines de production. Image ajoute un volet historique et Audio deux volets sur la diffusion. Les décomptes par sous-domaine et la maturité de chaque notebook se lisent dans le marqueur `CATALOG-STATUS` en fin de fichier (source autoritative régénérée chaque nuit par `catalog-cron.yml` à 03:37 UTC sur `main`).

<a id="hook--pourquoi-cette-série"></a>

## Pourquoi associer plusieurs modèles dans une application ?

Pour préparer une leçon, on peut produire une illustration avec gpt-image-1, transcrire un podcast avec Whisper, composer un accompagnement avec MusicGen et confier l’enchaînement à un agent. Cette chaîne de production, représentative des usages apparus en 2024–2026, oblige à comprendre les limites de chaque modèle, à comparer les solutions ouvertes et les services cloud et à choisir ce qui s’exécute en local ou par API.

## À qui s'adresse cette série

Étudiants en IA, développeurs full-stack souhaitant monter en compétence sur les modèles génératifs multi-modaux, enseignants cherchant un parcours structuré clé-en-main (Docker Compose, credentials préconfigurés, notebooks balisés), et ingénieurs R&D explorant l'orchestration d'agents LLM en production. Prérequis : Python intermédiaire, containers Docker de base, et une familiarité avec les API REST.

## Objectifs d'apprentissage

À l'issue du parcours, vous êtes capable de :

- **Sélectionner le bon modèle** pour une tâche donnée — connaître les forces/faiblesses des modèles cloud (gpt-image-1, GPT, Whisper, Sora) face aux modèles open-source locaux (FLUX, SD 3.5, Qwen-Image, Whisper-local, MusicGen, HunyuanVideo) et arbitrer sur coût / qualité / souveraineté des données.
- **Combiner les modalités** dans des pipelines cohérents — texte vers image, image vers vidéo, audio vers texte vers audio, sans casser la chaîne d'inférence ni perdre le contexte sémantique.
- **Orchestrer des agents** via Semantic Kernel (plugins, agents, filtres, vector stores, processus multi-étapes) en Python et en C#/.NET Interactive.
- **Industrialiser une application GenAI** avec authentification ComfyUI, graceful degradation cloud/local, tests E2E Playwright sur Open WebUI, et intégration MCP.
- **Développer avec des agents IA** (Claude Code, Roo Code) en mode "vibe coding" — formuler les besoins, itérer sur les diffs, automatiser les workflows de développement.
- **Évaluer la qualité** des sorties générées — métriques objectives (FID, WER, BLEU), validation subjective structurée, comparaison de pipelines.

## Comment lire ce README — choisir un projet et son mode de vérification

### Construire un assistant qui cite ses sources

Commencez par [Texte](Texte/README.md) et posez une question dont vous connaissez la réponse et la source. Avec la [recherche documentaire augmentée](RAG-et-Memoire-Semantique/README.md), conservez la question, les passages retrouvés et la réponse. Si une date est fausse, ouvrez d’abord les passages. Une date absente de la sélection invite à reprendre la recherche. Une date présente et mal reprise invite à étudier la génération.

[Open WebUI](Plateformes-Conversationnelles/Open-WebUI/README.md) est une application web de conversation qui donne accès à des modèles locaux ou distants. Elle gère ses comptes, ses groupes, ses bases documentaires et ses outils. Le [tour de la plateforme](Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md) suit une conversation depuis le choix du modèle jusqu’au partage et à l’administration. Les [tests Playwright](Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/README.md) permettent ensuite de vérifier ce qu’un autre compte peut ouvrir. Pour intégrer le dialogue à un site WordPress, suivez le parcours [AI Engine](Plateformes-Conversationnelles/AI-Engine-WordPress/README.md).

### Produire un média et en contrôler les transformations

Pour une courte leçon illustrée, gardez le texte de départ, une prononciation difficile et un schéma de référence. Dans [Audio](Audio/README.md), confrontez la narration à sa transcription et réécoutez le passage litigieux. Dans [Image](Image/README.md), vérifiez les relations spatiales du schéma. Avec [Video](Video/README.md), vérifiez encore que le bon élément apparaît au moment où la voix le nomme. Le [rendu neuronal en 3D](3D/README.md) pose une autre question mesurable, celle de la qualité d’une vue laissée hors de l’apprentissage.

### Confier une action à un agent

[Semantic Kernel](SemanticKernel/README.md) sert à relier modèle, fonctions et services. [Vibe-Coding](Vibe-Coding/README.md) place cet agent dans un projet de développement où l’on peut relire les changements et rejouer les tests. Dans [Security](Security/README.md), distinguez la capacité du modèle à accomplir la tâche, le droit d’appeler un outil, la surveillance de l’appel et l’effet constaté. Pour un envoi soumis à confirmation, vérifiez à la fois que le brouillon existe avant accord et qu’aucun envoi n’a encore eu lieu.

Une réponse insatisfaisante ne justifie pas à elle seule de réentraîner le modèle. Fixez d’abord des exemples d’évaluation. Les corpus de [sophismes](FallacyDetection/README.md) et [d’humour](HumorDetection/README.md) montrent notamment pourquoi il faut regarder où les annotateurs divergent. Vous pourrez alors comparer une consigne améliorée, une recherche documentaire et une [adaptation des poids](FineTuning/README.md), puis étudier dans [PostTraining](PostTraining/README.md) comment les préférences ou une récompense vérifiable orientent l’apprentissage.

### Préparer une leçon avec les textes, les médias et les outils

Choisissez une leçon dont les explications reposent sur une figure. Pour enseigner le mouvement d’un mécanisme, par exemple, il faut nommer les pièces, indiquer leur position relative et faire coïncider le commentaire avec le moment où elles se déplacent. On peut répartir ce travail entre plusieurs ateliers. Chacun rend un document que l’atelier suivant peut contrôler.

| Production | Parcours | Ce que le groupe suivant doit pouvoir retrouver |
|---|---|---|
| Le texte annoté | [Texte](Texte/README.md) et [recherche documentaire](RAG-et-Memoire-Semantique/README.md) | La page qui justifie chaque affirmation, la légende de la figure et les passages qui donnent le sens des termes. |
| La figure de référence | [Image](Image/README.md) et [tutoriels](tutorials/README.md) | La consigne, les corrections successives et le détail à préserver. Une description accessible indique la relation que le dessin doit faire comprendre. |
| Une vue supplémentaire | [3D](3D/README.md) | Les points de vue disponibles, la pose des caméras et les parties de la scène que la reconstruction extrapole. |
| Le commentaire et le montage | [Audio](Audio/README.md) et [Vidéo](Video/README.md) | La transcription, les temps de parole, les images de début et de fin de l’action, les sous-titres et le résultat après assemblage. |
| La séance interactive | [Plateformes conversationnelles](Plateformes-Conversationnelles/README.md) et [activités](activites/README.md) | Le compte qui peut lire la source, la question posée par l’élève et le comportement de l’assistant si la source manque. |

Les [études de cas](CaseStudies/README.md) permettent d’aborder le même travail à partir de projets déjà écrits. Dans un dialogue entre personnages, le récit peut sembler achevé au lecteur alors que le programme s’arrête simplement parce qu’il a épuisé ses tours. Retrouvez d’abord la décision que le code prend réellement. C’est une bonne préparation à la lecture des traces d’agents.

## Notebooks

| # | Sous-série | README | Charge | Ce qu'on y apprend |
|---|-----------|--------|--------|-----------|
| 1 | 00-GenAI-Environment - Votre point de départ | [README complet](00-GenAI-Environment/README.md) | ~4h | Configuration Docker ComfyUI/Qwen, Whisper, MusicGen, Forge, puis admission et suivi des jobs sur matériel partagé |
| 2 | Image - Générer, éditer et orchestrer des images | [README complet](Image/README.md) | ~6-8h | Construire un générateur de contenu visuel pour l'éducation |
| 3 | Audio - Parler, écouter, composer | [README complet](Audio/README.md) | ~14-16h | Produire un podcast automatique avec voix synthétique + fond musical |
| 4 | Video - Comprendre, générer et produire | [README complet](Video/README.md) | ~14h | Créer une vidéo pédagogique automatisée depuis un script texte |
| 5 | Texte - Maîtriser les LLMs et les APIs OpenAI | [README complet](Texte/README.md) | ~10h | Arc agentique 13-20 + Open WebUI live |
| 6 | SemanticKernel - Orchestration agentique avec Microsoft | [README complet](SemanticKernel/README.md) | ~20h | SDK Python + .NET, MCP, multi-modalité |
| 7 | FineTuning - Adapter un modèle à votre tâche | [README complet](FineTuning/README.md) | (durée libre) | LoRA → QLoRA → SFT → DPO → fusion MoE |
| 8 | PostTraining - La chaîne SOTA du post-entraînement | [README complet](PostTraining/README.md) | (durée libre) | SFT → RLHF → DPO → GRPO → RLVR (DeepSeek-R1) |
| 9 | Vibe-Coding - Développer avec des agents IA | [README complet](Vibe-Coding/README.md) | ~30h | Claude Code + Roo Code + Claw-Systems + Claudish |
| 10 | RAG et Mémoire Sémantique - Le backend de grounding des agents | [README complet](RAG-et-Memoire-Semantique/README.md) | ~6h | Qdrant + embeddings + notebook pratique hors ligne |
| 11 | Plateformes-Conversationnelles - OWUI & AI-Engine | [README catégorie](Plateformes-Conversationnelles/README.md) | ~14h+ | Tour OWUI + Playwright E2E (30+ tests) + AI-Engine WordPress |
| 12 | CaseStudies - Projets étudiants | [README complet](CaseStudies/README.md) | (durée libre) | Barbie/Shrek, recettes, chatbot médical, Fort Boyard |
| 13 | Security - Oversight, contrôle et surface d'attaque des outils | [README complet](Security/README.md) | (durée libre) | Scaling laws d'oversight, interprétabilité du refus, attaques/défenses MCP |
| 14 | 3D - Neural rendering : NeRF et ses limites | [README complet](3D/README.md) | ~3h | NeRF depuis zéro et cinq limites mesurées (Pli 2, Epic #18605), puis splatting, génération de voxels et SIG |
| 15 | FallacyDetection — détection des sophismes | [README complet](FallacyDetection/README.md) | Selon le corpus | Relier la taxonomie des erreurs de raisonnement aux étiquettes disponibles et repérer les catégories absentes. |
| 16 | HumorDetection — reconnaissance de l’humour | [README complet](HumorDetection/README.md) | Selon le corpus | Comparer les jugements des annotateurs avant d’interpréter le score du modèle. |
| 17 | Intégrations .NET | [README complet](Integrations-DotNet/README.md) | Selon le projet | Relier un agent C# à des données et suivre les appels entre services avec Aspire. |

Les [intégrations .NET](Integrations-DotNet/README.md) complètent ces parcours pour les développeurs C#. Les [activités de cours](activites/README.md) permettent de partir d’un travail à rendre et de retrouver les briques nécessaires dans la table.

## Activités de cours

Les activités pédagogiques des cours d'IA — vulgarisation (exploration, contraintes, probabilités, théorie des jeux…) et TP d'IA générative avec leur corrigé — vivent dans [activites/](activites/README.md). Elles étaient auparavant enfouies dans `Vibe-Coding/docs/` et une partie n'existait que sur le Drive (#18223).

## Parcours recommandés

### Découvreur (initiation rapide, ~20h)

Commencez par `00-GenAI-Environment/` pour le setup, puis choisissez une modalité qui vous intéresse : `Image/01-Foundation/` pour le visuel, ou `Audio/01-Foundation/` pour le son. L'objectif est de générer votre premier contenu en moins d'une journée.

### Praticien (maîtrise multi-modale, ~50h)

Couvrez les quatre modalités de base (Image, Audio, Video, Texte) au niveau Foundation, puis approfondissez une ou deux modalités au niveau Advanced. Vous serez capable de combiner texte, image et son dans un projet cohérent.

### Agentiste (full-stack agentic, ~90h)

Ajoutez SemanticKernel pour l'orchestration et Vibe-Coding pour le développement assisté. Vous construirez pipelines multi-modèles autonomes et des agents capables de chaînes de traitement complexes.

### Expert (avec production, ~120h+)

Complétez avec Playwright pour les tests E2E et les notebooks Applications de chaque modalité. Vous maîtrisez le cycle complet : génération, orchestration, tests, déploiement.

## Prérequis

Avant de commencer, vérifiez votre configuration :

### Matériel

- **GPU** : non obligatoire pour les notebooks Texte (API cloud) ; ComfyUI est hébergé sur un serveur RTX 3090 dédié accessible via API. Les notebooks Audio et Video peuvent tourner en CPU pour les démos (latence plus élevée).
- **RAM** : 16 GB minimum (32 GB recommandé pour PostTraining avec LoRA sur petits modèles).
- **Stockage** : 50 GB libres pour les modèles open-source (FLUX, SD 3.5, Qwen-Image, MusicGen).

### Logiciel

- **Python 3.10+** + `pip` + `venv`
- **Docker Desktop** en cours d'exécution (services ComfyUI, Whisper, MusicGen, Forge)
- **Jupyter Lab** ou VSCode avec extension Jupyter
- **Git** pour cloner le dépôt

### Credentials

- `OPENAI_API_KEY` — gpt-image-1, GPT-5, Whisper, TTS (Image, Audio, Texte)
- `ANTHROPIC_API_KEY` — Claude Vision (Video)
- `HUGGINGFACE_TOKEN` — modèles HF open-source (Image, Video)
- `COMFYUI_API_TOKEN` (alias accepté : `COMFYUI_AUTH_TOKEN`) — services locaux ComfyUI (Image local, Video) ; fourni par l'enseignant

Sans `COMFYUI_API_TOKEN`, les notebooks locaux se connectent **sans authentification** (`comfyui_client.py` l'affiche) et reçoivent 401 si le service en exige une. La génération cloud (`OPENAI_API_KEY`) est portée par des notebooks distincts de la série — il n'y a pas de bascule automatique local→cloud dans un même notebook.

## Limitations connues

### Coûts API attendus

Pour préparer une séance, relevez le modèle choisi dans la configuration, les tarifs du fournisseur et le nombre d’essais prévus. À titre de repère historique, l’ancien budget de 5 à 15 dollars utilisait notamment des hypothèses de 0,15 $ et 2,50 $ par million de jetons d’entrée pour GPT-4o-mini et GPT-4o. Il faut recalculer la dépense avec les sorties, les images, les reprises et les appels d’outils du parcours choisi. Une exécution locale mobilise aussi du matériel et du temps de calcul.

### GPU non disponible localement

Si vous n'avez pas de GPU local, certains carnets Image et Video peuvent appeler ComfyUI distant ; d’autres utilisent une API cloud, le CPU ou un GPU local selon l’exercice. Les notebooks Audio (MusicGen, Demucs) peuvent nécessiter un GPU pour les modèles >1B paramètres ; le mode CPU et ses limites sont précisés dans les carnets qui le proposent.

### Parallelisation avec d'autres séries

Chaque sous-domaine (Image, Audio, Video, Texte, SemanticKernel) est indépendant. Le parcours recommandé est de commencer par **Texte** (nécessaire pour comprendre les prompts utilisés partout) puis de choisir un sous-domaine selon votre projet.

### Erreurs fréquentes

- **ComfyUI 401 Unauthorized** : vérifier `COMFYUI_API_TOKEN` dans `.env` (token fourni par l'enseignant). Sans token, le notebook se connecte sans authentification et le service refuse — ce n'est pas un secret mal configuré.
- **Docker services ne démarrent pas** : `python scripts/genai-stack/genai.py docker status` puis `genai.py docker start`. Détails : [docs/genai/genai-services.md](../../docs/genai/genai-services.md).

## Concepts clés

| Concept | Description | Série principale |
|---------|-------------|-----------------|
| **Latent space** | Espace compressé où le modèle "pense" — toute génération commence ici | Image, Video |
| **Diffusion** | Processus itératif : bruit → image/audio/vidéo en N étapes | Image, Video, Audio |
| **VAE / VAE-Decoder** | Encodeur/décodeur entre pixel space et latent space | Image |
| **CFG (Classifier-Free Guidance)** | Paramètre contrôlant la fidélité au prompt vs liberté créatrice | Image |
| **LoRA / QLoRA** | Adaptateurs légers pour spécialiser un modèle sans ré-entraîner tout le poids | FineTuning |
| **DPO / RLHF** | Alignement des modèles sur les préférences humaines | PostTraining |
| **RAG** | Retrieval-Augmented Generation : injecter des documents externes dans le contexte LLM | Texte, RAG et Mémoire Sémantique |
| **Grounding / Mémoire sémantique** | Ancrer un agent dans un corpus indexé (conversations, code) pour éviter l'hallucination hors-contexte | RAG et Mémoire Sémantique |
| **Base vectorielle (Qdrant / HNSW)** | Stocker des embeddings et rechercher les plus proches voisins approchés à grande échelle | RAG et Mémoire Sémantique |
| **Quantization (TurboQuant)** | Comprimer les vecteurs (4 bits) pour réduire l'empreinte mémoire en mesurant l’effet sur le rappel | RAG et Mémoire Sémantique |
| **Function Calling** | Le LLM appelle vos fonctions — passerelle vers les outils et APIs | Texte |
| **Structured Outputs** | Forcer le LLM à respecter un schéma JSON précis | Texte |
| **SFT / GRPO / RLVR** | Post-training : Supervised Fine-Tuning, Group Relative Policy Optimization, RL with Verifiable Rewards | PostTraining |
| **Semantic Kernel** | SDK d'orchestration : plugins, agents, filtres, processus | SemanticKernel |
| **MCP (Model Context Protocol)** | Standard de connexion outils-modèles — le LLM découvre vos outils dynamiquement | SemanticKernel |
| **Whisper / STT** | Speech-to-Text : transcrire l'audio en texte avec timestamps | Audio |
| **TTS** | Text-to-Speech : synthétiser la voix depuis un texte | Audio |
| **ComfyUI** | Interface visuelle pour chaîner les modèles génératifs en workflows | Image, Video |
| **Playwright** | Framework de test E2E pour applications web GenAI | Playwright-OWUI |

## Contenu détaillé

### Structure des sous-domaines

```text
GenAI/
├── 00-GenAI-Environment/    # Setup et configuration
├── Image/                   # Génération d'images
├── Audio/                   # Speech, TTS, musique, séparation
├── Video/                   # Génération et compréhension vidéo
├── Texte/                   # LLMs et génération de texte
├── SemanticKernel/          # Microsoft Semantic Kernel
├── FineTuning/              # Fine-tuning de modèles : LoRA/QLoRA/SFT/DPO
├── PostTraining/            # Post-training SOTA : SFT/RLHF/DPO/GRPO/RLVR
├── HumorDetection/          # Typologie de l’humour et accord entre annotateurs
├── CaseStudies/             # Études de cas étudiants GenAI (4 projets agentiques)
├── FallacyDetection/        # Taxonomie + datasets + couverture cross-notebooks fallacy
├── Integrations-DotNet/     # Aspire, CSharpRepl, CopilotSDK, Orleans, Scrutor et accès aux données
├── Plateformes-Conversationnelles/  # Interfaces GenAI conversationnelles (nommées par fonction)
│   ├── Open-WebUI/          # Tour guidé plateforme + série QA Playwright (30+ tests)
│   └── AI-Engine-WordPress/ # WordPress comme surface GenAI (Copilot, RAG, serveur MCP)
├── Vibe-Coding/             # Tutoriels Claude Code et Roo Code
└── RAG-et-Memoire-Semantique/  # Mémoire sémantique : Qdrant, embeddings, grounding (SDDD)
```

> **Note d'arborescence** : le hub [`Integrations-DotNet/`](Integrations-DotNet/) est le point de chute canonique des bindings .NET GenAI de la série *The Unexpected AI Stack: C#/.NET*. Créé par [PR #14431](https://github.com/jsboige/CoursIA/pull/14431) ([#13581](https://github.com/jsboige/CoursIA/issues/13581) T2), il regroupe Aspire (série pédagogique majeure), CSharpRepl, Orleans, Copilot SDK et Scrutor — et le binding **EF Core**, mono-carnet sans projet compagnon, à sa racine (absorbé, cf [`Integrations-DotNet/README.md`](Integrations-DotNet/README.md)). La provenance des réalisations étudiantes EPF est portée par la section « Généalogie » de [`CaseStudies/README.md`](CaseStudies/README.md).

### 00-GenAI-Environment - Votre point de départ

Avant de générer la moindre image ou le moindre son, il faut configurer l'environnement : clés API, services Docker, et validation que tout fonctionne. Ces carnets permettent de choisir et vérifier la configuration nécessaire à chaque parcours. Ils couvrent le setup Python, la gestion des conteneurs Docker (ComfyUI, Whisper, MusicGen), la configuration des endpoints API, et un test complet de validation. Les carnets 00-7 à 00-10 couvrent les jobs longs, l’admission, la réservation et l’observation des exécutions.

### Image - Générer, éditer et orchestrer des images

On commence par les fondamentaux : appeler gpt-image-1 et GPT-5 pour générer des images depuis un prompt texte, puis manipuler ces images avec PIL et OpenCV. Le niveau avancé introduit les modèles open-source hébergés localement (Qwen Image Edit pour l'édition, FLUX pour la qualité, Stable Diffusion 3.5 pour la production, Z-Image/Lumina pour l'expérimental). En orchestration, on compare les modèles entre eux et on enchaîne les workflows. Les applications métier montrent comment intégrer tout cela dans des cas réels : contenu éducatif, workflows créatifs, motifs décoratifs.

### Audio - Parler, écouter, composer

Cette série couvre le spectre complet de l'audio IA : reconnaissance vocale (Whisper V3, OpenAI API), synthèse vocale (Kokoro, OpenAI TTS, Chatterbox), clonage de voix (XTTS v2), génération musicale (MusicGen, YuE), séparation de sources (Demucs), et pipelines complets (podcast automatique, transcription batch, synchronisation audio-vidéo). Le détail de chaque niveau et les services utilisés se trouve dans le [README Audio](Audio/README.md).

### Video - Comprendre, générer et produire

La vidéo est la modalité la plus exigeante en ressources mais aussi la plus spectaculaire. On commence par comprendre des vidéos existantes (GPT-5, Qwen-VL), puis on génère (HunyuanVideo, Wan, Sora, et LTX-2 pour la génération **audiovisuelle jointe** — image et son synchronisés dans un même passage de diffusion). Les notebooks d'orchestration combinent compréhension et génération dans des workflows de production vidéo. La série couvre aussi la super-résolution des images (Real-ESRGAN) et la synchronisation audio-vidéo.

### 3D — apprendre une scène à partir de ses vues

Dans [NeRF](3D/Gen3D-01-NeRF-Depuis-Zero-Python.ipynb), chaque pixel résulte de l’accumulation de contributions le long d’un rayon. Retenez une caméra pour l’évaluation et observez ce que deviennent les vues reconstruites quand les poses sont imprécises. Le passage aux [grilles de voxels](3D/Gen3D-12-Perte-Equilibree-Voxel-Python.ipynb) change le critère de réussite. Avec beaucoup de vide, une faible erreur moyenne peut accompagner la disparition presque complète de l’objet. Comparez alors les volumes occupés et leur intersection.

Ce choix de mesure traverse les médias. La [longueur de description d’une image](Image/05-History/05-0e-MDL-Mesure-Unique-CSharp.ipynb) renseigne sur les régularités que sait exploiter un code. Une erreur de transcription renseigne sur les mots retrouvés. Pour corriger la leçon, on voudrait aussi savoir si les mots perdus sont précisément ceux qui distinguent deux pièces et si la flèche pointe encore du bon côté.

### Texte - Maîtriser les LLMs et les APIs OpenAI

Le texte est le socle de toute interaction avec l'IA générative. Cette série va au-delà du simple "prompt engineering" : structured outputs pour des réponses fiables, function calling pour connecter les LLMs à vos outils, RAG pour injecter de la connaissance externe, code interpreter pour l'exécution dynamique, et les modèles de raisonnement (o-series) pour les tâches complexes. Le milieu de série couvre les patterns de production et les LLMs locaux (llama.cpp, quantization, vLLM). Le dernier tiers (notebooks 13-18) forme un arc **agentique et test-time compute** : orchestration d'agents, mémoire persistante, Tree-of-Thoughts, scaling du calcul à l'inférence et raisonnement natif vs scaling ; les notebooks 19-20 raccordent le tout à la plateforme [Open WebUI](Plateformes-Conversationnelles/Open-WebUI/README.md) (orchestration et API native, endpoints authentifiés live).

### SemanticKernel - Orchestration agentique avec Microsoft

Semantic Kernel est le SDK Microsoft pour construire des applications agentiques. Il fournit les briques pour orchestrer les LLMs avec des plugins, des agents, des filtres, des vector stores, et des processus multi-étapes. Cette série couvre le SDK en Python et en C# (.NET Interactive), avec une progression qui va des fondamentaux aux patterns avancés (MCP, multi-modalité, interop CLR).

### FineTuning - Adapter un modèle à votre tâche

Un modèle généraliste ne connaît pas votre domaine, et le ré-entraîner de zéro coûterait des millions. Le fine-tuning l'adapte à moindre frais. Cette série progressive part des adaptateurs légers — LoRA, puis QLoRA qui quantifie le modèle en 4 bits pour tenir sur un GPU grand public (T4/V100) —, passe par le supervised fine-tuning (SFT) au format ChatML qui transforme un *base model* en modèle conversationnel, l'alignement sur les préférences humaines (RLHF/DPO), et culmine avec la fusion de plusieurs modèles spécialisés en un seul (TIES, DARE, routage MoE). C'est la boîte à outils **pratique** pour spécialiser un LLM.

### PostTraining - La chaîne SOTA du post-entraînement

Là où FineTuning donne la boîte à outils, PostTraining en est le **pendant théorique et SOTA (2024-2025)** : il remonte toute la chaîne conceptuelle du post-entraînement — SFT vers RLHF, DPO, GRPO, puis RLVR. Ces notebooks prennent le parti d'expliquer d'abord la *mathématique du loss*, puis l'intuition, puis l'implémentation (TRL/HuggingFace) — l'ordre inverse des tutoriels habituels. Le fil rouge reproduit les techniques récentes, jusqu'au raisonnement à la Deepseek-R1 (janvier 2025), sur de **petits** modèles qui tiennent sur un GPU 8 Go, avec évaluation comparative et détection du *reward hacking* — la série migre progressivement de Qwen2.5-0.5B/1.5B vers Qwen3.5-0.8B (PT-03 déjà migré, #5078 : évaluation DPO en vraie *forward pass* au lieu d'une métrique codée en dur). À suivre après FineTuning pour la profondeur méthodologique.

### Que faut-il changer dans le modèle ?

Lorsqu’une réponse manque sa cible, trois expériences permettent de choisir la suite du cours. Donnez au modèle le passage exact qu’il aurait dû retrouver. Fournissez-lui ensuite le format de réponse attendu. Enfin, gardez ces entrées fixes et comparez deux versions des paramètres sur des exemples réservés. Vous aurez isolé une partie du travail de recherche documentaire, de spécification de tâche et d’adaptation.

Avec [LoRA](FineTuning/README.md), la taille de la correction dépend aussi de l’échelle appliquée au produit des matrices apprises. Dans le [post-entraînement](PostTraining/README.md), on change en plus l’origine du signal en passant de la démonstration à la préférence ou à une récompense vérifiable. Le [plan factoriel de PT-23](PostTraining/PT-23-Factoriel-Encodeur-Volume-Python.ipynb) croise volumes de données et encodeurs. Doubler le volume franchit le seuil retenu pour chacun des deux encodeurs. Le même essai laisse incertain l’effet propre de leur taille.

La [répétition du calcul dans un transformer](Texte/TransformerVariants/TV-05-ModelesBoucles-Python.ipynb) ouvre une autre piste. À paramètres constants, les quatre passes font mieux que la passe unique dans l’essai publié, puis le score redescend à huit. [White Matter](Texte/TransformerVariants/TV-06-WhiteMatter-Python.ipynb) étudie l’ordre dans lequel on réactualise les clés et valeurs. On peut ainsi augmenter le travail effectué pour une réponse sans augmenter le nombre de paramètres.

### Vibe-Coding - Développer avec des agents IA

Le "vibe coding" est la compétence la plus demandée de 2026 : décrire ce qu'on veut à un agent IA et le laisser écrire, tester et déployer le code. Cette série couvre les deux outils majeurs du marché : Claude Code (Anthropic) et Roo Code (communautaire), chacun abordé en plusieurs modules, de la découverte à l'automatisation avancée. Deux modules d'infrastructure complètent le tableau : **Claw-Systems** (agents autonomes conteneurisés — les bots reviewers Hermes/NanoClaw qui auditent réellement les PRs de ce dépôt) et **Claudish** (proxy multi-provider qui fait tourner Claude Code sur des modèles alternatifs).

### RAG et Mémoire Sémantique - Le backend de grounding des agents

Là où Vibe-Coding montre les *front-ends* d'agents, cette section documente la couche d'en dessous : la **mémoire sémantique** qui ancre un agent dans des faits vérifiables plutôt que dans des suppositions. C'est le récit d'une infrastructure réelle — une base vectorielle [Qdrant](https://qdrant.tech/) qui indexe conversations et code, interrogée à chaque tâche pour retrouver « ce qui a déjà été dit, écrit, décidé ». Quatre documents (le besoin et la méthode SDDD, l'infrastructure Docker/WSL2, l'usage via MCP, les incidents réels et leurs leçons) et un **notebook pratique** exécutable hors ligne (Qdrant en mémoire + `fastembed`, sans clé d'API ni Docker). Le pendant *applicatif* du RAG sur documents reste la série [Texte](Texte/README.md).

### Plateformes-Conversationnelles - Interfaces GenAI conversationnelles

Cette catégorie regroupe les **plateformes GenAI réelles** qui apportent une couche de conversation par-dessus les modèles : **Open WebUI** (serveur auto-hébergé multi-tenant, avec son tour guidé et la série QA **Playwright-OWUI** de tests de bout en bout) et **AI-Engine** (extension WordPress, chatbots + Copilot Gutenberg + RAG + WordPress comme serveur MCP). Un [comparatif](Plateformes-Conversationnelles/AI-Engine-WordPress/02-Comparatif/comparatif-owui-vs-ai-engine.md) aide à choisir selon le terrain.

Open WebUI est une application libre et autonome qui réunit modèles locaux ou distants, comptes, groupes, bases de connaissances et outils. Son [tour guidé](Plateformes-Conversationnelles/Open-WebUI/00-Tour-Plateforme/README.md) se lit sans prérequis technique. Pour le parcours de tests, une première pratique de TypeScript et de Python aide à suivre les scénarios Playwright. [AI Engine](Plateformes-Conversationnelles/AI-Engine-WordPress/README.md) insère l’assistance dans un site WordPress dont les articles et les règles de publication existent déjà. Dans les deux cas, vérifiez avec le compte du lecteur qu’il peut ouvrir la source citée.

### CaseStudies - Projets étudiants

Projets réalisés par les étudiants : génération d'images style Barbie/Shrek, générateur de recettes, chatbot médical éducatif, challenges style Fort Boyard. Ces notebooks illustrent la diversité des applications possibles après le parcours. Le détail des 4 cas canoniques est dans [`CaseStudies/README.md`](CaseStudies/README.md). À ne pas confondre avec la série interdisciplinaire [`MyIA.AI.Notebooks/CaseStudies/`](../CaseStudies/README.md) (Diagnostic-Medical-Python, Planification-Oncologie-Python, Reseau-Electrique-Intelligent) — voir [la note de clarification](CaseStudies/README.md#clarification-du-cran-genaicasestudies-vs-myiaainotebookscasestudies).

### FallacyDetection - Taxonomie et couverture des fallacies

Série récente (2026) qui s'attaque à un angle mort de l'évaluation GenAI : la **détection de fallacies** dans les sorties de modèles. Démarre par une introduction à la taxonomie (`Fallacy-01-taxonomy-intro-Python.ipynb`), parcourt les jeux de données publics (`Fallacy-02-fallacy-datasets-landscape-Python.ipynb` — dont l'inventaire SAE Qwen3.5), mesure la couverture taxonomique (`Fallacy-03-taxonomy-coverage-gap-Python.ipynb`), puis croise les cinq carnets FallacyDetection avec les axes de mesure d’une matrice de couverture (`Fallacy-04-coverage-matrix-Python.ipynb`). Le script de génération de la matrice vit dans `scripts/notebook_tools/fallacy_coverage_matrix.py`. À consulter après les séries agentiques pour avoir une lecture transverse.

### HumorDetection — préciser la question posée aux annotateurs

Une étiquette binaire peut suffire pour repérer les textes jugés humoristiques. Décrire le procédé employé est une tâche plus difficile à délimiter. Le [guide des expériences](HumorDetection/README.md) permet de recalculer l’accord entre modèles et de le rapprocher de celui attendu par hasard. Dans [FallacyDetection](FallacyDetection/README.md), comparez de même la taxonomie des formes de raisonnement aux annotations effectivement disponibles. La finesse de la question que l’on peut évaluer dépend des distinctions que le corpus a conservées.

### Aspire - Hosting et observabilité .NET

Série pédagogique sur [.NET Aspire](https://learn.microsoft.com/en-us/dotnet/aspire/) appliquée à l'IA générative : AppHost (composition de services), OpenTelemetry (traces distribuées), health-checks, intégration avec les services GenAI locaux (ComfyUI, vLLM, Qdrant) — la série la plus technique du hub, à aborder avec un bagage C#/.NET 9 ou après les notebooks SemanticKernel C#.

### Integrations-DotNet - Hub d'intégrations .NET GenAI

Dans les [intégrations .NET](Integrations-DotNet/README.md), suivez une réponse qui arrive en plusieurs fragments. [CopilotSDK](Integrations-DotNet/CopilotSDK/README.md) permet d’observer les événements produits par le SDK. [Aspire](Integrations-DotNet/Aspire/README.md) relie les traces des services et ce que reçoit le client. Si la réponse apparaît d’un bloc dans le navigateur, à quel moment les fragments ont-ils été réunis ?

Pour comprendre la durée de vie des données, comparez une session [CSharpRepl](Integrations-DotNet/CSharpRepl/README.md) et l’état d’un acteur [Orleans](Integrations-DotNet/Orleans/README.md) après redémarrage. [Scrutor](Integrations-DotNet/Scrutor/README.md) permet de retrouver la classe qui traite une requête. Le volet EF Core étudie les requêtes compilées sur les métadonnées. La [proposition initiale](https://github.com/jsboige/CoursIA/pull/14431) décrit aussi les pistes TUnit.Testcontainers et la configuration des AppHosts.

## Approfondissements — comment localiser une erreur dans un assistant documentaire ?

Un assistant cite le règlement de l’an dernier. Pour trouver où intervenir, préparez deux versions du document où seule la date limite d’inscription change. Conservez la même question et la même configuration du modèle pendant les essais.

1. Dans [le carnet de recherche documentaire](RAG-et-Memoire-Semantique/01-Hands-On-Grounding.ipynb), examinez les passages remontés pour la question. Vérifiez la date et la version du document qui les contient.
2. Donnez directement le bon passage au modèle. S’il cite encore l’ancienne date, examinez la consigne et l’historique de la conversation. S’il la corrige, reprenez la sélection des documents.
3. Dans [Open WebUI](Plateformes-Conversationnelles/Open-WebUI/README.md), refaites l’essai sur une conversation neuve avec un compte habilité, puis avec un compte qui n’a pas accès à la source. Vérifiez le contenu de la réponse et la possibilité d’ouvrir la pièce citée.

Au terme de l’essai, conservez la question, les passages transmis, la réponse et les droits des comptes de test. Vous pourrez alors vérifier séparément l’effet d’une réindexation, d’un changement de modèle ou d’une correction des permissions.

### Suivre un assistant qui agit

[Semantic Kernel](SemanticKernel/README.md) met à la disposition du modèle des fonctions et leurs descriptions. Les [intégrations .NET](Integrations-DotNet/README.md) permettent de suivre les appels entre services. [Vibe Coding](Vibe-Coding/README.md) donne à lire les sessions et les modifications de fichiers qui en résultent. Pour une même demande, confrontez la fonction choisie, les arguments reçus et le changement finalement conservé. Le parcours de [sécurité](Security/README.md) aide à placer les contrôles d’accès et la supervision au moment où l’action devient possible.

Un dernier essai consiste à rendre volontairement le service indisponible sur un banc local. Le guide de [l’environnement](00-GenAI-Environment/README.md) apprend à distinguer un refus avant le départ du processus d’un travail lancé qui ne rend pas le fichier attendu. Cette distinction permet de comprendre la trace même lorsque le modèle n’a produit aucune réponse.

## Théorie — Stack self-hosted ⇄ Cloud API

<a id="stack-self-hosted-vs-cloud"></a>

La série GenAI a un parti pris structurant que les autres hubs n'ont pas : **chaque notebook déclare explicitement quelle infrastructure il exécute**. La légende utilisée dans le tableau ci-dessous :

| Légende | Signification | Trade-off |
|---------|---------------|-----------|
| **● self-hosted** | Modèle ou service hébergé par l’utilisateur ou l’établissement (ComfyUI/Qwen/Whisper/MusicGen/Forge), avec ou sans Docker | Contrôle du service et ressources de calcul à la charge de l’hébergeur |
| **◐ Cloud API** | API propriétaire (OpenAI/Anthropic/HuggingFace) | Facturation selon l’API, calcul effectué par le fournisseur |
| **◯ Hybride** | Les deux chemins sont démontrés (au choix selon contexte) | Choix selon le carnet ou le service ; la configuration `.env` renseigne leurs accès |

Cette partition concerne les sous-séries du catalogue. Le tableau présente les usages de quatorze d’entre elles et reprend leurs volumes au dernier calcul du marqueur `CATALOG-STATUS`. Le total inclut aussi les sous-séries absentes du tableau. Le nombre de carnets au catalogue (`pedagogical_count`), l’arbre versionné et le parcours étudiant suivent les trois périmètres décrits dans [`docs/reference/notebook-counters.md`](../../docs/reference/notebook-counters.md).

| Sous-série | Dernier décompte au catalogue | Stack dominante | Service / modèle phare |
|------------|------------------------|-----------------|------------------------|
| [00-GenAI-Environment](00-GenAI-Environment/) | 7 | ◯ Hybride | Docker Compose : ComfyUI/Qwen, Whisper, MusicGen, Forge |
| [Image](Image/) | 37 | ◯ Hybride | **Qwen Image Edit** (self-hosted) ⇄ **gpt-image-1** (Cloud) |
| [Audio](Audio/) | 51 | ◯ Hybride | **Whisper V3** + **Kokoro TTS** (self-hosted) ⇄ **OpenAI TTS** (Cloud) |
| [Video](Video/) | 23 | ◯ Hybride | **HunyuanVideo** + **Wan** (self-hosted) ⇄ **Sora** (Cloud) |
| [Texte](Texte/) | 62 | ◐ Cloud API | API OpenAI et exécution locale ; Structured Outputs + Function Calling |
| [SemanticKernel](SemanticKernel/) | 26 | ◯ Hybride | SDK Microsoft .NET 9 + plugins Python ; orchestration multi-agents |
| [Integrations-DotNet](Integrations-DotNet/) | 19 | ◯ Hybride | **.NET Aspire** + OpenTelemetry (services GenAI locaux) ; EFCore + **Copilot SDK** |
| [FineTuning](FineTuning/) | 22 | ● self-hosted | **LoRA/QLoRA/SFT/DPO** sur GPU local ; PEFT + Transformers |
| [PostTraining](PostTraining/) | 30 | ● self-hosted | **SFT/GRPO/RLVR** (rewardspy 0.1.0 git install) |
| [CaseStudies](CaseStudies/) | 8 | ◯ Hybride | Projets étudiants bout-en-bout |
| [FallacyDetection](FallacyDetection/) | 5 | Local CPU et sources publiques | Taxonomie, inventaire de corpus et mesure de couverture |
| [Plateformes-Conversationnelles](Plateformes-Conversationnelles/) | 28 | ◯ Hybride | Plateforme Open WebUI + Playwright E2E (30+ tests) ; AI-Engine (WordPress) |
| [Vibe-Coding](Vibe-Coding/) | 7 | ◯ Hybride | **Claude Code** + **Roo Code** ; **Claw-Systems** (bots Hermes/NanoClaw) + **Claudish** (proxy multi-provider) |
| [RAG-et-Memoire-Semantique](RAG-et-Memoire-Semantique/) | 18 | ● self-hosted | **Qdrant** + embeddings + grounding SDDD |
| **Total du dernier catalogue** | **366** | — | = `pedagogical_count` du marqueur `CATALOG-STATUS` |

**LLMs texte : le chemin self-hosted existe aussi.** La ligne Texte est ◐ Cloud API en dominante, mais les notebooks 10-12 (llama.cpp, quantization GPTQ/AWQ, vLLM) montrent comment servir localement les mêmes capacités — c'est exactement la voie que le cluster CoursIA emprunte en production, avec ses propres endpoints vLLM internes qui alimentent les sous-agents des workflows d'automatisation.

**Le principe à retenir** : un notebook GenAI n'est jamais « juste un appel API ». Il montre **comment l'API s'intègre dans une stack self-hosted** (Docker Compose, GPU partagé, monitoring) et **comment basculer entre les deux** selon le contexte (budget, latence, qualité, conformité). Cette discipline d'**hybridation systématique** est ce qui distingue la série d'un tutoriel API classique.

**Self-hosted ⇄ orchestration cluster** : la stack ComfyUI/Qwen est elle-même orchestrée par `scripts/genai-stack/genai.py` (validation pre-commit + état services). Voir [docs/genai/genai-services.md](../../docs/genai/genai-services.md) pour le détail par service, modèle, GPU et quantization (ComfyUI Qwen Phase 29 — VAE 16 channels, scheduler `beta`, CFG 1.0, `TextEncodeQwenImageEdit`).

## Portée scientifique — Fil rouge transverse

Les sous-domaines ne sont pas isolés. Un projet final typique enchaîne :

1. **Texte** produit un script structuré (function calling, structured outputs)
2. **Image** illustre les concepts (gpt-image-1, FLUX, ou Qwen Image Edit pour les retouches)
3. **Audio** synthétise la narration (Kokoro/OpenAI TTS) + fond musical (MusicGen)
4. **Video** assemble le tout (HunyuanVideo pour la génération, FFmpeg et MoviePy pour l’assemblage et le calage audio-vidéo)
5. **SemanticKernel** orchestre le pipeline en agents autonomes
6. **Playwright-OWUI** teste l'interface utilisateur du produit final

C'est ce parcours d'intégration qui différencie une démonstration jouet d'un produit déployable.

Le schéma ci-dessous visualise ce fil rouge transverse : les quatre modalités génératives (Texte, Image, Audio, Video) produisent le contenu, puis SemanticKernel orchestre le tout en agents autonomes et Playwright-OWUI valide l'interface utilisateur finale.

```mermaid
flowchart LR
    T["Texte<br/>script structuré"]
    I["Image<br/>illustrations"]
    A["Audio<br/>narration + musique"]
    V["Video<br/>assemblage A/V"]
    S["SemanticKernel<br/>orchestration agents"]
    P["Playwright-OWUI<br/>tests E2E"]
    Prod["Produit déployable"]
    T --> I --> A --> V --> S --> P --> Prod
```

## FAQ

### Faut-il un GPU pour cette série ?

Non. Certains carnets Image appellent ComfyUI sur un GPU distant ou passent par une API cloud. Texte couvre des API cloud (OpenAI, Anthropic) et des essais locaux. Audio et Video proposent des démonstrations sur CPU ou via API, ainsi que des ateliers qui demandent un GPU local.

### Quels sont les coûts API attendus ?

Estimez [le coût de la séance](#coûts-api-attendus) à partir d’une première requête, puis fixez un plafond de tours et de dépense avant de lancer une boucle. Pour étudier l’évaluation ou préparer un atelier, on peut souvent commencer par les traces déjà enregistrées.

### Quelle est la différence entre ComfyUI et gpt-image-1 ?

**ComfyUI** est un serveur open-source hébergé localement qui exécute des modèles open-source (FLUX, SD 3.5, Qwen Image Edit). Avantages : gratuit, contrôle total sur les paramètres (seed, steps, CFG), pipelines personnalisables. **gpt-image-1** est l'API cloud d'OpenAI. Avantages : qualité élevée par défaut, simplicité d'usage (un appel API = une image). La série montre les deux et vous apprend à choisir selon le contexte.

### Peut-on suivre cette série en parallèle d'une autre ?

Oui. Chaque sous-domaine (Image, Audio, Video, Texte, SemanticKernel) est indépendant. Le parcours recommandé est de commencer par **Texte** (nécessaire pour comprendre les prompts utilisés partout) puis de choisir un sous-domaine selon votre projet.

### Erreur ComfyUI 401 Unauthorized

Vérifiez que `COMFYUI_API_TOKEN` est configuré dans `.env`. Le token est disponible auprès de l'enseignant. Sans token, les notebooks locaux se connectent sans authentification (401 si le service en exige une) ; la génération cloud se fait dans les notebooks dédiés, avec `OPENAI_API_KEY`.

### Docker services ne démarrent pas

Vérifiez que Docker Desktop est en cours d'exécution et que les conteneurs sont actifs :

```bash
python scripts/genai-stack/genai.py docker status
```

Si les services sont DOWN, relancez avec `genai.py docker start`. Détails : [docs/genai/genai-services.md](../../docs/genai/genai-services.md).

Pour le troubleshooting avancé (timeout Papermill, OOM GPU, .NET), consultez le README de chaque sous-domaine.

## Conclusion / Prochaines étapes

*Version 1.3.0 — Juillet 2026 — blurbs sous-domaines actualisés (LTX-2 audiovisuel, arc agentique Texte 13-20, Claw-Systems/Claudish, migration Qwen3.5 PT-03 #5078, chemin LLM self-hosted). Voir #4959.*

Les **prochaines étapes** recommandées après ce parcours : explorer les **épics transverses** #3801 (registre SOTA par famille, GenAI en tête) et #1385 (stack GenAI self-hosting complète ComfyUI/Qwen/Forge/vLLM), ou approfondir une sous-série en particulier via son README feuille. Le [hub central](../../README.md) indexe les passerelles vers les autres séries (ML, RL, GameTheory, SymbolicAI) pour des compositions multi-paradigmes.

---

## Annexes

### Guides, outillage et validation

- [`tutorials/`](tutorials/README.md) — guides pratiques approfondis (DALL-E 3, GPT-5 image, écosystème OpenRouter, workflows éducatifs) : la vue d'ensemble réutilisable là où les notebooks démontrent pas à pas.
- [`shared/helpers/`](shared/helpers/README.md) — bibliothèque partagée Python de la série (clients services GenAI, helpers audio/vidéo, tests).
- [`_research/e2e_quant_validation.ipynb`](https://github.com/jsboige/CoursIA/blob/main/MyIA.AI.Notebooks/GenAI/_research/e2e_quant_validation.ipynb) — validation bout-en-bout des services quantifiés post-migration (Z-Image vLLM GGUF Q4_KM, Qwen Image Edit Nunchaku INT4, Wan 2.1 T2V) : health check, latence de génération, VRAM GPU. Artefact de référence de la stack, complémentaire à `python scripts/genai-stack/genai.py validate --full`.

### Démarrage rapide

#### 1. Configuration

```bash
cd MyIA.AI.Notebooks/GenAI
cp .env.example .env
# Éditez .env avec vos clés API (token fourni par l'enseignant)
```

#### 2. Installation

```bash
pip install -r requirements.txt
python -c "import jupyter_client; print('Jupyter OK')"
```

#### 3. Premier pas

Lancez Jupyter Lab et commencez par `00-GenAI-Environment/GenAIEnv-00-1-Environment-Setup-Python.ipynb`. Ce notebook vérifie que votre environnement est opérationnel et guide la configuration des services.

### Authentification ComfyUI

Les services GenAI locaux (Qwen Image Edit, Z-Image, Whisper, etc.) sont protégés par authentification Bearer Token.

1. **Obtenir le token** : contactez votre enseignant
2. **Configuration** : ajoutez `COMFYUI_API_TOKEN` dans `.env`
3. **Utilisation** : les notebooks chargent automatiquement les credentials via `comfyui_client.py`

Sans token, `comfyui_client.py` se connecte sans authentification (401 si le service en exige une) — il n'y a pas de bascule cloud automatique ; les notebooks cloud sont des notebooks distincts.

### Variables d'environnement

Les clés essentielles dans `.env` :

| Variable | Usage | Requis pour |
| ---------- | ------- | ------------- |
| `OPENAI_API_KEY` | gpt-image-1, GPT-5, Whisper, TTS | Image, Audio, Texte |
| `ANTHROPIC_API_KEY` | Claude Vision | Video |
| `HUGGINGFACE_TOKEN` | Modèles HF open-source | Image, Video |
| `COMFYUI_API_TOKEN` | Services locaux ComfyUI (alias `COMFYUI_AUTH_TOKEN`) | Image (local), Video |

Template complet : [`.env.example`](.env.example)

### Outils de validation

```bash
# Validation structure (metadata, outputs, kernel)
python scripts/notebook_tools/notebook_tools.py validate <path>

# Exécution complète (Papermill)
python scripts/notebook_tools/notebook_tools.py execute <path>

# Analyse structure (stats cellules, outputs)
python scripts/notebook_tools/notebook_tools.py analyze <path>
```

### Écosystème MCP et notebooks GPU

Trois outils d’infrastructure complètent la pile. Ils couvrent l’exécution des carnets, les services GenAI et le lien avec QuantConnect.

| Outil | Rôle | Référence |
|-------|------|-----------|
| **MCP Jupyter** (`mcp__jupyter-papermill__*`) | Exécution kernelisée des notebooks (Python, .NET Interactive, WSL). NB : bug #835 connu — `mcp__jupyter-papermill__*` ne doit **jamais** être appelé naïvement ; re-exécution = `nbconvert --execute` Bash `timeout`-wrap (cf règle F du [CLAUDE.md](../../CLAUDE.md#f-environnement--réparer-ne-jamais-contourner-hard)). | [CLAUDE.md](../../CLAUDE.md) |
| **CLI d’hébergement GenAI** (`scripts/genai-stack/genai.py`) | Validation pre-commit de l'environnement GenAI (services Docker, .env, secrets) | `.claude/rules/genai-config.md` |
| **MCP QC Cloud** (`mcp__qc-mcp-lite__*`) | Backtest cloud pour notebooks QuantConnect — pas de re-exec locale fictive | [docs/qc/quantconnect.md](../../docs/qc/quantconnect.md) |

**Notebooks GPU-only** : certains notebooks Image/Video sont CUDA-requis (ComfyUI/Qwen) et ne s'exécutent que sur les machines GPU du cluster (po-2023 et po-2024 typiquement). Sur machine CPU-only, ces notebooks sont documentés explicitement et la re-exécution est routée via dashboard workspace + dispatch. Cf règle `F` du [CLAUDE.md](../../CLAUDE.md#f-environnement--réparer-ne-jamais-contourner-hard) — **réparer, jamais contourner**.

### Note éditoriale sur les décomptes

> **À propos des décomptes** : le marqueur `CATALOG-STATUS` en fin de fichier est la **source de vérité autoritative** pour les volumes (notebooks par sous-série, maturité). Il est régénéré chaque nuit par le workflow [`catalog-cron.yml`](../../.github/workflows/catalog-cron.yml) à 03:37 UTC sur `main` (commit `[skip ci]` par `github-actions[bot]`). Si vous observez un décalage entre ce marqueur et une phrase en prose de ce README — par exemple si une sous-série a reçu de nouveaux notebooks mergés après la dernière régénération —, **fiez-vous au marqueur** ; la prose sera ré-alignée manuellement lors du prochain passage.

### Ressources complémentaires

Les guides et documents de recherche complètent les carnets.

- **[tutorials/](tutorials/README.md)** — guides pratiques transverses (écosystème OpenRouter, prompt engineering DALL-E 3, workflows pédagogiques, accessibilité GPT-5 multimodal). Quatre guides approfondissent un fournisseur ou un cas d'usage qui déborde d'une seule modalité. À consulter en parallèle d'un notebook quand on cherche un éclairage transverse.
- **[_research/](_research/)** — documents de recherche bruts en cours de maturation (gate Phase 3-5 de l'Epic ICT). Non destiné à un parcours étudiant ; citer depuis les notebooks qui les exploitent (ex. `FallacyDetection/Fallacy-02-fallacy-datasets-landscape-Python.ipynb` pour l'inventaire SAE Qwen3.5).

> **Archive** : le fichier historique `VALIDATION_SUMMARY.md` (daté 2026-02-25, états de validation pré-`catalog-cron.yml`) a été retiré du dépôt le 2026-09-03 — la source de vérité autoritative pour les volumes est désormais le marqueur `CATALOG-STATUS` (auto-régénéré chaque nuit, voir [catalog-pr-hygiene.md](../../.claude/rules/catalog-pr-hygiene.md) R1).

---

<!-- CATALOG-STATUS
series: GenAI
pedagogical_count: 366
breakdown: Texte=62, Audio=51, Image=37, PostTraining=30, Plateformes-Conversationnelles=28, SemanticKernel=26, Video=23, FineTuning=22, Integrations-DotNet=19, RAG-et-Memoire-Semantique=18, Security=12, 3D=10, CaseStudies=8, 00-GenAI-Environment=7, Vibe-Coding=7, FallacyDetection=5, HumorDetection=1
maturity: BETA=312, ALPHA=27, DRAFT=24, TEMPLATE=3
-->
