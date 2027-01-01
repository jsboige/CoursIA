# SemanticKernel - Microsoft Semantic Kernel

<!-- CATALOG-STATUS
series: GenAI-SemanticKernel
pedagogical_count: 30
breakdown: SemanticKernel=30
maturity: BETA=24, TEMPLATE=3, DRAFT=2, ALPHA=1
-->

[← Documentation GenAI](../README.md) | [↑ ..](../README.md) | [→ Génération de texte](../Texte/README.md)

Microsoft Semantic Kernel représente un tournant dans la manière de construire des applications intelligentes. Ce SDK d'orchestration agentique connecte les LLMs aux outils, données et workflows de votre système. La réponse de Microsoft à l'écosystème LangChain, Semantic Kernel transforme des applications statiques en systèmes autonomes capables de raisonnement, d'apprentissage et d'action.

Cette série pédagogique vous guidera à travers la transition entre le prompt engineering simple et la construction de systèmes multi-agents sophistiqués, où chaque composant travaille de concert pour résoudre des problèmes d'une complexité croissante.

**Fil rouge** : le NotebookMaker, un système à 3 agents (Admin, Coder, Reviewer) qui génère automatiquement des notebooks pédagogiques. Ce démonstrateur incarne l'essence même de Semantic Kernel : orchestrer des agents spécialisés pour résoudre des problèmes complexes.

> **Et Microsoft Agent Framework ?** C'est le successeur de Semantic Kernel, qui reste maintenu jusqu'à début avril 2027. Les carnets portés sur ce moteur vivent dans un dossier distinct, [AgentFramework](../AgentFramework/README.md), sous le même numéro qu'ici : les deux versions se lisent côte à côte. Rien n'est remplacé dans la présente série.

## Comment lire ce README

Le parcours principal suit les numéros nus ; les lettres approfondissent un palier et restent facultatives. Cette série applique le principe des [parcours à plusieurs vitesses](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) présenté dans le README racine.

- Vous découvrez Semantic Kernel : suivez le parcours principal dans l'ordre.
- Vous creusez un palier : ouvrez sa section d'approfondissements.
- Vous cherchez les applications et les ressources : consultez les démos, les templates et « Pour aller plus loin ».

### Suivre un appel de fonction de bout en bout

Un assistant doit rechercher un document, puis citer un passage. Commencez par appeler la fonction de recherche avec des arguments fixés à la main. Le [contrôle de configuration](SemanticKernel-00-Environnement-Python.ipynb) · [jumeau Rust](SemanticKernel-00-Environnement-Rust.ipynb) permet d’identifier les paramètres requis par l’activité. Les introductions en [Python](SemanticKernel-01-Intro-Python.ipynb) et en [C#](SemanticKernel-01-Intro-CSharp.ipynb) montrent ensuite comment enregistrer le service et exposer une fonction au noyau.

Rendez au modèle la liberté de choisir cette fonction. Dans [la boucle d’agent](SemanticKernel-03-Agents-Python.ipynb), conservez le nom demandé, les arguments et la valeur renvoyée. [Les filtres et les traces](SemanticKernel-04-Filters-Observability-Python.ipynb) séparent le temps de l’appel au modèle de celui de l’outil. Pour comprendre une attente anormalement longue, repérez dans [la trace OpenTelemetry](aspire-otel/README.md) la dernière opération terminée.

[Le client MCP en C#](SemanticKernel-08-MCP-CSharp.ipynb) et [le transport HTTP distant](SemanticKernel-08a-MCP-Remote-HTTP-Python.ipynb) dissocient encore une étape. On peut découvrir des outils et produire une réponse sourcée déterministe sans modèle de langage. Lors de la comparaison avec le service REST, garder la même taille de page ne garantit ni la même sélection ni le même instant de consultation. Examinez les enregistrements eux-mêmes avant de comparer les durées.

## Parcours principal

Le parcours commence par les fondations Python, puis va des agents et de leurs outils vers le NotebookMaker et l'interopérabilité. Les numéros nus forment la progression ; les durées sont les estimations déjà associées aux carnets.

| # | Notebook | Ce qu'on y apprend | Durée | Pour approfondir |
|---|----------|-------------------|-------|-------------------|
| 00 | [Préparer son environnement](SemanticKernel-00-Environnement-Python.ipynb) | Variables, services et protection des secrets ; exemples fictifs sans connexion distante | 20 min | — |
| 01 | [SK-1-Fundamentals](SemanticKernel-01-Intro-Python.ipynb) | Kernel, Services, Plugins, Chat | 45 min | [01 C#](SemanticKernel-01-Intro-CSharp.ipynb) |
| 02 | [SK-2-Functions](SemanticKernel-02-Functions-Advanced-Python.ipynb) | Function Calling moderne, Memory, Groundedness | 50 min | — |
| 03 | [SK-3-Agents](SemanticKernel-03-Agents-Python.ipynb) | ChatCompletionAgent, AgentGroupChat, OpenAIAssistant | 90 min | — |
| 04 | [SK-4-Filters](SemanticKernel-04-Filters-Observability-Python.ipynb) | Filtres, Logging, OpenTelemetry | 45 min | — |
| 05 | [SK-5-VectorStores](SemanticKernel-05-VectorStores-Python.ipynb) | RAG, Embeddings, Qdrant | 50 min | — |
| 06 | [SK-6-ProcessFramework](SemanticKernel-06-ProcessFramework-Python.ipynb) | Workflows, Orchestration, State | 40 min | — |
| 07 | [SK-7-MultiModal](SemanticKernel-07-MultiModal-Python.ipynb) | gpt-image-1 (génération), Whisper (transcription), GPT-5.6 (analyse visuelle) | 45 min | — |
| 08 | [SK-8-MCP](SemanticKernel-08-MCP-Python.ipynb) | Model Context Protocol, Interopérabilité | 50 min | [08a](SemanticKernel-08a-MCP-Remote-HTTP-Python.ipynb) · [version Agent Framework](../AgentFramework/AgentFramework-08-MCP-Python.ipynb) |
| 09 | [SK-9-Building-CLR](SemanticKernel-09-Building-CLR-Python.ipynb) | Interop Python/C# via pythonnet, chargement DLL .NET | 40 min | — |
| 10 | [SK-10-NotebookMaker](SemanticKernel-10-NotebookMaker-Python.ipynb) | **Système 3-agents** interactif (Admin, Coder, Reviewer) avec function calling | 60 min | [10a](SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb) · [10b](SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb) |
| 11 | [SK-11-A2A](SemanticKernel-11-A2A-Python.ipynb) | Le protocole Agent2Agent à côté de MCP : AgentCard, serveur FastAPI local, cycle de vie des tâches, échange client réel | 40 min | — |

## Parité Python / C#

| Sujet | Python | C# | Particularités |
|---|---|---|---|
| Fondations : Kernel, Services, Plugins, Chat | [SK-1](SemanticKernel-01-Intro-Python.ipynb) | [SK-1 C#](SemanticKernel-01-Intro-CSharp.ipynb) | C# : le Kernel se construit via un builder immuable (`Kernel.CreateBuilder()`), le plugin se charge par `ImportPluginFromPromptDirectory`, et les fonctions sémantiques inline par `CreateFunctionFromPrompt` (variables inférées du template, pas d'`InputVariable` à déclarer). Le `.env` est lu par un parseur key=value local — aucune valeur de clé n'est affichée. |
| MCP et Semantic Kernel | [SK-8](SemanticKernel-08-MCP-Python.ipynb) | [SK-8 C#](SemanticKernel-08-MCP-CSharp.ipynb) | SDK MCP et SK natifs ; C# adapte les `AIFunction`, et teste aussi l’export SK sur stdio. Le contrôle de chemin C# est lexical et ne résout pas les liens symboliques. Le carnet Python a une **contrepartie migrée** sur Microsoft Agent Framework : [AgentFramework-08-MCP-Python](../AgentFramework/AgentFramework-08-MCP-Python.ipynb) (`MCPStdioTool`, SDK `mcp` 2.2.0). |

## Approfondissements

### Autour de 08 — MCP

Ces carnets approfondissent le palier 08 (MCP) sans être des étapes requises. Le carnet 08 branche un serveur MCP **local** via le transport `stdio` ; le carnet 08a consomme un serveur MCP **public distant** via le transport **Streamable HTTP** — le seul qui traverse un Jupyter sous Windows — sur le serveur data.gouv.fr, sans clé API.

| Notebook | Apport | Prérequis | Durée |
|----------|--------|-----------|-------|
| [SK-8a-MCP-Remote-HTTP](SemanticKernel-08a-MCP-Remote-HTTP-Python.ipynb) | Transport Streamable HTTP : `initialize`/`tools/list`/`tools/call` à la main, agent `MCPStreamableHttpPlugin` déterministe sans LLM qui cite ses sources, comparaison MCP vs REST mesurée | [08](SemanticKernel-08-MCP-Python.ipynb) ; réseau (aucune clé) | 45 min |

### Autour de 10 — NotebookMaker

Ces deux variantes reprennent le NotebookMaker introduit en 10 et ajoutent des modes d'exécution distincts. Elles approfondissent le palier 10 ; elles ne sont pas des étapes requises pour continuer vers le notebook 11.

| Notebook | Apport | Prérequis | Durée |
|----------|--------|-----------|-------|
| [SK-10a-NotebookMaker-batch](SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb) | Version batch avec contexte agentique borné et budget de tours | NotebookMaker [10](SemanticKernel-10-NotebookMaker-Python.ipynb) | 30 min |
| [SK-10b-NotebookMaker-batch-param](SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb) | Version batch paramétrée pour Papermill | NotebookMaker [10](SemanticKernel-10-NotebookMaker-Python.ipynb) ; variante batch [10a](SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb) ; paramètres Papermill | 30 min |

## Démos interactives (curriculum)

Ces notebooks appliquent Semantic Kernel à des cas d'usage concrets. Ils font partie du curriculum (exercices stub inclus), mais sont listés à part : leurs numéros (12 à 18) prolongent la numérotation sans faire partie du parcours principal 01-11.

| Notebook | Langage | Contenu | Exercices |
|----------|---------|---------|-----------|
| [SemanticKernel-12-AutoInteractive-CSharp](SemanticKernel-12-AutoInteractive-CSharp.ipynb) | C# (.NET) | **Conception de notebook assistée** : SK + OpenAI function calling pour générer et exécuter d'autres notebooks .NET interactifs | 3 |
| [SemanticKernel-13-Createur-Mail-Personnalise-Python](SemanticKernel-13-Createur-Mail-Personnalise-Python.ipynb) | Python | Workflow multi-agents SK (InputCollector, EmailGenerator) pour la rédaction de courriels | 3 |
| [SemanticKernel-14-Fort-Boyard-CSharp](SemanticKernel-14-Fort-Boyard-CSharp.ipynb) | C# (.NET) | AgentGroupChat : duel Père Fouras vs Laurent Jalabert (jeu de devinette) | 3 |
| [SemanticKernel-14-Fort-Boyard-Python](SemanticKernel-14-Fort-Boyard-Python.ipynb) | Python | Contrepartie Python du duel Fort Boyard (`TerminationStrategy` personnalisée) ; [version Agent Framework](../AgentFramework/AgentFramework-14-Fort-Boyard-Python.ipynb) | 3 |
| [SemanticKernel-15-Fleet-Decision-CSharp](SemanticKernel-15-Fleet-Decision-CSharp.ipynb) | C# (.NET) | **Couche de décision de la flotte, hors ligne** : table de routage par signature, arbitre pondéré coût/latence, chaîne de repli annoncée et plafond de budget à refus explicite — le contrat que 16, 17 et 18 consomment | 3 |
| [SemanticKernel-16-Fleet-Radix-PromptMatcher-CSharp](SemanticKernel-16-Fleet-Radix-PromptMatcher-CSharp.ipynb) | C# (.NET) | **Routage MultiConnector par préfixe** : matcher radix-tree de l'organe réel du sous-module `semantic-fleet` (plus long préfixe) vs scan O(n), incluant le branchement drop-in du délégué `PromptMatcher` | 3 |
| [SemanticKernel-17-Fleet-MultiConnector-Routing-CSharp](SemanticKernel-17-Fleet-MultiConnector-Routing-CSharp.ipynb) | C# (.NET) | **Routage MultiConnector entre modèles réels** : l'organe `Connectors.AI.MultiConnector` route chaque prompt (par préfixe de signature) vers trois fournisseurs réels — OpenAI direct et deux modèles via OpenRouter — avec arbitre pondéré coût/latence, repli du connecteur principal et échec bloquant sur préfixe inconnu | 3 |
| [SemanticKernel-18-Fleet-Claudish-Routing-CSharp](SemanticKernel-18-Fleet-Claudish-Routing-CSharp.ipynb) | C# (.NET) | **Routage multi-modèles via la passerelle claudish** : découverte des alias servis, fabrique native `ClaudishConnectorConfiguration`, appels réels vers trois alias, sélection effective de `MultiTextCompletion`, rôle de `VettingLevel` et lecture du comparateur coût/latence | 3 |
| [SemanticKernel-19-Fleet-Capstone-CSharp](SemanticKernel-19-Fleet-Capstone-CSharp.ipynb) | C# (.NET) | **Capstone de la flotte** : charge de six tâches sous deux politiques (coût contre latence), budgets de coût et de latence à refus explicite, panne injectée et bilan de fin de charge | 3 |

## Templates

| Template | Description |
|----------|-------------|
| [SemanticKernel-90-Notebook-Template-Python](SemanticKernel-90-Notebook-Template-Python.ipynb) · [jumeau C#](SemanticKernel-90-Notebook-Template-CSharp.ipynb) | Gabarit de base du NotebookMaker Python (10, 10a, 10b), noyau `python3` |
| [SemanticKernel-91-Workbook-Template-CSharp](SemanticKernel-91-Workbook-Template-CSharp.ipynb) | Template workbook C# |
| [SemanticKernel-91-Workbook-Template-Python](SemanticKernel-91-Workbook-Template-Python.ipynb) | Template Python |

## Artefacts générés (hors curriculum)

> ⚠️ Les notebooks ci-dessous sont des **sorties produites par le système NotebookMaker / AutoInteractive**, pas du curriculum pédagogique. Ils illustrent ce que la chaîne d'agents génère mais ne contiennent pas de parcours d'apprentissage. Ils sont **exclus du compte catalogue pédagogique** (`pedagogical_count`) et ne doivent pas être comptés comme notebooks de la série.

| Fichier | Nature | Origine |
|---------|--------|---------|
| [SemanticKernel-99-Notebook-Generated-Python](SemanticKernel-99-Notebook-Generated-Python.ipynb) | Scaffold généré (dataset Titanic) | Output du [NotebookMaker](SemanticKernel-10-NotebookMaker-Python.ipynb) / [AutoInteractive](SemanticKernel-12-AutoInteractive-CSharp.ipynb) |
| `SemanticKernel-13-Createur-Mail-Personnalise-Python_output.ipynb` | Copie exécutée Papermill | Artefact d'exécution de [SemanticKernel-13-Createur-Mail-Personnalise-Python](SemanticKernel-13-Createur-Mail-Personnalise-Python.ipynb) (suffixe `_output`, non tracké : produit local d'une exécution Papermill) |

Le notebook canonique « SemanticKernel-13-Createur-Mail-Personnalise-Python » (sans suffixe `_output`) est, lui, un vrai notebook de curriculum (cf. table [Démos interactives](#démos-interactives-curriculum)).

### Quand le travail dépasse la fenêtre de contexte

Dans [la version non interactive de NotebookMaker](SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb), suivez une consigne depuis l’inventaire compact du carnet jusqu’à la lecture ciblée d’une cellule. Quelle information reste disponible quand l’agent ouvre une nouvelle partie du carnet ? Quelle vérification doit relire le document entier pour détecter une définition contradictoire ?

Les [pilotes d’évaluation](eval-pilots/README.md) apprennent enfin à distinguer la présence d’une méthode dans une API, la succession d’appels réellement enregistrée et la réussite du travail demandé. Pour comparer deux cadres d’orchestration, commencez par vérifier qu’ils ont traité la même charge avec les mêmes outils.

## Prérequis

### Python

Utilisez `python3` si la commande `python` n'existe pas.

```bash
# Environnement recommandé
python -m venv venv
source venv/bin/activate  # Linux/macOS
venv\Scripts\activate     # Windows

# Dépendances
pip install semantic-kernel python-dotenv openai qdrant-client
```

### Configuration

Créer un fichier `.env` dans le répertoire :

```bash
OPENAI_API_KEY=sk-...
OPENAI_CHAT_MODEL_ID=gpt-5.6-luna

# Optionnel : Qdrant pour notebook 05
QDRANT_URL=https://qdrant.myia.io
QDRANT_API_KEY=...

# Optionnel : Azure OpenAI
AZURE_OPENAI_ENDPOINT=https://...
AZURE_OPENAI_API_KEY=...
```

### .NET (pour notebooks C#)

```bash
# .NET SDK 9.0+ requis
dotnet --version

# Packages (références dans notebooks)
# - Microsoft.SemanticKernel
# - Microsoft.SemanticKernel.Agents.Core
```

## Pour aller plus loin

### Concepts clés

| Concept | Description | Notebook |
|---------|-------------|----------|
| **Kernel** | Orchestrateur central | 01 |
| **Services** | Connexions LLM (OpenAI, Azure) | 01 |
| **Plugins** | Collections de fonctions | 01, 02 |
| **Function Calling** | `FunctionChoiceBehavior.Auto()` | 02 |
| **Agents** | Entités autonomes | 03 |
| **AgentGroupChat** | Collaboration multi-agents | 03, 10 |
| **Filters** | Interception avant/après | 04 |
| **Vector Stores** | RAG, embeddings | 05 |
| **Process Framework** | Workflows orchestrés | 06 |
| **Multi-Modal** | Images, audio, vision | 07 |
| **MCP** | Interopérabilité des outils | 08 |
| **pythonnet/CLR** | Interop Python/.NET | 09 |
| **NotebookState** | Gestion état notebook | 10 |
| **SelectionStrategy** | Choix agent dynamique | 10 |

### Parcours recommandé

```text
┌─────────────────────────────────────────────────────────────────────┐
│                     SÉRIE PRINCIPALE (Python)                       │
├─────────────────────────────────────────────────────────────────────┤
│                                                                     │
│  01-Fundamentals ───> 02-Functions ───> 03-Agents                   │
│        │                    │                │                      │
│        v                    v                v                      │
│  04-Filters <────────> 05-VectorStores      │                      │
│        │                    │                │                      │
│        v                    v                │                      │
│  06-ProcessFramework   07-MultiModal         │                      │
│        │                    │                │                      │
│        └──────────> 08-MCP <─┘               │                      │
│                                              │                      │
├─────────────────────────────────────────────────────────────────────┤
│                     SÉRIE AVANCÉE (Interop)                         │
├─────────────────────────────────────────────────────────────────────┤
│                                              │                      │
│                                              v                      │
│  09-Building-CLR ─────────────────> 10-NotebookMaker ──> 11-A2A     │
│  (Python/C# Interop)                (Agents générateurs) (Interop.)  │
│                                      ↳ 10a batch → 10b Papermill     │
│                                                                     │
└─────────────────────────────────────────────────────────────────────┘
```

### Recette : construire le NotebookMaker (système 3 agents)

Le fil rouge de cette série est le NotebookMaker, un système multi-agents qui génère automatiquement des notebooks pédagogiques. Voici comment les notebooks s'articulent :

1. **Fondations (01-03)** : [01](SemanticKernel-01-Intro-Python.ipynb) crée un Kernel et connecte un LLM. [02](SemanticKernel-02-Functions-Advanced-Python.ipynb) ajoute le function calling et la mémoire. [03](SemanticKernel-03-Agents-Python.ipynb) introduit les agents autonomes et la collaboration via AgentGroupChat.

2. **Observabilité et données (04-06)** : [04](SemanticKernel-04-Filters-Observability-Python.ipynb) intercepte et log les appels. [05](SemanticKernel-05-VectorStores-Python.ipynb) connecte une base vectorielle (RAG). [06](SemanticKernel-06-ProcessFramework-Python.ipynb) orchestre des workflows avec état.

3. **Extensions (07-08)** : [07](SemanticKernel-07-MultiModal-Python.ipynb) ajoute les capacités multimodales (images, audio). [08](SemanticKernel-08-MCP-Python.ipynb) connecte le Kernel au protocole MCP pour l'interopérabilité.

4. **Interopérabilité et NotebookMaker (09-11)** : [09](SemanticKernel-09-Building-CLR-Python.ipynb) prépare l'interop Python/C#. [10](SemanticKernel-10-NotebookMaker-Python.ipynb) assemble le système à 3 agents (Admin, Coder, Reviewer), puis [11](SemanticKernel-11-A2A-Python.ipynb) explore le protocole Agent2Agent. Les versions facultatives [10a](SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb) et [10b](SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb) approfondissent le mode batch et sa paramétrisation Papermill.

### Historique des versions

### Décembre 2026

- Renommage de tous les carnets au canon de la série (`SemanticKernel-NN-<Titre>-<Langage>`), avec un identifiant stable par carnet. Les gabarits portent les numéros 90-91 et la sortie du générateur le numéro 99 ; les anciens noms sont conservés dans le registre des renommages (`docs/reference/rename-ledger.d/`).

### Février 2026

- Réorganisation de la série complète (01-10)
- Renumérotation notebooks avancés : 09-Building-CLR, 10-NotebookMaker
- Vérification et validation de tous les notebooks (100% exécution)
- Mise à jour README avec parcours recommandé amélioré

### Janvier 2026

- Modernisation complète de la série Python
- Ajout notebooks 04-08 (Filters, VectorStores, Process, MultiModal, MCP)
- Remplacement des Planners dépréciés par `FunctionChoiceBehavior.Auto()`
- Ajout interprétations pédagogiques style GameTheory
- Intégration Qdrant pour Vector Stores

### FAQ

#### `semantic-kernel` installé mais `ImportError` au premier notebook

Semantic Kernel évolue rapidement et les versions sont parfois incompatibles entre elles. Si `ImportError: cannot import name 'Kernel'` ou similaire :

```bash
# Vérifier la version installée
pip show semantic-kernel

# Installer la version testée avec les notebooks
pip install semantic-kernel>=1.30.0 python-dotenv openai
```

Les notebooks 01-03 utilisent les APIs stables (`Kernel`, `ChatCompletionAgent`, `AgentGroupChat`). Les APIs dépréciées (`Planner`, `SKContext`) ont été remplacées par `FunctionChoiceBehavior.Auto()` depuis janvier 2026. Si votre code utilise encore `Planner`, consulter le notebook [02](SemanticKernel-02-Functions-Advanced-Python.ipynb) pour la migration.

#### Le NotebookMaker génère des notebooks vides ou incomplets

Le NotebookMaker (notebook [10](SemanticKernel-10-NotebookMaker-Python.ipynb)) orchestre 3 agents (Admin, Coder, Reviewer) pour générer un notebook. Si le résultat est vide ou incomplet :

- Vérifier que le modèle LLM configuré supporte le function calling. Avec un serveur vLLM compatible OpenAI, l'erreur HTTP 400 `"auto" tool choice requires --enable-auto-tool-choice and --tool-call-parser` signifie que le serveur doit être redémarré avec ces deux options et un parseur adapté au modèle ; désactiver les outils empêcherait les agents de modifier et valider le notebook.
- Si une erreur HTTP 400 signale que la longueur du contexte dépasse la fenêtre du modèle, ne pas réinjecter le notebook brut à chaque tour : ses outputs et métadonnées Papermill s'accumulent dans l'historique. La variante [10a](SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb) expose un inventaire JSON compact, permet de relire une cellule ciblée sans les rendus volumineux et conserve un budget explicite de 24 messages agentiques.
- Le système nécessite généralement 3 à 5 itérations agentiques pour converger. La variante paramétrée [10b](SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb) permet en plus de piloter la tâche avec Papermill.
- Les filtres d'observabilité (notebook [04](SemanticKernel-04-Filters-Observability-Python.ipynb)) permettent de tracer chaque échange agentique et diagnostiquer les blocages.

#### Quelle différence entre Semantic Kernel et LangChain ?

| Critère | Semantic Kernel | LangChain |
|---------|----------------|-----------|
| **Éditeur** | Microsoft | Communautaire |
| **Langues** | Python + C# | Python + JS/TS |
| **Approche** | Plugins et Kernel central | Chains et LCEL |
| **Agents** | `ChatCompletionAgent` + `AgentGroupChat` | `AgentExecutor` |
| **RAG** | VectorStores natifs | Retrievers + VectorStores |
| **Interop .NET** | Natif (pythonnet/CLR) | Non |
| **Maturité entreprise** | Intègre Azure | Écosystème large |

Si vous travaillez dans l'écosystème Microsoft (Azure, .NET, Teams), Semantic Kernel est le choix naturel. Pour un écosystème Python pur ou du prototypage rapide, LangChain offre plus de flexibilité.

#### Les agents SK bouclent sans converger

L'`AgentGroupChat` (notebook [03](SemanticKernel-03-Agents-Python.ipynb)) peut entrer en boucle infinie si la `SelectionStrategy` ne définit pas de condition de terminaison claire. Mitigation :

- Utiliser une `TerminationStrategy` explicite (nombre max de tours, mot-clé de fin).
- Limiter `maximum_iterations` dans la configuration du chat.
- La `SelectionStrategy` par défaut est round-robin — pour des agents spécialisés, implémenter une stratégie basée sur le contexte (voir NotebookMaker notebook [10](SemanticKernel-10-NotebookMaker-Python.ipynb)).

#### VectorStores / RAG : Qdrant injoignable

Le notebook [05](SemanticKernel-05-VectorStores-Python.ipynb) utilise Qdrant pour le RAG. Si erreur de connexion :

```bash
# Vérifier que Qdrant est actif
curl http://localhost:6333/collections

# Ou utiliser l'instance cloud
QDRANT_URL=https://qdrant.myia.io
QDRANT_API_KEY=votre-cle
```

Le notebook fonctionne en mode démo avec un magasin en mémoire si Qdrant n'est pas disponible. Pour la production, Qdrant (ou un autre store persistant) est recommandé.

#### Comment utiliser les filtres pour déboguer les appels LLM ?

Les filtres SK (notebook [04](SemanticKernel-04-Filters-Observability-Python.ipynb)) interceptent chaque appel LLM avant et après exécution. Pour le debug :

```python
from semantic_kernel.filters import FilterTypes

@kernel.filter(FilterTypes.FUNCTION_INVOCATION)
async def log_filter(context, next):
    print(f"Appel: {context.function.name}")
    print(f"Args: {context.arguments}")
    await next(context)
    print(f"Resultat: {context.result}")
```

Ce pattern est essentiel pour comprendre ce que font les agents dans un système multi-agents comme le NotebookMaker.

## Ressources

- [Semantic Kernel Documentation](https://learn.microsoft.com/en-us/semantic-kernel/)
- [Semantic Kernel GitHub](https://github.com/microsoft/semantic-kernel)
- [SK Blog](https://devblogs.microsoft.com/semantic-kernel/)
- [MCP Specification](https://modelcontextprotocol.io/)

## Licence

Voir la licence du repository principal.
