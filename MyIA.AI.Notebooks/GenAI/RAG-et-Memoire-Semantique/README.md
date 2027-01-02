# RAG et Mémoire Sémantique — Infrastructure de Grounding (Qdrant)

[← GenAI](../README.md) | [Vibe-Coding — front-ends agents](../Vibe-Coding/README.md)

Cette section documente le **backend de mémoire sémantique** qui donne aux agents de codage une mémoire long-terme et les ancre dans des faits vérifiables plutôt que dans des suppositions : une base de données vectorielle [Qdrant](https://qdrant.tech/) qui indexe l'historique des conversations d'agents et le code des dépôts, interrogée à chaque tâche pour retrouver « ce qui a déjà été dit, écrit, décidé ». Le contenu est volontairement honnête sur les incidents traversés (pertes de données, dérives de montage disque, sauvegardes à moitié câblées) : ces pannes sont la matière pédagogique la plus utile.

> Avertissement de scope : ce répertoire documente le **backend mémoire/recherche** (Qdrant, embeddings, indexation, grounding). Les architectures d'agents autonomes sont couvertes par [Claw Systems](../Vibe-Coding/Claw-Systems/), et l'assurance qualité des notebooks par leurs sections respectives. Tous les exemples sont **anonymisés** : aucune clé d'API, aucun secret, aucune adresse interne réelle.

## Hook — pourquoi cette section

Les sections [Claude Code](../Vibe-Coding/Claude-Code/), [Roo Code](../Vibe-Coding/Roo-Code/) et [Claw Systems](../Vibe-Coding/Claw-Systems/) décrivent des **front-ends d'agents** : les interfaces par lesquelles un humain (ou un bot) pilote un assistant de codage. Cette section documente la couche d'en dessous.

Un assistant de codage sans mémoire externe ré-explore le même terrain à chaque session, re-pose des questions déjà tranchées, et finit par **halluciner** un état du projet qui n'existe plus. La mémoire sémantique répond à ce manque : elle transforme des milliers de conversations et de fichiers en un index interrogeable par le sens, pas seulement par les mots-clés.

| Aspect | Front-ends agents (Claude/Roo/Claw) | Mémoire sémantique (cette section) |
|--------|-------------------------------------|-------------------------------------|
| **Rôle** | Exécuter la tâche demandée | Fournir le contexte vérifié à l'agent |
| **Question posée** | « Comment fais-je X ? » | « Qu'a-t-on déjà fait autour de X ? » |
| **Objet** | LLM + outils | Base vectorielle + embeddings + indexation |
| **Horizon mémoire** | La session courante | L'historique complet du cluster |
| **Échec typique** | Mauvaise édition de code | Hallucination faute de contexte |
| **Persistance** | Éphémère (le contexte se résume) | Durable (sur disque, sauvegardée) |

## À qui s'adresse cette section

- **Opérateurs d'agents** qui veulent comprendre comment leurs outils sont *ancrés* dans un historique vérifié.
- **Curieux d'infrastructure ML / vectorielle** qui cherchent un récit honnête de mise en production (Docker, WSL2, quantization, anti-split-brain).
- **Lecteurs des notebooks pratiques** `RAG-01-Hands-On-Grounding-Python.ipynb` (le contexte de l'infrastructure avant de manipuler Qdrant), `RAG-02-Retrieval-Avance-Python.ipynb` (mesurer HyDE et le reranking sur un gold français), `RAG-03-Embeddings-From-Scratch-Python.ipynb` (ce qu'un embedding *est*, avant de s'en servir), `RAG-03b-Espace-Embeddings-Visualisation-Python.ipynb` (voir l'espace : PCA à la main et t-SNE pour projeter les embeddings en deux axes, et un banc de trois modèles mesuré sur le même corpus français), `RAG-04-Tokenisation-From-Scratch-Python.ipynb` (ce qu'un token *est*, l'unité de compte que tout le dépôt consomme), `RAG-04b-Tokenisateurs-Compares-Python.ipynb` (WordPiece et Unigram construits à la main et comparés au BPE, à budget de vocabulaire égal, avec l'effet multilingue), `RAG-05-Stockage-Vectoriel-Python.ipynb` (la persistance sur disque et le compromis exact/ANN quand le corpus ne tient plus en RAM), `RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb` (le même compromis sur un serveur Qdrant réel, puis FAISS, pgvector et le SDK Qdrant mesurés à côté de lui sur le même corpus — rappel, latence, mémoire, et où passe le filtre métadonnées) et `RAG-06-KernelMemory-InProcess-CSharp.ipynb` (la couche d'abstraction Kernel Memory par-dessus l'infrastructure), `RAG-07-KernelMemory-Quickstart-Python.ipynb` (le jumeau Python en mode service : ingestion HTTP, citations, mesure), `RAG-08-KernelMemory-Hybrid-Search-Python.ipynb` (la seconde jambe : BM25 + dense fusionnés en RRF sur l'index KM projeté, et la mesure honnête du gain sur petit corpus), `RAG-09-KernelMemory-Multimodal-Python.ipynb` (le plafond multimodal du service OSS, constaté puis franchi par le pont vision, avec mesure avant/après), `RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb` (le RAG visuel sans OCR : l'embedding joint SigLIP interroge les pages par leur apparence, l'écart mesuré par classe de requête), `RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb` (comparer récupération et géométrie des représentations image-texte, sans supposer leur convergence) et `RAG-12-Redaction-Rapport-STORM-Python.ipynb` (le pipeline STORM de rédaction d'un rapport sourcé, parcouru en classes puis disséqué dans ses artéfacts, rejoué sur un corpus fermé et chiffré).
- **Personnes ayant vécu un incident** (perte de données, dérive de montage disque, sauvegardes à moitié câblées) et cherchant des leçons partageables.

## Objectifs d'apprentissage

À l'issue de cette section, vous saurez :

1. **Pourquoi** une base vectorielle est nécessaire pour ancrer un agent dans des faits vérifiables (grounding, méthode SDDD).
2. **Comment** déployer Qdrant en Docker, sur WSL2, avec quantization (TurboQuant) et durcissement anti-split-brain.
3. **Comment** brancher un agent via MCP, indexer du code et des conversations, requêter par le sens (pas par mots-clés).
4. **Quelles pannes réelles** peuvent survenir en production (dérive de montage disque, perte de données, sauvegardes mal câblées) et comment durcir l'infrastructure.
5. **Comment mesurer** un alignement image-texte et distinguer la récupération de paires de la similarité géométrique des représentations.

## Comment lire ce README (Découverte)

- **Vous n'avez jamais touché de base vectorielle** : commencez par le carnet 01 — il fait tourner Qdrant en mémoire, sans Docker ni clé d'API, et pose les quatre gestes du socle : embeddings, upsert, recherche, index de payload.
- **Vous voulez mesurer une récupération** : le carnet 02 est le poste de mesure de la série — il définit Recall@k et nDCG@k sans bibliothèque de métriques, pose la baseline bi-encoder, puis compare HyDE et le reranking sur un gold français.
- **Vous préférez comprendre la brique avant de l'utiliser** : les carnets 03, 04 et 05 la construisent à la main — word2vec, BPE, puis HNSW — et mesurent ce que chaque choix coûte.
- **Vous branchez un agent réel** : les carnets 06, 07 et 08 délèguent la chaîne à Kernel Memory — d'abord en processus (.NET), puis en service (Python), puis en recherche hybride BM25 + dense.
- **Vous sortez du texte** : les carnets 09, 10 et 11 franchissent la frontière modale — plafond du service OSS, pont vision, RAG visuel sans OCR, alignement cross-modal ; le carnet 12 fait l'inverse, il transforme un corpus en rapport sourcé.

## Parcours principal (Découverte)

Cette section regroupe les notebooks pratiques énumérés ci-dessous (Qdrant en mémoire, retrieval avancé mesuré, embeddings from scratch puis leur espace visualisé et mis en banc de modèles, tokenisation BPE à la main puis ses familles concurrentes, stockage vectoriel persistant puis son variant serveur, qui compare quatre moteurs côte à côte sur un seul corpus, la couche d'abstraction Kernel Memory en .NET in-process comme en service Python, la recherche hybride BM25+dense mesurée, le plafond multimodal du service OSS franchi par le pont vision, puis le RAG visuel et la mesure de l'alignement image-texte) :

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [RAG-01-Hands-On-Grounding-Python.ipynb](RAG-01-Hands-On-Grounding-Python.ipynb) | Manipuler Qdrant en mémoire : embeddings, upsert, recherche, index de payload — zéro dépendance externe | Découverte | [01 - Pourquoi la mémoire sémantique](docs/01-Pourquoi-Memoire-Semantique.md) |
| 02 | [RAG-02-Retrieval-Avance-Python.ipynb](RAG-02-Retrieval-Avance-Python.ipynb) | Comparer baseline bi-encoder, HyDE et reranking cross-encoder sur 24 questions françaises avec Recall@k et nDCG@k | Recherche | [03 - Utilisation et indexation](docs/03-Utilisation-MCP-Indexation.md) |
| 03 | [RAG-03-Embeddings-From-Scratch-Python.ipynb](RAG-03-Embeddings-From-Scratch-Python.ipynb) | Construire un word2vec (skip-gram NSG) en NumPy : co-occurrences + PMI, la géométrie qui émerge, et le pont vers un transformer contextuel | Découverte | [03b - Espace des embeddings](RAG-03b-Espace-Embeddings-Visualisation-Python.ipynb) |
| 04 | [RAG-04-Tokenisation-From-Scratch-Python.ipynb](RAG-04-Tokenisation-From-Scratch-Python.ipynb) · [jumeau Rust](RAG-04-Tokenisation-From-Scratch-Rust.ipynb) | Construire une tokenisation BPE à la main, et mesurer le coût du choix de tokenizer sur le chunking et le budget de contexte | Découverte | [04b - Tokeniseurs comparés](RAG-04b-Tokenisateurs-Compares-Python.ipynb) |
| 05 | [RAG-05-Stockage-Vectoriel-Python.ipynb](RAG-05-Stockage-Vectoriel-Python.ipynb) | Persistance sur disque (Qdrant), HNSW déplié à la main, et le compromis rappel-exact vs ANN mesuré — zéro conteneur | Découverte | [05b - Stockage vectoriel, serveur](RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb) |
| 06 | [RAG-06-KernelMemory-InProcess-CSharp.ipynb](RAG-06-KernelMemory-InProcess-CSharp.ipynb) | **.NET 10** — La couche d'abstraction Kernel Memory in-process : ETL documentaire, partitionnement en paragraphes, recherche avec citations, et le compromis granularité/rappel mesuré — embeddings locaux via LLamaSharp (GGUF `granite-embedding` CPU), zéro service. **Prérequis runtime : noyau .NET Interactive en .NET 10** (parité `Microsoft.Extensions.Logging.Abstractions 10.x` ↔ `Microsoft.KernelMemory.Core 0.98` compilé en 9.x) ; sur un hôte .NET 9 uniquement, ajouter `DOTNET_ROLL_FORWARD=LatestMajor` au lancement de la cellule 2 | Découverte | [02 - Infrastructure Qdrant](docs/02-Infrastructure-Qdrant.md) |
| 07 | [RAG-07-KernelMemory-Quickstart-Python.ipynb](RAG-07-KernelMemory-Quickstart-Python.ipynb) | **Python** — Le jumeau Python du 06, en mode service : le service web Kernel Memory (Docker `kernelmemory/service`) piloté en HTTP depuis Python — ingestion d'un corpus hétérogène (22 textes français + PDF réel du dépôt + code source), recherche par similarité avec citations, inspection de ce que KM écrit dans Qdrant, `/ask` sourcé, gold-set français mesuré, épreuve de persistance par redémarrage | Licence | [03 - Utilisation et indexation](docs/03-Utilisation-MCP-Indexation.md) |
| 08 | [RAG-08-KernelMemory-Hybrid-Search-Python.ipynb](RAG-08-KernelMemory-Hybrid-Search-Python.ipynb) | **Python** — La recherche hybride par-dessus l'index KM : corpus français ingéré par le service Kernel Memory, constat des deux verrous (KM dense-only, Qdrant refuse d'étendre une collection existante), projection vers une collection hybride (dense + BM25 `Qdrant/bm25` via fastembed), puis mesure contrôlée dense vs BM25 vs fusion RRF — recall@3/@5 et MRR@10 sur un gold à deux classes (terme exact rare vs paraphrase sémantique) | Licence | [02 - Infrastructure Qdrant](docs/02-Infrastructure-Qdrant.md) |
| 09 | [RAG-09-KernelMemory-Multimodal-Python.ipynb](RAG-09-KernelMemory-Multimodal-Python.ipynb) | **Python** — La frontière modale du service KM OSS, mesurée : corpus polarisé par modalité (PDF réel, textes, schéma PNG) — le PNG est accepté (202) mais son pipeline **stand silencieusement** à l'extraction (zéro record), plafond documenté ; puis le pont vision : un modèle de vision décrit l'image, la description est ingérée, et la mesure avant/après montre les termes propres à l'image (`capteur impairfaux`) passant de miss à hit avec citations | Recherche | [04 - Incidents et leçons](docs/04-Incidents-et-Lecons.md) |
| 10 | [RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb](RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb) | **Python** — Le RAG visuel **sans OCR ni description intermédiaire** : les 446 pages des decks de slides du dépôt embeddées par SigLIP multilingue dans un espace joint image-texte, interrogées en français, recall@k et MRR mesurés par classe de requête contre une baseline couche-texte — l'écart des requêtes visuelles rendu visible | Recherche | [11 - Alignement cross-modal](RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb) |
| 11 | [RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb](RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb) | **Python** — Sur 72 paires synthétiques image-légende, comparer voisins mutuels de SigLIP et CKA entre encodeurs, avec contrôle brouillé et plafond lié au contenu des légendes ; la pente de convergence attendue ne se manifeste pas sur ce corpus hors distribution | Recherche | [10 - RAG visuel, embedding joint](RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb) |
| 12 | [RAG-12-Redaction-Rapport-STORM-Python.ipynb](RAG-12-Redaction-Rapport-STORM-Python.ipynb) | **Python** — Le pipeline [STORM](https://arxiv.org/abs/2402.14207) parcouru en classes : perspectives, conversation simulée, plan et article poli lus dans leurs artéfacts ; le même runner rejoué sur la documentation de la série via `VectorRM` ; le coût du run mesuré (tokens, recherches, durée) et Co-STORM cité par code | Recherche | [5_RAG_Modern - RAG côté application](../Texte/Texte-05-RAG_Modern-Python.ipynb) |

## Approfondissements (Découverte)

Cette section porte des **paliers lettrés** : ils prolongent une étape du parcours principal sans en faire des étapes à part entière. Les jumeaux C# y figurent aussi — ils reprennent les mêmes algorithmes, exercices et mesures côté .NET.

- **[RAG-03b-Espace-Embeddings-Visualisation-Python.ipynb](RAG-03b-Espace-Embeddings-Visualisation-Python.ipynb)** — Voir l'espace des embeddings : PCA construite à la main (SVD, variance expliquée, validation contre sklearn) puis t-SNE via l'organ natif, sur un banc de trois modèles (MiniLM, DistilUSE, E5 et son préfixe `passage:`) encodant le même corpus français — silhouette, voisins croisés, contrôle négatif, et le coût mesuré de la réduction en deux axes.
- **[RAG-04-Tokenisation-From-Scratch-CSharp.ipynb](RAG-04-Tokenisation-From-Scratch-CSharp.ipynb)** — **C#** : construire BPE et comparer au tokenizer Qwen réel, avec la BCL et `Microsoft.ML.Tokenizers` 3.0.0.
- **[RAG-04b-Tokenisateurs-Compares-CSharp.ipynb](RAG-04b-Tokenisateurs-Compares-CSharp.ipynb)** — le jumeau C# du carnet 04b : mêmes algorithmes pédagogiques, mêmes exercices et mêmes mesures, avec Python.NET appelant les entraîneurs Rust et le pipeline DistilBERT.
- **[RAG-05-Stockage-Vectoriel-CSharp.ipynb](RAG-05-Stockage-Vectoriel-CSharp.ipynb)** — le jumeau C# du carnet 05 : mêmes mesures, même graphe pédagogique et même filtrage, avec Qdrant.Client 1.20.0 et un serveur Qdrant 1.20.0 dans Docker.
- **[RAG-04b-Tokenisateurs-Compares-Python.ipynb](RAG-04b-Tokenisateurs-Compares-Python.ipynb)** — WordPiece et Unigram construits à la main sur le corpus du 04, comparés à budget de vocabulaire égal, parité contre la bibliothèque `tokenizers`, et l'effet multilingue du choix de tokenizer sur le coût.
- **[RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb](RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb)** — Le compromis ef exact/ANN sur un serveur Qdrant réel, 10k vecteurs, puis **quatre portes de mesure sur un seul corpus** — le serveur en HTTP, FAISS (bibliothèque C), pgvector (base SQL conteneurisée) et le SDK Qdrant (même serveur, autre porte) : rappel, latence médiane, empreinte mémoire mesurée, et la vraie divergence, où passe le filtre métadonnées (intégré au graphe, plan SQL strict ou itératif, post-filtre manuel et ses requêtes incomplètes).
- **les documents de cadrage** — le besoin, le déploiement, l'usage et les retours d'expérience sont résumés dans la section ci-dessous.
- **la règle de lecture** des README de série, exposée à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Documents de cadrage

Le dossier `docs/` porte les quatre documents de cadrage de la section :

| Document | Ce qu'on y apprend | Public |
|---|---|---|
| [01 - Pourquoi la mémoire sémantique](docs/01-Pourquoi-Memoire-Semantique.md) | Le besoin : grounding, SDDD, RAG | Découverte |
| [02 - Infrastructure Qdrant](docs/02-Infrastructure-Qdrant.md) | Docker, WSL2, quantization, anti-split-brain | Licence |
| [03 - Utilisation et indexation](docs/03-Utilisation-MCP-Indexation.md) | Brancher un agent via MCP, indexer, rechercher | Licence |
| [04 - Incidents et leçons](docs/04-Incidents-et-Lecons.md) | Diagnostiquer une dérive de montage, une perte de données, durcir les sauvegardes | Recherche |

## Parcours recommandés

| Profil | Parcours suggéré |
|--------|------------------|
| **Vous découvrez la mémoire sémantique** | [01 - Pourquoi](docs/01-Pourquoi-Memoire-Semantique.md) → [Notebook Hands-On](RAG-01-Hands-On-Grounding-Python.ipynb) → [03 - Utilisation](docs/03-Utilisation-MCP-Indexation.md) |
| **Vous voulez déployer Qdrant** | [02 - Infrastructure](docs/02-Infrastructure-Qdrant.md) → [04 - Incidents](docs/04-Incidents-et-Lecons.md) |
| **Vous voulez brancher un agent MCP** | [03 - Utilisation](docs/03-Utilisation-MCP-Indexation.md) → [Notebook Hands-On](RAG-01-Hands-On-Grounding-Python.ipynb) |
| **Vous explorez les représentations multimodales** | [RAG visuel SigLIP](RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb) → [Alignement cross-modal](RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb) : voisins mutuels, CKA et limites de transfert |
| **Vous avez vécu un incident** | [04 - Incidents](docs/04-Incidents-et-Lecons.md) en priorité, puis [02 - Infrastructure](docs/02-Infrastructure-Qdrant.md) |

## Prérequis

- **Docker** + Docker Compose.
- Notions de **base de données vectorielle** et de **plongements** (embeddings) — couvertes dans le [document 01](docs/01-Pourquoi-Memoire-Semantique.md).
- Pour reproduire l'usage avec un agent : une installation [Claude Code](../Vibe-Coding/Claude-Code/) ou [Roo Code](../Vibe-Coding/Roo-Code/) et le serveur MCP correspondant.
- Pour la partie infrastructure avancée (document 02/04) : familiarité avec WSL2 sous Windows, ou un hôte Linux équivalent.

## Limitations connues

- **Dépendance à un service externe pour la production.** Le notebook pratique fonctionne en mémoire sans dépendance, mais l'usage réel (indexation de conversations et de code) requiert Qdrant + service d'embeddings opérationnels.
- **Coût mémoire / disque.** Qdrant scale linéairement avec le corpus indexé ; un cluster de développement actif consomme rapidement plusieurs dizaines de Go. Prévoir un disque virtuel isolé (VHDX ou volume dédié) pour éviter les collisions de montage avec d'autres services GenAI.
- **Quantization = précision moindre.** Le service d'embeddings `qwen3-4b-awq` en 2560 dimensions remplace une API 1536 dimensions propriétaire : moins de dimensions, mais c'est *un modèle ouvert* et *auto-hébergé* — pas de dépendance à un fournisseur externe.
- **Honnêteté sur les incidents.** Le contenu documente des pertes de données et des dérives de montage disque traversées en production. Ces récits ne sont pas là pour décourager, mais pour armer le lecteur en cas de panne similaire.

## Concepts clés

- **Qdrant** — moteur de recherche vectorielle écrit en Rust. Il stocke des *points* (un vecteur + une charge utile JSON) regroupés en *collections*, et répond à des requêtes de plus proches voisins via un index HNSW.
- **Service d'embeddings** — modèle auto-hébergé (`qwen3-4b-awq`, 2560 dimensions) qui transforme un texte en vecteur. Il a remplacé une API commerciale propriétaire (1536 dimensions), coûteuse et fermée.
- **Serveur MCP `roo-state-manager`** — pont entre les agents et Qdrant. Il indexe les conversations et les dépôts, et expose des outils de recherche (`codebase_search`, `roosync_search`) directement dans l'agent.
- **Flotte d'agents** — Claude Code et Roo Code, sur plusieurs machines, qui produisent le contenu indexé *et* le consomment via les outils de recherche.
- **Grounding** — action d'ancrer une réponse d'agent dans des faits vérifiables, plutôt que dans une hallucination. La mémoire sémantique est l'infrastructure qui rend le grounding opérationnel.

## Contenu détaillé

### Écosystème

Quatre briques coopèrent pour former la chaîne de grounding :

1. **Qdrant** — le moteur de recherche vectorielle (Rust). *Points* (vecteur + payload JSON) regroupés en *collections*, recherche HNSW.
2. **Service d'embeddings** — modèle auto-hébergé (`qwen3-4b-awq`, 2560 dimensions). Remplace une API commerciale propriétaire (1536 dimensions) coûteuse et fermée.
3. **Serveur MCP `roo-state-manager`** — pont entre agents et Qdrant. Indexe conversations et dépôts, expose `codebase_search` et `roosync_search` directement dans l'agent.
4. **Flotte d'agents** — Claude Code et Roo Code, sur plusieurs machines, qui produisent le contenu indexé *et* le consomment via les outils de recherche.

### Schéma du pipeline

```text
   Conversations d'agents          Dépôts de code
   (Claude Code, Roo Code)         (fichiers source)
            │                             │
            └──────────────┬──────────────┘
                           ▼
              Découpage en fragments (chunking)
                           ▼
              Service d'embeddings (qwen3-4b-awq, 2560d)
                           ▼
              Qdrant — upsert dans une collection
              (vecteur + payload : source, date, type…)
                           ▼
   ┌───────────────────────────────────────────────┐
   │  Requête de l'agent : codebase_search(...)     │
   │   texte → embedding → recherche HNSW → top-k   │
   └───────────────────────────────────────────────┘
                           ▼
              Fragments pertinents réinjectés
              dans le contexte de l'agent (grounding)
```

### Structure du répertoire

```text
RAG-et-Memoire-Semantique/
├── README.md                              # Ce fichier — cadrage et vue d'ensemble
├── RAG-01-Hands-On-Grounding-Python.ipynb            # Notebook pratique — Qdrant en mémoire, zéro dépendance
├── RAG-02-Retrieval-Avance-Python.ipynb              # Notebook pratique — HyDE + reranking évalués sur gold français
├── RAG-03-Embeddings-From-Scratch-Python.ipynb       # Notebook pratique — word2vec from scratch + pont transformer
├── RAG-04-Tokenisation-From-Scratch-Python.ipynb     # Notebook pratique — BPE from scratch + coût du choix de tokenizer
├── RAG-05-Stockage-Vectoriel-Python.ipynb            # Notebook pratique — persistance + HNSW + compromis exact/ANN
├── RAG-06-KernelMemory-InProcess-CSharp.ipynb        # Notebook pratique (.NET 10) — Kernel Memory in-process, LLamaSharp CPU (DOTNET_ROLL_FORWARD=LatestMajor si hôte .NET 9)
├── RAG-07-KernelMemory-Quickstart-Python.ipynb # Notebook pratique (Python) — service KM en HTTP, corpus hétérogène, citations
├── RAG-08-KernelMemory-Hybrid-Search-Python.ipynb    # Notebook pratique (Python) — hybride BM25+dense RRF sur index KM projeté, mesure
├── RAG-09-KernelMemory-Multimodal-Python.ipynb        # Notebook pratique (Python) — plafond multimodal OSS + pont vision, mesure avant/après
├── RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb  # Notebook pratique (Python) — embedding joint SigLIP sur pages de slides, requêtes FR, mesure par classe
├── RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb  # Notebook pratique — voisins mutuels, CKA et limites cross-modales
├── RAG-12-Redaction-Rapport-STORM-Python.ipynb       # Notebook pratique — pipeline STORM : étages, article sourcé, VectorRM, coût mesuré
├── docs/
│   ├── 01-Pourquoi-Memoire-Semantique.md  # Le besoin : grounding, SDDD, RAG
│   ├── 02-Infrastructure-Qdrant.md        # Le déploiement : Docker, WSL2, quantization
│   ├── 03-Utilisation-MCP-Indexation.md   # L'usage : MCP, indexation, recherche
│   └── 04-Incidents-et-Lecons.md          # Les pannes réelles et ce qu'elles enseignent
└── configs/
    ├── docker-compose.qdrant.example.yml  # Template Docker Compose (anonymisé)
    ├── qdrant.production.example.yaml      # Config moteur (HNSW, quantization, limites)
    └── qdrant.env.example                  # Variables d'environnement (placeholders)
```

### Infrastructure requise

| Composant | Rôle | Empreinte indicative |
|-----------|------|----------------------|
| Qdrant (Docker) | Base vectorielle | 1 conteneur, RAM selon volume (dizaines de Go) |
| Service d'embeddings | Texte → vecteur | 1 modèle ~4B en VRAM, ou API |
| Serveur MCP | Pont agent ↔ Qdrant | Process Node, léger |
| Stockage dédié | Données Qdrant | Disque virtuel isolé (VHDX/volume), proportionnel au corpus |

## Théorie — grounding, RAG, et la différence backend / application

Cette section documente l'**infrastructure** de mémoire sémantique : le backend Qdrant qui ancre des agents. Pour le versant **applicatif** du RAG (*Retrieval-Augmented Generation*) sur des documents texte, deux notebooks de la section [Texte](../Texte/) sont complémentaires :

- [`5_RAG_Modern.ipynb`](../Texte/Texte-05-RAG_Modern-Python.ipynb) — construire un pipeline RAG moderne (découpage, embeddings, recherche, génération augmentée) : le pendant « application » de l'infrastructure décrite ici.
- [`Texte-14-Persistent_Memory-Python.ipynb`](../Texte/Texte-14-Persistent_Memory-Python.ipynb) — donner une mémoire persistante à un agent conversationnel : le même besoin de mémoire long-terme, vu côté application plutôt que côté infrastructure.

Le notebook pratique de cette section, [`RAG-01-Hands-On-Grounding-Python.ipynb`](RAG-01-Hands-On-Grounding-Python.ipynb), fait le pont : il manipule Qdrant directement (embeddings → upsert → recherche → index de payload) sur une base **en mémoire**, sans aucune dépendance externe.

## Portée scientifique

- Les documents relatent l'**infrastructure opérationnelle** ; les notebooks explorent aussi les embeddings, la recherche et l'alignement multimodal par des mesures contrôlées.
- Les passages « théorie » (méthode SDDD, RAG, grounding) renvoient à des sources externes (Qdrant docs, articles RAG, méthode SDDD) plutôt que de ré-exposer des mathématiques ou algorithmes.
- Cette section complète la littérature RAG classique par le retour de production et des expériences sur la représentation et la recherche ; elle ne prétend pas démontrer une convergence générale des modèles.

## FAQ

**Q : Cette section parle-t-elle de RAG ?**
R : Oui, mais du **côté backend** (base vectorielle, embeddings, indexation). Le côté *application* (pipeline RAG complet : découper, indexer, rechercher, générer) est traité dans la section [Texte](../Texte/) via [`5_RAG_Modern.ipynb`](../Texte/Texte-05-RAG_Modern-Python.ipynb).

**Q : Faut-il Docker pour suivre le notebook ?**
R : Non. Le notebook `RAG-01-Hands-On-Grounding-Python.ipynb` utilise Qdrant **en mémoire** (client Python Qdrant), zéro dépendance externe. Docker n'est requis que pour reproduire l'infrastructure de production décrite dans le document 02.

**Q : Pourquoi un disque virtuel isolé pour les données Qdrant ?**
R : Pour éviter les collisions de montage avec d'autres services GenAI qui partagent parfois le même répertoire hôte. C'est aussi un garde-fou anti-split-brain : Qdrant voit un seul volume dédié, pas une agrégation de montages hétérogènes.

**Q : Puis-je utiliser une autre base vectorielle (Chroma, Weaviate, Milvus) ?**
R : Le notebook pratique est spécifique à Qdrant (client Python Qdrant). Les concepts (HNSW, payload, upsert) se transfèrent, mais les API diffèrent. Le document 03 se concentre sur Qdrant pour cette raison.

**Q : Quelle est la différence entre « mémoire sémantique » et « mémoire long-terme » ?**
R : La mémoire sémantique est *indexée par le sens* (embeddings + recherche vectorielle). La mémoire long-terme est une notion plus large qui inclut aussi les fichiers, les bases SQL, les caches. Cette section documente spécifiquement la **mémoire sémantique vectorielle** comme backend de grounding.

## Conclusion / Prochaines étapes

`RAG-et-Memoire-Semantique` est une section modeste en volume mais dense en leçons opérationnelles : chaque incident documenté a renforcé une règle de durcissement (disque dédié, sauvegardes testées, anti-split-brain). Pour aller plus loin :

- **Lire les incidents.** Le document [04 - Incidents et leçons](docs/04-Incidents-et-Lecons.md) est la matière pédagogique la plus utile de cette section — il documente des pannes *réelles* et leurs *solutions*.
- **Faire tourner les notebooks.** [`RAG-01-Hands-On-Grounding-Python.ipynb`](RAG-01-Hands-On-Grounding-Python.ipynb) fonctionne en mémoire, sans Docker, en quelques minutes ; [`RAG-02-Retrieval-Avance-Python.ipynb`](RAG-02-Retrieval-Avance-Python.ipynb) mesure réellement HyDE et un cross-encoder multilingue sur CPU ; [`RAG-03-Embeddings-From-Scratch-Python.ipynb`](RAG-03-Embeddings-From-Scratch-Python.ipynb) construit un word2vec en NumPy, puis le compare à un transformer contextuel ; [`RAG-04-Tokenisation-From-Scratch-Python.ipynb`](RAG-04-Tokenisation-From-Scratch-Python.ipynb) construit un BPE à la main et mesure le coût du choix de tokenizer ; [`RAG-04b-Tokenisateurs-Compares-Python.ipynb`](RAG-04b-Tokenisateurs-Compares-Python.ipynb) construit WordPiece et Unigram sur le même corpus et mesure l'effet multilingue du choix de tokenizer ; [`RAG-05-Stockage-Vectoriel-Python.ipynb`](RAG-05-Stockage-Vectoriel-Python.ipynb) déplie un HNSW à la main et mesure le compromis rappel-exact vs ANN ; [`RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb`](RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb) rejoue le compromis sur un serveur Qdrant réel ; [`RAG-06-KernelMemory-InProcess-CSharp.ipynb`](RAG-06-KernelMemory-InProcess-CSharp.ipynb) (.NET 10 ou .NET 9 + `DOTNET_ROLL_FORWARD=LatestMajor`, modèle GGUF d'embeddings mis en cache, inférence llama.cpp CPU) délègue le pipeline à Kernel Memory et mesure le compromis granularité/rappel — sans service ni conteneur ; [`RAG-07-KernelMemory-Quickstart-Python.ipynb`](RAG-07-KernelMemory-Quickstart-Python.ipynb) en est le jumeau Python en mode service : le conteneur `kernelmemory/service` piloté en HTTP, ingestion d'un corpus hétérogène (textes français, PDF réel, code source), citations, réponse sourcée et épreuve de persistance ; [`RAG-08-KernelMemory-Hybrid-Search-Python.ipynb`](RAG-08-KernelMemory-Hybrid-Search-Python.ipynb) projette l'index vers une collection hybride dense + BM25 et mesure honnêtement ce que la fusion RRF ajoute ; [`RAG-09-KernelMemory-Multimodal-Python.ipynb`](RAG-09-KernelMemory-Multimodal-Python.ipynb) pousse jusqu'à la frontière modale : le schéma PNG accepté mais jamais indexé (plafond OCR du service OSS), puis rendu cherchable par le pont vision, mesure avant/après à l'appui ; [`RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb`](RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb) referme la boucle sans OCR : l'embedding joint SigLIP interroge les pages par leur apparence, l'écart rendu visible par classe de requête.
- **Comparer les représentations.** Après le RAG visuel du 10, le [carnet 11](RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb) met à l’épreuve l’[hypothèse platonicienne des représentations](https://arxiv.org/abs/2405.07987) sur 72 paires de formes et légendes synthétiques. Il emploie un voisin mutuel strict en top-1, distinct du recouvrement à k = 10 du papier, et une CKA linéaire pour comparer les géométries. SigLIP retrouve les paires au niveau du hasard ; la pente attendue entre `e5-small` et `e5-base` ne se lit pas ici. La CKA de DINOv2 et e5 compare leurs géométries, sans mesurer leur récupération mutuelle. Ces résultats sur un petit corpus hors distribution ne tranchent pas la convergence générale. Les modèles publics sont téléchargés au premier usage.
- **Brancher un agent.** Le document [03 - Utilisation et indexation](docs/03-Utilisation-MCP-Indexation.md) montre comment relier Claude Code ou Roo Code à Qdrant via MCP.
- **Rédiger un rapport sourcé.** Le [carnet 12](RAG-12-Redaction-Rapport-STORM-Python.ipynb) parcourt le pipeline [STORM](https://arxiv.org/abs/2402.14207) étage par étage — perspectives, conversation simulée, plan, article poli et table de références — puis rejoue le même runner sur la documentation de cette série via `VectorRM`, et mesure le coût du run (tokens, recherches, durée).

Pour le versant *application* du RAG (pas infrastructure), voir les notebooks [`5_RAG_Modern.ipynb`](../Texte/Texte-05-RAG_Modern-Python.ipynb) et [`Texte-14-Persistent_Memory-Python.ipynb`](../Texte/Texte-14-Persistent_Memory-Python.ipynb) de la section Texte.

## Annexes

### Liens transverses

- [Notebook pratique — Hands-On Grounding](RAG-01-Hands-On-Grounding-Python.ipynb)
- [Notebook pratique — Retrieval avancé](RAG-02-Retrieval-Avance-Python.ipynb)
- [Notebook pratique — Embeddings from scratch](RAG-03-Embeddings-From-Scratch-Python.ipynb)
- [Notebook pratique — Tokenisation from scratch](RAG-04-Tokenisation-From-Scratch-Python.ipynb)
- [Notebook pratique — Tokenisateurs comparés](RAG-04b-Tokenisateurs-Compares-Python.ipynb)
- [Notebook pratique — Stockage vectoriel](RAG-05-Stockage-Vectoriel-Python.ipynb)
- [Notebook pratique — Stockage vectoriel, serveur](RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb)
- [Notebook pratique — Kernel Memory in-process (.NET 10)](RAG-06-KernelMemory-InProcess-CSharp.ipynb)
- [Notebook pratique — Kernel Memory Python, mode service](RAG-07-KernelMemory-Quickstart-Python.ipynb)
- [Notebook pratique — Kernel Memory hybride BM25+dense](RAG-08-KernelMemory-Hybrid-Search-Python.ipynb)
- [Notebook pratique — Kernel Memory multimodal, pont vision](RAG-09-KernelMemory-Multimodal-Python.ipynb)
- [Notebook pratique — RAG visuel par embedding joint](RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb)
- [Notebook pratique — Alignement représentationnel cross-modal](RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb)
- [Notebook pratique — Rédaction d'un rapport sourcé (STORM)](RAG-12-Redaction-Rapport-STORM-Python.ipynb)
- [Pourquoi la mémoire sémantique](docs/01-Pourquoi-Memoire-Semantique.md)
- [Infrastructure Qdrant](docs/02-Infrastructure-Qdrant.md)
- [Utilisation et indexation](docs/03-Utilisation-MCP-Indexation.md)
- [Incidents et leçons](docs/04-Incidents-et-Lecons.md)
- [Documentation Qdrant officielle](https://qdrant.tech/documentation/)
- RAG appliqué au texte : [5_RAG_Modern](../Texte/Texte-05-RAG_Modern-Python.ipynb) · [Texte-14-Persistent_Memory-Python](../Texte/Texte-14-Persistent_Memory-Python.ipynb)
- [GenAI (parent)](../README.md)
- [Vibe-Coding — front-ends agents (Claude Code, Roo Code, Claw Systems)](../Vibe-Coding/README.md)

### Parcours de lecture par niveau

| Document | Vous y apprendrez | Niveau |
|----------|-------------------|--------|
| [01 - Pourquoi la mémoire sémantique](docs/01-Pourquoi-Memoire-Semantique.md) | Pourquoi une base vectorielle, ce qu'est le grounding, la méthode SDDD | Débutant+ |
| [02 - Infrastructure Qdrant](docs/02-Infrastructure-Qdrant.md) | Déployer Qdrant en Docker, le stockage WSL2, la quantization TurboQuant, l'anti-split-brain | Intermédiaire |
| [03 - Utilisation et indexation](docs/03-Utilisation-MCP-Indexation.md) | Brancher un agent via MCP, indexer code et conversations, requêter par le sens | Intermédiaire |
| [04 - Incidents et leçons](docs/04-Incidents-et-Lecons.md) | Diagnostiquer une dérive de montage, une perte de données, durcir les sauvegardes | Avancé |
| [Notebook — Hands-On Grounding](RAG-01-Hands-On-Grounding-Python.ipynb) | Manipuler Qdrant en mémoire : embeddings, upsert, recherche, index de payload | Pratique |
| [Notebook — Retrieval avancé](RAG-02-Retrieval-Avance-Python.ipynb) | Évaluer bi-encoder, HyDE et cross-encoder avec Recall@k, nDCG@k et cas hors corpus | Avancé |
| [Notebook — Embeddings from scratch](RAG-03-Embeddings-From-Scratch-Python.ipynb) | Construire un word2vec (skip-gram NSG) en NumPy, lire la géométrie, comparer à un transformer | Pratique |
| [Notebook — Tokenisation from scratch](RAG-04-Tokenisation-From-Scratch-Python.ipynb) | Construire une tokenisation BPE à la main, mesurer le coût du choix de tokenizer sur le chunking et le budget | Pratique |
| [Notebook — Tokenisateurs comparés](RAG-04b-Tokenisateurs-Compares-Python.ipynb) | WordPiece et Unigram from scratch sur le même corpus, parité contre la bibliothèque `tokenizers`, effet multilingue sur le coût | Pratique |
| [Notebook — Stockage vectoriel](RAG-05-Stockage-Vectoriel-Python.ipynb) | Persister sur disque, déplier un HNSW à la main, mesurer le compromis rappel-exact vs ANN | Pratique |
| [Notebook — Stockage vectoriel, serveur](RAG-05b-Stockage-Vectoriel-Serveur-Python.ipynb) | Rejouer le compromis ef exact/ANN sur un serveur Qdrant réel, 10k vecteurs | Pratique |
| [Notebook — Kernel Memory in-process](RAG-06-KernelMemory-InProcess-CSharp.ipynb) | Déléguer ETL, partitionnement et citations à Kernel Memory (.NET 10 — ou .NET 9 avec `DOTNET_ROLL_FORWARD=LatestMajor`), mesurer la granularité contre le rappel | Pratique |
| [Notebook — Kernel Memory Python, mode service](RAG-07-KernelMemory-Quickstart-Python.ipynb) | Piloter le service web Kernel Memory en HTTP depuis Python : corpus hétérogène, citations, pont Qdrant, réponse sourcée, gold-set mesuré | Pratique |
| [Notebook — Kernel Memory hybride BM25+dense](RAG-08-KernelMemory-Hybrid-Search-Python.ipynb) | Projeter l'index KM vers une collection hybride (dense + BM25 fastembed) et mesurer honnêtement ce que la fusion RRF ajoute — y compris quand elle n'ajoute rien — gold à deux classes, recall@k et MRR | Pratique |
| [Notebook — Kernel Memory multimodal, pont vision](RAG-09-KernelMemory-Multimodal-Python.ipynb) | Constater le plafond OCR du service OSS (PNG accepté, pipeline figé), le franchir par le pont vision, mesurer avant/après | Pratique |
| [Notebook — RAG visuel, embedding joint](RAG-10-RAG-Visuel-Embedding-Conjoint-Python.ipynb) | Retrouver des pages par leur apparence sans OCR : SigLIP multilingue embedde requête et image dans un même espace, recall@k et MRR mesurés par classe contre une baseline couche-texte | Pratique |
| [Notebook — Alignement représentationnel cross-modal](RAG-11-Alignement-Representationnel-Cross-Modal-Python.ipynb) | Distinguer récupération par voisins mutuels et géométrie CKA, examiner la pente et les limites sur 72 paires synthétiques | Avancé |
| [Notebook — Rédaction d'un rapport sourcé (STORM)](RAG-12-Redaction-Rapport-STORM-Python.ipynb) | Dérouler le pipeline STORM en classes, lire ses artéfacts étage par étage, le brancher sur un corpus fermé et mesurer son coût | Avancé |


### Compagnon C# des tokenisateurs comparés

Le [carnet C# 04b](RAG-04b-Tokenisateurs-Compares-CSharp.ipynb) reprend les algorithmes pédagogiques, les exercices et les mesures du [carnet Python](RAG-04b-Tokenisateurs-Compares-Python.ipynb). La BCL réalise les jouets ; `Microsoft.ML.Tokenizers` 3.0.0 calcule Qwen, tandis que Python.NET 3.1.0 appelle les vrais entraîneurs Rust et le pipeline DistilBERT. Le SDK BERT .NET et la référence diffèrent pour certains caractères (par exemple `🙂`).

Les deux paquets Python s'installent dans un environnement virtuel ; Jupyter se lance ensuite **depuis le même terminal**. Sous Linux et macOS :

```bash
python3 -m venv .venv-tokenizers
source .venv-tokenizers/bin/activate
pip install tokenizers==0.23.3 huggingface-hub==2.4.0
# Lancer ici Jupyter avec le noyau .NET Interactive.
```

Sous Windows, dans PowerShell :

```powershell
py -m venv .venv-tokenizers
.venv-tokenizers\Scripts\Activate.ps1
pip install tokenizers==0.23.3 huggingface-hub==2.4.0
```

Il n'y a pas de variable à positionner : le [chargeur partagé](../../Config/PythonNetLoader.cs) retient le premier interpréteur du poste qui importe `tokenizers`. Sous Windows, il essaie les installations standard de Python (`C:\Python3xx`, `Program Files`, `%LOCALAPPDATA%\Programs\Python`, conda) avant le `python` du `PATH` : l'environnement virtuel activé passe en dernier. Pour imposer un Python précis, définir `PYTHONNET_PYDLL` (sa bibliothèque partagée, prioritaire) **et** `PYTHONPATH` (son dossier `site-packages`, par exemple `.venv-tokenizers\Lib\site-packages`, ou `.venv-tokenizers/lib/python3.x/site-packages` sous Linux et macOS) : `PYTHONNET_PYDLL` seule ne transmet pas les paquets d'un environnement virtuel. Deux précautions :

- sous Debian et Ubuntu, la bibliothèque partagée de Python vient d'un paquet à part : `sudo apt install libpython3.12`, avec le numéro que donne `python3 --version` ;
- rester sous `tokenizers` 1.0 : cette version n'a plus de module `trainers`, et l'encodage y passe par `Tokenizer.compile()`. Le carnet appelle l'ancienne interface.

Les paquets NuGet sont restaurés par le carnet. Au premier lancement, Hugging Face télécharge les petits fichiers de tokenisation publics (sans poids de modèle ni clé) ; les révisions sont épinglées et leurs empreintes vérifiées. Ensuite le cache peut être réutilisé. Aucun service GenAI ni GPU n'est requis.

---

*Section RAG et Mémoire Sémantique — Juin 2026*

### Compagnon C# du stockage vectoriel

Le carnet [RAG-05-Stockage-Vectoriel-CSharp](RAG-05-Stockage-Vectoriel-CSharp.ipynb) reprend les mesures exactes, le graphe pédagogique, le filtrage et les exercices du [carnet Python](RAG-05-Stockage-Vectoriel-Python.ipynb). Il utilise Qdrant.Client 1.20.0 et un serveur Qdrant 1.20.0 dans Docker, requis pour l'exécution : le SDK .NET ne propose pas le mode local Python. Les requêtes persistantes sont exactes ; le moteur serveur et les tirages aléatoires diffèrent du mode local Python.
