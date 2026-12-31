# Vibe-Coding - Ateliers IA Generative pour le Développement

<!-- CATALOG-STATUS
series: GenAI-Vibe-Coding
pedagogical_count: 7
breakdown: Vibe-Coding=7
maturity: BETA=7
-->

[← Documentation GenAI](../README.md) | [↑ ..](../README.md) | [→ Claude Discovery](Claude-Code/01-decouverte/README.md)

Cette série couvre les ateliers de **vibe-coding** : décrire ce que vous voulez construire en langage naturel, et l'IA écrit le code. Deux assistants majeurs sont couverts (Claude Code et Roo Code), avec des exercices progressifs allant de la découverte à l'automatisation avancée, plus un module d'agents autonomes (Claw Systems).

## Structure du répertoire

```text
Vibe-Coding/
├── Claude-Code/          # Ateliers Claude Code
├── Roo-Code/             # Ateliers Roo Code et modules avancés
├── Claw-Systems/         # Agents IA autonomes (NanoClaw, OpenClaw)
├── Claudish/             # Proxy multi-provider (route assistants vers Anthropic/GLM/Qwen)
├── analyzers/            # Sous-série Roslyn : MyIA.AgentSafetyAnalyzer + carnet de démonstration
└── docs/                 # Documentation commune et introductions
```

## Claude Code - Ateliers

Assistant de codage agentique développé par Anthropic. Interface CLI + Extension VS Code.

| Module | Nom | Durée | Niveau | Description |
|--------|-----|-------|--------|-------------|
| 01 | [Découverte](Claude-Code/01-decouverte/) | 2-3h | Débutant | Installation, sessions, @-mentions, CLAUDE.md |
| 02 | [Orchestration](Claude-Code/02-orchestration-taches/) | 2-3h | Débutant+ | Agents Explore/Plan, recherche web |
| 03 | [Assistant Developpeur](Claude-Code/03-assistant-developpeur/) | 3h | Intermédiaire | /commit, /review, debug, refactoring |
| 04 | [Création de Code](Claude-Code/04-creation-code/) | 3h | Intermédiaire | Génération projet, tests, documentation |
| 05 | [Automatisation Avancée](Claude-Code/05-automatisation-avancee/) | 3-4h | Avancé | Skills, Subagents, MCP, Hooks |

**Durée totale : 13-16 heures**

### Ressources supplémentaires Claude Code

- `Scripts/` - Scripts de préparation des workspaces : `.ps1` (Windows) et `.sh` (Linux / macOS)
- `workspaces/` - Espaces de travail par participant
- `docs/` - Documentation spécifique Claude Code

### Installation Claude Code

```bash
# Installation CLI - chemin canonique : installation native (Node.js non requis)
#   Windows : installateur depuis https://claude.com/code
#   macOS   : brew install --cask claude-code
#   Linux   : curl -fsSL https://claude.ai/install.sh | bash
claude --version
```

Configuration OpenRouter : `ANTHROPIC_BASE_URL` pointe **directement** vers `https://openrouter.ai/api` — OpenRouter sert nativement le protocole Anthropic, **aucun proxy local n'est a installer**. Le montage par `openrouter-proxy` que cette ligne decrivait auparavant est obsolete. Guide pas-a-pas dans [OPENROUTER_SETUP.md](Claude-Code/docs/OPENROUTER_SETUP.md). Alternative npm : `npm install -g @anthropic-ai/claude-code` (voir le [guide d'installation](Claude-Code/docs/INSTALLATION-CLAUDE-CODE.md)).

## Roo Code - Ateliers

Framework de codage IA avec interface VS Code uniquement. Idéal pour les débutants.

| Module | Nom | Contenu |
|--------|-----|---------|
| 01 | [Découverte](Roo-Code/01-decouverte/) | Premiers pas, conversations, vision |
| 02 | [Orchestration des tâches](Roo-Code/02-orchestration-taches/) | Gestion des tâches et workflows |
| 03 | [Assistant Pro](Roo-Code/03-assistant-pro/) | Mode assistant professionnel |
| 04 | [Création de contenu](Roo-Code/04-creation-contenu/) | Génération de code et contenu |
| 05 | [Projets avancés](Roo-Code/05-projets-avances/) | Projets complexes et integration |

### Ressources supplémentaires Roo Code

- `Ateliers avances/` - Modules supplémentaires avancés
- `Corrections/` - Solutions des exercices
- `Demo-Roo-Capabilities/` - Démonstrations des capacités Roo
- `Scripts/` - Scripts de préparation : `.ps1` (Windows) et `.sh` (Linux / macOS)
- `workspaces/` - Espaces de travail par participant
- `docs/` - Documentation spécifique Roo Code

### Préparation de l'environnement

Depuis le dossier `Roo-Code/` :

```powershell
# Windows - créer son workspace
./Scripts/prepare-workspaces.ps1 -UserName "VotreNom"

# Nettoyer après la formation
./Scripts/clean-workspaces.ps1 -UserName "VotreNom"
```

```bash
# Linux / macOS - créer son workspace
./Scripts/prepare-workspaces.sh --user-name "VotreNom"

# Nettoyer après la formation
./Scripts/clean-workspaces.sh --user-name "VotreNom"
```

## Claw Systems - Agents Autonomes

Plateformes d'agents IA conteneurisés, self-hosted, opérant de manière autonome via Telegram et API.

| Document | Description |
|----------|-------------|
| [README](Claw-Systems/README.md) | Vue d'ensemble, comparaison avec Claude/Roo |
| [Architecture](Claw-Systems/docs/02-NanoClaw-Architecture.md) | Architecture technique NanoClaw |
| [Déploiement](Claw-Systems/docs/03-NanoClaw-Deploy.md) | Guide de déploiement Docker |
| [ASR Integration](Claw-Systems/docs/04-ASR-Integration.md) | Transcription vocale Whisper |

**Cas d'usage** : Agent Telegram avec transcription vocale, orchestration multi-agents, déploiement production.

## Claudish - Proxy Multi-Provider

Proxy/routeur qui rend les assistants (Claude Code, Roo Code) et les bots (Hermes, NanoClaw) **agnostiques du fournisseur** : un wire Anthropic en entrée, le provider budgeté en sortie (Anthropic, z.ai GLM, Qwen self-hosté), jamais de bascule silencieuse.

| Document | Description |
|----------|-------------|
| [README](Claudish/README.md) | Vue d'ensemble, écosystème 3 tiers, pipeline |
| [Proxy en détail](Claudish/docs/Claudish-Proxy.md) | Principe wire, topologie, router, connecter un agent, avancées du fork, troubleshooting |
| [Config](Claudish/configs/claudish.env.secrets.example) | Template de configuration (placeholders uniquement) |

## Mémoire sémantique et grounding — voir la section dédiée

Le **backend de mémoire sémantique** qui donne aux agents de codage une mémoire long-terme et les ancre dans des faits vérifiables (grounding) a été promu en **section top-level** : [RAG et Mémoire Sémantique](../RAG-et-Memoire-Semantique/). Là où les ateliers ci-dessus décrivent les front-ends agents, cette section documente l'infrastructure qui les alimente — base vectorielle Qdrant, embeddings, indexation, et un notebook pratique de grounding — avec les incidents d'ops réels (dérives de montage, pertes de données, durcissement des sauvegardes) comme matière pédagogique.

## Notre harnais réel — la couche sous les front-ends

Les sections précédentes ([Claude Code](#claude-code---ateliers), [Roo Code](#roo-code---ateliers), [Claw Systems](#claw-systems---agents-autonomes), [Claudish](#claudish---proxy-multi-provider)) décrivent les **front-ends agents** tels qu'un utilisateur final les voit. Cette section décrit la couche qui les fait *tenir à l'échelle d'une flotte* : un MCP maison d'orchestration, un écosystème de MCPs de domaine, et un pattern coordinateur/workers multi-machines. C'est le « vibe-coding » vu du côté opérationnel, pas du côté session unique.

### roo-state-manager — le MCP d'orchestration

[`roo-state-manager`](https://github.com/jsboige/roo-extensions) est un MCP maison qui regroupe **18 outils** d'orchestration inter-agents et de mémoire collective. La doc pérenne détaille le rôle de chacun : [HARNESS-OVERVIEW.md §2](https://github.com/jsboige/roo-extensions/blob/main/docs/harness/HARNESS-OVERVIEW.md) (6 coordination + 4 mémoire/recherche + 6 infrastructure + 2 campagnes de flotte). Pour le cycle de vie et le diagnostic des serveurs MCP eux-mêmes, voir [docs/reference/architecture_mcp_roo.md](../../../docs/reference/architecture_mcp_roo.md).

Les 18 outils, dans les quatre catégories de `HARNESS-OVERVIEW.md` :

| Catégorie | Outil | Rôle |
|-----------|-------|------|
| **Coordination** (6) | `roosync_dashboard` | Canal principal entre agents — 3 types : `global`, `machine`, `workspace`. |
| | `roosync_messages` | DM point-à-point ; survit à la condensation du dashboard. |
| | `roosync_inventory` | Inventaire machines, heartbeats, santé du cluster. |
| | `roosync_config` | Collecte / publication / application de configuration entre machines. |
| | `roosync_baseline` | Versionnage et restauration d'une configuration de référence. |
| | `roosync_compare_config` | Diff de configuration entre deux machines. |
| **Mémoire & recherche** (4) | `codebase_search` | Recherche sémantique dans le code par concept, pas par mot-clé. |
| | `roosync_search` | Recherche sémantique ou plein-texte dans l'historique des tâches. |
| | `conversation_browser` | Navigation dans les sessions d'agents (lister d'abord, puis voir / arborer / résumer). |
| | `export_data` | Export XML / JSON / CSV / Markdown d'une tâche, conversation ou projet. |
| **Infrastructure** (6) | `roosync_diagnose` | Diagnostic d'environnement, cycle de vie d'agent, santé du harnais. |
| | `roosync_mcp_management` | Gestion des serveurs MCP (lecture / écriture de config, rebuild, reload). |
| | `roosync_storage_management` | Inspection du stockage et maintenance (reconstruction de cache, réparation BOM). |
| | `read_vscode_logs` | Lecture des logs Extension Host / Renderer — le diagnostic de dernier recours. |
| | `roosync_indexing` | Index Qdrant, cache, archivage — la mémoire collective elle-même. |
| | `claudish_traffic` | Lecture des traces du routeur de modèles : volume de requêtes par heure, date du dernier appel. |
| **Campagnes de flotte** (2) | `roosync_harmonization` | Porter un même fichier de réglages sur toutes les machines, avec confirmation par relecture. |
| | `roosync_claudish_cascade` | Publier, comparer et appliquer la configuration de référence du routeur de modèles. |

**Un point de modèle mental** qui trompe souvent quand on découvre MCP : dans cet écosystème, **une action n'est pas un outil**. `roosync_dashboard` est *un* outil dont le comportement est piloté par un paramètre (`action: "read" | "append" | "write" | …`) ; il n'existe pas de `roosync_dashboard_update` à côté. C'est un choix de conception délibéré — regrouper une famille d'actions derrière un outil paramétré garde la surface d'outils lisible pour l'agent (18 descriptions à charger, pas 60), au prix d'un schéma d'entrée plus riche. Un agent qui invente `<outil>_<action>` par analogie échoue à l'appel : la liste ci-dessus est exhaustive.

Ces outils sont le **câblage** sans lequel les agents travailleraient en silos : un dashboard workspace, c'est ce qui fait qu'un worker sur une machine sait ce que le coordinateur attend de lui, et inversement. Le détail de l'architecture (processus, cycle de vie, configuration, diagnostic) est dans [architecture_mcp_roo.md](../../../docs/reference/architecture_mcp_roo.md).

### MCPs maison de domaine

L'écosystème autour de `roo-state-manager` est composé de MCPs ciblés sur des domaines opérationnels. En voici trois :

| MCP | Domaine | Quand il est utile |
|-----|---------|--------------------|
| **`jupyter-papermill`** | Exécution de notebooks Jupyter | Ré-exécuter un notebook bout-en-bout avec paramètres injectés (`execute_notebook`), inspecter les cellules (`read_cells`, `inspect_notebook`), gérer le cycle de vie d'un kernel Jupyter (`manage_kernel`). Indispensable pour valider qu'un notebook pédagogique tourne réellement. |
| **`qc-mcp-lite`** | QuantConnect (backtests cloud) | Cycle `create_compile` → `create_backtest` → `read_backtest` pour valider une stratégie de trading sur la plateforme cloud. Renvoie Sharpe, CAGR, MaxDD — le trio à surveiller en QC. |
| **`sk-agent`** | Vision / multi-agent local | Délégation à des agents locaux spécialisés (vision, OCR, analyse de slides), multi-agent conversation presets, ou simple appel LLM local avec attachment image/document. |

D'autres MCPs complètent la palette (recherche web canonique, navigation web automatisée, conversion document→Markdown, etc.). Le catalogue est volontairement modulaire : un MCP = un domaine, jamais un fourre-tout.

### Le pattern coordinateur / workers multi-machines

Le harnais réel fonctionne comme une **flotte** d'agents qui se coordonnent sans fusion. Le schéma est le suivant, anonymisé volontairement — pas de hostnames réels, pas de comptes sensibles, pas de clés.

```text
                 ┌──────────────────────────────────┐
                 │         Coordinateur             │
                 │  (merge, dispatch, dashboard)    │
                 │  Un seul agent dans ce rôle.     │
                 └──────────────────────────────────┘
                    │              │            │
                    │ DM RooSync   │ DM RooSync │ DM RooSync
                    ▼              ▼            ▼
            ┌──────────┐    ┌──────────┐    ┌──────────┐
            │ Worker A │    │ Worker B │    │ Worker C │
            │ (lane-1) │    │ (lane-2) │    │ (lane-N) │
            └────┬─────┘    └────┬─────┘    └────┬─────┘
                 │               │               │
                 ▼               ▼               ▼
            ┌─────────────────────────────────────┐
            │  Dashboards workspace (3 niveaux)   │
            │  global / par machine / par projet  │
            │  + DM inbox point-à-point           │
            └─────────────────────────────────────┘
                 │               │
                 ▼               ▼
            ┌─────────┐    ┌──────────┐
            │ Qdrant  │    │  GitHub  │
            │ (mémoire│    │ (PR /    │
            │  vector)│    │  issues) │
            └─────────┘    └──────────┘
```

**Coordinateur** : un seul agent dans ce rôle. Il review et merge les PRs, dispatche le travail via DM + dashboard, lit les deux dashboards workspace co-égaux (jamais un seul), et garde la cohérence cross-machine. Il ne commite jamais dans une branche feature et ne ferme jamais une issue qui ne lui appartient pas.

**Workers** : N agents, chacun portant typiquement une *lane* (machine × workspace). Un worker pioche dans le pool d'issues ouvertes (cross-lane, pas siloté par famille), livre une PR, et poste un rapport court sur son dashboard. Il peut aussi déléguer des side-tracks à des sous-agents spécialisés (exécution notebook, audit, prover Lean) en arrière-plan pendant qu'il tient une track principale. Chaque cycle vise **plusieurs grains, dont au moins un DEEP de contenu** ; le plancher est une substance, jamais un scan-générable.

**Gouvernance** : les règles de coordination (dispatch DM-first, jamais d'idle sanctionné, deep-queue par lane, fallback perenne quand la queue s'épuise) vivent dans `.claude/rules/coordinator-discipline.md` et `.claude/rules/proactive-coordination.md`. Elles sont **auto-chargées** au début de chaque session — c'est ce qui fait que le comportement du cluster est stable même quand un worker change.

**Côté pédagogique** : ce pattern montre qu'un « vibe-coding » professionnel n'est pas la délégation totale à un agent pendant une session : c'est l'orchestration de plusieurs agents, sur plusieurs machines, avec gouvernance explicite. C'est aussi une bonne introduction aux systèmes multi-agents (un coordinateur, N workers, une mémoire partagée).

### Voir le dépôt vivre — animation Gource de l'historique

Avec plus de 22 000 commits sur quatre ans, l'historique git de CoursIA se prête à une **animation [Gource](https://gource.io/)** : le dépôt comme arbre qui pousse, chaque commit est une étincelle sur un fichier. C'est le même harnais que vous venez de lire — vu de l'extérieur, dans le temps.

**Accès** : la vidéo (`gource-coursia-history-v4-2160p.mp4`, 3840×2160, 30 images par seconde, 5 474 images, 3 min 02,5, 293 120 563 octets) est stockée **hors dépôt** — une vidéo de cette taille n'entre pas dans le dépôt. Elle vit dans le Google Drive du mainteneur, dossier `MyIA/IA/CoursIA-artefacts/`, qui garde aussi les cinq rendus qui l'ont précédée, pour comparer les étiquetages : le film sans dé-collision (`gource-coursia-history-v2-2160p.mp4`, 350 406 615 octets), un rendu intermédiaire (`gource-coursia-history-v3-2160p.mp4`, 303 016 807 octets), le rendu 4K de la première version (`gource-coursia-history-2160p.mp4`, 252 631 744 octets), un rendu 1080p (`gource-coursia-history-1080p.mp4`, 127 858 763 octets) et le tout premier (`gource-coursia-history.mp4`, 119 041 199 octets, 1024×768) — demander l'accès au mainteneur pour les consulter. Un second rendu du même journal, `gource-coursia-history-v5-2160p-dirname03.mp4` (290 770 081 octets, mêmes 5 474 images et 182,5 s), n'en diffère que par la durée d'affichage d'un nom, 0,3 s au lieu de 0,6 s : c'est la variante `t03` mesurée plus bas, à regarder entre les secondes 150 et 172, là où le film est le plus dense. Le relevé hebdomadaire du 21/12/2026 y a ajouté un film rendu depuis un journal plus récent, au réglage de la variante `t03` : `gource-coursia-history-v6-2160p.mp4` (5 661 images, 188,7 s, 307 539 497 octets), qui va jusqu'à la révision `8b1fb40e8a40391087568bd99065e61be0a0cb6e` — `main` au 2026-12-21 10:07:13, 25 892 commits —, soit 119 584 événements de fichier (35 539 ajouts, 73 556 modifications, 10 489 suppressions) sur 24 769 instants et 99 noms d'auteur ; son journal est rangé à côté, sous `gource-main-8b1fb40e.log`. Le relevé du 28/12/2026 y ajoute le film du premier run du workflow `.github/workflows/gource-weekly.yml` — lancé à la main à 11:52 UTC, parce que le tir planifié de 05:07 UTC n'a été servi qu'à 14:05 UTC et a publié un second artéfact, du même nom, qui n'est pas lu ici (étape 4) —, rendu sur le serveur d'intégration continue au même réglage `t03` : `gource-coursia-history-v7-2160p.mp4` (5 750 images, 191,7 s, 306 378 917 octets), qui va jusqu'à la révision `da4345f28b3e78a823395f6b6b887b12eee4c7da` — `main` au 2026-12-28 11:52:05 UTC, 27 433 commits —, soit 133 857 événements de fichier (39 945 ajouts, 82 244 modifications, 11 668 suppressions) sur 26 251 instants et 103 noms d'auteur ; son journal est rangé à côté, sous `gource-main-da4345f2.log`, avec le journal des boîtes de ce rendu, `gource-boxes-da4345f2.tsv`. Les seize images ci-dessous sont dans le dépôt, sous `assets/gource/` — huit trames clés réduites à 1600×900, deux découpes à l'échelle 1 de la même seconde, avant et après dé-collision, et les trois paires de trames des relevés hebdomadaires (v5, v6, puis v7) — pour que l'histoire reste lisible sans la vidéo.

**Ce qu'elle montre** : l'arborescence réelle du dépôt telle que git la connaît, à la révision `c65f61c8320afd7ed71b785a640644562941181e` — `main` au 2026-11-26 14:46:43, 22 732 commits —, et les auteurs git tels qu'ils sont enregistrés dans l'historique public. Le rendu compte 97 251 événements de fichier (28 283 ajouts, 60 491 modifications, 8 477 suppressions) produits par les 21 938 commits qui changent au moins un chemin ; les 794 autres — fusions et commits vides — n'y laissent aucune trace. Les 97 noms d'auteur distincts de l'historique y apparaissent comme des disques, **sans leur nom** : les réglages du rendu masquent les noms d'utilisateur (`--hide usernames`), et seul `--hide users` retirerait le disque lui-même. Ce qu'un spectateur peut donc y lire, ce sont les noms de répertoires — jusqu'au cinquième niveau — et le bandeau de date, que le moteur dessine en anglais ; aucune identité nominative, aucun nom de fichier, aucun chemin en dehors des noms de répertoires.

**Ce qu'elle ne montre pas** (bornes à garder en tête) :

- Gource ne distingue pas une contribution humaine d'une contribution agentique : sous un compte git partagé, les deux apparaissent mêlées.
- Les **sous-modules** (Z3.Linq, Argumentum, …) apparaissent comme un seul fichier (le *gitlink*) : leur historique interne ne se déploie pas dans l'animation.
- Un commit est un événement git, pas une mesure de valeur pédagogique.
- Le temps de la vidéo n'est **pas** proportionnel au temps calendaire : Gource saute les périodes sans commit. Mesuré sur le film livré par OCR du bandeau, une lecture par seconde (179 trames portent du texte, dont 171 une date complète ; 8 bandeaux sont illisibles) : la première trame porte le 2022-08-21, soit deux jours après le premier commit (2022-08-19, 15:38:09) ; les vingt et un mois qui séparent l'été 2022 des premiers carnets tiennent dans un seul saut, entre la 4ᵉ et la 5ᵉ seconde (2022-09-06 → 2024-05-16, 618 jours) ; 2025 commence à la seconde 33 (bandeau du 2025-01-07) et 2026 à la seconde 92 (2026-01-13) ; la date se fige à la seconde 172 sur le dernier commit du journal, 2026-11-26 14:46:43, et le reste pendant les dix dernières secondes. De 33 à 172 s, 139 s sur 182,5 font 76 % du film : les trois quarts de la durée couvrent 2025 et 2026. Deux reculs de date apparaissent dans la lecture (trames 33→34 et 41→42) : ce sont des erreurs de l'OCR, qui lit 2026 là où le bandeau porte 2025.

**Moins d'étiquettes, et les bonnes.** La première version nommait les répertoires sans discernement : les répertoires de premier niveau y restaient affichés en permanence, alors que les nœuds qui changent — hubs actifs, séries en cours de transformation — n'apparaissaient presque pas. La cause est dans `RDirNode::fileUpdated()` (`src/dirnode.cpp`) : chaque apparition de fichier appelle `parent->nodeUpdated(true)`, ce qui ré-arme le minuteur de **tous** les ancêtres jusqu'à la racine ; un répertoire de tête ne s'éteint donc jamais tant qu'un descendant bouge. Deux autres faits bornaient les réglages : `--dir-name-depth` est une profondeur **maximale** — le test du code est `dir_name_depth < depth - 1`, les répertoires de premier niveau étant à `depth 1` — et la durée du fondu d'un nom était une constante de cinq secondes dans le code, qu'aucune option n'exposait ; `--filename-time`, le seul réglage de durée d'affichage, ne concerne que les noms de fichiers (masqués ici) et refuse moins de 2 s.

La version livrée lève ces bornes par des patches de source, versionnés avec le dépôt :

- **`assets/gource/patches/0002-dir-name-labels.patch`** ajoute quatre options, **inactives par défaut** — sans aucune d'elles, le binaire rend le même flux d'images que Gource 0.53 d'origine :
  - `--dir-name-time SECONDES` : durée du fondu d'un nom (5,0 par défaut ; la constante d'origine devient réglable) ;
  - `--dir-name-direct` : le nom suit les fichiers **du répertoire lui-même** (`since_last_file_change`) au lieu de ceux de son sous-arbre (`since_last_node_change`), de sorte que la récursion des ancêtres ne garde plus les parents allumés ;
  - `--dir-name-hubs N` : un répertoire qui détient **directement** au moins `N` fichiers visibles garde une étiquette discrète une fois son nom éteint — les hubs restent identifiables ;
  - `--dir-name-hub-alpha FLOAT` : alpha de ces étiquettes de hub (0,5 par défaut).
- **`assets/gource/patches/0001-boost-190-compat.patch`** permet à la 0.53 de compiler avec Boost 1.90 : il remplace l'appel à la fonction libre `extension(p)`, retirée de Boost, par la méthode `p.extension().string()`.
- **`assets/gource/patches/0003-dir-name-decollide.patch`** ajoute cinq options, **inactives par défaut** — sans aucune d'elles, le binaire rend le même flux d'images que Gource 0.53 d'origine :
  - `--dir-name-decollide` : écarte le nom dont la boîte recouvrirait celle d'un nom déjà retenu ;
  - `--dir-name-gap INT` : marge en pixels laissée entre deux noms retenus (4 par défaut ; le film livré en demande 8) ;
  - `--dir-name-max INT` : ne garder qu'au plus `INT` noms par image, les plus visibles d'abord (0 = pas de plafond) ;
  - `--dir-label-boxes FICHIER` : écrire dans `FICHIER`, pour chaque image journalisée, la boîte de chaque nom candidat — retenu ou écarté — et le nom qui l'a écarté ;
  - `--dir-label-boxes-every N` : écrire ce journal toutes les `N` images (30 par défaut).
- **`assets/gource/build-gource.sh`** télécharge l'archive 0.53 (empreinte SHA-256 vérifiée avant extraction), applique les patches, compile, installe le binaire sous un préfixe (`$HOME/gource-0.53-labels` par défaut) et imprime les options ajoutées. La recette complète est en fin de section.

La règle de sélection est explicite dans le patch, et c'est elle qui fait le film : les candidats sont triés en trois groupes (ce qui change hors des hubs, les hubs, ce qui change sous un hub nommé), puis par le rang qu'un nom occupait au top précédent, puis par alpha décroissant, puis par profondeur croissante, puis par ordre alphabétique. Un nom écarté n'est **pas déplacé** : il disparaît de l'image pour ce top, et le nom qui l'a écarté est écrit dans le journal. La préséance du rang est ce qui supprime le clignotement : sans elle, un nom cède sa place dès qu'un voisin change.

Le choix des valeurs s'est fait à la mesure. Six variantes ont été rendues sur le même extrait 4K de la fin de l'historique, puis comptées par OCR à une lecture par seconde :

| Variante | Options | Étiquettes de répertoire, moyenne puis maximum par trame |
|---|---|---|
| `ref` — première version | profondeur 1, `--max-file-lag 0.3` | 4,5 puis 9 |
| `d3` | profondeur 3, 0,3 s, direct, hubs 100 | 7,2 puis 25 |
| `d5` | profondeur 5, 0,3 s, direct, hubs 100 | 10,3 puis 36 |
| **`d5t06` — retenue** | profondeur 5, 0,6 s, direct, hubs 100, alpha 0,35 | **12,2 puis 46** |
| `d5t1` | profondeur 5, 1,0 s, direct, hubs 100 | 15,5 puis 51 |
| `d5h50` | profondeur 5, 1,0 s, hubs 50 | 19,1 puis 49 |

La variante la plus fournie n'est pas la meilleure : `d5t06` est la dernière dont l'image reste lisible au pic de densité. Au-delà, l'OCR compte plus d'étiquettes, mais la lecture des trames montre des noms superposés — et une étiquette qu'on ne peut pas lire ne renseigne pas.

**Le contrôle sur trames intermédiaires.** Le film livré a été relu par OCR, une lecture par seconde sur ses 179 trames lisibles, en comptant les étiquettes de répertoire et en excluant le bandeau de date. Le profil obtenu décrit la densification puis sa décrue : 0,8 étiquette par trame sur les dix premières secondes, 3,4 entre 70 et 79 s, 6,5 entre 90 et 99 s, 15,9 entre 120 et 129 s, 25,0 entre 140 et 149 s, un maximum moyen de 31,7 entre 150 et 159 s (pic à 41 sur la trame 151), puis 12,7 entre 170 et 179 s et 7,0 sur les dernières secondes. Sur ces 179 trames, l'OCR relève 1 689 étiquettes au total, soit 9,4 par trame en moyenne, une médiane de 5, et 36 trames sans aucune étiquette. Le film précédent, sans dé-collision, en faisait lire 2 055 — 11,5 par trame, pic à 54, 40 trames sans étiquette.

**La même mesure à 0,3 s.** Le film livré garde un nom 0,6 s (`d5t06`); une variante, `t03`, l'éteint au bout de 0,3 s. Rendue le 2026-12-01 depuis le même journal, avec la même commande et en 3840×2160 comme lui, elle n'en diffère donc que par cette durée — c'est ce que demande le mainteneur depuis le 26/11/2026. Les deux films ont été lus par le même OCR, une lecture par seconde sur la trame entière, bandeau de date exclu :

| Mesure OCR, trames entières | Film livré, 0,6 s | Variante `t03`, 0,3 s |
|---|---|---|
| Trames portant du texte, étiquettes lues | 179, 1 689 | 176, 1 306 |
| Étiquettes par trame, moyenne puis médiane | 9,4 puis 5 | 7,4 puis 3 |
| Trames sans aucune étiquette | 36 | 47 |
| Maximum (trame) | 41 (151) | 32 (152) |
| 120 à 129 s, puis 140 à 149 s | 15,9 puis 25,0 | 14,0 puis 19,1 |
| 150 à 159 s | 31,7 | 24,0 |
| 170 à 179 s, puis dernières secondes | 12,7 puis 7,0 | 11,2 puis 7,3 |
| Bandeaux de date illisibles (trames) | 8 (21, 32, 36, 49, 50, 51, 62, 68) | 3 (32, 51, 67) |
| Paires de boîtes lues en chevauchement | 1 paire sur 1 trame | 4 paires sur 4 trames |

Le journal du binaire dit la même chose depuis le moteur :

| Mesure du journal | Film livré, 0,6 s | Variante `t03`, 0,3 s |
|---|---|---|
| Noms candidats par top, moyenne | 67,1 | 44,2 |
| Noms retenus par top, moyenne | 15,7 | 12,8 |
| Part des étiquettes de hub parmi les retenues | 15,9 % | 20,9 % |
| Paires en chevauchement avant sélection, sur les 10 949 tops | 7 749 124 | 3 775 133 |
| Après sélection | 0 | 0 |
| Sur les 183 trames intermédiaires | 130 176 paires sur 107 trames | 66 312 paires sur 93 trames |
| Noms retenus qui le restent à la lecture suivante | 98,4 % | 96,6 % |
| Durée de vie d'un nom retenu, moyenne puis médiane | 61,0 tops puis 35 (1,02 s puis 0,58 s) | 29,0 tops puis 17 (0,48 s puis 0,28 s) |
| Étiquette la plus persistante | `scripts`, 29 trames | `scripts`, 26 trames |

À 0,3 s, il y a moins de noms sur l'image à chaque instant — un cinquième d'étiquettes lues en moins, un pic plus bas d'un cinquième —, et aucun chevauchement nouveau : les quatre paires que l'OCR lit sont des fragments qui se touchent (`Sud&ku-09-graphcoloring` sur `…-04-simulatedannealing`, 414×6 pixels, à la trame 160), pas deux noms superposés. Ce que la mesure ne dit pas, c'est si un nom reste assez longtemps pour être lu : sa vie moyenne tombe de 1,02 s à 0,48 s, et il en passe une plus grande part en fondu, là où ni l'OCR ni l'œil ne le lisent bien. Ce jugement appartient au visionnage, aux secondes 150 à 172 d'abord, puis 120 à 149.

**Les mêmes mesures sur le film v7** (relevé du 28/12/2026 : réglage `t03`, journal capturé à `da4345f2`, journal des boîtes écrit à chaque top et rangé avec le film) : 58,4 noms candidats par top (44,2 sur `t03`), 13,4 retenus (12,8), 21,1 % d'étiquettes de hub parmi les retenues (20,9 %) ; 9 602 812 paires de boîtes en chevauchement avant sélection sur les 11 500 tops (3 775 133 sur 10 949), et **0 après, sur chaque top** ; sur les 192 trames intermédiaires, 148 325 paires avant sélection réparties sur 105 trames, la pire à la seconde 180 (26 148 paires) ; 96,6 % des noms retenus qui le restent à la lecture suivante (96,6 %) ; durée de vie d'un nom retenu 29,0 tops en moyenne, 17 en médiane (29,0 et 17). Le film est plus chargé — un tiers de candidats de plus par top —, et la dé-collision tient toujours : le journal des boîtes ne compte aucune paire superposée après la sélection. Les journaux de boîtes des films précédents ne sont pas rangés sur le Drive : ces comptes ne se comparent qu'à ceux du tableau ci-dessus.

**Les étiquettes qui se chevauchent.** Deux boîtes de texte qui se recouvrent, c'est deux noms superposés à l'écran : aucun des deux ne se lit entier, et l'OCR n'y voit plus qu'un texte informe. Dans le film précédent, le moteur dessinait tous les noms candidats ; le film livré écarte un nom dès que sa boîte recouvrirait celle d'un nom déjà retenu. Le journal du binaire — qui porte, pour chaque image, les boîtes de tous les candidats, retenus ou écartés — donne sur les 183 trames intermédiaires (une par seconde) : **130 176 paires de boîtes en chevauchement avant sélection, réparties sur 107 trames — 58,5 % d'entre elles** ; la trame la plus dense en portait 1 207 et la pire, à la seconde 171, en portait 17 640. Sur l'ensemble des 10 949 tops du film, le compte est de 7 749 124 paires. Après sélection, le même journal donne **0 paire à chaque top** : aucune image du film ne porte deux noms superposés. Contrôle par les pixels, sur les trames du film encodé : 75 paires de boîtes lues en chevauchement sur 46 des 179 trames (25,7 %, au plus 3 sur une même trame) pour le film précédent ; **1 paire sur 1 trame** (0,6 %) pour le film livré — deux fragments d'un même nom, `twin_pairs.d`, à la seconde 156.

**Ce que la dé-collision coûte.** Un nom écarté n'est pas déplacé, il disparaît. Sur l'ensemble des 10 949 tops du film, le moteur avait en moyenne 67,1 noms candidats devant lui et n'en garde que 15,7 ; à l'OCR, le film livré fait lire 9,4 étiquettes par trame contre 11,5 pour le précédent, et 40 contre 54 à la seconde 151. C'est le prix de l'absence de chevauchement : il est mesuré, et le reste du film — le choix des noms qui restent — est ce qui le rend acceptable.

**La stabilité de l'image.** Un second défaut se voyait à l'œil : le jeu de noms clignotait à la cadence des commits — un nom disparaissait dès qu'un voisin bougeait, alors qu'il était toujours candidat. Deux rendus ont été comparés avec le même instrument, le journal du binaire : celui qui départage les candidats par alpha (87,9 % des noms retenus le restent au top suivant, 11,3 % sont déplacés, 0,9 % disparaissent ; durée de vie moyenne d'un nom retenu 8,23 tops) et celui du film livré, qui départage d'abord par le rang tenu au top précédent (**98,4 %** restent retenus, 0,2 % sont déplacés, 1,4 % disparaissent ; durée de vie moyenne **61,01 tops**, médiane 35, plus longue 2 445). L'écart entre les deux durées de vie mesure le clignotement supprimé.

**Aucun nom ne reste allumé.** Toujours sur ces 179 trames, l'étiquette la plus persistante est `scripts`, présente sur 29 d'entre elles (16 %) et jamais plus de 10 trames d'affilée ; `docs` suit avec 20 trames (11 %) et des séries de 5 au plus, `tests` avec 18 trames (10 %) et des séries de 6. Le plus gros répertoire de tête, `MyIA.AI.Notebooks`, apparaît — entier ou découpé par l'OCR — sur 40 trames (22 %), le plus souvent sous sa forme de **hub** : un gris à 35 % d'opacité qui l'ancre dans l'image sans l'occuper. C'est la réponse au défaut constaté : le graphe est légendé là où il travaille, pas sur ses seules racines.

**Ce que portent les noms, à l'échelle 1.** Les images 09 et 10 découpent la même fenêtre — 1920×1080 pixels pris en (600, 400) dans la trame 4K — à la seconde 151 de deux films (bandeau du 2026-09-06) : avant dé-collision (image 09), puis dans le film livré (image 10). À cette seconde, le journal du moteur retient 65 noms sur la trame entière : 5 étiquettes de hub en gris (`images`, `screenshots`, `twin_pairs.d`, `Grothendieck`), 2 sous un hub nommé et 58 hors des hubs, du second niveau (`MyIA.AI.Notebooks`, `docs`, `scripts`) aux feuilles (`Conway`, `kelly_lean`, `PyMC`, `Z3-API`). Dans la seule fenêtre découpée, ce sont 166 noms candidats, 46 retenus, 991 paires de boîtes qui se seraient recouvertes, 0 après sélection ; sur la trame entière, 219 candidats, 65 retenus, 1 207 paires avant, 0 après. L'OCR des trames entières, dans la même fenêtre, lit 34 étiquettes avant (3 noms entiers : `tests`, `prover`, `scripts` ; 2 paires qui se chevauchent) et 27 après (2 noms entiers : `Grothendieck`, `scripts` ; 0 paire), le plus souvent des queues de noms longs. Le gain n'est pas dans le nombre de noms lus entiers (3 puis 2) : il est dans l'absence de superposition.

La chaîne qui a produit la première version, gardée ici comme point de comparaison, se mesure sur le même extrait, par OCR à une lecture par seconde, en comptant les lignes de texte autres que la date : 151 lignes et jusqu'à 25 noms simultanés en profondeur 2 ; 66 lignes et 10 noms en profondeur 1 ; 41 lignes et 9 noms en ajoutant `--max-file-lag 0.3`. Sur cet extrait le dernier nom s'éteint à 13 s, 10 s puis 6 s, et le troisième film dure 12,4 s au lieu de 17,0 s — l'écart entre les deux fenêtres de fichiers fait 4,7 s. Sur le premier film, la même mesure donne 828 lignes sur 182 trames (moyenne 4,55 par trame), un maximum de 12 vers 150 s, et plus aucun nom après 175 s. La police des noms passe de 26 à 20 : en 4K, les étiquettes que l'OCR restitue mesurent 30 à 38 pixels de haut.

Trois bornes de méthode subsistent. L'OCR de Windows lit mal un nom en fondu ou masqué par un autre, et il n'a pas lu l'heure sur tous les bandeaux du film, alors que l'encre des chiffres y est : ces comptes sont des ordres de grandeur, pas des énumérations. Les heures manquantes des trames clés ont été relues par gabarit sur les glyphes du bandeau, puis recoupées sur les trames voisines et sur l'horodatage des commits — pour la trame du 14 juin 2026, l'heure ainsi lue (22:56:51) est exactement celle du commit affiché. L'OCR d'une découpe, lui, déplaçait les boîtes de 60 à 85 pixels : les positions ne viennent que du journal du moteur, de l'OCR sur trame entière ou d'un OCR sur région isolée. Enfin un compte ne dit pas ce qu'un spectateur voit : le film livré a été mesuré par le journal du moteur et par OCR, et ces instruments ne jugent ni le rendu d'un nom en fondu, ni la lisibilité d'une image à l'œil ; seul un visionnage le dit, et il porte sur la copie du Drive, qui n'est pas versionnée avec le dépôt.

**Jalons de l'historique** — premier commit qui ajoute un fichier du périmètre, lu par `git log --reverse --no-renames --diff-filter=A --name-only -- <motif>` ; la date est celle de l'**auteur**, dans son fuseau :

| Date | Commit | Motif | Jalon |
|------|--------|-------|-------|
| 2022-08-19 | `9278c78` | `.` | Premier commit du dépôt |
| 2024-05-14 | `190682b` | `*.ipynb`, `*.csproj` | Premier carnet Jupyter et premier projet .NET |
| 2024-05-20 | `3d806da` | `*.cs` | Premier fichier C# |
| 2024-11-18 | `a15299d` | `MyIA.AI.Notebooks/Search/` | Première série Search (GeneticSharp) |
| 2025-01-31 | `a7848f0` | `MyIA.AI.Notebooks/GenAI/` | Première série GenAI |
| 2026-01-23 | `c3bf482` | `*.lean`, `MyIA.AI.Notebooks/SymbolicAI/Lean/` | Premier fichier Lean et dossier `SymbolicAI/Lean/` |
| 2026-01-27 | `ec61fd5` | `*GameTheory*` | Première série GameTheory |
| 2026-02-02 | `806ecf1` | `*QuantConnect*` | Premier projet QuantConnect |
| 2026-06-11 | `34d9dba` | `MyIA.AI.Notebooks/SymbolicAI/Z3/` | Première série Z3 / SMT, rangée sous `SMT/` le 2026-06-13 (`9aaad5c`) |

Un fichier **déplacé ou renommé** compte pour un ajout à son nouveau chemin, puisque aucun renommage n'est suivi. Un motif de nom (`*GameTheory*`) donne donc le premier instant où un fichier répondant au motif existe dans l'arbre, quel que soit son chemin ; un motif de dossier donne la création de ce dossier : le premier carnet nommé `Z3` date du 2024-05-19 (`1617c61`, `Sudoku-4-Z3.ipynb`), son dossier `Z3/` du 2026-06-11, et le dossier `SMT/` où il est rangé du 2026-06-13, jour du déplacement.

**Trames clés.** Chaque image est une trame extraite du film, réduite à 1600×900 pour le dépôt (de 15 à 198 Ko), et sa date est celle que Gource dessine lui-même en haut, en anglais comme le binaire le fait : la provenance est dans l'image, pas dans une correspondance externe. Six trames sont ancrées sur les jalons du tableau ci-dessus, la septième sur la zone la plus dense du film, la huitième sur la dernière seconde datée ; la neuvième est une découpe à l'échelle 1 de la trame la plus dense du film précédent, la dixième la même découpe dans le film livré — pour juger la lisibilité des étiquettes sans réduction, et l'effet de la dé-collision à l'identique. Pour chacune, deux mesures indépendantes se lisent côte à côte : la date et les noms lus par OCR sur la trame, et l'arbre que git avait à cet instant (`git ls-tree -r` sur le dernier commit antérieur à l'heure du bandeau).

![2022-08-21 : le premier commit, trois fichiers à la racine](assets/gource/01-2022-08-naissance.jpg)

*Bandeau : dimanche 21 août 2022, 15:38:09. Trois fichiers à la racine, aucun répertoire — il n'y a donc rien à nommer, et l'OCR n'y lit aucune étiquette. L'arbre est exactement celui du premier commit, daté du 19 août à la même heure (15:38:09) : entre les deux, aucun fichier n'a été ajouté.*

![2024-05-16 : les premiers carnets, un seul répertoire](assets/gource/02-2024-05-premiers-carnets.jpg)

*Bandeau : jeudi 16 mai 2024, 02:11:34. Six fichiers et un seul répertoire de premier niveau, `MyIA.AI.Notebooks` ; l'arbre est celui du commit du 14 mai, qui fait entrer le premier carnet Jupyter et le premier projet .NET — la trame tombe deux jours plus tard. L'OCR y lit deux fragments, dont un seul nom reconnaissable : `l. Notebooks`, la fin de `MyIA.AI.Notebooks` découpée par le fondu. Le répertoire est nommé parce qu'il vient de changer, et son nom s'éteint 0,6 s plus tard.*

![2024-11-20 : trois répertoires, la première série Search](assets/gource/03-2024-11-premieres-series.jpg)

*Bandeau : mercredi 20 novembre 2024, 17:43:24. Cinquante-six fichiers et trois répertoires de premier niveau (`.vscode`, `MyIA.AI.Notebooks`, `MyIA.AI.Shared`), l'arbre laissé par le dernier commit du 19 novembre. La première série Search (GeneticSharp) est entrée le 18. Quatre étiquettes sont lues, dont une seule entière, `Search` ; les autres sont des fragments (`ylA.Al.Notebooks`, `DF.Net`, `Sem ntic-Ke ne`).*

![2025-01-31 : l'entrée de GenAI dans l'historique](assets/gource/04-2025-02-entree-genai.jpg)

*Bandeau : samedi 1ᵉʳ février 2025, 01:10:06. Soixante-deux fichiers et trois répertoires, l'arbre du commit de 18:55 la veille — celui qui fait entrer la série GenAI ; la trame tombe plus de six heures plus tard. L'OCR y lit quatre lignes, dont une seule est un nom, `Search` ; les trois autres ne sont que des paquets de glyphes.*

![2026-01-25 : les premiers fichiers Lean](assets/gource/05-2026-01-serie-lean.jpg)

*Bandeau : dimanche 25 janvier 2026, 23:07:53. Mille trente-sept fichiers et douze répertoires de premier niveau, seize fois plus que la trame précédente ; l'arbre est celui du dernier commit antérieur, daté du 24 janvier. Les premiers fichiers Lean sont entrés deux jours plus tôt (2026-01-23), sous `MyIA.AI.Notebooks/SymbolicAI/Lean/` : cinq à cette date. L'OCR y lit onze étiquettes, toutes partielles — un nom se découpe dès qu'un voisin le recouvre : `enai-image`, `ab3-CV crying`, `cripts`, `G hAl`, `N04-lmages-Applications`.*

![2026-06-14 : Z3 / SMT, au lendemain de son rangement sous SMT](assets/gource/06-2026-06-z3-smt.jpg)

*Bandeau : dimanche 14 juin 2026, 22:56:51 — l'heure est celle du commit affiché, une mise à jour de sous-module. Cinq mille quatre cent soixante-quatre fichiers et onze répertoires de premier niveau ; la série Z3 / SMT a été rangée sous `SMT/` le 13, la veille. L'OCR y lit quatorze étiquettes : `docs` et `archive` entiers, des fragments — `sc•réenshots`, `oAf.Noteb o s`, `nners-fast-downward`, `Qiebook tools` — et des restes illisibles.*

![2026-09-06 : dix-huit répertoires, la densification](assets/gource/07-2026-09-densification.jpg)

*Bandeau : dimanche 6 septembre 2026, 22:44:12. Neuf mille cent quarante-trois fichiers et dix-huit répertoires de premier niveau — le maximum des huit trames — et l'une des trames les plus denses du film : l'OCR y compte quarante étiquettes, juste sous le pic de la lecture (quarante et une, sur la trame 151). Les noms entiers y voisinent avec les fragments : `screenshots`, `Grothendieck`, `scripts`, à côté de `pro•er`, `ests`, `ra$ing.Backtester`, `-vs-me lpy`. C'est cette trame que découpent les images 09 et 10, à l'échelle 1.*

![2026-11-26 14:46:43 : l'état final](assets/gource/08-2026-11-etat-final.jpg)

*Bandeau : jeudi 26 novembre 2026, 14:46:43 — l'heure du dernier commit du rendu, et celle sur laquelle la date se fige pour les dix dernières secondes. Dix-neuf mille cent quarante et un fichiers et treize répertoires de premier niveau, les projets .NET repartis sous `dotnet/`. L'OCR y lit onze étiquettes, une seule entière : `Images` ; les autres sont des fragments de noms connus (`Ss Ereenshots`, `mages`, `rkflows`, `ests`, `otebookS tools`, `win_pairs.d`) ou des restes (`-metada`, `r •nation`, `o -ca paigns-2026q3`). Plus rien ne bouge, et les hubs restent nommés — c'est leur fonction.*

![2026-09-06, la trame la plus dense découpée à l'échelle 1 : hubs en gris, nœuds en transformation en clair](assets/gource/09-2026-09-controle-hubs-echelle-1.jpg)

*Découpe de la seconde 151 du film précédent — une fenêtre de 1920×1080, sans réduction, si bien que chaque nom y garde sa taille de rendu (30 à 38 pixels de haut pour un nom complet). Les deux registres s'y lisent côte à côte : en gris, les étiquettes de hub (`MyIA.AI.Notebooks`, `docs`, `scripts`, `tests`, `prover`) ; en clair, les nœuds qui changent à cette seconde-là (`ICT-Series`, `SymbolicAI`, `GameTheory`, `QuantConnect`, `GenAI`, `SocialChoice`, `Part4-Metaheuristics`, `MGS-vs-mealpy`, `04-NeuroSymbolic-EML-precursor-SL12`). Au centre-gauche, un paquet de noms se chevauchent et aucun ne s'y lit entier : c'est la borne que la dé-collision fait disparaître dans l'image suivante. Avec la suivante, c'est la seule image de la série qui ne soit pas réduite, d'où ses 471 Ko.*

![2026-09-06, la même découpe dans le film livré : plus aucune superposition](assets/gource/10-2026-09-controle-decollision-echelle-1.jpg)

*La même fenêtre (1920×1080 pixels pris en (600, 400) dans la trame 4K), à la seconde 151 du film livré. Les deux films ne datent pas cette seconde du même instant (21:43:06 pour le précédent, 22:44:12 pour le livré) : la comparaison porte sur la règle de sélection des noms, pas sur une scène identique au commit près. Aucun nom n'y chevauche son voisin — le journal du moteur compte 991 paires de boîtes qui se seraient recouvertes avant sélection dans cette fenêtre, et aucune après. Les hubs restent en gris, les nœuds en transformation en clair ; les noms entiers que l'OCR lit dans la fenêtre sont au nombre de deux (`Grothendieck`, `scripts`), contre trois avant (`tests`, `prover`, `scripts`) — le gain n'est pas dans le nombre de noms, il est dans l'absence de superposition.*

![2026-11-26, la trame finale du film v5 : la boîte d'encre occupe 45 % de la largeur et 92 % de la hauteur du cadre](assets/gource/11-2026-11-trame-finale-v5.jpg)

*Bandeau : jeudi 26 novembre 2026, 14:46:43 — la trame finale du film v5, la même scène que l'image 08 (les deux films partagent le journal ; seule la durée d'affichage des noms les distingue). Elle ouvre le relevé hebdomadaire demandé sur #28070 : suivre d'une vue d'ensemble l'équilibre de la structuration du dépôt. Mesurée sans modèle de vision (`assets/gource/mesurer_equilibre.py trame`, sur le JPEG committé à mi-échelle) : l'encre occupe 7,9 % de la trame et sa boîte englobante, bandeau de date compris, 45 % de la largeur du cadre pour 92 % de sa hauteur — plus de la moitié de la largeur reste vide. La masse se tient en haut (ligne 2 de la grille 12×8 : jusqu'à 86 % d'encre par case), puis descend par une seule colonne à droite (colonnes 6 à 8), seule à porter de l'encre jusqu'à la dernière ligne de cases ; sur la trame 4K d'origine, les mêmes mesures donnent 7,7 % d'encre et 88,6 % pour la case la plus dense.*

![2026-11-26, la trame de la 172e seconde : les noms y rendent la colonne lisible](assets/gource/12-2026-11-trame-172s-v5-noms.jpg)

*Même bandeau, dix secondes plus tôt. L'OCR y relève bien plus de lignes de texte hors bandeau que sur la trame finale : c'est l'instant où les noms se lisent (`MGS-vs-mealpy`, `pptx-reference`, `notebook_tools`, fragments de `twin_pairs.d` et de `complexity-07c-bilan-mathocalypse`), alignés sur la colonne descendante. La branche qui ploie est celle-là : `scripts/notebook_tools/twin_pairs.d` concentre à lui seul des centaines d'entrées directes à la révision du journal, et il a encore grossi depuis — `mesurer_equilibre.py poids --contre` chiffre la comparaison entre deux révisions épinglées, comme le relevé du fil #28070 le fait pour celles du jour. Le contrôle attendu du miroir #31742 se lira sur cette même mesure : la boîte d'encre de la trame finale, dépliée par série.*

![2026-12-21, la trame finale du film v6 : la boîte d'encre ne couvre plus que 39 % de la largeur du cadre, et un disque lourd termine la colonne](assets/gource/13-2026-12-trame-finale-v6.jpg)

*Bandeau : lundi 21 décembre 2026, 10:07:13 — l'heure du commit `8b1fb40e`, le dernier du journal : c'est le relevé du 21/12/2026, rendu au même réglage que l'image 11 (`t03`) depuis un journal capturé ce jour-là. Mesurée comme elle, sur le JPEG committé : l'encre occupe 7,2 % de la trame (7,9 % en v5) et sa boîte englobante 39 % de la largeur du cadre (45 % en v5) pour la même hauteur, 92 % ; sur la trame 4K d'origine, 6,9 % d'encre et 87,8 % pour la case la plus dense (7,7 % et 88,6 % en v5). L'arbre s'est donc **allongé** plus qu'il ne s'est élargi, en un mois où son nombre de fichiers a crû de 27 % — la caméra cadre sa hauteur, et sa largeur relative recule : la masse du haut tient dans les colonnes 4 à 7 de la grille, et une seule colonne, la septième, porte l'encre jusqu'à la dernière ligne de cases. Elle aboutit à un disque rose que l'œil voit d'abord, sous l'étiquette `twin_pairs.d`, dont les fichiers directs ont crû de 61 % depuis le relevé précédent. Le miroir #31742, qui devait le déplier, n'est pas encore fusionné ; la mesure dit ce qu'il a laissé faire.*

![2026-12-21, la trame de l'image 5 361 : la colonne descendante, nommée de bout en bout](assets/gource/14-2026-12-trame-5361-v6-noms.jpg)

*Même bandeau — le journal est épuisé, seule la caméra bouge encore —, dix secondes plus tôt (image 5 361 sur 5 661). L'OCR de Windows y lit, hors bandeau, les noms qui jalonnent la colonne, le plus souvent en fragments : `ICT-Series`, `pptx-reference`, `workflows`, `size_ceilings.d`, `notebook_tools`, `tests`, `win_pairs.d` ; à l'œil, `SemanticKernel` et `screenshots` se lisent aussi. `script_size_ceilings.d` est un répertoire né dans le mois, absent du relevé du 26/11 : la colonne est celle de `scripts`, qui compte désormais un tiers de fichiers de plus que `MyIA.AI.Notebooks`.*

![2026-12-28, la trame finale du film v7 : la boîte d'encre recouvre 55 % de la largeur du cadre, et la branche de scripts descend en diagonale vers le disque de twin_pairs.d](assets/gource/15-2026-12-28-trame-finale-v7.jpg)

*Bandeau : lundi 28 décembre 2026, 11:52:05 — l'heure du commit `da4345f2`, le dernier du journal : c'est le relevé du 28/12/2026, rendu par le workflow hebdomadaire au réglage des images 11 et 13 (`t03`), depuis un journal capturé au lancement du rendu ; c'est la dernière image du film, la 5 750ᵉ. Mesurée comme elles, sur le JPEG committé à 1600×900 : l'encre occupe 9,3 % de la trame (7,2 % en v6) et sa boîte englobante, bandeau compris, 55 % de la largeur du cadre (39 % en v6) pour 91 % de sa hauteur (92 %) ; sur la trame 4K d'origine, 8,8 % d'encre et 86,7 % pour la case la plus dense (6,9 % et 87,8 % en v6). La part d'encre dépend peu du filtre de réduction — sur cette trame réduite par six filtres de Pillow, elle va de 9,26 % à 9,33 % —, et l'écart avec v6 (2,1 points) n'en vient pas. Le bandeau a la même largeur dans les deux films, sur les lignes 8 à 19 ; l'arbre seul va de 48 à 824 px de haut (de 48 à 836 en v6) et de 348 à 1228 px de large (de 508 à 1136). À hauteur tenue — 776 px contre 788 —, il est donc **40 % plus large** qu'une semaine plus tôt : 160 px gagnés à gauche, 92 à droite, pour un centre à peine déplacé (788 px, contre 822). Plus long que large en v6 (largeur sur hauteur : 0,80), il est plus large que long en v7 (1,13). Sur la grille de cases (lignes et colonnes numérotées depuis 0), la masse du haut tient dans les colonnes 3 à 6 (4 à 7 en v6) ; la case la plus chargée de chaque ligne tombe, des lignes 1 à 7, dans les colonnes 4, 4, 6, 6, 7, 8 et 8 — en v6, 5, 5, 6, puis 7 quatre fois : le bas de l'arbre, tenu par une seule colonne la semaine précédente, s'incline désormais vers la droite. Le journal des boîtes nomme ce que l'œil voit : sur le dernier top, quatorze noms, tous des étiquettes de hub. Sur la gauche, la couronne des séries (`Complexity`, `GameTheory`, `ICT-Series`) ; au centre, `reference`, `images`, `pptx-reference` et `workflows` ; sur la droite, la branche de `scripts`, qui descend en diagonale par `ci`, `notebook_tools` et `tests` jusqu'à `twin_pairs.d`, chacun plus bas et plus à droite que le précédent — la case de son disque rose, colonne 8, ligne 6, tient 82 % d'encre. À la taille du dépôt, l'OCR de Windows n'y lit aucune ligne, bandeau compris ; sur la trame 4K, il lit le bandeau et onze lignes de noms, dont deux entières (`tests`, `pptx-reference`) ; les autres sont tronquées ou dénaturées (`Images`, `Theory`, `ICT-Serie`, `otebook tools`, `win_paj`).*

![2026-12-20, la trame de l'image 5 361 : la branche de scripts, nommée de haut en bas jusqu'au disque de twin_pairs.d](assets/gource/16-2026-12-28-trame-5361-v7-noms.jpg)

*Bandeau : dimanche 20 décembre 2026, 00:23:13 — treize secondes avant la fin (image 5 361 sur 5 750). Sur son top, le journal du moteur retient 42 noms, dont 14 de profondeur 3 au plus : c'est le maximum des vingt dernières secondes, et la dernière image qui l'atteint. L'encre y occupe 14,8 % de la trame et sa boîte 68 % de la largeur du cadre, contre 9,3 % et 55 % sur l'image 15 — et 10,2 % et 40 % sur l'image 14, son homologue de la semaine précédente, qui ne rejoue pas la même scène. Le journal dit ce qui est dessiné, l'OCR ce qui se lit à la taille du dépôt : hors bandeau, 19 rangées de texte sur le JPEG committé, aucun nom entier (`otebook tools`, `airs.d`, `ssion-03-lz77`, `ystems-01 -perception-vers- action-c`, `ory- 12-reputationgames`). La branche de `scripts` s'y nomme de haut en bas — `scripts`, `argumentation`, `lean`, `notebook_tools`, `figures_inventory`, `_archive`, `tests`, `twin_pairs.d` — et se termine au disque rose de `twin_pairs.d`, suivi en bas à droite de trois noms de ses sous-répertoires : `compression-03-lz77`, `agentsystems-01-perception-vers-action-c`, `gametheory-12-reputationgames`. Autour de la racine se tiennent les noms de premier niveau (`MyIA.AI.Notebooks`, `docs`, `slides`, `tests`, `scripts`) et, sous `.github`, `workflows` ; à leur gauche, la couronne des séries (`Lean`, `Sudoku`, `Droit`, `GenAI`, `research`, `04-Audiobook`). À l'œil, de longs traits verts partent de la racine vers le bas de la branche de `scripts`.*

**Le relevé du 21/12/2026, en chiffres.** `mesurer_equilibre.py poids c65f61c83 --contre 8b1fb40e8`, entre les deux révisions de journal (26/11 et 21/12) : le dépôt gagne 27 % de fichiers. La croissance va pour les trois quarts à `scripts` (+51 %), pour un cinquième à `MyIA.AI.Notebooks` (+14 %) ; `docs` en prend quelques pour cent et `slides` recule légèrement. Les répertoires qui grossissent le plus, en fichiers directs, sont de l'outillage : `scripts/tests` (+49 %), `scripts/notebook_tools/twin_pairs.d` (+61 %), `scripts/notebook_tools/rust_conformance.d` (triplé), `scripts/ci` (+73 %), `scripts/coordination` (+90 %). Côté carnets, la plus forte hausse directe, loin derrière, est `MyIA.AI.Notebooks/GameTheory`. Lu sur l'image 13, cet écart a une forme : un arbre plus long que large, qui pèse sur une branche plutôt qu'il ne s'étale en séries.

**Le relevé du 28/12/2026, en chiffres.** `mesurer_equilibre.py poids da4345f28b --contre 8b1fb40e8`, entre les deux révisions de journal (21/12 et 28/12) : le dépôt gagne 13 % de fichiers (3 225) en sept jours, après 27 % en vingt-cinq. La croissance va pour les trois quarts à `scripts` (+21 %), pour un cinquième à `MyIA.AI.Notebooks` (+7 %) ; `docs` gagne 9 % et `slides` 1 %. `scripts` compte désormais une fois et demie autant de fichiers que `MyIA.AI.Notebooks` (14 475 contre 9 509), contre un tiers de plus la semaine précédente. Lue un niveau plus bas, elle est plus concentrée encore : `scripts/notebook_tools` prend 2 270 des 2 476 gagnés par `scripts` (92 %), et `twin_pairs.d` seul 1 913 — 59 % de la croissance du dépôt. Le compte des fichiers directs n'en montre qu'une part : `scripts/notebook_tools/twin_pairs.d` passe de 615 à 657 en direct (+42, soit +7 %), mais de 8 393 à 10 306 en récursif (+23 %), ses sous-répertoires directs passant de 614 à 656 ; c'est donc par ses sous-répertoires qu'il a grossi. Les autres fortes hausses, en fichiers directs, sont de l'outillage : `scripts/notebook_tools/rust_conformance.d` (208 → 445), `scripts/tests` (856 → 921), `docs/reference/rename-ledger.d` (54 → 105), `scripts/ci` (279 → 308) ; un répertoire neuf paraît, `scripts/notebook_tools/rust_crate_map.d` (51). Côté carnets, `MyIA.AI.Notebooks/SciencesCalcul` plus que double, de 484 à 1 081 en toute profondeur : 254 y arrivent par un déménagement — le répertoire `Grothendieck` quitte `SymbolicAI/Lean` pour `SciencesCalcul/Mathematiques` —, 152 naissent dans deux séries neuves sous `Mathematiques`, `Noeuds` (80) et `Serre100` (72), et le reste se répartit entre `Complexity` (+43), `Physique` (+40), `Biologie` (+18) et les autres ; la série `GameTheory` en gagne 82. Lu sur l'image 15, cet écart a une forme : à hauteur tenue, l'arbre s'est élargi de 40 %, à gauche comme à droite — et le miroir de `twin_pairs.d` (#31742) n'a toujours pas migré : sa PR de migration (#32023) est ouverte au 28/12/2026.

Le relevé, son mode opératoire et son calendrier vivent dans [l'issue de suivi](https://github.com/jsboige/CoursIA/issues/31751) ; l'instrument est versionné à côté des autres, pour qu'un lecteur puisse refaire les comptes. L'instrument demande Pillow (`pip install pillow`) ; sa sous-commande `poids` lit un clone local qui contient les révisions comparées. Une trame prise en cours de film ne sert pas de relevé : la caméra n'y est pas encore stabilisée — c'est une scène de travail, pas une vue d'ensemble. Seule la trame finale, caméra stabilisée par `--stop-at-end`, montre l'arbre entier. Un relevé hebdomadaire ne se compare qu'à format, seuil et révision constants : la part d'encre dépend du seuil de binarisation et de la taille de la trame, la boîte d'encre beaucoup moins ; le découpage `--tuiles` ne rend qu'une tuile sur le JPEG à mi-échelle, il ne vaut qu'à l'échelle pleine.

**Comment la reproduire** (procédure reproductible) :

1. **Prérequis** : un système Debian/Ubuntu avec `build-essential pkg-config libgl1-mesa-dev libglu1-mesa-dev libfreetype6-dev libpcre2-dev libglew-dev libglm-dev libboost-filesystem-dev libboost-system-dev libpng-dev libsdl2-dev libsdl2-image-dev`, **ffmpeg** dans le PATH, et un clone **complet** du dépôt (pas shallow — Gource lit tout l'historique, et sur un clone superficiel il produit une animation tronquée **sans erreur**). Gource est un client **OpenGL** : les paquets ci-dessus lient le moteur graphique, ils ne fournissent pas d'affichage, et le rendu en demande un. Les films v2, v3 et v4 ont été rendus sous Ubuntu dans WSL2 à travers **WSLg** (`DISPLAY=:0`, `/mnt/wslg` présent), sans serveur X virtuel ; les films antérieurs — 1024×768, 1080p et le premier 4K — l'ont été sous Windows, avec le binaire officiel de la 0.53, sur le bureau de la machine. Le film v6 (21/12/2026), lui, a été rendu **sans affichage** : dans le serveur X virtuel de `xvfb-run` (paquet `xvfb`), écran de 3840×2160 en 24 bits, `DISPLAY` et `WAYLAND_DISPLAY` retirés de l'environnement pour que Gource ne trouve pas WSLg — 5 661 images en 1 050 s, décodées de bout en bout. `render-film.sh --headless` porte cette enveloppe ; lancé depuis un shell où `DISPLAY=:0` était posé, sur les 400 premières lignes du journal, il a rendu 1 547 images (51,6 s de film) en 169 s. C'est la condition d'un rendu planifié, sur une machine sans bureau.
2. **Binaire étiqueté** : `MyIA.AI.Notebooks/GenAI/Vibe-Coding/assets/gource/build-gource.sh` compile la 0.53 avec les trois patches et installe `bin/gource` sous `$HOME/gource-0.53-labels` (`--tarball` évite le téléchargement quand l'archive est déjà là). Le script termine en imprimant les neuf options ajoutées.
3. **Journal figé** : Gource sait rejouer le dépôt directement, mais deux versions ne se comparent qu'à entrée identique. Le film est donc rendu depuis un journal capturé une fois (`--output-custom-log`), que le rendu rejoue ensuite. Le journal des films livrés a été capturé à la révision `c65f61c8320afd7ed71b785a640644562941181e` — `main` au 2026-11-26 14:46:43 — : 97 251 événements de fichier, un par ligne, sur 21 625 instants de commit. Une copie en est gardée à côté des films, dans le dossier Drive `MyIA/IA/CoursIA-artefacts/`, sous le nom `gource-main.log`. Son empreinte se prend **fins de ligne normalisées** : SHA-256 `327513db98364bd7506e14e14453f880f5d1d45750627cddd4343d48fc70363e`. Le binaire officiel 0.53 de Windows écrit le journal en fins de ligne CRLF, et la copie du Drive, capturée ainsi, porte à l'octet `f7692da995cdc665c88ceb27562cd275bdd076e8f34c723904f48e6b92e170a2` ; le binaire étiqueté, sous Ubuntu, écrit le même journal en LF. Recapturé le 21/12/2026 à cette même révision sous Linux, le journal redonne les mêmes lignes à l'identique : les deux fichiers ne diffèrent que par leurs fins de ligne, et l'empreinte normalisée est la même. Pour le recapturer sans toucher au clone de travail, sur un clone complet :

   ```bash
   git worktree add --no-checkout --detach ../gource-c65f61c8 c65f61c8320afd7ed71b785a640644562941181e
   gource --output-custom-log gource-main.log ../gource-c65f61c8
   tr -d '\r' < gource-main.log | sha256sum
   ```

   `assets/gource/render-film.sh --capture` exécute ces trois commandes, compare l'empreinte obtenue à celle qui précède et refuse au-delà ; `--check` ne capture rien et se contente de contrôler les prérequis et l'empreinte d'un journal déjà présent. Un worktree créé par `--no-checkout` n'a aucun fichier extrait : `git worktree remove` le refuse alors (« contains modified or untracked files ») et `--force` n'est pas employé ici — le script retire le seul fichier `.git` qu'il a créé, puis le répertoire vide, puis l'entrée de registre par `git worktree prune`.

   Le journal ne sort pas du moteur de rendu mais de `git log` (`--pretty=format:user:%aN%n%ct --reverse --raw --no-renames`), lu par Gource ; les patches du binaire étiqueté ne touchent pas ce lecteur. Chaque événement y porte l'horodatage de **commit** de son commit, pas celui de son auteur, et les fusions comme les commits vides n'y écrivent rien. Le format est celui du journal « custom » de Gource, quatre champs par ligne (`horodatage|auteur|action|chemin`, actions `A`, `M`, `D`), dans les fins de ligne du système qui le capture (CRLF sous Windows, LF sous Linux), sans adresse de courriel ni empreinte.

   Ce qui se reproduit, aux fins de ligne près, c'est cette entrée, et non le film. Le film est un rendu **OpenGL** multi-échantillonné : deux rendus lancés depuis le même journal peuvent différer d'un bit sans que la procédure soit en faute, et leur égalité binaire n'a **pas** été mesurée ici. Ce que la procédure garantit, ce sont les ingrédients — la révision, le journal ci-dessus par son empreinte, les réglages de l'étape 4 — pas le fichier vidéo lui-même.

4. **Rendu** (depuis la racine du clone ; `-s 0.25` = 0,25 s de vidéo par jour d'historique, l'auto-skip de Gource compresse les périodes sans commit) :

   ```bash
   gource --log-format custom --viewport 3840x2160 --multi-sampling \
          --hide filenames,usernames,mouse \
          --dir-name-depth 5 --dir-name-time 0.6 --dir-name-direct \
          --dir-name-hubs 100 --dir-name-hub-alpha 0.35 \
          --dir-name-decollide --dir-name-gap 8 \
          --dir-label-boxes boxes-v4.tsv --dir-label-boxes-every 1 \
          --dir-font-size 20 --file-font-size 12 --max-file-lag 0.3 \
          -s 0.25 -r 30 --stop-at-end --output-ppm-stream - gource-main.log \
     | ffmpeg -y -v error -r 30 -f image2pipe -vcodec ppm -i - \
              -c:v libx264 -crf 18 -preset medium -pix_fmt yuv420p \
              gource-coursia-history-v4-2160p.mp4
   ```

   Le flux d'images intermédiaire (de l'ordre de 10 Go de PPM en 4K pour l'extrait dense) passe par le tube : il ne touche pas le disque. Le film précédent se rend avec la même commande, sans les options de dé-collision et de journal : c'est la seule différence de réglage entre les deux films, qui partagent le même journal. La variante `t03` se rend avec la même commande, où `--dir-name-time 0.3` remplace `0.6` et `boxes-v5.tsv` remplace `boxes-v4.tsv` : c'est la seule différence de réglage entre les deux films.

   `assets/gource/render-film.sh` porte cette commande, de la capture au film : `--capture` refait l'étape 3 à la révision figée, le rendu par défaut écrit le film livré, `--dir-name-time 0.3 --boxes boxes-v5.tsv --out gource-coursia-history-v5-2160p-dirname03.mp4` produit la variante v5, `--check` mesure les prérequis et l'empreinte sans rien rendre, et `--headless` rend sans affichage, sous `xvfb-run`. Le film v6 s'obtient avec `--log gource-main-8b1fb40e.log --rev 8b1fb40e8a40391087568bd99065e61be0a0cb6e --sha256 f594e63121da730be46530da69f82cebdba5a004822c17bba33fce70c8cb1a73 --dir-name-time 0.3 --boxes boxes-v6.tsv --out gource-coursia-history-v6-2160p.mp4 --headless` ; sans la copie du Drive, lancer d'abord la même commande avec `--capture` (ou `--all`, qui capture puis rend). Il ne promet pas deux rendus identiques : il garantit l'entrée — révision, journal et son empreinte, réglages — pas le flux OpenGL, qui reste multi-échantillonné et non comparable à l'octet. `boxes-v4.tsv` et `boxes-v5.tsv` ne sont pas des entrées : ce sont les journaux de boîtes que le rendu écrit (`--dir-label-boxes`), et que `analyse_journal.py` relit.

   **Le rendu hebdomadaire** (depuis le 24/12/2026) : `.github/workflows/gource-weekly.yml` est déclenché chaque lundi à 05:07 UTC, ou à la main. Il clone l'historique complet, compile le binaire étiqueté, puis lance `render-film.sh --all --headless --rev "$(git rev-parse HEAD)" --dir-name-time 0.3 --allow-log-mismatch` (sorties et `--gource` omis ici), sous `xvfb` : le journal est capturé à la tête de `main`, le film rendu sans affichage et le journal des boîtes écrit à chaque top. Quatre fichiers en sortent, publiés en artéfact et conservés 90 jours : le film, le journal, le journal des boîtes et une image dite de fin. L'empreinte figée de l'étape 3 ne s'applique pas à une tête qui bouge : `--allow-log-mismatch` est donc passé sciemment, et le script imprime l'empreinte du journal capturé, en avertissant deux fois qu'elle diffère de celle du journal de référence. L'image dite de fin est extraite par `ffmpeg -sseof -1` : c'est l'image à une seconde de la fin, pas la dernière (#35360) — sur le film v7, elle en diffère sur 17,7 % des pixels, sans que sa boîte d'encre s'en écarte de plus de deux pixels. Le film v7 du relevé du 28/12/2026 en vient (run `52289242559`, lancé à la main à 11:52 UTC : le tir planifié de ce lundi, à 05:07 UTC, n'a été servi qu'à 14:05 UTC, avec près de neuf heures de retard, comme les autres tirages planifiés du petit matin relevés ce jour-là — son run `52311145023` a réussi, à une révision plus récente de `main`, et son artéfact porte le même nom que celui du premier run ; #35360 en tient le compte) : `render-film.sh` y a capturé `da4345f2`, écrit un journal d'empreinte `126ef7e181395b3d23a00c46e8c9be405e8a6a3b12941b5870bf5092fd879f30` et rendu 5 750 images.

5. **Les films**. Le film livré (v4) a été rendu le 28/11/2026 depuis le même journal : 5 474 images, **182,5 s**, 293 120 563 octets en 3840×2160. La variante `t03` (v5, rendue le 01/12/2026) : mêmes 5 474 images et 182,5 s, 290 770 081 octets, décodée de bout en bout par `ffprobe -count_frames`. Le film du relevé du 21/12/2026 (v6), au réglage de la variante `t03` mais depuis le journal capturé à `8b1fb40e` (`gource-main-8b1fb40e.log`, SHA-256 en fins de ligne normalisées `f594e63121da730be46530da69f82cebdba5a004822c17bba33fce70c8cb1a73`) : 5 661 images, **188,7 s**, 307 539 497 octets, en 1 050 s de rendu ; le lecteur PPM de ffmpeg y a émis quatre avertissements `Invalid maxval: 0`, sans effet mesuré sur le décompte des images, et leur cause n'a pas été établie. Avant le film livré, le film précédent (v2, rendu le 27/11/2026 sans dé-collision) : 350 406 615 octets ; le rendu intermédiaire (v3, dé-collision avec départage par alpha) : 303 016 807 octets ; le premier film 4K (26/11/2026, options de la version 1) : 5 449 images, 181,6 s, 252 631 744 octets. Les rendus antérieurs, gardés dans le même dossier Drive : le 1080p (1920×1080, 6 306 images en 210,2 s, 127 858 763 octets) et la première version (`-b:v 4000k`, sortie 1024×768, 6 258 images en 208,6 s, 119 041 199 octets). Un film 4K pèse environ 250 Mo : c'est la raison pour laquelle il vit hors du dépôt. Le film du relevé du 28/12/2026 (v7), rendu par le workflow `gource-weekly.yml` depuis le journal capturé à `da4345f2` (`gource-main-da4345f2.log`, SHA-256 `126ef7e181395b3d23a00c46e8c9be405e8a6a3b12941b5870bf5092fd879f30`, fins de ligne LF) : 5 750 images, **191,7 s**, 306 378 917 octets ; `ffprobe -count_frames` l'a décodé de bout en bout trois fois — deux dans le workflow, par `render-film.sh` puis par le workflow lui-même, et une après téléchargement —, au même compte ; le lecteur PPM y a émis quatre avertissements `Invalid maxval: 0`, comme sur v6, sur un journal et une machine différents, et la cause en reste inconnue. Chacun de ces neuf films a été décodé de bout en bout par `ffprobe -count_frames`, sans erreur : c'est la preuve de lecture retenue, et le nombre d'images cité vient de là.
6. **Trames clés, méthode** : la date d'une trame ne se projette pas depuis un index de commit, elle se lit sur le film. Une courbe date ↔ temps est d'abord établie par OCR du bandeau, une lecture par seconde — 179 trames portent du texte sur le film livré, dont 171 une date complète ; les 8 bandeaux illisibles sont les trames 21, 32, 36, 49, 50, 51, 62 et 68 — et c'est elle qui donne les instants des sauts et celui où la date se fige. Le bandeau n'est pas l'horodatage d'un commit : dans le source de la 0.53 (`src/gource.cpp`), quand une image est exportée le temps avance à cadence fixe plutôt que sur l'horloge réelle — ici deux tops par image, 5 760 s par top à 0,25 s de vidéo par jour. L'horloge affichée part de l'heure du premier commit, perd sa partie fractionnaire à chaque top qui applique un commit, revient à l'horodatage d'un commit plus ancien quand le journal en applique un après un plus récent, et saute à l'heure du commit suivant lorsque la scène est restée inactive `--auto-skip-seconds` secondes (3 s par défaut). Une trame tombe donc le plus souvent entre deux commits, et l'arbre d'une trame se mesure sur le **dernier commit antérieur** à l'heure du bandeau, jamais sur un commit présumé. Quatre des huit trames clés portent une heure que l'OCR n'a pas lue : elle a été relue par gabarit sur les glyphes du bandeau, puis recoupée sur les trames voisines et sur l'horodatage des commits. Le bandeau est aussi dessiné **en anglais** (`Sunday, 21 August, 2022 15:38:09`), au format `%A, %d %B, %Y %X` du moteur : les légendes ci-dessus en donnent l'équivalent français, l'image garde l'original. Chaque trame est ensuite extraite en pleine résolution à la seconde qui atteint son jalon (puis réduite à 1600×900 pour le dépôt), son bandeau est relu par OCR **sur l'image extraite**, et les noms de répertoires sont comptés par le même OCR sur la trame entière, bandeau exclu (`y + h/2 ≥ 130 px` en 4K). Le moteur est celui livré avec Windows (`Windows.Media.Ocr`, appelable depuis Windows PowerShell 5.1, qui n'accepte que des chemins absolus), appliqué à la trame pleine : en 4K, les noms y mesurent 30 à 38 pixels de haut. La neuvième et la dixième images sont des découpes à l'échelle 1 de la seconde la plus dense, non réduites, pour que la lisibilité se juge sans interpolation. Les instruments de cette mesure sont versionnés à côté du patch, pour qu'un lecteur puisse refaire les comptes : `assets/gource/ocr_trames.ps1` parcourt les trames d'un dossier et écrit un TSV (`variante, indice, x, y, largeur, hauteur, texte`) ; `assets/gource/analyse_etiquettes.py` en tire la courbe date ↔ temps, la densité par trame et par tranche de 10 s ; `assets/gource/analyse_journal.py` lit le journal des boîtes et compte les chevauchements ; `assets/gource/lire_noms.py` compare les noms lus par OCR aux noms du journal. Les variantes de réglage se comparent de la même façon, sur un extrait rendu en 4K prélevé à intervalle régulier, et se tranchent à l'œil en plus du compte.
7. **Note Gource** : le flag `-a` n'est **pas** un booléen dans la 0.53 — c'est `--auto-skip-seconds SECONDS` (actif par défaut) ; il n'y a pas de `--auto-skip-times` dans ce binaire.
8. **Le moteur et son auteur** : Gource 0.53 est écrit par Andrew Caudwell et distribué sous licence GNU GPL, version 3 ou ultérieure (en-tête de `src/gource.cpp` et fichier `COPYING` de l'archive amont). Le dépôt n'en versionne aucun fichier : les trois fichiers de `assets/gource/patches/` sont des différences unifiées contre ses sources — leur poids se mesure par `git apply --numstat`, il n'est pas figé ici — et `build-gource.sh` télécharge l'archive amont et en vérifie l'empreinte SHA-256 avant de l'extraire. Le film, lui, est une image de l'historique de ce dépôt : il est hébergé hors du dépôt, dans un dossier privé, et son accès se demande au mainteneur.

### Références croisées

- Pour aller plus loin sur ce qui précède (anatomie d'un cycle worker `/continue`, garde-fous auto-chargés, situation dans le parcours pédagogique) : [CLUSTER-ORCHESTRATION.md](docs/CLUSTER-ORCHESTRATION.md)
- Pour le passage de la topologie anonymisée à la galerie nominative fonctionnelle et la liste des séries-workspaces accessibles depuis la flotte : [CLUSTER-ORCHESTRATION.md § Séries-workspaces et page collective](docs/CLUSTER-ORCHESTRATION.md#séries-workspaces-et-page-collective)
- Architecture des MCPs (processus, démarrage, mise à jour, diagnostic) : [docs/reference/architecture_mcp_roo.md](../../../docs/reference/architecture_mcp_roo.md)
- Spécialisations infrastructure (machines, GPUs, dispatch par mission) : [docs/reference/cluster-agents.md](../../../docs/reference/cluster-agents.md)
- Mémoire sémantique (Qdrant, embeddings, indexation, notebook Hands-On) : [RAG et Mémoire Sémantique](../RAG-et-Memoire-Semantique/)
- Règles de coordination auto-chargées : [coordinator-discipline.md](../../../.claude/rules/coordinator-discipline.md), [proactive-coordination.md](../../../.claude/rules/proactive-coordination.md)

Tous les exemples de cette section sont volontairement **anonymisés** : pas de hostname machine réel, pas de clé d'API, pas de token, pas de compte nominatif. La doc pérenne (`architecture_mcp_roo.md`, `cluster-agents.md`) liste les rôles fonctionnels ; les détails d'infra sensibles restent dans des fichiers gitignored.

## Documentation commune

Le répertoire `docs/` contient :

| Document | Description |
|----------|-------------|
| [INTRO-GENAI.md](docs/INTRO-GENAI.md) | Introduction pratique à l'IA générative |
| [CLUSTER-ORCHESTRATION.md](docs/CLUSTER-ORCHESTRATION.md) | Orchestration cluster (coordinateur/workers, MCPs maison, RooSync) — le vibe-coding à l'échelle d'une flotte |
| [exploitation-roosync.md](docs/exploitation-roosync.md) | Exploiter RooSync : ce qui tient la flotte ensemble (tableaux, messages, réservations), les pannes datées et ce qu'on en a tiré |
| [CARTE-ESPACES.md](docs/CARTE-ESPACES.md) | Carte des espaces de la série (#14526) : inventaire mesuré des workspaces et voisins, classification, arborescence cible et plan de PRs atomiques |
| [ROSTER-MACHINES.md](docs/ROSTER-MACHINES.md) | Roster daté des identités machine:workspace du cluster (#14527) : quatre groupes (actifs, dormants, joignables par WAKE, redondants) par faisceau de preuves, en attente du choix utilisateur |
| [exploitation-memoire-du-cluster.md](docs/exploitation-memoire-du-cluster.md) | Mémoire du cluster : pourquoi et comment elle est passée d'un partage de fichiers à une base PostgreSQL — ce que c'est, l'ordre des gestes, les épisodes datés de l'exploitation, ce qui se mesure mieux depuis (#4427) |
| [Claude-Code/docs/](Claude-Code/docs/) | Documentation Claude Code (installation, concepts, aide-mémoire) |
| [Roo-Code/docs/](Roo-Code/docs/) | Documentation Roo Code (installation, guide) |
| [activites/](../activites/) | Activités pédagogiques (déménagées hors Vibe-Coding, #18223 — lieu unique `GenAI/activites/`) |
| [sessions/](docs/sessions/) | Sessions de formation |

### Guides disponibles

**Claude Code :**
- `INTRO-CLAUDE-CODE.md` - Concepts et fonctionnalités
- `INSTALLATION-CLAUDE-CODE.md` - Guide d'installation avec OpenRouter
- `CHEAT-SHEET.md` - Commandes essentielles
- `CONCEPTS-AVANCES.md` - Skills, Subagents, Hooks, MCP
- `COMPARAISON-CLAUDE-ROO.md` - Comparaison Claude Code vs Roo Code

**Roo Code :**
- `INSTALLATION-ROO.md` - Guide d'installation
- `ROO-GUIDED-PATH.md` - Parcours d'apprentissage guide

## Prérequis techniques

- **VS Code** 1.60.0+
- **Node.js** 18+ (pour le proxy OpenRouter et l'alternative npm uniquement — pas requis pour l'installation native de Claude Code)
- Un compte **OpenRouter** avec une clé API
- Connaissances de base en programmation

## Objectifs d'apprentissage

A l'issue de cette série, vous serez capable de :

1. **Décrire** un projet en langage naturel et obtenir du code fonctionnel via l'IA
2. **Orchestrer** des workflows multi-agents (recherche, planification, exécution)
3. **Automatiser** les tâches courantes du développeur (tests, documentation, déploiement)
4. **Configurer** des agents autonomes conteneurisés (Claw Systems)

## FAQ

### Claude Code ne s'installe pas ou erreur `command not found`

Claude Code (modules [01](Claude-Code/01-decouverte/) a [05](Claude-Code/05-automatisation-avancee/)) s'installe par le **chemin canonique : l'installation native** (défaut de la documentation officielle, Node.js non requis — guide : [INSTALLATION-CLAUDE-CODE.md](Claude-Code/docs/INSTALLATION-CLAUDE-CODE.md)). Si erreur `claude: command not found` après installation native : vérifier que `~/.local/bin` est dans le PATH, puis redémarrer le terminal.

Si vous avez utilisé l'alternative npm :

```bash
# Verifier Node.js (18+ requis)
node --version

# Installer globalement
npm install -g @anthropic-ai/claude-code

# Si toujours introuvable, verifier le PATH npm
npm config get prefix
# Ajouter au PATH si necessaire
#   Windows (PowerShell) : $env:PATH += ";$(npm config get prefix)"
#   Linux / macOS        : export PATH="$PATH:$(npm config get prefix)/bin"
```

Si vous utilisez VS Code uniquement (sans CLI), l'extension Claude Code dans le Marketplace suffit. Le module [01](Claude-Code/01-decouverte/) couvre les deux modes d'installation.

### Quelle différence entre Claude Code et Roo Code ?

| Critère | Claude Code | Roo Code |
|---------|-------------|----------|
| **Interface** | CLI + VS Code | VS Code uniquement |
| **Agents paralleles** | Jusqu'a 10 simultanés | Séquentiel |
| **MCP** | Support complet | Partiel |
| **Skills/Commands** | Écosystème standardisé | Configuration manuelle |
| **Courbe d'apprentissage** | Moyenne | Facile |
| **OpenRouter** | Oui | Oui |

**Recommandation** : débutants complets -> commencer par Roo Code ([module 01](Roo-Code/01-decouverte/)) ; développeurs -> Claude Code ([module 01](Claude-Code/01-decouverte/)) offre plus de puissance. Les deux coexistent dans le même VS Code. Voir le tableau comparatif ci-dessus pour les différences détaillées.

### Erreur d'authentification OpenRouter ou "401 Unauthorized"

Les ateliers Claude Code et Roo Code utilisent OpenRouter comme fournisseur LLM. Si erreur 401 :

```powershell
# Windows - vérifier les variables d'environnement
$env:ANTHROPIC_BASE_URL    # doit etre "https://openrouter.ai/api" (direct, sans proxy local, cf OPENROUTER_SETUP.md)
$env:ANTHROPIC_AUTH_TOKEN   # doit commencer par "sk-or-v1-..."
```

```bash
# Linux / macOS - mêmes valeurs attendues
echo "$ANTHROPIC_BASE_URL"
echo "$ANTHROPIC_AUTH_TOKEN"
```

Points fréquents :

- La clé OpenRouter doit être active sur [openrouter.ai/keys](https://openrouter.ai/keys) avec des credits disponibles.
- Ne pas confondre clé OpenAI (`sk-...`) et clé OpenRouter (`sk-or-v1-...`) -- les deux commencent par `sk-` mais ne sont pas interchangeables.
- Le guide d'installation ([INSTALLATION-CLAUDE-CODE.md](Claude-Code/docs/INSTALLATION-CLAUDE-CODE.md)) détaille la configuration pas-a-pas.

### Les scripts de préparation échouent

Les scripts `prepare-workspaces` et `clean-workspaces` des dossiers `Claude-Code/Scripts/` et `Roo-Code/Scripts/` préparent les espaces de travail individuels. Chacun existe en PowerShell (`.ps1`, Windows) et en Bash (`.sh`, Linux et macOS). Si erreur :

```powershell
# Windows - vérifier la politique d'execution PowerShell
Get-ExecutionPolicy
# Si "Restricted", autoriser les scripts locaux
Set-ExecutionPolicy -ExecutionPolicy RemoteSigned -Scope CurrentUser

# Executer depuis le bon repertoire
cd MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code
./Scripts/prepare-workspaces.ps1 -UserName "VotreNom"
```

```bash
# Linux / macOS - exécuter depuis le bon répertoire
cd MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code
./Scripts/prepare-workspaces.sh --user-name "VotreNom"

# "Permission denied" (droit d'exécution perdu lors d'une copie) : passer par bash
bash ./Scripts/prepare-workspaces.sh --user-name "VotreNom"
```

Le setup du poste contributeur Mac/Linux (kernels, clés, stack GenAI) : [setup-linux-macos.md](../../../docs/reference/setup-linux-macos.md).

Si le nom d'utilisateur contient des espaces, l'entourer de guillemets. Les workspaces sont créés dans le dossier `workspaces/` de chaque sous-répertoire (Claude Code et Roo Code séparent leurs espaces).

### NanoClaw / OpenClaw : comment déployer un agent autonome ?

Les Claw Systems ([README](Claw-Systems/README.md)) sont des agents IA conteneurisés qui opèrent via Telegram et API. Pour demarrer :

1. Lire l'[Architecture](Claw-Systems/docs/02-NanoClaw-Architecture.md) pour comprendre les composants (LLM, ASR Whisper, Telegram bot).
2. Suivre le [Guide de déploiement](Claw-Systems/docs/03-NanoClaw-Deploy.md) pour Docker Compose.
3. Configurer l'[ASR Whisper](Claw-Systems/docs/04-ASR-Integration.md) si la transcription vocale est requise.

**Prérequis** : Docker + Docker Compose, un token Telegram Bot (`@BotFather`), une clé API LLM (OpenRouter ou OpenAI). Le déploiement complet tourne sur un VPS 4 GB RAM minimum.

### Peut-on faire les ateliers sans OpenRouter ?

Oui, partiellement. OpenRouter est le fournisseur par défaut car il aggrege plusieurs modèles (Claude, GPT, Gemini) sous une seule clé. Alternatives :

- **API Anthropic directe** : `$env:ANTHROPIC_API_KEY = "sk-ant-..."` sous PowerShell, `export ANTHROPIC_API_KEY="sk-ant-..."` sous Linux et macOS (sans `ANTHROPIC_BASE_URL`). Fonctionne avec les modèles Claude uniquement.
- **API OpenAI directe** : configurée via les settings Claude Code (sans OpenRouter). Modèles GPT uniquement.
- **Mode hors-ligne** : les modules [01](Claude-Code/01-decouverte/) et [02](Claude-Code/02-orchestration-taches/) contiennent des exercices de découverte qui ne nécessitent pas d'API (exploration de l'interface, configuration CLAUDE.md, gestion de sessions).

Le module [05](Claude-Code/05-automatisation-avancee/) (Skills, Subagents, MCP) nécessite un LLM actif pour les démonstrations avancées.

---

*Version 1.0.0 - Février 2026*
