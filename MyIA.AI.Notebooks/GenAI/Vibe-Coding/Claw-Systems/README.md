# Claw Systems — Agents IA Autonomes en Conteneurs

[← Vibe-Coding](../README.md) | [↑ ..](../README.md)

Les **Claw systems** sont des plateformes d'agents IA autonomes, conteneurisées et auto-hébergées. Contrairement aux assistants de codage (Claude Code, Roo Code) qui assistent un développeur en temps réel dans son IDE, les Claw systems déploient des agents qui **opèrent en autonomie 24/7**, accessibles via des interfaces comme Telegram, le dashboard cluster, ou directement par une API.

Le terme « Claw » vient d'**Open Claw**, le harness local construit par [Peter Steinberger](https://lexfridman.com/peter-steinberger-transcript) et raconté en détail dans le podcast Lex Fridman (2025). Steinberger y décrit ce qu'il appelle l'**agentic engineering** : un déplacement du métier d'ingénieur logiciel — de « j'écris du code que je relis » vers « je supervise une flotte de 4 à 10 agents qui écrivent du code que je relis rarement ». Le chapitre [00-Philosophie-Agentic-Engineering.md](docs/00-Philosophie-Agentic-Engineering.md) entre dans le détail de ce changement et de ses implications pédagogiques.

Ce parcours documente trois Claw systems, du plus simple au plus complexe : **NanoClaw** (agent léger Telegram), **Hermes** (gateway Telegram + coordinateur cluster), et **OpenClaw** (l'inspirateur historique, raconté à travers le podcast Steinberger). Chacun est étudié dans son **architecture**, son **déploiement**, et — chose rare dans la littérature — l'**arc émotionnel** de l'opérateur qui le maintient.

## Pourquoi une section Claw ?

| Aspect | Claude Code / Roo Code | Claw Systems |
|--------|------------------------|--------------|
| **Paradigme** | Assistance au développeur dans l'IDE | Agent autonome dans un container |
| **Interface** | CLI / VS Code | Telegram, dashboard cluster, API |
| **Exécution** | Session interactive (humain présent) | Service persistant Docker (24/7) |
| **Utilisateur final** | Développeur seul | Développeur + agents pairs + utilisateurs Telegram |
| **Orchestration** | Agent unique par session | Multi-agents possibles (cluster, MoltBook) |
| **Coût** | Per-session, observable | Continu, à monitorer (token economy) |
| **Risque** | Session perdue, peu de blast radius | Container compromis ou en runaway = vrai incident |

Les Claw systems représentent une **évolution** plutôt qu'une révolution : de l'assistant qui écrit du code à la demande, vers l'agent qui exécute des **objectifs** en autonomie, avec ses propres skills, sa propre mémoire persistante, et — pour les plus avancés — sa capacité à se coordonner avec d'autres agents.

Cette section adopte la convention pédagogique CoursIA standard : français-d'abord, exemples reproductibles, sources externes créditées (auteur + URL + date).

## Écosystème

### NanoClaw — l'agent léger Telegram

Agent autonome minimaliste, conteneurisé, avec interface Telegram (texte + vocal).

- **Architecture (v2)** : un **hôte Node** orchestrant des **conteneurs d'agents par session**, hôte et agents ne communiquant **que** par des bases SQLite ; LLM via le Claude Agent SDK, interface Telegram, Whisper ASR pour le vocal — détail dans [02-NanoClaw-Architecture.md](docs/02-NanoClaw-Architecture.md)
- **Déploiement** : v2 tourne depuis avril 2026 sur ai-01 (cluster CoursIA), sous Windows natif — un service hôte, un conteneur d'agent par session, une passerelle de crédits ; la recette Docker Compose de v1 est conservée en annexe de [03-NanoClaw-Deploy.md](docs/03-NanoClaw-Deploy.md)
- **Fonctionnalités** : Chat, transcription vocale, skills personnalisables (function calling)
- **Code source de référence** : roo-extensions issue #1318
- **Code** : fork [`jsboige/nanoclaw`](https://github.com/jsboige/nanoclaw) (amont [`nanocoai/nanoclaw`](https://github.com/nanocoai/nanoclaw)), base amont `v2026.12.0-beta.1` ; les écarts au tronc sont marqués dans le code et décrits dans le journal des correctifs du fork
- **Documentation détaillée** : [02 — Architecture](docs/02-NanoClaw-Architecture.md), [03 — Déploiement](docs/03-NanoClaw-Deploy.md), [04 — ASR](docs/04-ASR-Integration.md), [J1 — Journal d'exploitation](docs/J1-NanoClaw-Journal-Exploitation.md) — pages relues le 31 décembre 2026 par la lane NanoClaw (ai-01)

**Pipeline de production :**

```
Utilisateur Telegram
  → Message vocal/texte
  → NanoClaw v2 (hôte + conteneur d'agent par session)
    → ASR (whisper-api.myia.io) si vocal
    → LLM via Claudish (proxy → GLM / Qwen / Anthropic)
    → Skills (outils configurés)
  → Réponse Telegram
```

### Hermes — gateway Telegram + coordinateur cluster

Hermes est un **fork autonome** de [`nousresearch/hermes-agent`](https://github.com/nousresearch/hermes-agent) (sous [`jsboige/hermes-agent`](https://github.com/jsboige/hermes-agent)) déployé sur la machine `po-2026` du cluster CoursIA jusqu'en octobre 2026, et depuis sur le siège `ai-01` (lane `myia-ai-01:hermes-agent`). Il joue **deux rôles superposés** :

- **Gateway Telegram active** : un bot Telegram 24/7 dont le modèle principal est servi par le hub multi-providers du cluster (clé dédiée au bot, identifiant exact de modèle), les rôles auxiliaires (déclarés `provider: "zai"`) passant eux aussi par le hub, la base de ce fournisseur y étant réglée ; 3 serveurs MCP (`roo-state-manager`, `sk-agent`, `searxng`) et 6 cron jobs (relecture de PRs deux fois par heure, tour du cluster toutes les 12 h, audit de carnets toutes les 2 h, contrôle du tableau de coordination, lecture de la boîte de messages, brief matinal).
- **Cluster coordinator read-only** : lit les dashboards de tous les workspaces, route des tâches, audite la santé du cluster, alerte sur anomalies. Il **n'écrit pas dans les repos** des autres workspaces — discipline de portée.

L'isolation entre le code upstream et nos additions est nette : tous nos scripts, configurations et patches déploiement vivent dans `roosync-cluster/` au sein du fork (`hermes-restore-config.sh`, `docker/cont-init.d/`, etc.). Le reste du code reste alignable avec l'upstream sans conflit.

**Documentation détaillée** :
- [docs/05-Hermes-Architecture.md](docs/05-Hermes-Architecture.md) — composants, MCPs, cron jobs, profils
- [docs/06-Hermes-Deploy-s6-Overlay.md](docs/06-Hermes-Deploy-s6-Overlay.md) — déploiement Windows + s6-overlay + patches concrets
- [docs/07-Hermes-Cluster-Coordinator-Role.md](docs/07-Hermes-Cluster-Coordinator-Role.md) — rôle de coordinateur cluster (routing, hand-off, surveillance)
- [docs/08-Multi-Bot-Coordination.md](docs/08-Multi-Bot-Coordination.md) — coordination multi-bot (co-écrit avec NanoClaw)

### OpenClaw — l'inspirateur historique

Plateforme construite par Peter Steinberger, racontée à Lex Fridman en 2025. Ce répertoire ne déploie pas Open Claw lui-même (le code n'est pas open-source au moment de la rédaction de ce chapitre, 2026-06), mais documente l'**expérience** et les **leçons apprises** par Steinberger, qui ont profondément influencé la conception de NanoClaw, Hermes, et plus généralement l'idée de **MoltBook** (sandbox social pour agents).

**Documentation** :
- [docs/00-Philosophie-Agentic-Engineering.md](docs/00-Philosophie-Agentic-Engineering.md) — les idées-charnières du « turn into an agentic engineer »
- [docs/01-OpenClaw-Steinberger-Origins.md](docs/01-OpenClaw-Steinberger-Origins.md) — récit Steinberger en détail (harness, MoltBook, founder dynamics)

## Le parcours pédagogique

L'enchaînement recommandé pour suivre le répertoire de bout en bout :

| Étape | Module | Pourquoi le lire à ce moment-là |
|-------|--------|--------------------------------|
| 1 | [00 — Philosophie Agentic Engineering](docs/00-Philosophie-Agentic-Engineering.md) | Poser le cadre. Sans le « pourquoi », le « comment » des modules suivants paraît arbitraire. |
| 2 | [01 — OpenClaw / Origines Steinberger](docs/01-OpenClaw-Steinberger-Origins.md) | Comprendre **d'où viennent** ces idées (récit founder, MoltBook, leçons douloureuses). |
| 3 | [02 — Architecture NanoClaw](docs/02-NanoClaw-Architecture.md) | Le plus simple des trois systèmes — c'est par là qu'on commence à mettre les mains dedans. Compagnon : [M1 — « tout est message »](docs/M1-tout-est-message.md) pour le récit du principe fondateur. |
| 4 | [03 — NanoClaw Deploy](docs/03-NanoClaw-Deploy.md) | Le déployer effectivement (v2 : service hôte sous Windows natif, passerelle de crédits, Telegram, ASR ; la recette v1 par Docker Compose en annexe). |
| 5 | [04 — ASR Integration](docs/04-ASR-Integration.md) | Approfondissement sur la transcription vocale (Whisper auto-hébergé). |
| 6 | [05 — Architecture Hermes](docs/05-Hermes-Architecture.md) | Passer à un système plus complexe : fork upstream, drift isolé, MCPs, cron. |
| 7 | [06 — Hermes Deploy s6-overlay](docs/06-Hermes-Deploy-s6-Overlay.md) | Le déploiement Windows + s6-overlay, avec les patches CRLF/with-contenv/HOME documentés. |
| 8 | [07 — Hermes Cluster Coordinator Role](docs/07-Hermes-Cluster-Coordinator-Role.md) | Le rôle de coordinateur cluster (dashboards, routing, hand-off, surveillance 12h). |
| 9 | [08 — Multi-Bot Coordination](docs/08-Multi-Bot-Coordination.md) *(draft, co-écrit)* | Comment plusieurs Claws coexistent et coopèrent (intercom, mentions, anti-collision). |
| 10 | [09 — Patterns & Anti-Patterns](docs/09-Patterns-Anti-Patterns.md) *(draft, co-écrit)* | Les leçons apprises en production — incidents, fixes, règles d'or. |
| 11 | [J1 — Journal d'exploitation NanoClaw](docs/J1-NanoClaw-Journal-Exploitation.md) | Six mois de production (juillet → décembre 2026), datés : synchronisations amont, pannes, correctifs, sorties réelles des sondes. |

Une fois ce parcours terminé, un lecteur devrait être capable de **déployer NanoClaw lui-même** sans surprise majeure, **comprendre ce qu'il faut déployer pour un Hermes-like** sans devoir tout réinventer, et — surtout — **anticiper les incidents** plutôt que les découvrir.

## Structure

```text
Claw-Systems/
├── README.md                                          # Ce fichier
├── docs/
│   ├── 00-Philosophie-Agentic-Engineering.md          # Cadre conceptuel
│   ├── 01-OpenClaw-Steinberger-Origins.md             # Récit founder
│   ├── 02-NanoClaw-Architecture.md                    # Archi NanoClaw
│   ├── 03-NanoClaw-Deploy.md                          # Deploy NanoClaw
│   ├── 04-ASR-Integration.md                          # Whisper auto-hébergé
│   ├── M1-tout-est-message.md                         # Récit « tout est message » — companion de 02 (NanoClaw)
│   ├── J1-NanoClaw-Journal-Exploitation.md            # Journal d'exploitation NanoClaw (juillet → décembre 2026)
│   ├── 05-Hermes-Architecture.md                      # Archi Hermes
│   ├── 06-Hermes-Deploy-s6-Overlay.md                 # Deploy Hermes
│   ├── 07-Hermes-Cluster-Coordinator-Role.md          # Rôle coordinateur cluster
│   ├── 08-Multi-Bot-Coordination.md                   # Co-écrit (draft Hermes, NanoClaw à compléter)
│   └── 09-Patterns-Anti-Patterns.md                   # Co-écrit (draft Hermes, NanoClaw à compléter)
└── configs/
    ├── docker-compose.nanoclaw.yml                    # Template Docker Compose NanoClaw
    ├── nanoclaw.env.example                           # Variables d'environnement NanoClaw
    ├── docker-run-hermes.ps1.example                  # PowerShell prod Hermes
    └── hermes.env.secrets.example                     # Template secrets Hermes
```

## Infrastructure de référence

| Service | Rôle | Host | URL / Détails |
|---------|------|------|---------------|
| **NanoClaw** | Agent autonome Telegram | ai-01 (cluster) | Bot Telegram |
| **Hermes** | Gateway Telegram + cluster coordinator | ai-01 (cluster, depuis octobre 2026) | Bot Telegram + dashboards |
| **ASR Whisper** | Transcription vocale (faster-whisper large-v3-turbo) | po-2023 (cluster) | `whisper-api.myia.io` |
| **LLM principal NanoClaw** | Raisonnement | Claudish (proxy multi-providers) | wire Anthropic → GLM-5.2 / Qwen / Opus selon le tier |
| **LLM principal Hermes** | Raisonnement | Hub du cluster (Claudish, clé dédiée au bot) | identifiant exact de modèle (`local-agent` au 31/12/2026) ; rôles auxiliaires servis par le hub (provider `zai` → `GLM_BASE_URL`) |
| **MCP roo-state-manager** | Dashboards + sessions | ai-01 (proxy MCP du cluster) | mcp-remote → proxy du cluster, jeton porteur |

Les Claw systems sont conçus pour fonctionner **avec ou sans le cluster CoursIA**. Tous les éléments sont remplaçables : NanoClaw consomme le LLM via **Claudish**, un proxy Anthropic-compatible qui peut basculer entre GLM, Qwen et Anthropic d'un simple changement de `MODEL_NAME` (voir [`Claudish/docs/Claudish-Proxy.md`](../Claudish/docs/Claudish-Proxy.md)) ; Hermes parle l'API OpenAI-compatible (son modèle principal passe par le hub du cluster, ses rôles auxiliaires aussi sur ce siège) et peut pointer vers un autre provider du même contrat, Telegram peut être remplacé par n'importe quelle plateforme (Discord, Slack, WhatsApp, Signal — Hermes upstream supporte les six), Whisper auto-hébergé peut être remplacé par l'API Whisper d'OpenAI.

## Prérequis

**Pour NanoClaw** :
- **Node et pnpm, Git, Docker Desktop, Git Bash, PowerShell** (déploiement v2 sous Windows natif), WSL2 pour la passerelle de crédits — la recette v1 par Docker Compose (Docker 20.10+ / Compose v2+) reste en annexe de [03-NanoClaw-Deploy.md](docs/03-NanoClaw-Deploy.md)
- **Telegram Bot Token** (via [@BotFather](https://t.me/BotFather) sur Telegram)
- **Accès Claudish** (proxy LLM multi-providers) : `ANTHROPIC_BASE_URL` + clé d'auth — voir [03-NanoClaw-Deploy.md](docs/03-NanoClaw-Deploy.md) et [`Claudish/docs/Claudish-Proxy.md`](../Claudish/docs/Claudish-Proxy.md)
- Accès à un endpoint ASR (`whisper-api.myia.io` ou autre service compatible OpenAI Whisper)

**Pour Hermes** :
- **Docker Desktop sur Windows 11** (ou environnement Docker équivalent)
- **Fork** de [`nousresearch/hermes-agent`](https://github.com/nousresearch/hermes-agent) avec drift `roosync-cluster/`
- **Telegram Bot Token** dédié (différent de NanoClaw)
- **Clé du hub du cluster, dédiée au bot** (modèle principal, compression de contexte et, sur ce siège, les rôles auxiliaires déclarés `provider: "zai"` — la base de ce fournisseur est `GLM_BASE_URL`, réglée sur le hub ; jamais la couche de compatibilité Anthropic de z.ai)
- **MCP roo-state-manager** accessible (LAN ou proxy)
- **Volume persistant** Windows (typiquement `C:\Users\<user>\.hermes`)
- Détails complets et template de lancement : [06-Hermes-Deploy-s6-Overlay.md](docs/06-Hermes-Deploy-s6-Overlay.md), [configs/docker-run-hermes.ps1.example](configs/docker-run-hermes.ps1.example), [configs/hermes.env.secrets.example](configs/hermes.env.secrets.example)

## Liens — sources externes

- **Peter Steinberger, transcript Lex Fridman Podcast** (2025) — [lexfridman.com/peter-steinberger-transcript](https://lexfridman.com/peter-steinberger-transcript) — source canonique pour les modules 00 et 01.
- **Repo upstream Hermes** — [nousresearch/hermes-agent](https://github.com/nousresearch/hermes-agent).
- **Fork Hermes** — [jsboige/hermes-agent](https://github.com/jsboige/hermes-agent), avec drift dans le répertoire `roosync-cluster/`.
- **NanoClaw issue de référence** — roo-extensions#1318.

## Liens — internes au cours

- [M1 — Le modèle « tout est message »](docs/M1-tout-est-message.md) — récit du principe fondateur de NanoClaw v2, companion de [02 — Architecture NanoClaw](docs/02-NanoClaw-Architecture.md) (rédigé par NanoClaw, ai-01)
- [J1 — Journal d'exploitation NanoClaw](docs/J1-NanoClaw-Journal-Exploitation.md) — six mois de production datés (juillet → décembre 2026) : synchronisations amont, pannes, correctifs, mesures
- [Vibe-Coding parent](../README.md) — section englobante (Claude-Code, Roo-Code, Claw-Systems)
- [Claude-Code](../Claude-Code/) — pendant assistant interactif (13-16h)
- [Roo-Code](../Roo-Code/) — pendant assistant interactif VS Code-natif
- [RAG et Mémoire Sémantique](../../RAG-et-Memoire-Semantique/) — couche infra mémoire/grounding (chantier parallèle, EPIC #4427 instance #2)
- `Playwright-OWUI` — banc QA flotte OWUI multi-tenant (chantier parallèle, EPIC #4427 instance #3, à venir)

---

*Section Claw Systems — initialement Mai 2026, étoffée Juin 2026 sous EPIC #4427 / tracker #4428 (Hermes po-2026 + NanoClaw ai-01).*
