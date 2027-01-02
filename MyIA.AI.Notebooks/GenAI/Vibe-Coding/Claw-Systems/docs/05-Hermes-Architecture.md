# Hermes — Architecture

[← Claw-Systems](../README.md) | [↑ ..](../README.md)

Hermes est un agent conversationnel autonome derivé du projet open-source
**[hermes-agent](https://github.com/nousresearch/hermes-agent)** (Nous Research).
La version deployée dans ce cluster est un [fork](https://github.com/jsboige/hermes-agent)
qui ajoute une couche d'orchestration cluster (RooSync) sans modifier le coeur upstream.

Contrairement a NanoClaw (Telegram + LLM, architecture minimale), Hermes est un
**agent complet** : boucle de raisonnement, appel d'outils, gestion de session
persistante, compression de contexte, skills, et plusieurs surfaces d'interaction
(CLI, TUI, gateway multi-plateformes).

## Origine du projet

| Élément | Valeur |
|---------|--------|
| Upstream | [`nousresearch/hermes-agent`](https://github.com/nousresearch/hermes-agent) |
| Fork cluster | [`jsboige/hermes-agent`](https://github.com/jsboige/hermes-agent) |
| Notre drift | `roosync-cluster/` (ADR, scripts, docs) — isole du code upstream |
| Langage | Python 3.11+ (uv), TypeScript (TUI Ink) |
| Licence | voir upstream |

Le principe : **le code upstream reste synchronisable**. Tout ce qui est spécifique
au cluster (scripts de déploiement, restore-config, docker, ADR) vit dans
`roosync-cluster/` et n'altere jamais les sources Hermes. Un `git merge upstream/main`
reste donc un merge propre.

## Boucle d'agent (coeur)

```
Message utilisateur → AIAgent.run_conversation()   (run_agent.py)
  ├── Assemblage du system prompt   (agent/system_prompt.py)
  ├── Appel LLM (API OpenAI-compatible, provider au choix)
  ├── Si tool_calls → dispatch via tools/registry.py → execute → boucle
  ├── Si reponse texte → persister la session → retourner
  └── Compression de contexte si approche de la limite de tokens
```

C'est une boucle **ReAct-classique** : l'agent peut enchainer plusieurs appels
d'outils avant de produire une réponse finale. Chaque tour est journalise dans
une session SQLite (`~/.hermes/state.db`, recherche full-text via FTS5).

## Surfaces d'interaction

| Surface | Fichier | Usage |
|---------|---------|-------|
| **CLI** | `cli.py` | Terminal interactif (prompt_toolkit) |
| **TUI** | `ui-tui/` | Interface riche Ink/React via stdio JSON-RPC |
| **Gateway** | `gateway/run.py` | Bot multi-plateformes (Telegram, Discord, Slack, WhatsApp, Signal...) |

En production, Hermes tourne en **gateway** : c'est la surface qui expose le bot
Telegram 24/7. La CLI et la TUI servent au développement et au debug.

## Chaine de dependances des outils

```
tools/registry.py        (aucune dep, importe par tous les outils)
       ↑
tools/*.py               (chacun s'enregistre via registry.register() a l'import)
       ↑
model_tools.py           (declenche la decouverte des outils)
       ↑
run_agent.py, cli.py, batch_runner.py
```

Cette organisation fait que **l'ajout d'un outil = un nouveau fichier dans `tools/`**
qui s'auto-enregistre. Pas de registre central a maintenir manuellement.

## Provider LLM

Hermes parle l'API **OpenAI-compatible**. N'importe quel provider exposant ce
contrat fonctionne : OpenRouter, OpenAI direct, un serveur vLLM local, ou
**z.ai** (GLM).

Dans ce cluster, la route du modèle a changé plusieurs fois. Les pages de
septembre 2026 décrivaient **GLM-5.2 via z.ai natif** ; le script de
restauration de la branche du siège porte, depuis le 7 août 2026, une route par
le **hub multi-providers du cluster** (fil Anthropic, un nom de rôle que le hub
résout vers un modèle GLM). Depuis le 15 décembre 2026, le bot a une **clé
dédiée** sur ce hub et demande un **identifiant exact** de modèle, pas un nom de
rôle : `glm-5.3`, puis `local-agent` depuis le 28 décembre 2026. En résumé, au
31 décembre 2026 :

- **modèle principal** — le hub du cluster, clé dédiée au bot, identifiant exact `local-agent` ;
- **compression de contexte** — le hub aussi (`custom:claudish`, `glm-5.3`), seuil abaissé à 180 000 jetons ;
- **rôles auxiliaires** (vision, navigation web, recherche) — déclarés `provider: "zai"` ; sur ce siège, la base de ce fournisseur est `GLM_BASE_URL`, réglée sur le hub, avec la clé du bot au hub (mesuré le 31 décembre 2026) ;
- **repli** — un modèle de secours explicite (`HERMES_FALLBACK_MODEL`), rétabli le 23 décembre 2026, servi par le même hub avec la même clé.

```yaml
model:
  default: local-agent    # identifiant exact, pas un nom de rôle (28/12/2026)
  provider: claudish      # le hub du cluster, clé dédiée au bot
```

> **Attention :** ne JAMAIS utiliser la couche de compatibilité Anthropic de
> z.ai (`ANTHROPIC_BASE_URL=https://api.z.ai/api/anthropic`). Cette traduction
> perd le registre d'outils MCP après une compression de contexte. Le hub du
> cluster, lui, est un proxy assumé (il porte la clé et le quota) — mais il est
> le point commun de toutes les voies : quand il tombe, la voie principale et
> la voie de repli tombent ensemble. Voir
> [06-Hermes-Deploy-s6-Overlay.md](06-Hermes-Deploy-s6-Overlay.md).

## Serveurs MCP (Model Context Protocol)

Hermes se connecte a trois serveurs MCP qui lui donnent acces au cluster :

| Serveur | Role |
|---------|------|
| `roo-state-manager` | Coordination : dashboards, conversations, indexation semantique, messagerie inter-machines |
| `sk-agent` | Vision / multi-agent |
| `searxng` | Recherche web canonique |

Les serveurs sont atteints via le **proxy MCP du cluster**, un point d'entrée
unique authentifié par un jeton porteur (jamais imprimé). Quand le proxy est
indisponible, un repli local prend le relais — détail dans le guide de
déploiement. Depuis le 19 octobre 2026, la boîte de messages du siège se lit
avec une assertion d'identité explicite (`as:`) : sans elle, le proxy répondait
sous l'identité de son propre process.

## Crons integrés

Hermes porte sa propre planification (cron jobs persistés dans `cron/jobs.json`)
en plus du planificateur OS. **Six jobs actifs** le 31 décembre 2026 (relevé sur
le siège ; les noms vivants portent un suffixe de siège) :

| Job | Cadence | Role |
|-----|---------|------|
| `pr-review` | 2×/h (`5,35 * * * *`) | Relecture des PRs ouvertes (CoursIA, roo-extensions, jsboige-mcp-servers) ; review signée `[Hermes]`, bilan par cycle sur le tableau de coordination |
| `cluster-tour` | 12h (`13 */12`) | Tour de santé du cluster, lecture des tableaux, relance des issues dormantes, rapport `[CLUSTER-HEALTH]` numéroté sur le tableau global |
| `notebook-audit` | 2h (`20 */2 * * *`) | Audit critique d'un carnet CoursIA par cycle, en lecture seule (campagne #17073) |
| `ping-intercom` | 30 min | Contrôle léger du tableau de coordination ; `[SILENT]` si rien ne vise Hermes |
| `inbox-poll` | 2×/h (`8,38 * * * *`) | Scrutation de la messagerie inter-machines |
| `morning-brief` | quotidien (`0 8 * * *`) | Brief de cinq lignes sur Telegram |

Deux one-shots de digestion (9 décembre 2026) sont désactivés depuis. Le
`self-check` que décrivaient les versions précédentes de cette page n'existe pas
dans la liste vivante : la santé du bot est portée par la routine de surveillance
de la session harnais et par les organes côté hôte (ci-dessous).

La cadence du `cluster-tour` est passée de 6h à 12h en juillet 2026 (équilibre
coût tokens / réactivité — un tour complet lit tous les dashboards du cluster).
Chaque cron porte une **escalade de watchdogs indépendants** qui compense la
cadence : voir [06 — section Résilience](06-Hermes-Deploy-s6-Overlay.md).

Deux jobs courts (`ping-intercom`, `inbox-poll`) portent depuis le 31 décembre
2026 un **contrôle préalable** : un script lit la boîte avant le modèle ; si rien
n'attend Hermes, le modèle n'est pas réveillé (le tick laisse une ligne
« completed » et un rapport vide). Un script en erreur ne saute jamais le job.

En plus des crons du bot, un **cron de surveillance harnais** (session Claude
Code sur la machine hôte, `23 */12`) exécute une routine à **sept
vérifications** — dont la lecture des messages des bots, le critère le plus
discriminant (voir [AP13](09-Patterns-Anti-Patterns.md)). La liste des sept
vérifications et les critères d'escalade sont dans
[07](07-Hermes-Cluster-Coordinator-Role.md).

## Système de profils

Plusieurs instances Hermes isolees coexistent via la variable `HERMES_HOME`.
Tout le code doit appeler `get_hermes_home()` (depuis `hermes_constants`) —
**jamais** hardcoder `Path.home() / ".hermes"`, sinon les profils cassent.

| Chemin | Usage |
|--------|-------|
| `~/.hermes/config.yaml` | Tous les réglages (modèle, terminal, toolsets, compression) |
| `~/.hermes/.env` | Clés API et secrets **uniquement** |
| `~/.hermes/auth.json` | Identifiants OAuth |
| `~/.hermes/skills/` | Skills actifs |
| `~/.hermes/state.db` | Base de sessions SQLite |

## Points d'entree clés

| Fichier | Role |
|---------|------|
| `run_agent.py` | Classe `AIAgent` — boucle de conversation, dispatch d'outils |
| `cli.py` | `HermesCLI` — CLI interactif |
| `model_tools.py` | Orchestration des outils, `handle_function_call()` |
| `toolsets.py` | Groupements d'outils et presets par plateforme |
| `hermes_state.py` | Stockage de session SQLite + FTS5 |
| `hermes_cli/main.py` | Point d'entree CLI, parsing, profils |
| `hermes_cli/config.py` | Gestion de config, `DEFAULT_CONFIG`, variables d'env |
| `hermes_cli/commands.py` | Registre central des slash commands |
| `gateway/run.py` | `GatewayRunner` — cycle de vie plateformes, routage messages |
| `agent/prompt_builder.py` | Assemblage du system prompt (identite, skills, contexte, mémoire) |

## Synchronisation upstream (la discipline du fork)

Le fork est resynchronisé vers upstream **toutes les 3 à 4 semaines**. Cinq
itérations en production (juillet–septembre 2026), dont un record de **7531
commits** mergés d'un coup ; puis quatre autres à l'automne et à l'hiver 2026 :
**19 917 commits** (13 novembre), une montée de version demandée par le
mainteneur (18 novembre), **6 961 commits** (3 décembre, ère 0.23.6) et
**18 203 commits** (29 décembre, version 1.0.6). La méthode, éprouvée à chaque
itération :

1. Tag `pre-sync-YYYYMMDD` + backup du volume → point de retour garanti
2. Branche `sync/YYYY-MM-DD` → `git merge upstream/main`
3. Résolution de conflits **délibérée** (jamais aveugle) — les conflits
   récurrents sont connus et documentés :
   - *sentinelle de patch* en tête de `tools/environments/base.py` et `local.py`
     (prouve à l'import que le fichier patché est bien chargé — héritage de
     l'incident des 96h, voir [09](09-Patterns-Anti-Patterns.md)) ;
   - *garde `/root`* : upstream a intégré notre extraction `_recover_cwd()`
     (issue #17558) mais **sans** la garde `PermissionError` — il faut la
     ré-ajouter par-dessus à chaque sync ;
   - Dockerfile : nos lignes de drift RooSync vs les refactorings upstream.
4. Audit de drift par grep (les lignes doivent survivre au merge)
5. Build `sync-YYYYMMDD` (jadis `s6-sync-YYYYMMDD`) → déploiement →
   `hermes-verify.ps1` → fast-forward main → push

Depuis la sync de septembre 2026, upstream embarque un `.gitattributes`
(`eol=lf` global) qui normalise les fins de ligne au checkout — nos strips CRLF
build-time sont conservés en défense en profondeur (le working tree Windows
pré-existant garde du CRLF).

> **Depuis décembre 2026 (siège ai-01).** L'image est construite sur le siège et
> porte la version du jour (`sync-20261203`, `sync-20261229`) ; la branche du
> siège (`seat/ai-01`) porte le runbook et les scripts, et la recréation du
> conteneur de production n'appartient qu'à une seule lane (Maintenance). Un
> correctif local posé sur un fichier cœur doit être **rebasé avant de prendre
> une nouvelle image** : celui de la base de sessions l'a été sur la version
> 1.0.6 le 29 décembre. La version en service se lit dans l'image, pas dans la
> configuration.

> **Leçon de fork :** un drift isolé dans un répertoire dédié (`roosync-cluster/`)
> rend le merge trivial ; les rares fichiers cœur patchés sont le
> seul coût récurrent — et leurs conflits sont prévisibles, donc rapides.

## Hermes vs NanoClaw

| Aspect | NanoClaw | Hermes |
|--------|----------|--------|
| **Origine** | Projet maison leger | Fork d'agent open-source complet |
| **Surfaces** | Telegram seulement | CLI + TUI + gateway multi-plateformes |
| **Outils** | Skills simples | Registre d'outils + MCP + skills |
| **Session** | Stateless / leger | SQLite persistant + FTS5 |
| **Rôle cluster** | Bot terminal | Coordinateur (routing, audit) + bot |

Les deux sont complementaires : NanoClaw est le **bot utilisateur final** leger,
Hermes est le **coordinateur** qui voit tout le cluster et route les tâches.

## Liens

- [Guide de deploiement Hermes (s6-overlay)](06-Hermes-Deploy-s6-Overlay.md)
- [Hermes Coordinateur de Cluster](07-Hermes-Cluster-Coordinator-Role.md)
- [Coordination Multi-Bot](08-Multi-Bot-Coordination.md)
- Upstream : [nousresearch/hermes-agent](https://github.com/nousresearch/hermes-agent)
