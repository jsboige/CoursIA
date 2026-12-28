# Ateliers Claude Code

Bienvenue dans les ateliers pratiques pour **Claude Code**, l'assistant de codage agentique développé par Anthropic.

## Objectifs de la formation

Cette formation vous permettra de :

- Maîtriser Claude Code (CLI et Extension VS Code)
- Utiliser efficacement les agents intégrés (Explore, Plan)
- Automatiser vos workflows de développement
- Créer des Skills et Slash Commands personnalisés
- Configurer des intégrations MCP et Hooks avancés

## Prérequis

- **VS Code** installé (version 1.60.0+)
- **Node.js** 18+ — requis uniquement pour le proxy OpenRouter (brique d'accès aux modèles) et l'alternative npm, pas pour l'installation native de Claude Code
- Un compte **OpenRouter** avec une clé API
- Connaissances de base en programmation

## Structure des ateliers

| N° | Atelier | Durée | Niveau | Description |
|----|---------|-------|--------|-------------|
| 01 | [Découverte](01-decouverte/) | 2-3h | Débutant | Installation, sessions, @-mentions, CLAUDE.md |
| 02 | [Orchestration](02-orchestration-taches/) | 2-3h | Débutant+ | Agents Explore/Plan, recherche web |
| 03 | [Assistant Développeur](03-assistant-developpeur/) | 3h | Intermédiaire | /commit, /review, debug, refactoring |
| 04 | [Création de Code](04-creation-code/) | 3h | Intermédiaire | Génération projet, tests, documentation |
| 05 | [Automatisation Avancée](05-automatisation-avancee/) | 3-4h | Avancé | Skills, Subagents, MCP, Hooks |

**Durée totale estimée : 13-16 heures**

## Installation rapide

### 1. Installer Claude Code CLI

**Chemin canonique : l'installation native** (défaut de la documentation officielle Anthropic, Node.js non requis) :

- **Windows** : installateur depuis [claude.com/code](https://claude.com/code)
- **macOS** : `brew install --cask claude-code`
- **Linux / WSL** : `curl -fsSL https://claude.ai/install.sh | bash` — le domaine `install.claude.com` que cette ligne portait n'existe pas (`Could not resolve host`) : la commande échouait avant d'installer quoi que ce soit. Sous Linux, le binaire atterrit dans `~/.local/bin` : s'il n'est pas dans votre `PATH`, `claude --version` repond `command not found` alors que l'installation a reussi.

```bash
# Vérifier l'installation
claude --version
```

Alternative npm (uniquement si votre poste interdit les binaires hors gestionnaire de paquets) : `npm install -g @anthropic-ai/claude-code` — détails dans le [guide d'installation](docs/INSTALLATION-CLAUDE-CODE.md).

**Depuis Google Colab**, c'est la voie npm qui est mesurée : `npm install -g @anthropic-ai/claude-code` (11,5 s, code retour 0), binaire dans `/tools/node/bin` — déjà dans le `PATH` du runtime, et il survit au redémarrage de session. Un jeton absent y est signalé en moins de trois secondes ; un jeton refusé, lui, reste muet, donc bornez chaque appel. Recette complète et trace datée : [OpenRouter + Colab](docs/OPENROUTER_SETUP.md#étape-5-bis--depuis-google-colab-le-cas-qui-echouait-en-tp).

### 2. Configurer OpenRouter

Suivez le guide canonique **[Quickstart : Claude Code + OpenRouter](docs/OPENROUTER_SETUP.md)** (15 min, checkpoints à chaque étape). La configuration pointe `ANTHROPIC_BASE_URL` **directement** vers `https://openrouter.ai/api` : OpenRouter sert nativement le protocole Anthropic et **aucun proxy local n'est à installer**. Le montage par `openrouter-proxy` que ce guide décrivait auparavant est obsolète.

### 3. Installer l'extension VS Code

Recherchez "Claude Code" dans le marketplace VS Code et installez l'extension officielle Anthropic.

### 4. Vérifier la configuration

```bash
claude /status
```

## Préparation de l'environnement

Chaque participant dispose d'un espace de travail isolé. Pour préparer votre environnement :

```powershell
# Windows - Préparer tous les ateliers
.\Scripts\prepare-workspaces.ps1 -UserName "VotreNom"

# Pour un atelier spécifique
.\Scripts\prepare-workspaces.ps1 -UserName "VotreNom" -Workshop "01-decouverte"

# Nettoyer après la formation
.\Scripts\clean-workspaces.ps1 -UserName "VotreNom"
```

```bash
# Linux / macOS - Préparer tous les ateliers
./Scripts/prepare-workspaces.sh --user-name "VotreNom"

# Pour un atelier spécifique
./Scripts/prepare-workspaces.sh --user-name "VotreNom" --workshop "01-decouverte"

# Nettoyer après la formation
./Scripts/clean-workspaces.sh --user-name "VotreNom"
```

## Progression recommandée

```
Semaine 1: Ateliers 01 + 02 (Bases et orchestration)
           - Installation et configuration
           - Première session interactive
           - Agents Explore et Plan

Semaine 2: Ateliers 03 + 04 (Développement pratique)
           - Workflow Git avec /commit et /review
           - Debug et refactoring
           - Génération de code et tests

Semaine 3: Atelier 05 (Automatisation avancée)
           - Slash Commands personnalisés
           - Skills et Subagents
           - Configuration MCP et Hooks
```

## Fonctionnalités couvertes par niveau

### Niveau Basique (Ateliers 01-02)

- Installation CLI + Extension VS Code
- Configuration OpenRouter multi-modèles
- Sessions interactives (`claude`, `claude -c`, `claude -p`)
- @-mentions et références de fichiers
- Commande `/init` et fichier CLAUDE.md
- Modèles (sonnet, opus, haiku)
- Agents intégrés (Explore, Plan)

### Niveau Intermédiaire (Ateliers 03-04)

- Slash commands `/commit` et `/review`
- Permissions et modes de travail
- Outils Read, Write, Edit, Bash
- Recherche avec Glob et Grep
- Génération de code structuré
- Tests automatisés

### Niveau Avancé (Atelier 05)

- Slash commands personnalisés (`.claude/commands/`)
- Skills avec fichier SKILL.md
- Subagents (jusqu'à 10 parallèles)
- Serveurs MCP (searxng, playwright, github)
- Hooks (PreToolUse, PostToolUse)
- Configuration projet avancée

## Notebooks Interactifs CLI

Une série de **notebooks Jupyter** pour apprendre et expérimenter avec `claude -p` en ligne de commande.

| Notebook | Durée | Description |
|----------|-------|-------------|
| [Vibe-01-Claude-CLI-Bases-Python](notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb) | 20 min | Installation, première commande, modèles |
| [Vibe-02-Claude-CLI-Sessions-Python](notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb) | 25 min | Gestion des conversations et sessions |
| [Vibe-03-Claude-CLI-References-Python](notebooks/Vibe-03-Claude-CLI-References-Python.ipynb) | 25 min | @-mentions, contexte fichiers, CLAUDE.md |
| [Vibe-04-Claude-CLI-Agents-Python](notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) | 30 min | Agents Explore, Plan, subagents |
| [Vibe-05-Claude-CLI-Automatisation-Python](notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) | 30 min | Pipelines, scripts, hooks |

**Durée totale : 2h10** | [README des notebooks](notebooks/README.md)

## Documentation complémentaire

### Guides dans ce dépôt

| Document | Emplacement | Description |
|----------|-------------|-------------|
| **Quickstart OpenRouter** | [docs/OPENROUTER_SETUP.md](docs/OPENROUTER_SETUP.md) | 15 min, prise en main étape par étape |
| **Introduction** | [INTRO-CLAUDE-CODE.md](docs/INTRO-CLAUDE-CODE.md) | Concepts et fonctionnalités |
| **Installation** | [INSTALLATION-CLAUDE-CODE.md](docs/INSTALLATION-CLAUDE-CODE.md) | Guide complet avec OpenRouter |
| **Modèles alternatifs** | [INSTALLATION-CLAUDE-CODE.md#modeles-alternatifs-via-openrouter](docs/INSTALLATION-CLAUDE-CODE.md#modeles-alternatifs-via-openrouter) | GLM-4.7, Qwen3 Coder via OpenRouter |
| **Aide-mémoire** | [CHEAT-SHEET.md](docs/CHEAT-SHEET.md) | Commandes essentielles |
| **Concepts avancés** | [CONCEPTS-AVANCES.md](docs/CONCEPTS-AVANCES.md) | Skills, Subagents, Hooks, MCP |
| **Comparaison** | [COMPARAISON-CLAUDE-ROO.md](../docs/COMPARAISON-CLAUDE-ROO.md) | Claude Code vs Roo Code |

### Documentation officielle

- [Claude Code Docs](https://code.claude.com/docs)
- [CLI Reference](https://code.claude.com/docs/en/cli-reference)
- [Agent Skills](https://code.claude.com/docs/en/skills)
- [MCP Documentation](https://code.claude.com/docs/en/mcp)

### Ressources communautaires

- [Awesome Claude Code](https://github.com/hesreallyhim/awesome-claude-code) - Liste curatée de skills et hooks
- [SkillsMP Marketplace](https://skillsmp.com/) - Marketplace de skills
- [Best Practices](https://www.anthropic.com/engineering/claude-code-best-practices) - Guide officiel Anthropic

## Comparaison avec Roo Code

Si vous avez déjà utilisé les [Ateliers Roo Code](../Roo-Code/), voici les principales différences :

| Aspect | Claude Code | Roo Code |
|--------|-------------|----------|
| **Interface** | CLI + VS Code | VS Code uniquement |
| **Agents parallèles** | Jusqu'à 10 | Séquentiel |
| **MCP** | Support complet | Partiel |
| **Skills/Commands** | Ecosystem standardisé | Configuration manuelle |
| **Courbe d'apprentissage** | Moyenne | Facile |
| **Idéal pour** | Projets complexes | Débutants |

**Recommandation** :
- **Débutants complets** : Commencer avec [Roo Code](../Roo-Code/)
- **Développeurs** : Claude Code offre plus de puissance
- **Les deux peuvent coexister** dans le même environnement VS Code

## Aide-Mémoire rapide

### Commandes CLI essentielles

```bash
# Session interactive
claude

# Query ponctuelle
claude -p "explique ce code"

# Continuer dernière conversation
claude -c

# Avec modèle spécifique
claude --model opus

# Générer CLAUDE.md
claude
> /init

# Créer un commit
claude
> /commit

# Analyser les changements
claude
> /review
```

### Raccourcis VS Code

| Raccourci | Action |
|-----------|--------|
| `Cmd/Ctrl + Esc` | Toggle Claude Code |
| `Cmd/Ctrl + Shift + Esc` | Nouvelle conversation |
| `Alt + K` | Insérer @-mention |

## Résolution de problèmes

| Problème | Solution |
|----------|----------|
| `command not found: claude` | Installation native : `~/.local/bin` dans le PATH + redémarrer le terminal. Alternative npm : réinstaller avec `npm install -g` |
| `Authentication failed` | Vérifier `ANTHROPIC_AUTH_TOKEN` et `ANTHROPIC_BASE_URL` |
| Extension ne se connecte pas | Activer "Disable Login Prompt" dans les settings |
| MCP timeout | Augmenter la variable `MCP_TIMEOUT` |
| Les carnets répondent en décrivant votre configuration (serveurs MCP, « scratchpad ») | Les exécuter hors de la session Claude Code, en mode sûr : [procédure](notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) |

**Guide complet** : [INSTALLATION-CLAUDE-CODE.md](docs/INSTALLATION-CLAUDE-CODE.md#résolution-de-problèmes)

## Support

- **Questions techniques** : Consultez la [documentation](docs/)
- **Issues Claude Code** : [github.com/anthropics/claude-code/issues](https://github.com/anthropics/claude-code/issues)
- **Formation ECE** : Contactez votre formateur

---

**Bon apprentissage avec Claude Code !**

*Version 1.0.0 - Janvier 2026*
