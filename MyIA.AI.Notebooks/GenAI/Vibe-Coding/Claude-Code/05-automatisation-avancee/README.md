# Atelier 05 - Automatisation Avancée

[← Création de code](../04-creation-code/README.md) · [Claude Code](../README.md) · [Carnets →](../notebooks/README.md)

## Objectifs pédagogiques

À la fin de cet atelier, vous serez capable de :

- Créer des Slash Commands personnalisés
- Développer des Skills réutilisables
- Orchestrer des Subagents pour des tâches complexes
- Configurer des serveurs MCP pour étendre les capacités
- Mettre en place des Hooks pour automatiser des actions

## Prérequis

- Ateliers 01 à 04 complétés
- Compréhension solide de Claude Code
- Connaissances en configuration YAML/JSON

## Durée estimée

**3 à 4 heures**

Pour une tâche familière, commencez par créer une commande sur une copie de travail. Pour organiser une revue, faites prédire le résultat numérique avant de le calculer, puis comparez une seconde lecture indépendante. Pour étudier les outils, partez du catalogue : son client et son serveur Python peuvent dialoguer sans modèle.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts clés

### Architecture d'extension de Claude Code

```
┌─────────────────────────────────────────────────────────┐
│                     Claude Code                          │
├─────────────────────────────────────────────────────────┤
│  Slash Commands    │    Skills    │    Subagents        │
│  (.claude/commands)│ (.claude/skills)│ (Task tool)       │
├─────────────────────────────────────────────────────────┤
│                    MCP Servers                           │
│  (searxng, github, playwright, custom...)               │
├─────────────────────────────────────────────────────────┤
│                      Hooks                               │
│  (PreToolUse, PostToolUse, UserPromptSubmit...)         │
└─────────────────────────────────────────────────────────┘
```

### Comparaison des mécanismes

| Mécanisme | Usage | Persistance | Complexité |
|-----------|-------|-------------|------------|
| Slash Commands | Raccourcis pour prompts | Session | Faible |
| Skills | Connaissances réutilisables | Projet | Moyenne |
| Subagents | Délégation de tâches | Session | Moyenne |
| MCP | Outils externes | Config | Élevée |
| Hooks | Automatisation | Config | Moyenne |

## Structure de l'atelier

| Demo | Titre | Durée | Description |
|------|-------|-------|-------------|
| 1 | [Slash Commands](demo-1-slash-commands/) | 45 min | Créer des commandes personnalisées |
| 2 | [Skills et Subagents](demo-2-skills-subagents/) | 60 min | Skills réutilisables et orchestration |
| 3 | [MCP et Hooks](demo-3-mcp-hooks/) | 50 min | Intégrations et automatisations |

Pour choisir un point d'entrée, la première démonstration convient à la découverte ; les exercices sur les sous-agents, puis sur MCP et les hooks, proposent des approfondissements de niveau licence. Ces repères n'empêchent pas d'adapter le parcours à votre expérience.

## Démos

### Demo 1 - Slash Commands Personnalisés

**Objectif** : Créer des commandes pour automatiser des tâches répétitives.

Les Slash Commands sont des prompts sauvegardés, invoqués avec `/nom`.

```
.claude/commands/
├── lint.md          # /lint
├── test-current.md  # /test-current
└── deploy-check.md  # /deploy-check
```

**Exemple** :
```markdown
# lint.md
Analyse le code modifié et vérifie :
- Conformité PEP 8
- Type hints présents
- Docstrings complètes
Propose les corrections nécessaires.
```

### Demo 2 - Skills et Subagents

**Objectif** : Créer des connaissances réutilisables et déléguer des tâches.

**Skills** : Fichiers SKILL.md avec instructions pour Claude.

```yaml
---
name: python-reviewer
description: Expert code review pour Python
---

Tu es un expert en revue de code Python...
```

**Subagents** : Instances spécialisées pour des tâches isolées.

```
Délègue l'analyse de sécurité à un agent spécialisé.
```

### Demo 3 - MCP et Hooks

**Objectif** : Étendre Claude Code avec des outils externes et automatiser.

**MCP (Model Context Protocol)** : Connexion à des services externes.

```bash
claude mcp add --transport http searxng http://localhost:8181/
claude mcp add github https://api.githubcopilot.com/mcp/
```

> L'URL locale suppose une instance SearXNG lancée en Docker sur le port 8181
> avec le format JSON activé — recette complète dans
> `docs/INSTALLATION-CLAUDE-CODE.md` § « Serveur de Recherche Web ».
>
> Une interface de recherche JSON ne constitue pas nécessairement un serveur MCP : avant d'utiliser cet exemple, vérifiez que l'URL expose effectivement le protocole et le transport attendus par le client.

**Hooks** : Actions automatiques sur des événements.

```json
{
  "hooks": {
    "PostToolUse": {
      "Edit": "npm run lint --fix"
    }
  }
}
```

## Trois expériences pour vérifier l'automatisation

Dans une copie de travail, créez une commande personnalisée `/test-this` qui propose des tests et leur fichier cible avant toute écriture : examinez la proposition et décidez si elle couvre les cas importants. Vous pouvez aussi créer une compétence dans `.claude/skills/revue-calcul/SKILL.md` pour guider une revue ; pour établir qu'un sous-agent a vraiment travaillé, recherchez dans la trace l'appel, la mission transmise et le résultat, plutôt que le seul récit final.

Pour comparer les arguments d'une commande, essayez `/explain` sur une moyenne puis sur un écart-type : séparez le plan commun des éléments propres à chaque exemple. Si une commande `/commit-msg` propose un message à partir des changements indexés, comparez sa proposition à `git diff --cached` ; un message proposé ne prouve pas qu'un commit a été créé.

Pour un contrôle numérique, comparez les séries `0, 1, 2` et `1000000000, 1000000001, 1000000002`. Leur écart-type de population est identique, environ 0,8165. Une formule soustrayant deux grands nombres arrondis peut pourtant donner zéro : un test fondé sur la dispersion centrée révèle cette différence. Pour le cadre général de la revue assistée, consultez la [démonstration skills et sous-agents](demo-2-skills-subagents/README.md).

Dans les deux séries, les écarts à la moyenne sont `-1, 0, 1` : la moyenne de leurs carrés vaut `2/3`, dont la racine est proche de `0,8165`. Dans [Vibe-04](../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb), identifiez aussi la fonction réellement visée par les tests réussis : que permettent-ils de conclure sur ce calcul de dispersion ?

Essayez également la compétence de revue sur un programme qui affiche simplement « Bonjour » : une réponse utile doit signaler l'absence de calcul de dispersion, plutôt qu'inventer un diagnostic. Pour une lecture indépendante par un sous-agent, transmettez le fichier et la grandeur à vérifier, puis comparez les conclusions sans imposer votre diagnostic initial.

Dans [Vibe-05](../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb), une fonction illustre un contrôle du contenu avant écriture. Son test direct ne prouve pas qu'elle intercepte toutes les modifications d'une session : identifiez la configuration et observez une action réelle avant de conclure à son branchement.

Pour prolonger la [démonstration MCP et hooks](demo-3-mcp-hooks/README.md), imaginez un catalogue et un hook de consultation : une réponse « titre inconnu » pourrait accompagner un avis « catalogue consulté ». La réussite de la consultation ne garantit pas que le livre existe : pourrait-on réserver le titre sur cette seule preuve ? Ce catalogue est un exercice à construire, pas un serveur fourni par la démonstration. Testez séparément le client et le hook que vous créez, puis leur liaison dans une session réelle en relevant l'outil, son argument, sa réponse et l'avis. La présence d'un serveur dans `claude mcp list` ne prouve pas qu'il répond ; vérifiez la syntaxe de votre version avec `claude mcp --help`.

Avant d'ajouter la connexion de l'exercice, relevez `claude mcp list`, puis comparez après ajout et inspectez l'entrée avec `claude mcp get nom`, en remplaçant `nom` par celui que vous avez choisi. L'inscription dans la liste ne remplace pas un appel réel à l'outil ; vérifiez l'aide de votre version avant de retirer la configuration de l'exercice. Le [guide des carnets](../notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) évoque un mode sûr dont les effets dépendent de la version utilisée : vérifiez la configuration active lors de la comparaison des résultats, notamment les skills, serveurs MCP et hooks.

Par exemple, si le catalogue fictif associe 80 pages au titre *Le Pont*, une consultation de ce titre retourne 80 pages et l'avis de consultation ; un titre inconnu retourne « titre inconnu » avec le même avis. En revanche, la lecture ordinaire d'un fichier ne devrait pas déclencher cet avis. Ces trois cas distinguent la réussite de l'appel, son résultat métier et le filtrage du hook. Ajoutez ensuite le titre inconnu au catalogue de votre copie et redémarrez la connexion : prédisez le changement de réponse et l'avis qui doit rester identique. Un décompte des seuls avis de consultation ne permet pas de savoir combien de titres ont été trouvés.

L'essai numérique utilise Python 3 ; pour le catalogue, la démonstration indique Python 3.11 ou ultérieur et le SDK MCP 1.x à partir de la version 1.29. Le client et le serveur Python peuvent être essayés sans requête à un modèle. Consultez les [tâches de l'atelier](taches-demo.md), l'[aide-mémoire](../docs/CHEAT-SHEET.md) et la [documentation du protocole MCP](https://modelcontextprotocol.io/) pour préparer puis vérifier chaque étape.

La procédure de connexion du catalogue est donnée pour Bash. Avant toute modification de configuration, vérifiez la version de Claude Code, les autorisations et les réglages déjà présents ; gardez les clés hors des fichiers partagés.

## Fichiers de configuration

### Structure des fichiers

```
projet/
├── .claude/
│   ├── settings.json       # Configuration Claude Code
│   ├── settings.local.json # Secrets (non versionné)
│   ├── commands/           # Slash Commands
│   │   ├── lint.md
│   │   └── review.md
│   └── skills/             # Skills personnalisés
│       └── python-expert/
│           └── SKILL.md
├── .mcp.json               # Serveurs MCP du projet
└── CLAUDE.md               # Mémoire projet
```

### settings.json

```json
{
  "permissions": {
    "allow": ["Read", "Write", "Edit", "Bash"],
    "deny": ["mcp__dangerous__*"]
  },
  "hooks": {
    "PostToolUse": {
      "Edit": {
        "command": "npm run lint-staged",
        "timeout": 30000
      }
    }
  }
}
```

### .mcp.json

```json
{
  "mcpServers": {
    "searxng": {
      "url": "http://localhost:8181/",
      "transport": "http"
    },
    "github": {
      "command": "npx",
      "args": ["-y", "@modelcontextprotocol/server-github"],
      "env": {
        "GITHUB_TOKEN": "${GITHUB_TOKEN}"
      }
    }
  }
}
```

## Commandes essentielles

```bash
# Slash Commands
claude
> /ma-commande          # Exécute .claude/commands/ma-commande.md

# MCP
claude mcp list         # Liste les serveurs configurés
claude mcp add nom url  # Ajoute un serveur
claude mcp remove nom   # Supprime un serveur

# Skills
# Les skills sont auto-découverts dans .claude/skills/
> Utilise le skill python-reviewer pour analyser ce code

# Configuration
claude config list      # Liste la configuration
claude config set key value
```

## Bonnes pratiques

### Slash Commands

1. **Noms courts et descriptifs** : `/lint`, `/test`, `/deploy`
2. **Instructions claires** : Décrivez précisément ce que vous voulez
3. **Réutilisables** : Évitez les références à des fichiers spécifiques

### Skills

1. **Scopés** : Un skill = une expertise
2. **Documentés** : Description claire dans le frontmatter
3. **Testés** : Validez que le skill fonctionne

### MCP

1. **Sécurité** : Tokens dans settings.local.json
2. **Scope projet** : Utilisez `--scope project` pour les MCPs projet
3. **Timeout** : Configurez des timeouts raisonnables

### Hooks

1. **Rapides** : Les hooks bloquent, gardez-les courts
2. **Robustes** : Gérez les erreurs, ne cassez pas le workflow
3. **Ciblés** : Limitez les hooks aux outils pertinents

## Ressources

- [Skills Documentation](https://code.claude.com/docs/en/skills)
- [MCP Servers Registry](https://github.com/modelcontextprotocol/servers)
- [Hooks Documentation](https://code.claude.com/docs/en/hooks)
- [Awesome Claude Code](https://github.com/hesreallyhim/awesome-claude-code)

## Checklist de validation

- [ ] A créé au moins 3 Slash Commands fonctionnels
- [ ] A développé un Skill personnalisé
- [ ] Comprend le concept de Subagents
- [ ] A configuré un serveur MCP
- [ ] A mis en place un Hook fonctionnel
- [ ] Comprend la hiérarchie de configuration

---

**Félicitations !** Vous avez terminé la formation Claude Code.
