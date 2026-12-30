# Notebooks Interactifs Claude CLI

Cette série de notebooks Jupyter permet d'apprendre et d'expérimenter avec Claude Code en ligne de commande (`claude -p "..."`).

## Comment lire ce README (Découverte)

- **Vous n'avez jamais lancé la CLI** : commencez par le carnet des bases — il vérifie l'installation, lance une première commande et montre les deux formats de sortie.
- **Vous voulez de la mémoire entre deux appels** : le carnet sur les sessions explique pourquoi `claude -p` est sans état et comment reprendre une conversation par son identifiant.
- **Vous voulez brancher votre contexte** : le carnet sur les références montre les `@-mentions`, les plages de lignes et le rôle de `CLAUDE.md`.
- **Vous industrialisez** : les deux derniers carnets couvrent les agents intégrés et les sous-agents, puis l'automatisation par scripts, commandes slash et hooks.
- **Vous n'avez pas de clé API** : le mode simulation décrit plus bas permet de rédiger et de relire les carnets sans consommer de quota.

## Prérequis

Avant d'exécuter ces notebooks, assurez-vous d'avoir :

1. **Claude Code CLI installé** :
   ```bash
   claude --version
   ```

2. **OpenRouter configuré** (ou Anthropic directement) :
   ```bash
   claude /status
   ```

3. **Python 3.9+** avec les dépendances :
   ```bash
   pip install jupyter ipykernel
   ```

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Durée | Pour approfondir |
|---|---|---|---|---|---|
| 01 | [Claude CLI — Les Bases](Vibe-01-Claude-CLI-Bases-Python.ipynb) | Vérifier que la CLI est bien installée et présente dans le `PATH`, lancer une première commande `claude -p`, lire les deux formats de sortie (texte et JSON), choisir un modèle, faire analyser du code, valider une réponse JSON et relancer le modèle quand elle est mal formée, composer un prompt paramétré. | Découverte | 20 min | [Guide d'installation](../docs/INSTALLATION-CLAUDE-CODE.md) |
| 02 | [Claude CLI — Gestion des Sessions](Vibe-02-Claude-CLI-Sessions-Python.ipynb) | Pourquoi `claude -p` est sans état, comment continuer une conversation avec `-c`, comment reprendre une session précise par son identifiant, et comment le contexte conversationnel s'accumule. | Découverte | 25 min | [Guide d'installation](../docs/INSTALLATION-CLAUDE-CODE.md) |
| 03 | [Claude CLI — Références et Contexte](Vibe-03-Claude-CLI-References-Python.ipynb) | Référencer un fichier par `@-mention`, borner une plage de lignes (`@fichier:10-20`), viser un répertoire entier, et comprendre ce que change un `CLAUDE.md` dans le contexte injecté — sur un mini-projet complet. | Licence | 25 min | [Cheat sheet](../docs/CHEAT-SHEET.md) |
| 04 | [Claude CLI — Agents et Sous-agents](Vibe-04-Claude-CLI-Agents-Python.ipynb) | Les agents intégrés : `Explore` pour la recherche de code, `Plan` pour la planification, la création de sous-agents personnalisés et la parallélisation de tâches — et ce que le mode `-p` refuse d'approuver, donc quels outils leur donner. | Licence | 30 min | [Cheat sheet](../docs/CHEAT-SHEET.md) |
| 05 | [Claude CLI — Automatisation avancée](Vibe-05-Claude-CLI-Automatisation-Python.ipynb) · [jumeau C#](Vibe-05-Claude-CLI-Automatisation-CSharp.ipynb) | Construire un pipeline d'automatisation : `subprocess` vers la CLI, intégration dans des scripts Bash ou PowerShell, commandes slash (`/commit`, `/review`), hooks `PreToolUse`/`PostToolUse`, et une revue de code automatisée. | Recherche | 30 min | [Documentation officielle](https://docs.claude.com/code) |

Les durées sont indicatives et valent pour une lecture active ; le mode simulation décrit plus bas permet de parcourir les carnets sans clé API.

## Approfondissements (Découverte)

Cette série ne porte aucun palier lettré : la gradation est portée par la numérotation du parcours principal. Les prolongements sont dans les documents voisins :

- **le guide d'installation** de la CLI et les modèles alternatifs : [INSTALLATION-CLAUDE-CODE.md](../docs/INSTALLATION-CLAUDE-CODE.md) ;
- **la cheat sheet** des commandes et raccourcis : [CHEAT-SHEET.md](../docs/CHEAT-SHEET.md) ;
- **l'index de la série Claude Code**, qui liste les autres livrables du module : [../../README.md](../../README.md) ;
- **la règle de lecture** des README de série, exposée à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Structure du Répertoire

```
notebooks/
├── README.md                    # Ce fichier
├── Vibe-01-Claude-CLI-Bases-Python.ipynb
├── Vibe-02-Claude-CLI-Sessions-Python.ipynb
├── Vibe-03-Claude-CLI-References-Python.ipynb
├── Vibe-04-Claude-CLI-Agents-Python.ipynb
├── Vibe-05-Claude-CLI-Automatisation-Python.ipynb
├── helpers/
│   ├── __init__.py
│   └── claude_cli.py            # Fonctions utilitaires
└── examples/
    ├── sample_project/          # Mini-projet pour demos
    │   ├── main.py
    │   ├── utils.py
    │   └── tests/
    │       └── test_utils.py
    └── CLAUDE.md                # Exemple de fichier CLAUDE.md
```

## Utilisation

### Execution Standard

Ouvrez les notebooks dans VS Code ou Jupyter Lab :

```bash
# VS Code
code Vibe-01-Claude-CLI-Bases-Python.ipynb

# Jupyter Lab
jupyter lab
```

### Mode Simulation (Sans API)

Si vous n'avez pas de clé API configurée, les notebooks peuvent fonctionner en mode simulation. Definissez la variable dans la première cellule :

```python
SIMULATION_MODE = True
```

Les appels a Claude seront simules avec des réponses d'exemple.

## Coûts API

Chaque exécution de cellule consomme des tokens. Estimation par notebook :

| Notebook | Tokens estimés | Coût approximatif* |
|----------|---------------|-------------------|
| 01-Bases | ~2,000 | ~$0.01 |
| 02-Sessions | ~3,000 | ~$0.02 |
| 03-References | ~5,000 | ~$0.03 |
| 04-Agents | ~8,000 | ~$0.05 |
| 05-Automatisation | ~10,000 | ~$0.06 |

*Basé sur les tarifs OpenRouter avec GLM-4.7-Flash. Les coûts varient selon le modèle utilise.

## Module Helpers

Le module `helpers/claude_cli.py` fournit des fonctions utilitaires :

```python
from helpers.claude_cli import (
    run_claude,           # Execute claude -p et retourne stdout/stderr
    run_claude_json,      # Execute et parse la reponse JSON
    run_claude_continue,  # Continue une session avec -c
    run_claude_command,   # Execute une commande slash (/sessions, /status)
    get_claude_version,   # Retourne la version de Claude CLI
    check_claude_status,  # Verifie la connexion
    verify_installation   # Verifie l'installation
)

# Exemple
stdout, stderr, code = run_claude("Bonjour", model="haiku")
print(stdout)

# Continuer une conversation
stdout, stderr, code = run_claude_continue("Et pour les tuples ?")

# Commande slash
stdout, stderr, code = run_claude_command("/sessions")
```

## Fichiers Exemples

Le répertoire `examples/` contient des fichiers pour les exercices des notebooks 03-05 :

- **sample_project/** : Mini-projet Python avec structure standard
- **CLAUDE.md** : Exemple de fichier de contexte projet

## Résolution de Problèmes

### "claude: command not found"

1. Vérifiez l'installation : `where.exe claude` (Windows) ou `which claude` (macOS/Linux)
2. Ajoutez Claude au PATH si nécessaire
3. Redémarrez votre terminal/VS Code

### "Authentication failed"

1. Vérifiez les variables d'environnement :
   ```bash
   echo $ANTHROPIC_BASE_URL
   echo $ANTHROPIC_AUTH_TOKEN
   ```
2. Consultez [INSTALLATION-CLAUDE-CODE.md](../docs/INSTALLATION-CLAUDE-CODE.md)

### Timeout lors de l'exécution

Certaines commandes peuvent prendre du temps. Augmentez le timeout :

```python
stdout, stderr, code = run_claude("Question complexe", timeout=120)
```

### Réponses qui décrivent votre propre configuration Claude Code

Lancés depuis une session Claude Code (terminal intégré de l'extension, ou agent qui exécute les carnets avec papermill), les appels `claude -p` des cellules héritent de cette session :

- ses variables d'environnement (`CLAUDECODE`, `CLAUDE_CODE_*`, `MCP_*`) ;
- votre `CLAUDE.md` global, vos serveurs MCP, vos hooks et vos skills.

Les réponses décrivent alors votre propre configuration (outils MCP bloqués, fichier écrit « dans le scratchpad », permissions refusées « ce cycle ») au lieu de ce qu'obtient une personne qui vient de cloner le dépôt. Certaines cellules dépassent aussi leur délai.

Pour une exécution propre, retirez ces variables et activez le mode sûr de la CLI. `CLAUDE_CODE_SAFE_MODE=1` équivaut à l'option `--safe-mode` : `CLAUDE.md`, serveurs MCP, hooks, skills et plugins sont désactivés, et l'authentification par les variables `ANTHROPIC_*` est conservée. Depuis un terminal bash (Git Bash sous Windows) :

```bash
cd MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks
U=$(env | grep -E '^(CLAUDECODE|CLAUDE_[A-Z_]*|MCP_[A-Z_]*)=' | cut -d= -f1 | sed 's/^/-u /' | tr '\n' ' ')
env $U CLAUDE_CODE_SAFE_MODE=1 python -m papermill Vibe-04-Claude-CLI-Agents-Python.ipynb Vibe-04-Claude-CLI-Agents-Python.ipynb -k python3 --cwd .
```

Un dossier de configuration vide (`CLAUDE_CONFIG_DIR` pointé vers un répertoire neuf) ne convient pas : la CLI s'y considère comme non connectée.

Après l'exécution, cherchez dans les sorties les mots `scratchpad`, `MCP`, `cycle`, `permission` et `session` : chacun peut signaler une fuite de la configuration locale.

### « Les permissions bloquent l'écriture / l'exécution »

Ce message ne vient pas de votre configuration, et tout lecteur le verrait. En mode `-p`, personne ne peut approuver une action : tout outil qui demanderait une autorisation (écrire un fichier, lancer une commande) est refusé automatiquement. L'agent avait pris l'initiative de vérifier son travail, et il l'annonce non vérifié.

La parade est de donner à chaque agent les outils de son rôle, et eux seuls :

- un agent d'analyse reçoit les seuls outils de lecture : `--tools "Read,Glob,Grep"` ;
- un agent qui écrit et exécute travaille dans une copie temporaire du projet, avec des droits précis : `--allowedTools Write "Bash(python -m pytest *)"`.

Le carnet [Vibe-04-Claude-CLI-Agents-Python](Vibe-04-Claude-CLI-Agents-Python.ipynb) applique ces deux voies (section « Les permissions en mode `claude -p` ») ; le helper les transmet par `run_claude(..., extra_args=[...])`.

## Ressources

- [Guide Installation](../docs/INSTALLATION-CLAUDE-CODE.md)
- [Modèles Alternatifs OpenRouter](../docs/INSTALLATION-CLAUDE-CODE.md#modeles-alternatifs-via-openrouter)
- [Cheat Sheet](../docs/CHEAT-SHEET.md)
- [Documentation Officielle Claude Code](https://docs.claude.com/code)

---

*Ces notebooks font partie de la série Vibe-Coding du cours GenAI.*
