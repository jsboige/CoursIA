# Ateliers Claude Code

Bienvenue dans les ateliers pratiques pour **Claude Code**, l'assistant de codage agentique développé par Anthropic.

[↑ Vibe Coding](../README.md) · [Ouvrir les carnets](notebooks/README.md) · [Ateliers Roo Code](../Roo-Code/README.md) · [Suivre une requête avec Claudish](../Claudish/README.md)

## Objectifs de la formation

Cette formation vous permettra de :

- Maîtriser Claude Code (CLI et Extension VS Code)
- Utiliser efficacement les agents intégrés (Explore, Plan)
- Automatiser vos workflows de développement
- Créer des Skills et Slash Commands personnalisés
- Configurer des intégrations MCP et Hooks avancés

## Prérequis

- **VS Code** installé (version 1.60.0+)
- **Node.js** — nécessaire pour l'alternative d'installation npm, mais pas pour l'installation native ni pour la configuration directe d'OpenRouter présentée ici
- Un compte **OpenRouter** avec une clé API
- Connaissances de base en programmation

Pour les ateliers locaux, prévoyez également Git et un environnement Python isolé.

OpenRouter est la configuration proposée pour ce parcours, mais d'autres accès à un modèle sont possibles selon votre installation. Les sorties enregistrées des carnets et les essais Python locaux se consultent sans solliciter un modèle.

Après installation, `claude --help` présente les options disponibles ; dans une session interactive, consultez `/help` et `/status`. Vérifiez la destination et le coût des appels avant de solliciter un modèle, et gardez les clés hors du projet et des sorties partagées.

## Structure des ateliers

| N° | Atelier | Durée | Niveau | Description |
|----|---------|-------|--------|-------------|
| 01 | [Découverte](01-decouverte/) | 2-3h | Débutant | Installation, sessions, @-mentions, CLAUDE.md |
| 02 | [Orchestration](02-orchestration-taches/) | 2-3h | Débutant+ | Agents Explore/Plan, recherche web |
| 03 | [Assistant Développeur](03-assistant-developpeur/) | 3h | Intermédiaire | /commit, /review, debug, refactoring |
| 04 | [Création de Code](04-creation-code/) | 3h | Intermédiaire | Génération projet, tests, documentation |
| 05 | [Automatisation Avancée](05-automatisation-avancee/) | 3-4h | Avancé | Skills, Subagents, MCP, Hooks |

**Durée totale estimée : 13-16 heures**

Les ateliers 01 et 02 conviennent à la découverte ; les ateliers 03 et 04 s'adressent notamment à un public de licence, et le 05 à des lecteurs de licence ou de recherche. Les [carnets de la ligne de commande](notebooks/README.md), également accessibles à un public de licence, permettent d'examiner ce que Python transmet à `claude`, reçoit en retour et peut vérifier séparément.

Le parcours distingue d'abord mémoire de conversation, fichiers et consignes de projet ; il relie ensuite une carte de dépendances à un plan de vérification. La revue choisit quelle version examiner et ce qu'un utilisateur risque de perdre. La construction relie commande, test et notice autour d'un même livre enregistré ; enfin, l'automatisation borne une consigne réutilisable et observe la réponse d'un outil.

## Enquêter avant de modifier

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les ateliers peuvent être répartis sur plusieurs séances en binôme : prise en main et enquête, revue, construction, puis une demi-journée pour l'automatisation ; les carnets se lisent en parallèle.

Pour découvrir les sessions, commencez par l'[atelier de découverte](01-decouverte/README.md) ; sans accès à un modèle, suivez plutôt les sorties enregistrées des [carnets](notebooks/README.md). Pour une séance de développement, commencez par les cas du formulaire ci-dessous avant de construire BookTracker. Pour étudier la délégation, confiez la même question à deux lecteurs et gardez le résultat de référence jusqu'à leurs réponses.

Pour la découverte, préparez une liste de nombres et l'ordre dans lequel vous souhaitez les retrouver. Les sorties enregistrées permettent notamment de suivre une commande, une lecture de fichier et une recommandation ensuite démentie par le calcul.

Avant de tester, ouvrez le [README du projet exemple](01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md) et dessinez séparément les imports à partir de `tests/test_utils.py` et de `src/main.py`. Si vous sollicitez Explore, demandez-lui de citer ses sources pour chaque flèche.

Dans une copie vierge, les tests des utilitaires peuvent réussir alors que le programme s'arrête sur `models.user` avant l'affichage de la première fiche. Comment Explore représente-t-il ce module qu'il n'a pas trouvé ?

Dans les [utilitaires du projet exemple](01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py), essayez `validate_email("a@b.")`. Si la règle choisie interdit un domaine terminé par un point, ce cas fournit un test de refus ; `a@b.c` sert de témoin à conserver. Essayez aussi `a@b@c.d` pour exercer le cas où le découpage produit trop de morceaux. Une couverture élevée n'établit pas à elle seule que la règle est respectée. Comparez aussi les imports du test et du programme principal : leur réussite peut ne pas avoir la même portée. Pour chaque flèche du graphe obtenu, demandez quel fichier et quelle ligne la justifient ; représentez séparément le module `models.user` attendu mais absent.

Quand les tests passent et que la couverture atteint 100 %, qui choisit le prochain exemple susceptible de contredire la solution ? Gardez cette question pour la revue, même si l'assistant propose lui-même des cas. Donnez à Claude les exemples et la règle choisie, puis demandez un plan limité au validateur. Comparez-le au dessin des imports : quelle partie du fonctionnement du formulaire reste encore à établir pour la démonstration du lendemain ?

Dans une copie, ajoutez d'abord le test de refus de `a@b@c.d` : il peut couvrir la dernière instruction non exercée de `src.utils`. Ajoutez ensuite le test exigeant le refus de `a@b.` sans modifier la fonction : l'échec peut coexister avec 100 % de couverture des instructions du module. Le [détail de l'expérience](04-creation-code/demo-2-tests-automatises/README.md) distingue les deux suites et leur périmètre.

Dans le [gestionnaire de tâches](03-assistant-developpeur/demo-2-debug-refactor/ressources/projet-buggy/app.py), essayez une sauvegarde interrompue **dans une copie placée dans un dossier vide** : que deviendrait un fichier de travail préexistant ? Comparez ensuite `git diff`, `git diff --cached` et `git show -1` pour distinguer modifications en cours, sélectionnées et enregistrées.

La sauvegarde ouvre `tasks.json` en écriture avant que la sérialisation d'une date échoue. Inspectez le fichier produit dans votre dossier d'essai et définissez la garantie attendue pour protéger une sauvegarde précédente.

Pour le projet [BookTracker à construire](04-creation-code/README.md), décidez où la bibliothèque est enregistrée. Après avoir ajouté « Le Phare » et fermé le terminal, prévoyez le résultat d'une consultation depuis le même dossier puis depuis un autre si chaque dossier possède sa propre base SQLite. Faites suivre votre notice par un autre groupe et notez le premier endroit où ses lecteurs ont besoin d'aide.

Pour confronter deux lectures d'un calcul, comparez les données `0, 1, 2` et les mêmes valeurs augmentées d'un milliard : leur écart-type de population reste proche de 0,8165. Dans [Vibe-04](notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb), examinez l'effet des arrondis et la méthode de Welford ; identifiez aussi la fonction effectivement couverte par les tests avant d'en tirer une conclusion sur la dispersion.

Dans la sortie conservée du carnet, la formule qui soustrait deux grands nombres arrondis donne `0.0000` pour la série décalée, tandis que Welford retrouve `0.8165` en un passage. Les tests de `normalize_data` ne suffisent pas à établir ce résultat pour le calcul de dispersion.

Pour vérifier qu'une partie de cette enquête a réellement été déléguée, recherchez dans l'activité de la session l'appel au sous-agent et la mission transmise : un assistant qui joue plusieurs rôles ne démontre pas à lui seul cette délégation.

Pour travailler sur les carnets, ouvrez Jupyter dans `notebooks/` avec un noyau Python ayant accès à `helpers/` et `examples/`. Pour une lecture sans appel externe, consultez les sorties déjà enregistrées sans réexécuter les cellules. Le réglage de simulation dépend du carnet : dans un noyau neuf, le module partagé démarre avec `SIMULATION_MODE = False`. Les cellules de configuration des carnets 01 et 02 transmettent leur variable au module ; celles des carnets 03, 04 et 05 importent les fonctions sans effectuer ce réglage dans ces cellules. Vérifiez la configuration effective avant toute exécution et ne déduisez pas qu'un mode de la CLI empêche à lui seul les appels réseau.

Dans [Vibe-01](notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb), distinguez le décodage de l'enveloppe JSON de celui du document contenu dans la réponse. Dans [Vibe-03](notebooks/Vibe-03-Claude-CLI-References-Python.ipynb), recherchez les éventuelles troncatures avant de juger la réponse : il faut savoir quelles parties du projet ont effectivement été transmises.

Si la réponse décrit la configuration propre de l'assistant plutôt que le projet demandé, examinez le contexte hérité. La [procédure des carnets](notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) propose un terminal extérieur à la session, puis la réintroduction progressive des consignes utiles. Le mode sûr peut aussi écarter celles que l'exercice cherche à étudier.

Dans le [catalogue fictif](05-automatisation-avancee/demo-3-mcp-hooks/README.md), distinct de la base BookTracker, l'outil donne le nombre de pages d'un livre. « Titre inconnu » peut accompagner l'avis « Catalogue consulté » : l'outil a répondu sans trouver le livre. Dans [Vibe-05](notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb), un contrôle de présence d'un fichier de tests peut lui aussi réussir pour un fichier vide. Distinguez la propriété observée de celle que vous souhaitez réellement vérifier. L'outil est accessible par MCP, un protocole de communication avec des outils ; le hook est une action déclenchée par un événement. Essayez le titre fictif « La Jetée » puis demandez-vous quelle décision chacun de ces contrôles justifierait réellement.

MCP signifie *Model Context Protocol*. Le [module de commande des carnets](notebooks/helpers/claude_cli.py) porte leur réglage partagé ; le guide des carnets détaille les différences de configuration entre les cinq exemples.

Pour confronter deux démarches, confiez le programme et la règle de validation à un groupe, puis la règle seule à un autre groupe chargé d'écrire des tests avant de voir la solution. Gardez quelques adresses à part et comparez, à temps de travail comparable, les erreurs détectées et les comportements valides refusés. Inversez ensuite les rôles : l'expérience acquise peut elle aussi influencer la comparaison.

Pour comparer une revue spécialisée à une demande unique, gardez aussi la même version du projet, le même modèle et un budget comparable. Préparez des exemples comportant des défauts connus et d'autres corrects ; comptez séparément les défauts retrouvés, les alertes injustifiées et les modifications qui font échouer un test auparavant réussi.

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

Sur Colab, la [matrice de préparation](docs/COLAB-PREFLIGHT-MATRICE.md) distingue installation, accès au service et essai sur serveur simulé.

**Depuis Google Colab**, c'est la voie npm qui est mesurée : `npm install -g @anthropic-ai/claude-code` (11,5 s, code retour 0), binaire dans `/tools/node/bin` — déjà dans le `PATH` du runtime, et il survit au redémarrage de session. Un jeton absent y est signalé en moins de trois secondes ; un jeton refusé, lui, reste muet, donc bornez chaque appel. Recette complète et trace datée : [OpenRouter + Colab](docs/OPENROUTER_SETUP.md#étape-5-bis--depuis-google-colab-le-cas-qui-echouait-en-tp).

### 2. Configurer OpenRouter

Suivez le guide canonique **[Quickstart : Claude Code + OpenRouter](docs/OPENROUTER_SETUP.md)** (15 min, checkpoints à chaque étape). La configuration pointe `ANTHROPIC_BASE_URL` **directement** vers `https://openrouter.ai/api` : OpenRouter sert nativement le protocole Anthropic et **aucun proxy local n'est à installer**. Le montage par `openrouter-proxy` que ce guide décrivait auparavant est obsolète.

### 3. Installer l'extension VS Code

Recherchez "Claude Code" dans le marketplace VS Code et installez l'extension officielle Anthropic.

### 4. Vérifier la configuration

Dans le terminal, lancez `claude`, puis saisissez `/status` dans la session interactive pour consulter sa configuration.

## Préparation de l'environnement

Copiez les ressources de la démonstration choisie dans un répertoire neuf et sauvegardez séparément les travaux existants : le script PowerShell prépare les espaces sous `Claude-Code/workspaces/` et supprime **tout** le répertoire du participant si vous acceptez son remplacement, même lorsque `-Workshop` ne sélectionne qu'un atelier. L'option `-Force` supprime sans confirmation.

Pour consulter les espaces présents sans lancer leur nettoyage, l'option `-List` du script PowerShell [clean-workspaces.ps1](Scripts/clean-workspaces.ps1) affiche leur liste avant de terminer.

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

Le [comparatif détaillé](../docs/COMPARAISON-CLAUDE-ROO.md) permet d'examiner fournisseur, mémoire, serveurs MCP et permissions ; vérifiez les possibilités pour les versions que vous utilisez.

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
| Les carnets répondent en décrivant votre configuration (serveurs MCP, « scratchpad ») | Examiner le contexte hérité et les précautions de réexécution : [guide des carnets](notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) |

**Guide complet** : [INSTALLATION-CLAUDE-CODE.md](docs/INSTALLATION-CLAUDE-CODE.md#résolution-de-problèmes)

## Support

- **Questions techniques** : Consultez la [documentation](docs/)
- **Issues Claude Code** : [github.com/anthropics/claude-code/issues](https://github.com/anthropics/claude-code/issues)
- **Formation ECE** : Contactez votre formateur

---

**Bon apprentissage avec Claude Code !**

*Version 1.0.0 - Janvier 2026*
