# Notebooks Interactifs Claude CLI

Cette série de notebooks Jupyter permet d'apprendre et d'expérimenter avec Claude Code en ligne de commande (`claude -p "..."`).

## Comment lire ce README (Découverte)

- **Vous n'avez jamais lancé la CLI** : commencez par le carnet des bases — il vérifie l'installation, lance une première commande et montre les deux formats de sortie.
- **Vous voulez de la mémoire entre deux appels** : le carnet sur les sessions explique pourquoi `claude -p` est sans état et comment reprendre une conversation par son identifiant.
- **Vous voulez brancher votre contexte** : le carnet sur les références montre les `@-mentions`, les plages de lignes et le rôle de `CLAUDE.md`.
- **Vous industrialisez** : les deux derniers carnets couvrent les agents intégrés et les sous-agents, puis l'automatisation par scripts, commandes slash et hooks.
- **Vous n'avez pas de clé API** : relisez les sorties enregistrées ; le réglage de simulation décrit plus bas doit être vérifié avant toute exécution.

**Précision importante :** ce réglage n'est pas transmis de la même façon dans tous les carnets. Les sorties enregistrées peuvent être lues sans appel ; avant toute exécution, consultez la distinction entre les carnets 01–02 et 03–05 dans la section [mode simulation](#mode-simulation-sans-api).

Pour lire les traces, il suffit de connaître les fonctions Python, de savoir lancer une commande dans un terminal et de pouvoir lire un objet JSON ; une installation de la CLI et un accès configuré ne sont nécessaires que pour les appels réels. Trois façons de parcourir les exercices : demandez une réponse courte et contrôlez sa forme ; variez ensuite la conversation et les fichiers disponibles en gardant la question fixe ; enfin, éprouvez une recommandation et décidez à quelles conditions automatiser son contrôle. Avant la revue, demandez-vous quelle réponse le programme attend, quels fichiers et quelle conversation sont disponibles, et quel test pourrait démentir le conseil.

## Prérequis

Avant d'exécuter ces notebooks, assurez-vous d'avoir :

1. **Claude Code CLI installé** :
   ```bash
   claude --version
   ```

2. **OpenRouter configuré** (ou Anthropic directement) : lancez `claude` dans le terminal, puis saisissez `/status` dans la session interactive pour consulter la configuration.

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
| 04 | [Claude CLI — Agents et Sous-agents](Vibe-04-Claude-CLI-Agents-Python.ipynb) | Les rôles des agents `Explore` pour rechercher du code et `Plan` pour préparer un plan, les exemples de création de sous-agents personnalisés et de parallélisation, et les permissions à vérifier pour les outils en mode `-p`. | Licence | 30 min | [Cheat sheet](../docs/CHEAT-SHEET.md) |
| 05 | [Claude CLI — Automatisation avancée](Vibe-05-Claude-CLI-Automatisation-Python.ipynb) | Construire un pipeline d'automatisation : `subprocess` vers la CLI, intégration dans des scripts Bash ou PowerShell, commandes slash (`/commit`, `/review`), hooks `PreToolUse`/`PostToolUse`, et une revue de code automatisée. | Recherche | 30 min | [Documentation officielle](https://docs.claude.com/code) |

Les durées sont indicatives et valent pour une lecture active ; les sorties enregistrées permettent une première lecture sans appel externe.

Pour une lecture sans appel externe, consultez les sorties déjà enregistrées : le réglage de simulation doit être vérifié par carnet avant toute réexécution. Les numéros construisent progressivement une revue ; le carnet 04 permet aussi d'examiner directement un contre-exemple numérique.

## Approfondissements (Découverte)

Cette série ne porte aucun palier lettré : la gradation est portée par la numérotation du parcours principal. Les prolongements sont dans les documents voisins :

- **le guide d'installation** de la CLI et les modèles alternatifs : [INSTALLATION-CLAUDE-CODE.md](../docs/INSTALLATION-CLAUDE-CODE.md) ;
- **la cheat sheet** des commandes et raccourcis : [CHEAT-SHEET.md](../docs/CHEAT-SHEET.md) ;
- **l'index de la série Claude Code**, qui liste les autres livrables du module : [../../README.md](../../README.md) ;
- **la règle de lecture** des README de série, exposée à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Le lien `../../README.md` ci-dessus mène à l'index Vibe-Coding ; pour l'[index Claude Code](../README.md), remontez d'un seul niveau. Le [mini-projet d'exemple](examples/sample_project/) est accessible depuis ce répertoire.

### Lire les traces du parcours

- **01 — Forme et contenu.** Dans la sortie enregistrée « La capitale australienne est Canberra. », on compte cinq mots séparés par des espaces ; vérifiez ce compte en une ligne de Python. Le décodage de l'enveloppe JSON de la CLI ne garantit pas que le document demandé au modèle soit complet. Le carnet montre un JSON tronqué, puis une réponse corrigée contenant une clé `frameworks` : vérifiez aussi le schéma attendu, et distinguez réussite immédiate et réussite après relance.
- **02 — Continuité.** Le carnet illustre une discussion en trois tours avec `claude -p` puis l'option de continuation `-c` ; comparez une question dépendant d'un choix précédent à la même question isolée. La trace enregistrée rapporte une commande de liste des sessions inconnue et une tentative de bifurcation qui dépasse 60 secondes ; elle ne décrit pas nécessairement votre version ni l'interface interactive. Pour comparer deux variantes, consignez leur point de départ et vérifiez chaque reprise.
- **03 — Pièces fournies.** Lisez [le programme principal](examples/sample_project/main.py), [les utilitaires](examples/sample_project/utils.py) et [leurs tests](examples/sample_project/tests/test_utils.py). Que promet le programme à la personne qui lit le rapport ? Distinguez les références `@` des cellules qui lisent elles-mêmes un fichier et placent son contenu dans la demande. Comparez les consignes produites à [l'exemple de contexte](examples/CLAUDE.md).
- **04 — Contre-exemple.** Pour les valeurs un milliard, un milliard plus un et un milliard plus deux, les écarts à la moyenne sont −1, 0 et 1 : l'écart-type de population vaut la racine de deux tiers, soit environ 0,8165. Dans la trace, la différence entre moyenne des carrés et carré de la moyenne donne `0.0000`, tandis que deux passes et Welford donnent `0.8165` ; le projet arrondit ensuite son rapport à deux décimales. Une identité exacte sur papier ne garantit pas la précision en flottants. Un rôle décrit dans une réponse ne prouve pas une délégation à un sous-agent ; l'exemple parallèle du carnet est désactivé. Les 19 tests enregistrés ont utilisé une copie temporaire : vérifiez le fichier effectivement exécuté, car le code prévoit un repli.
- **05 — Contrôles distincts.** Le contrôle de présence d'un fichier de tests peut donner un avis favorable à un fichier vide. Cela ne démontre pas que des tests ont été exécutés ni que le calcul est correct : ajoutez une assertion avec une valeur attendue et exécutez-la. De même, un contrôle Python simulé ne prouve pas qu'un hook réel a été déclenché dans une session.

Pour approfondir ces traces : quelle structure donner à `frameworks` pour construire un tableau ? Le calcul de Welford permet une seule passe, sans adopter la formule instable. Dans le carnet 05, l'exemple de fichier de test vide se déroule dans un répertoire temporaire : vérifiez son contenu avant de conclure à une couverture réelle.

Pour comparer une revue spécialisée à une demande unique, gardez la même version du projet, le même modèle et un budget comparable ; mesurez séparément les défauts retrouvés, les alertes injustifiées et les modifications qui cassent un test existant.

Préparez des cas de référence comportant à la fois des défauts connus et des fonctions correctes. Le contre-exemple numérique du carnet 04 permet notamment de juger un conseil indépendamment de la fluidité de son explication : cherchez les valeurs qui le démentent avant de modifier le code.

Dans le carnet 01, conservez le diagnostic initial de décodage transmis au modèle : vous pourrez distinguer une réponse correcte dès le premier essai d'une correction après relance. Dans le carnet 03, examinez les tests de liste vide, d'élément isolé et de médiane entre deux observations avant de choisir les règles à conserver entre sessions. Dans le carnet 04, confrontez les consignes d'exploration, de planification et de rédaction de tests aux traces disponibles. Dans le carnet 05, distinguez l'inventaire des fichiers, la demande de revue et l'avis reçu ; les exemples de contrôle de message et de recherche de fichier de test ne prouvent pas à eux seuls le déclenchement d'un hook réel.

Depuis le dossier `notebooks`, avec `pytest` installé dans l'environnement du noyau, le mini-projet peut être testé séparément avec `python -m pytest -q examples/sample_project/tests`. Vous pouvez commencer par lui seul, sans appel au modèle. Le noyau doit pouvoir accéder aux dossiers `helpers` et `examples`. Réservez les essais qui écrivent à une copie du mini-projet ; vérifiez les fichiers produits et les résultats des tests après chaque action. Comparez aussi les consignes et extensions actives avant d'interpréter deux sessions.

Pour les appels réels, vérifiez `claude --version` dans l'environnement du noyau et gardez les valeurs d'accès hors des sorties. Un délai dépassé, une commande inconnue et une autorisation manquante demandent des diagnostics différents ; les relances consomment aussi du temps et du quota.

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

Dans les carnets 01 et 02, vous pouvez demander la simulation dans la cellule de configuration avant de l'exécuter :

```python
SIMULATION_MODE = True
```

Dans ces deux carnets, la cellule transmet la valeur locale à `helpers.claude_cli.SIMULATION_MODE` ; le helper fournit alors des réponses d'exemple pour ses appels simulés. Cela ne démontre pas à lui seul que toutes les cellules évitent les appels externes.

Choisissez `True` avant d'exécuter cette cellule. Dans les cellules de configuration des carnets 03, 04 et 05, les fonctions sont importées sans cette affectation ; dans un noyau neuf, le module démarre avec `SIMULATION_MODE = False`. Une variable locale seule ne suffit donc pas à garantir la simulation pour ces carnets. Pour éviter tout appel externe, limitez-vous aux sorties enregistrées ou aux calculs locaux vérifiés. Avant tout autre essai, examinez aussi les appels de la cellule : vérifier l'état du module ne suffit pas pour ceux qui ne passent pas par son helper. Un noyau déjà utilisé peut conserver un état différent.

## Coûts API

Les appels réels au modèle consomment des tokens ; une cellule qui effectue uniquement un calcul local n'en consomme pas. Estimations historiques par notebook, à vérifier selon les appels et tarifs actuels :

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
    run_claude_command,   # Transmet une commande slash à la CLI
    get_claude_version,   # Retourne la version de Claude CLI
    check_claude_status,  # Sonde la connexion, ou simule en mode simulation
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

Hors simulation, `check_claude_status()` lance une requête `claude -p` réelle, susceptible d'être facturée. `run_claude_command()` transmet l'argument à la CLI : la disponibilité d'une commande slash dépend du mode et de la version ; notamment, `/status` est réservé à la session interactive selon le helper.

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

1. Sous Bash, vérifiez la présence des variables sans afficher leur valeur :
   ```bash
   for variable in ANTHROPIC_BASE_URL ANTHROPIC_AUTH_TOKEN; do
     if [ -n "${!variable}" ]; then printf '%s : définie\n' "$variable"; else printf '%s : absente\n' "$variable"; fi
   done
   ```
   La présence d'une variable ne prouve pas que sa valeur est correcte. Ne recopiez jamais le jeton dans une sortie partagée.
2. Consultez [INSTALLATION-CLAUDE-CODE.md](../docs/INSTALLATION-CLAUDE-CODE.md).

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

L'exemple historique ci-dessous propose de retirer certaines variables et d'activer le mode sûr. Vérifiez d'abord les options et effets de votre version de la CLI : l'équivalence de la variable d'environnement et du drapeau, ainsi que l'authentification conservée, ne sont pas établies ici. **Cette commande réexécute et réécrit le carnet au même chemin et peut effectuer des appels facturés** : ne la lancez que sur une copie dont vous pouvez remplacer les sorties, après avoir examiné les cellules et les paramètres. Exemple historique pour Bash (Git Bash sous Windows) :

```bash
cd MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks
U=$(env | grep -E '^(CLAUDECODE|CLAUDE_[A-Z_]*|MCP_[A-Z_]*)=' | cut -d= -f1 | sed 's/^/-u /' | tr '\n' ' ')
env $U CLAUDE_CODE_SAFE_MODE=1 python -m papermill Vibe-04-Claude-CLI-Agents-Python.ipynb Vibe-04-Claude-CLI-Agents-Python.ipynb -k python3 --cwd .
```

Un dossier de configuration vide (`CLAUDE_CONFIG_DIR` pointé vers un répertoire neuf) ne convient pas : la CLI s'y considère comme non connectée.

Après l'exécution, cherchez dans les sorties les mots `scratchpad`, `MCP`, `cycle`, `permission` et `session` : chacun peut signaler une fuite de la configuration locale.

Si la réponse décrit votre environnement personnel plutôt que le mini-projet, fermez le noyau et lancez Jupyter depuis un terminal extérieur à la session de l'assistant. Travaillez dans un répertoire dédié, avec les seuls réglages nécessaires ; vérifiez le répertoire courant et les chemins des exemples. Établissez un point de comparaison avec le mode sûr seulement si votre version le propose, puis reprenez la même question en réintroduisant uniquement les consignes prévues pour l'exercice. Examinez les sorties avant de les enregistrer ou de partager le carnet : le mode sûr peut aussi écarter le contexte de projet que l'on cherche justement à étudier.

### « Les permissions bloquent l'écriture / l'exécution »

En mode `-p`, une action qui nécessite une approbation interactive peut être refusée faute de réponse. Le résultat dépend aussi des permissions et des outils configurés : ne supposez pas que tous les lecteurs rencontreront le même refus. Si l'agent n'a pas pu exécuter sa vérification, son travail reste à vérifier.

La parade est de donner à chaque agent les outils de son rôle, et eux seuls :

- un agent d'analyse reçoit les seuls outils de lecture : `--tools "Read,Glob,Grep"` ;
- un agent qui écrit et exécute travaille dans une copie temporaire du projet, avec des droits précis : `--allowedTools Write "Bash(python -m pytest *)"`.

Le carnet [Vibe-04-Claude-CLI-Agents-Python](Vibe-04-Claude-CLI-Agents-Python.ipynb) applique ces deux voies (section « Les permissions en mode `claude -p` ») ; le helper les transmet par `run_claude(..., extra_args=[...])`.

## Ressources

- [Guide Installation](../docs/INSTALLATION-CLAUDE-CODE.md)
- [Modèles Alternatifs OpenRouter](../docs/INSTALLATION-CLAUDE-CODE.md#modeles-alternatifs-via-openrouter)
- [Cheat Sheet](../docs/CHEAT-SHEET.md)
- [Documentation Officielle Claude Code](https://docs.claude.com/code)
- [Tests du module de commande](helpers/test_claude_cli.py) : réponses simulées et gestion des erreurs.
- [Claudish](../../Claudish/README.md) : suivre la demande une fois sortie du client.

---

*Ces notebooks font partie de la série Vibe-Coding du cours GenAI.*
