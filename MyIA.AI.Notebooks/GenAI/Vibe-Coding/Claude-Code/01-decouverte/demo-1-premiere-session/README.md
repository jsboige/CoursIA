# Demo 1 - Première Session avec Claude Code

[← Découverte](../README.md) · [Ateliers Claude Code](../../README.md) · [Références et contexte →](../demo-2-references-contexte/README.md)

## Objectif

Installer Claude Code, configurer l'accès via OpenRouter, et réaliser votre première interaction avec l'assistant.

## Durée estimée

**45 minutes**

Pour découvrir les échanges sans lancer de modèle, consultez les sorties des carnets liés ci-dessous. Si vous avez déjà un accès, commencez par la comparaison des réponses et préparez votre compte rendu ; sur un poste neuf, suivez d'abord l'installation et gardez le dépannage à portée de main.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Prérequis

- VS Code installé
- Node.js 18+ installé (`node --version`) — requis uniquement pour le proxy OpenRouter (brique d'accès aux modèles), pas pour l'installation native de Claude Code
- Compte OpenRouter avec clé API

Ces prérequis correspondent au parcours OpenRouter ; d'autres accès au modèle sont possibles. La configuration directe décrite ci-dessous ne nécessite pas de proxy local. La mention « uniquement pour le proxy » ci-dessus est trop restrictive : Node.js est aussi nécessaire si vous choisissez l'installation par npm, mais pas pour l'installation native.

## Étapes

### Étape 1 : Installation de Claude Code CLI (10 min)

#### Chemin canonique : installation native

C'est la méthode par défaut de la documentation officielle Anthropic — Node.js n'est pas requis pour cette étape :

- **Windows** : installateur depuis [claude.com/code](https://claude.com/code)
- **macOS** : `brew install --cask claude-code`
- **Linux / WSL** : `curl -fsSL https://claude.ai/install.sh | bash` (le domaine `install.claude.com` que cette ligne portait n'existe pas : la commande échouait avant d'installer quoi que ce soit)

Alternative npm (uniquement si votre poste interdit les binaires hors gestionnaire de paquets) : voir le [guide d'installation canonique](../../docs/INSTALLATION-CLAUDE-CODE.md).

#### Vérification

```bash
claude --version
```

Vous devriez voir quelque chose comme : `claude-code v1.x.x`

Ouvrez un nouveau terminal après l'installation si nécessaire, puis utilisez aussi `claude --help` pour vérifier les options disponibles dans votre version.

### Étape 2 : Configuration OpenRouter (10 min)

OpenRouter permet d'accéder à plusieurs modèles avec une clé unique. **Suivez le guide canonique** [Quickstart : Claude Code + OpenRouter](../../docs/OPENROUTER_SETUP.md) : il définit les variables d'environnement et mappe les modèles, étape par étape avec checkpoints.

En résumé : la configuration pointe `ANTHROPIC_BASE_URL` **directement** vers `https://openrouter.ai/api`. OpenRouter sert nativement le protocole Anthropic : **aucun proxy local n'est à lancer**. Le montage par `openrouter-proxy` que ce README décrivait auparavant est obsolète.

En cas d'erreur d'authentification, vérifiez la destination et la présence du paramètre attendu sans en afficher la valeur. Gardez le jeton privé, y compris pendant le dépannage.

### Étape 3 : Première session interactive (15 min)

#### Lancer Claude Code

```bash
claude
```

Vous entrez dans une session interactive. Le prompt change pour indiquer que vous parlez à Claude.

Pour les premiers essais, utilisez un dossier de travail vide et distinct de vos projets en cours. Les commandes se saisissent dans le terminal ; une fois la session ouverte, posez les questions dans Claude Code.

#### Commandes de base

| Commande | Description |
|----------|-------------|
| `/help` | Affiche l'aide |
| `/status` | Vérifie la connexion |
| `/clear` | Efface l'historique |
| `/exit` ou `Ctrl+C` | Quitte la session |

#### Première question

Posez une question simple pour vérifier que tout fonctionne :

```
Bonjour Claude ! Peux-tu te présenter brièvement ?
```

#### Distinguer réponse et reprise du contexte

Comparez trois essais dans un dossier de travail : une question unique avec `claude -p`, un dialogue interactif où vous donnez la liste `[31, 12, 31, 7]` et demandez de conserver son ordre, puis une reprise dans le même dossier avec `claude -c`. Après la reprise, demandez d'éliminer les doublons en conservant l'ordre : le résultat attendu est `[31, 12, 7]`. Vérifiez séparément que la réponse retrouve les données et que son code est correct.

Pour mesurer l'effet de la reprise, reposez la même question de suivi dans une conversation neuve et dans la conversation reprise, avec le même modèle. Comparez séparément le rappel des nombres, leur ordre et la justesse du code : une réponse peut restituer les données tout en proposant un résultat faux. Vous pouvez aussi demander quand choisir une liste ou un tuple, puis poursuivre avec « élimine les doublons en conservant l'ordre » en vérifiant que le même exemple est repris. Pour quitter la session avant de la reprendre, utilisez `/exit` si cette commande figure dans l'aide de votre version.

Dans les sorties enregistrées du [carnet Vibe-02](../../notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb), deux appels successifs utilisent la fonction de continuation pour comparer `list` à `tuple`, puis `dict` à `set`. Les réponses seules ne prouvent pas quels éléments du contexte précédent ont été repris : cherchez plutôt une contrainte propre à l'échange initial.

Consultez `/help` pour les commandes disponibles dans votre version. Une réponse isolée ne prouve pas qu'une session antérieure a été reprise ; `/clear` ouvre un nouveau contexte sans garantir l'effacement des conversations conservées sur le poste. Après `/clear`, posez uniquement la dernière question : quelles données devez-vous redonner pour obtenir une réponse comparable ? Distinguez trois réussites : le terminal trouve la commande, le modèle répond, et la réponse reprend effectivement les informations de l'échange précédent. Les appels au modèle peuvent être facturés : utilisez des données fictives et ne partagez ni identifiants de session ni jetons.

### Étape 4 : Explorer les modes d'interaction (10 min)

#### Mode interactif (conversation)

```bash
claude
```

Permet une conversation continue avec historique.

#### Mode query (question unique)

```bash
claude -p "Quelle est la syntaxe d'une boucle for en Python ?"
```

Exécute une seule question et retourne au terminal.

#### Comparer le texte et les métadonnées

Essayez également le format structuré, en tenant compte du fait que cet appel peut être facturé :

```bash
claude -p "Donne une boucle Python qui double les nombres de 1 à 3." --output-format json
```

Repérez la réponse dans l'objet retourné et distinguez-la des métadonnées. Un objet extérieur JSON valide ne garantit pas que le texte de réponse contient lui-même un JSON complet ou conforme au schéma attendu : le [carnet Vibe-01](../../notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb) illustre un texte tronqué, une relance après erreur et une validation de forme. Conservez le premier diagnostic et limitez les tentatives, qui peuvent être facturées. Avant de partager un extrait, retirez les identifiants de session et les informations propres à votre poste. Consultez `claude --help` si les options de votre version diffèrent. Dans le [carnet Vibe-02](../../notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb), un appel non interactif à `claude /sessions` passe par `run_claude_command` du module `helpers/claude_cli.py` et renvoie « Unknown skill: sessions » ; un essai de bifurcation dépasse 60 secondes. Ces observations ne décrivent pas nécessairement le menu interactif ni votre version.

Vibe-01 donne aussi une vérification simple de format : la réponse enregistrée « La capitale australienne est Canberra. » contient cinq mots si l'on sépare le texte sur les espaces. Cette convention de comptage doit être précisée avant de conclure que la contrainte est respectée. Dans l'exemple de relance, le premier texte JSON est volontairement tronqué ; la sortie enregistrée montre l'erreur initiale puis un objet décodable avec la clé `frameworks`. Décoder cet objet et vérifier le contenu attendu de sa liste restent deux contrôles distincts.

#### Continuer une session

```bash
claude -c
```

Reprend la dernière conversation où vous l'aviez laissée.

#### Changer de modèle

```bash
# Modèle par défaut (sonnet)
claude

# Modèle plus puissant
claude --model opus

# Modèle rapide et économique
claude --model haiku
```

Les modèles accessibles dépendent de votre configuration. Vérifiez le nom disponible et le coût des appels avant de multiplier les essais.

## Exercice pratique

### Questions progressives

Créez un fichier `mes-premieres-questions.md` et documentez vos échanges avec Claude en posant ces 5 questions :

1. **Question factuelle** : "Qu'est-ce que le pattern MVC en développement web ?"

2. **Question de comparaison** : "Quelles sont les différences entre REST et GraphQL ?"

3. **Question de recommandation** : "Je débute en Python, quelles bibliothèques dois-je apprendre en priorité ?"

4. **Question de génération** : "Génère un exemple de classe Python représentant un utilisateur avec nom, email et méthodes de validation."

5. **Question d'analyse** : "Voici du code : `[1,2,3].map(x => x*2)`. Explique ce qu'il fait et traduis-le en Python."

Pour approfondir ces questions, associez les responsabilités MVC à un écran connu ; confrontez REST et GraphQL au besoin d'une fiche utilisateur ; précisez le projet envisagé avant de comparer les recommandations Python. Utilisez des données fictives pour la classe et cherchez une entrée que sa validation accepterait à tort. Enfin, vérifiez que la traduction de `map` produit `[2, 4, 6]` et demandez quel est son type.

### Format du livrable

Pour chaque échange, consignez aussi votre vérification personnelle et la relance qui a fait progresser la réponse. Les ressources [exemples de questions](ressources/exemples-questions.md) et [conseils pour les prompts](ressources/conseils-prompts-efficaces.md) peuvent vous aider ; l'atelier suivant remplacera le seul souvenir de la conversation par un fichier que l'on peut rouvrir.

```markdown
# Mes Premières Questions - Claude Code

## Question 1 : Pattern MVC
**Ma question** : Qu'est-ce que le pattern MVC en développement web ?

**Réponse de Claude** :
[Copiez la réponse ici]

**Mon analyse** : [Votre ressenti sur la réponse]

---

## Question 2 : REST vs GraphQL
...
```

## Points clés à retenir

1. **Installation** : chemin canonique = installation native (défaut officiel, Node.js non requis) ; npm reste une alternative conditionnelle

2. **Configuration OpenRouter** : 3 variables d'environnement à définir

3. **Modes d'interaction** :
   - `claude` : session interactive
   - `claude -p "..."` : question unique
   - `claude -c` : continuer session

4. **Modèles disponibles** :
   - `sonnet` : équilibré (défaut)
   - `opus` : puissant
   - `haiku` : rapide

## Dépannage

### "command not found: claude"

- Installation native : le binaire vit sous `~/.local/bin` — vérifiez que ce répertoire est dans votre PATH, puis redémarrez votre terminal
- Alternative npm (si c'est le chemin que vous avez choisi) : vérifiez Node.js (`node --version`), réinstallez avec `npm install -g @anthropic-ai/claude-code`, vérifiez le PATH avec `npm bin -g`

### "Authentication failed"

- Vérifiez votre clé OpenRouter
- Assurez-vous que les variables d'environnement sont définies
- Testez avec : `echo $ANTHROPIC_AUTH_TOKEN` (Linux/Mac) ou `$env:ANTHROPIC_AUTH_TOKEN` (PowerShell)

**Attention : ces commandes affichent le jeton en clair.** Préférez vérifier uniquement sa présence, sans montrer sa valeur, et ne partagez pas les sorties contenant des secrets :

```bash
# Linux / macOS : le nom seulement, pas la valeur
if [ -n "$ANTHROPIC_AUTH_TOKEN" ]; then printf 'Jeton présent\n'; else printf 'Jeton absent\n'; fi
```

```powershell
# PowerShell : le nom seulement, pas la valeur
if ($env:ANTHROPIC_AUTH_TOKEN) { 'Jeton présent' } else { 'Jeton absent' }
```

La présence du jeton ne prouve ni sa validité ni les droits associés.

### Réponse très lente

- Vérifiez votre connexion internet
- Essayez le modèle haiku : `claude --model haiku`

## Ressources

- [Guide d'installation détaillé](../../docs/INSTALLATION-CLAUDE-CODE.md)
- [Documentation officielle](https://docs.anthropic.com/en/docs/claude-code)
- [Référence de la ligne de commande](https://code.claude.com/docs/en/cli-reference) : options de sortie et de reprise à vérifier selon votre version.

---

**Prochaine étape** : [Demo 2 - Références et Contexte](../demo-2-references-contexte/)
