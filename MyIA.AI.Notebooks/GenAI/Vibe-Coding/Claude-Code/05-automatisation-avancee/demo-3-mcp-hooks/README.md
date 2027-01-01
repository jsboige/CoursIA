# Demo 3 - MCP et Hooks

[← Skills et sous-agents](../demo-2-skills-subagents/README.md) · [Automatisation avancée](../README.md) · [Exercices](../taches-demo.md)

## Objectif

Étendre Claude Code avec des serveurs MCP et automatiser des actions avec des Hooks.

## Durée estimée

**50 minutes**

Pour interroger le catalogue, préparez un dossier Python et suivez le parcours du client ; il fonctionne seul. Pour observer Claude Code, reliez le serveur à une session puis filtrez les événements ; pour les services réels, comparez les vérifications nécessaires avant de connecter un moteur de recherche ou une forge.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### MCP (Model Context Protocol)

MCP est un protocole standard pour connecter Claude Code à des outils externes.

```
┌─────────────┐     ┌─────────────┐     ┌─────────────┐
│ Claude Code │ ──► │ MCP Server  │ ──► │ Service     │
│             │ ◄── │             │ ◄── │ (GitHub,    │
│             │     │             │     │  Search...) │
└─────────────┘     └─────────────┘     └─────────────┘
```

### Types de transport MCP

| Transport | Description | Usage |
|-----------|-------------|-------|
| HTTP | Échanges MCP sur HTTP, selon le transport pris en charge par le serveur | Serveurs distants |
| Stdio | Processus local | Outils en ligne de commande |
| SSE | Server-Sent Events | Flux d'événements ; vérifier la compatibilité avec la version du serveur |

Un transport HTTP n'implique pas que l'API du service soit une API REST compatible MCP : vérifiez le protocole et le transport annoncés par le serveur.

### Hooks

Les Hooks sont des actions automatiques déclenchées par des événements.

| Event | Déclencheur |
|-------|-------------|
| PreToolUse | Avant l'utilisation d'un outil |
| PostToolUse | Après l'utilisation d'un outil |
| UserPromptSubmit | Quand l'utilisateur envoie un message |
| Stop | Quand Claude termine |

### Exercice complémentaire : prouver une consultation

Dans un dossier d'essai vide, construisez un petit serveur MCP local exposant un outil `pages` sur deux livres fictifs, puis un client qui liste les outils et interroge deux titres connus et un inconnu. Avec le transport `stdio`, le client lance le serveur comme processus local et échange avec lui par ses flux d'entrée et de sortie. Réservez la sortie standard au protocole et envoyez les diagnostics vers l'erreur standard. Cet exemple de catalogue est à créer : il n'est pas fourni par la démonstration SearXNG ci-dessous.

Comme jeu de contrôle, associez 120 pages à *Le Phare* et 80 au *Pont* ; une recherche de *La Jetée* retourne « Titre inconnu ». Le client doit distinguer cette réponse métier normale d'une erreur de communication. Dans un environnement Python isolé, consultez la documentation du SDK MCP et les aides de votre version avant l'installation et la configuration locale ; prévoyez aussi le retrait du seul serveur ajouté pour l'exercice.

La valeur 120 apparaît aussi dans le sujet [BookTracker](../../04-creation-code/demo-1-generation-projet/README.md) : comment savoir si une réponse l'a reprise de la conversation ou provient d'une consultation effective ? Les données du catalogue ci-dessous sont fictives et ne touchent pas à votre bibliothèque personnelle. L'essai Python fonctionne sans Claude Code ; une trace de session reste nécessaire pour vérifier ensuite l'appel du serveur par Claude Code.

Pour réaliser ce contrôle, utilisez Python 3.11 ou ultérieur et installez le SDK dans un environnement virtuel d'essai avec `python -m pip install "mcp>=1.29,<2"`, puis créez `catalogue.py` :

Ces extraits utilisent la première génération du [SDK Python MCP](https://github.com/modelcontextprotocol/python-sdk).

```python
from mcp.server.fastmcp import FastMCP

service = FastMCP("bibliotheque")


@service.tool()
def pages(titre: str) -> str:
    """Donne le nombre de pages d'un livre fictif."""
    catalogue = {"Le Phare": 120, "Le Pont": 80}
    if titre not in catalogue:
        return "Titre inconnu"
    return f"{catalogue[titre]} pages"


if __name__ == "__main__":
    service.run(transport="stdio")
```

Créez `verifier.py` à côté, puis lancez `python verifier.py` depuis ce dossier. Le client démarre lui-même `catalogue.py` avec l'interpréteur Python courant, initialise la session, découvre les outils puis appelle `pages` pour chaque titre :

```python
import asyncio
import sys

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client


async def verifier():
    serveur = StdioServerParameters(command=sys.executable, args=["catalogue.py"])
    async with stdio_client(serveur) as (lecture, ecriture):
        async with ClientSession(lecture, ecriture) as session:
            await session.initialize()
            outils = await session.list_tools()
            print([outil.name for outil in outils.tools])
            for titre in ("Le Phare", "Le Pont", "La Jetée"):
                resultat = await session.call_tool("pages", {"titre": titre})
                if resultat.isError:
                    raise RuntimeError(resultat.content)
                print(titre, resultat.content[0].text)


asyncio.run(verifier())
```

La sortie attendue comprend `['pages']`, puis `Le Phare 120 pages`, `Le Pont 80 pages` et `La Jetée Titre inconnu`. Si le client s'arrête avant la liste, vérifiez l'interpréteur, le chemin du script et le démarrage du serveur. Sous Bash, dans ce dossier, vérifiez que le nom est libre avec `claude mcp list`, puis ajoutez le serveur au projet :

```bash
interpreteur=$(python -c 'import sys; print(sys.executable)')
claude mcp add --transport stdio --scope local bibliotheque -- "$interpreteur" "$PWD/catalogue.py"
claude mcp list
```

Les chemins absolus de l'interpréteur et du serveur aident à retrouver le bon environnement au prochain démarrage.

Avant l'ajout, consultez `claude mcp add --help` pour vérifier la syntaxe de votre version. Après connexion à Claude Code, consultez `/mcp`, demandez explicitement l'appel de l'outil et vérifiez son nom, son argument et sa réponse dans la trace. Examinez l'appel proposé avant de l'autoriser. Modifiez ensuite une donnée fictive, reconnectez le serveur et comparez la nouvelle réponse : une valeur correcte seule ne prouve pas qu'un outil a été appelé. Si le serveur ou le hook n'apparaît pas, le [guide des carnets](../../notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) évoque un mode sûr susceptible de désactiver ces personnalisations selon la version : contrôlez votre configuration sans renoncer aux protections nécessaires.

Pour cette étape, utilisez [Claude Code configuré](../../docs/INSTALLATION-CLAUDE-CODE.md) dans le projet d'essai seulement.

Pour observer l'événement, créez dans votre copie un hook `PostToolUse` filtré sur le nom exact de l'outil ; testez aussi une lecture de fichier hors filtre. Un titre inconnu peut être une réponse normale : l'avis du hook prouve la consultation, pas la présence du livre. Préservez les réglages existants et ne journalisez ni arguments privés ni secrets.

Créez `avis.py` dans le dossier d'essai :

```python
import json
import sys

evenement = json.load(sys.stdin)
if (
    evenement.get("hook_event_name") == "PostToolUse"
    and evenement.get("tool_name") == "mcp__bibliotheque__pages"
):
    print(json.dumps({"systemMessage": "Catalogue consulté"}))
```

Sous Bash, testez directement le filtre : seul le premier événement doit produire un objet JSON dont le champ `systemMessage` vaut « Catalogue consulté ». Le programme lit l'événement sur l'entrée standard sans recopier le titre ni la réponse :

```bash
echo '{"hook_event_name":"PostToolUse","tool_name":"mcp__bibliotheque__pages"}' | python avis.py
echo '{"hook_event_name":"PostToolUse","tool_name":"Read"}' | python avis.py
```

Pour une configuration locale neuve, placez l'objet suivant dans `.claude/settings.local.json`. Si le fichier existe, intégrez seulement cette règle à la liste existante sans écraser les autres réglages :

```json
{
  "hooks": {
    "PostToolUse": [
      {
        "matcher": "^mcp__bibliotheque__pages$",
        "hooks": [
          {
            "type": "command",
            "command": "python \"$CLAUDE_PROJECT_DIR/avis.py\"",
            "timeout": 5
          }
        ]
      }
    ]
  }
}
```

Ouvrez cette nouvelle session dans le même environnement virtuel que l'essai : la commande du hook doit y retrouver l'interpréteur Python attendu.

Dans une nouvelle session, contrôlez le chargement avec `/hooks`, puis comparez les traces d'une consultation du catalogue et d'un appel `Read`. En cas de silence, vérifiez l'événement, le nom exact de l'outil et l'interpréteur accessible. À la fin de l'essai, retirez uniquement la règle ajoutée et, si vous avez ajouté ce serveur, exécutez `claude mcp remove --scope local bibliotheque` depuis ce projet.

Après l'installation du hook, comparez aussi les appels pour *Le Pont* et *La Jetée* : une réponse « Titre inconnu » peut être une consultation aboutie et produire le même avis. Un tour peut contenir plusieurs appels ; comparez une action déclenchée après chaque appel réussi à une notification de fin de tour. Sur une copie, imaginez deux modifications réussies et un contrôle de style sans réécriture : combien de diagnostics et de notifications attendez-vous ? Vérifiez le comportement et les événements disponibles dans la documentation de votre version.

Dans le [carnet Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb), une fonction simule un contrôle avant écriture et un autre exemple cherche un fichier de tests associé. Ces vérifications locales ne prouvent ni qu'une session a déclenché un hook réel, ni que les tests passent : il faut respectivement examiner la trace d'appel et exécuter les tests.

Dans l'extrait fictif du carnet, le contrôle signale deux motifs : une possible clé API et un import avec astérisque. Ce résultat porte uniquement sur l'exemple fourni ; une absence d'alerte ne prouve pas l'absence de secrets.

Pour prolonger l'exercice, reprenez les [tâches 4, 5 et 7](../taches-demo.md), une capacité à la fois : serveur MCP, hook, puis pipeline. Pour la recherche, identifiez un serveur MCP qui expose la recherche comme outil, ainsi que son transport, par exemple HTTP en continu (*Streamable HTTP*), sans confondre une réponse JSON avec un service MCP. Pour un dépôt distant, commencez par lire une ressource d'essai avec des droits limités. Gardez les identifiants hors du dépôt et livrez uniquement des configurations sans secret.

## Étapes

### Étape 1 : Configurer un serveur MCP (15 min)

#### Lancer l'instance SearXNG (Docker, une seule fois)

Le conteneur `searxng/searxng:latest` désactive le format JSON par défaut (requis
par le MCP) et exige une `secret_key` dès qu'on monte son propre `settings.yml` :

```bash
mkdir -p searxng
cat > searxng/settings.yml << 'EOF'
use_default_settings: true
server:
  secret_key: "remplacez-par-une-chaine-aleatoire-longue"
search:
  formats:
    - html
    - json
EOF
docker run -d --name searxng -p 8181:8080 -v "$(pwd)/searxng:/etc/searxng" searxng/searxng:latest
```

#### Configuration locale (.mcp.json)

Une réponse JSON de SearXNG montre que son interface de recherche répond ; elle ne suffit pas à établir que cette URL expose un serveur MCP. L'URL de l'exemple ci-dessous désigne l'interface SearXNG lancée plus haut, pas un serveur MCP démontré : ne l'utilisez pas telle quelle comme configuration MCP. Identifiez d'abord le serveur qui expose effectivement l'outil de recherche et son transport. Utilisez un environnement d'essai et préservez toute configuration existante : la commande ci-dessous écrase `.mcp.json` si ce fichier existe.

```bash
cat > .mcp.json << 'EOF'
{
  "mcpServers": {
    "searxng": {
      "url": "http://localhost:8181/",
      "transport": "http",
      "description": "Moteur de recherche web distribué"
    }
  }
}
EOF
```

#### Vérifier la configuration

```bash
claude mcp list
```

#### Tester

```
Recherche les dernières nouveautés de Python 3.13
```

### Étape 2 : Ajouter le MCP GitHub (10 min)

#### Installation

```bash
# Ajouter au .mcp.json
cat > .mcp.json << 'EOF'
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
      },
      "transport": "stdio"
    }
  }
}
EOF
```

#### Configurer le token (non versionné)

Attention : la commande suivante **écrase** le fichier indiqué s'il existe. Ne l'exécutez pas sur votre configuration ; ne placez aucun vrai jeton dans un exemple ou un fichier versionné. Dans un projet d'essai, préservez les réglages existants et utilisez un secret fourni par l'environnement avec les droits minimaux nécessaires.

```bash
cat > .claude/settings.local.json << 'EOF'
{
  "env": {
    "GITHUB_TOKEN": "ghp_votre_token_github"
  }
}
EOF

# Ajouter au .gitignore
echo ".claude/settings.local.json" >> .gitignore
```

#### Tester

```
Liste mes 5 derniers repositories GitHub
```

La demande suivante crée une issue visible dans le dépôt choisi : ne l'essayez que sur un dépôt de test autorisé, après avoir vérifié les droits et accepté cet effet public.

```
Crée une issue sur mon-repo avec le titre "Test MCP" et une description
```

### Étape 3 : Configurer des Hooks basiques (10 min)

#### Configuration dans settings.json

La commande ci-dessous écrase `.claude/settings.json`. Son ancien schéma d'objets indexés par outil ne correspond pas à la structure en listes avec `matcher` et `hooks` montrée dans l'exercice complémentaire : ne l'appliquez pas tel quel. Dans une copie d'essai, consultez la référence des hooks de votre version et fusionnez seulement les réglages nécessaires ; ne remplacez pas une configuration existante. Pour un dépôt distant, commencez par une lecture avec des droits limités : créer une issue est une action publique distincte.

```bash
cat > .claude/settings.json << 'EOF'
{
  "permissions": {
    "allow": ["Read", "Write", "Edit", "Bash", "Glob", "Grep"]
  },
  "hooks": {
    "PostToolUse": {
      "Edit": {
        "command": "echo '✏️ Fichier modifié'",
        "timeout": 2000
      },
      "Write": {
        "command": "echo '📝 Fichier créé'",
        "timeout": 2000
      }
    }
  }
}
EOF
```

#### Tester

Modifiez un fichier et observez le message du hook.

### Étape 4 : Hook de linting automatique (10 min)

#### Configuration avancée

Cet exemple historique réutilise le schéma d'objets incompatible signalé à l'étape 3 et écrase aussi la configuration. Les noms `${file}`, `${tool}` et `${result}` ci-dessous ne sont pas établis comme variables disponibles : l'exemple `avis.py` lit l'événement JSON sur l'entrée standard. Consultez la référence de votre version avant de construire un hook et ne lancez pas cet exemple tel quel.

```bash
cat > .claude/settings.json << 'EOF'
{
  "permissions": {
    "allow": ["Read", "Write", "Edit", "Bash", "Glob", "Grep"]
  },
  "hooks": {
    "PostToolUse": {
      "Edit": {
        "command": "if [[ ${file} == *.py ]]; then python -m py_compile ${file} 2>&1 && echo '✅ Syntaxe OK' || echo '❌ Erreur de syntaxe'; fi",
        "timeout": 5000
      },
      "Write": {
        "command": "if [[ ${file} == *.py ]]; then black ${file} --quiet && echo '✨ Formaté avec Black'; fi",
        "timeout": 10000
      }
    }
  }
}
EOF
```

#### Variables supposées par l'exemple historique

Ces noms figurent dans l'ancien exemple ; leur disponibilité n'est pas établie. Ne les utilisez pas sans vérifier la documentation de votre version.

| Nom supposé | Rôle envisagé dans l'exemple |
|----------|-------------|
| `${file}` | Chemin du fichier concerné |
| `${tool}` | Nom de l'outil utilisé |
| `${result}` | Résultat de l'outil |

### Étape 5 : Hook de notification (5 min)

Les trois blocs historiques suivants utilisent eux aussi un objet `Stop` plutôt qu'une liste de règles de hook. Ne les appliquez pas tels quels : reprenez la structure de votre version et testez la notification dans une configuration d'essai.

#### Notification système (macOS)

```json
{
  "hooks": {
    "Stop": {
      "command": "osascript -e 'display notification \"Claude a terminé\" with title \"Claude Code\"'",
      "timeout": 2000
    }
  }
}
```

#### Notification système (Linux)

```json
{
  "hooks": {
    "Stop": {
      "command": "notify-send 'Claude Code' 'Tâche terminée'",
      "timeout": 2000
    }
  }
}
```

#### Notification système (Windows)

```json
{
  "hooks": {
    "Stop": {
      "command": "powershell -Command \"[System.Windows.MessageBox]::Show('Claude a terminé')\"",
      "timeout": 5000
    }
  }
}
```

## Exercice pratique

### Mission

Créez une configuration MCP + Hooks complète pour votre projet.

### Cahier des charges

1. **MCP Servers**
   - searxng pour la recherche web
   - github pour l'intégration Git
   - (optionnel) Un serveur custom

2. **Hooks**
   - Lint automatique après Edit sur fichiers Python
   - Notification quand Claude termine
   - Log des actions (optionnel)

### Template de configuration

Ces blocs historiques illustrent les composants à réunir, mais ne constituent pas une configuration directement utilisable : l'URL SearXNG ne démontre pas un serveur MCP, le schéma des hooks reprend les objets signalés plus haut et les commentaires `//` ne font pas partie de JSON. Reprenez la configuration dans un projet d'essai à partir des références de votre version, sans écraser vos réglages.

```json
// .mcp.json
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
      },
      "transport": "stdio"
    }
  }
}
```

```json
// .claude/settings.json
{
  "permissions": {
    "allow": ["Read", "Write", "Edit", "Bash", "Glob", "Grep", "WebSearch", "WebFetch"],
    "deny": []
  },
  "hooks": {
    "PostToolUse": {
      "Edit": {
        "command": "votre_commande_lint",
        "timeout": 10000
      }
    },
    "Stop": {
      "command": "votre_commande_notification",
      "timeout": 3000
    }
  }
}
```

### Livrable

Configuration fonctionnelle testée.

Remettez aussi les observations d'un appel ciblé et d'un appel hors périmètre, ainsi que la procédure pour retirer seulement vos ajouts. La documentation du [protocole MCP](https://modelcontextprotocol.io/), de la [connexion des serveurs](https://code.claude.com/docs/en/mcp) et des [hooks](https://code.claude.com/docs/en/hooks) permet de vérifier transports, portées et syntaxe pour votre version.

## Serveurs MCP populaires

| Serveur | Usage | Installation |
|---------|-------|--------------|
| Recherche web | Recherche via un outil MCP | Identifier un serveur MCP et son transport ; une instance SearXNG seule ne suffit pas |
| github | GitHub API | `@modelcontextprotocol/server-github` |
| filesystem | Accès fichiers | `@modelcontextprotocol/server-filesystem` |
| playwright | Browser automation | `@anthropic/mcp-server-playwright` |
| postgres | Base de données | `@modelcontextprotocol/server-postgres` |

## Bonnes pratiques

### MCP

1. **Sécurité** : Tokens dans settings.local.json (non versionné)
2. **Scope** : Utilisez des serveurs projet-spécifiques
3. **Timeout** : Configurez des timeouts raisonnables
4. **Logs** : Activez les logs pour le debug

### Hooks

1. **Rapidité** : Hooks courts (< 10s)
2. **Robustesse** : Gérez les erreurs silencieusement
3. **Ciblage** : Filtrez par type de fichier
4. **Non-bloquant** : Préférez les notifications async

## Dépannage

### MCP ne répond pas

```bash
# Vérifier la configuration
claude mcp list

# Tester manuellement (HTTP) — l'instance locale doit repondre 200
curl 'http://localhost:8181/search?q=test&format=json'

# Vérifier les logs
claude --debug
```

### Hook ne s'exécute pas

1. Vérifiez la syntaxe JSON
2. Vérifiez le chemin de la commande
3. Testez la commande manuellement
4. Vérifiez les permissions

## Points clés à retenir

1. **MCP = Extension** : Connectez Claude à n'importe quel service

2. **Hooks = Automatisation** : Actions sur événements

3. **Sécurité** : Secrets dans settings.local.json

4. **Modularité** : Configuration par projet

---

**Félicitations !** Vous avez terminé l'atelier 05 et la formation Claude Code.
