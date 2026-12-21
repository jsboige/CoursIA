# MCP et hooks — Qui a consulté le catalogue ?

[← Skills et sous-agents](../demo-2-skills-subagents/README.md) · [Automatisation avancée](../README.md) · [Exercices](../taches-demo.md)

« Combien de pages compte *Le Phare* ? » La réponse, 120, vous est familière depuis [BookTracker](../../04-creation-code/demo-1-generation-projet/README.md). Si Claude Code vous rend le même nombre, comment savoir s’il a consulté le catalogue ou simplement repris un exemple de la conversation ?

Pendant **50 minutes**, vous allez construire un service qui répond à cette question et un moyen d’observer son utilisation. Le protocole MCP (*Model Context Protocol*) permet au client de découvrir et d’appeler un outil. Un *hook* est une action déclenchée par un événement de la session. Nous allons nous servir du second pour suivre le premier.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour interroger le catalogue**, préparez [Python](#installation--un-projet-dessai-local) et suivez le [parcours](#parcours-principal--découverte). Le premier client fonctionne seul.
- **Pour observer Claude Code**, reliez le serveur à la session puis [filtrez les événements](#approfondissements--un-avis-après-la-consultation).
- **Pour aller vers les services du projet**, comparez [les vérifications nécessaires](#pour-aller-plus-loin--recherche) avant de connecter un moteur de recherche ou une forge.

## Parcours principal — Découverte

| Étape | Observation | Ce qu'on y apprend |
|---|---|---|
| Serveur · 15 min | Un catalogue de deux livres et une opération de lecture | Définir la capacité que l’on expose |
| Client · 10 min | Une liste d’outils, deux titres connus et un inconnu | Séparer la découverte de l’appel |
| Connexion · 10 min | Une trace d’utilisation dans Claude Code | Reconnaître le serveur et l’outil sollicités |
| Hook · 10 min | Un avis après la consultation | Rattacher une action à un événement précis |
| Contre-épreuve · 5 min | Aucun avis lors d’une autre action | Vérifier le périmètre du filtre |

### Un serveur sans accès à vos livres

Dans le dossier d’essai, créez `catalogue.py`. Les données fictives tiennent dans la fonction. Vous pouvez les modifier sans toucher à une bibliothèque personnelle.

```python
from mcp.server.fastmcp import FastMCP

service = FastMCP("bibliotheque")


@service.tool()
def pages(titre: str) -> str:
    """Donne le nombre de pages d'un livre du catalogue d'essai."""
    catalogue = {"Le Phare": 120, "Le Pont": 80}
    if titre not in catalogue:
        return "Titre inconnu"
    return f"{catalogue[titre]} pages"


if __name__ == "__main__":
    service.run(transport="stdio")
```

Le transport `stdio` permet à un client local de lancer le serveur et d’échanger avec lui par les flux d’entrée et de sortie du processus. La sortie standard est réservée au protocole. Si vous ajoutez des messages de diagnostic au serveur, dirigez-les vers la sortie d’erreur.

### Un client dont vous choisissez les trois questions

À côté du serveur, créez `verifier.py`. Ce client démarre lui-même `catalogue.py` avec l’interpréteur Python courant. Il commence par initialiser la session, demande les outils disponibles, puis appelle `pages` pour chaque titre.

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

Lancez `python verifier.py` depuis ce dossier. Vous devriez obtenir les quatre lignes suivantes.

```text
['pages']
Le Phare 120 pages
Le Pont 80 pages
La Jetée Titre inconnu
```

La dernière réponse est aussi instructive que les deux premières. La communication a abouti et l’outil a répondu que le livre manquait. Si le client s’arrête avant d’afficher la liste des outils, commencez plutôt par vérifier l’interpréteur, le chemin du script et le démarrage du serveur.

## Installation — Un projet d’essai local

Partez d’un dossier vide, avec Python 3.11 ou plus récent et un environnement virtuel activé. Les extraits utilisent la première génération du [SDK Python MCP](https://github.com/modelcontextprotocol/python-sdk).

```bash
python -m pip install "mcp>=1.29,<2"
```

Vous pouvez maintenant [faire l’essai Python](#parcours-principal--découverte). Pour la suite, utilisez [Claude Code configuré](../../docs/INSTALLATION-CLAUDE-CODE.md) dans ce seul projet. Vérifiez la syntaxe de votre version avec `claude mcp add --help`. Le mode sûr décrit dans le [guide des carnets](../../notebooks/README.md) désactive les serveurs et les hooks.

### Passer au client Claude Code

Sous Bash, depuis le dossier contenant `catalogue.py`, vérifiez que le nom `bibliotheque` est libre avec `claude mcp list`. Cette commande d’ajout inscrit le serveur dans votre configuration locale pour le projet courant. Les chemins absolus permettent de retrouver le bon environnement au prochain démarrage.

```bash
interpreteur=$(python -c 'import sys; print(sys.executable)')
claude mcp add --transport stdio --scope local bibliotheque -- "$interpreteur" "$PWD/catalogue.py"
claude mcp list
```

Ouvrez une session et consultez `/mcp`. Demandez explicitement d’utiliser l’outil `pages` du serveur `bibliotheque` pour *Le Pont*. Examinez l’appel proposé avant de l’autoriser. Relevez son argument et sa réponse dans la trace. Remplacez ensuite le nombre de pages dans votre fichier d’essai, redémarrez la connexion et posez de nouveau la question. Quelle valeur une réponse fondée sur le seul échange précédent donnerait-elle ?

## Approfondissements — Un avis après la consultation

`UserPromptSubmit` intervient à l’envoi de la demande, `PreToolUse` avant un appel, `PostToolUse` après sa réussite et `Stop` lorsque Claude termine sa réponse. Un même tour peut comporter plusieurs appels. Pour signaler chaque consultation aboutie, choisissez `PostToolUse`.

Créez `avis.py` à la racine du dossier. Ce programme lit un événement JSON sur l’entrée standard. Il ne recopie ni le titre demandé ni la réponse de l’outil.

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

Testez le programme directement sous Bash avec deux événements réduits aux champs utilisés.

```bash
echo '{"hook_event_name":"PostToolUse","tool_name":"mcp__bibliotheque__pages"}' | python avis.py
echo '{"hook_event_name":"PostToolUse","tool_name":"Read"}' | python avis.py
```

Seul le premier essai doit produire un objet JSON dont le champ `systemMessage` vaut « Catalogue consulté ». Il reste à faire parvenir les vrais événements au programme. Vérifiez dans la session le nom complet de l’outil. Pour une configuration locale neuve sous Bash, créez `.claude/settings.local.json` avec le contenu suivant. Si ce fichier existe, intégrez la règle à sa liste de hooks en préservant les autres réglages.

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

Relisez la commande et son chemin, puis ouvrez une nouvelle session dans le même environnement virtuel. Contrôlez le chargement de la règle dans `/hooks`. Refaites la consultation, puis demandez une simple lecture de fichier avec l’outil `Read`. Comparez les traces détaillées des deux appels et le message du hook. Essayez aussi de chercher *La Jetée*. Vous devriez recevoir le même avis que pour *Le Pont*. « Titre inconnu » est une réponse normale de cet outil. Le message confirme la consultation et laisse au lecteur le soin de vérifier si le catalogue contient le livre.

En cas de silence, vérifiez d’abord l’événement, puis le nom exact reçu par le filtre, enfin l’interpréteur accessible à la commande.

Dans [Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb), une fonction Python simule un contrôle avant écriture. Elle signale deux motifs dans un extrait fictif, une possible clé d’API et un import avec astérisque. Un autre exercice recherche un fichier de tests associé. Ce sont deux vérifications locales. Pour établir qu’une session a déclenché le contrôle, il vous faut en plus la trace d’appel. Pour établir que les tests réussissent, il faut les lancer.

## Pour aller plus loin — Recherche

Reprenez les [tâches 4, 5 et 7](../taches-demo.md) en ajoutant une capacité à la fois.

- **Recherche web.** Une réponse JSON de SearXNG établit que le moteur sait répondre. Pour l’utiliser via MCP, identifiez le serveur qui expose la recherche comme outil et vérifiez son transport, par exemple HTTP en continu (*Streamable HTTP*).
- **Dépôt distant.** Pour une intégration GitHub, commencez par lire une ressource d’essai avec des droits limités. Gardez les identifiants hors du dépôt. La création d’une issue aurait un effet public distinct.
- **Qualité du code.** Après `Edit` sur une copie Python, essayez un contrôle de style sans réécriture. Comparez ses diagnostics à une notification de fin de tour. Lequel des deux effets doit se produire deux fois si le même tour comporte deux modifications réussies ?

Livrez une configuration sans secret, les observations d’un appel pertinent et d’un appel hors périmètre, ainsi que la procédure pour retirer vos ajouts. Après l’essai, retirez uniquement la règle que vous avez ajoutée et, si vous avez ajouté ce serveur, utilisez `claude mcp remove --scope local bibliotheque` depuis le même projet.

## Ressources — Tous niveaux

- [Model Context Protocol](https://modelcontextprotocol.io/) pour distinguer client, serveur et transport.
- [Connexion des serveurs MCP](https://code.claude.com/docs/en/mcp) pour vérifier la portée et la syntaxe des commandes.
- [Référence des hooks](https://code.claude.com/docs/en/hooks) pour les événements, les filtres et les réponses JSON.
