# Architecture MCP : comment nos serveurs démarrent, répondent et tombent en panne

> REFERENCE — vivante — dernière révision 2026-12-31

Un serveur MCP (*Model Context Protocol*) donne des outils à un agent : lire un tableau de bord, exécuter un carnet, chercher dans le code. Cette page dit qui lance ces serveurs, dans quel ordre les choses se passent, et où regarder quand un outil manque.

Les serveurs maison sont développés dans [roo-extensions](https://github.com/jsboige/roo-extensions). La lane `myia-ai-01:roo-extensions` tient cette page.

**Le client est aujourd'hui Claude Code sur toute la flotte.** L'extension Roo, que cette page décrivait à l'origine, y est désactivée (décision confirmée le 2026-11-08). Son fonctionnement reste documenté [en annexe](#annexe--lextension-roo-analyse-dorigine) : il vaut pour qui l'utilise encore, par exemple dans les [ateliers Roo Code](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/README.md).

## 1. Qui lance quoi

```text
session Claude Code ──stdin/stdout──► lanceur ──► roo-state-manager   (Node)
        │                                              │
        │                                              ├─► magasin partagé (PostgreSQL)
        │                                              └─► index sémantique (Qdrant)
        ├────stdin/stdout──► jupyter-papermill   (Python)
        ├────stdin/stdout──► sk-agent            (Python)
        └────stdin/stdout──► playwright, searxng (Node)
```

- **Chaque session lance ses propres serveurs.** Ce sont des processus enfants. Ils parlent au client par leur entrée et leur sortie standard, et s'arrêtent avec la session.
- **Trois endroits décident de ce qui démarre** : le fichier de l'utilisateur (`~/.claude.json`), celui du projet (`.mcp.json`), et la liste des serveurs désactivés pour ce projet. Cette liste l'emporte : un serveur bien installé peut donc être absent d'un seul dossier.
- **La liste des serveurs désactivés est rangée par chemin de dossier.** Déplacer un dépôt la fait oublier, et le serveur revient sans prévenir.

Ce choix est simple, et il coûte de la mémoire. Le 30/12, le poste coordinateur tenait 32 sessions : `roo-state-manager` y occupait 34 processus et 3,6 Go. Un serveur unique par poste est à l'essai ([roo-extensions#6009](https://github.com/jsboige/roo-extensions/issues/6009)).

## 2. Le démarrage, étape par étape

1. Le client lance la commande du serveur.
2. Il envoie `initialize`. Le serveur répond avec sa version et ses capacités.
3. Le client envoie `notifications/initialized`, puis `tools/list`.
4. Le serveur rend la liste de ses outils, avec leurs paramètres. L'agent ne connaît que cette liste.
5. À chaque usage, le client envoie `tools/call`.

Quatre règles viennent de pannes réelles sur `roo-state-manager`.

| Règle | Pourquoi |
|---|---|
| **Répondre vite à `tools/list`** | Charger tous les outils au démarrage prenait 8,6 secondes. La liste est maintenant un fichier statique, et le code d'un outil se charge à son premier appel. |
| **Ne rien écrire sur la sortie standard** | Elle porte le protocole. Un seul `console.log` au mauvais endroit casse l'échange. Le serveur renvoie donc tous ses messages vers la sortie d'erreur. |
| **Démarrer même s'il manque une dépendance** | Sans l'index sémantique, la recherche échoue avec un message clair, et les autres outils continuent. |
| **Borner la durée de chaque appel** | Un appel est resté bloqué 22 heures sur une dépendance morte. La limite est de 2 minutes par défaut, et plus longue pour les outils lourds. |

## 3. Mettre à jour un serveur pendant que des sessions tournent

Un processus garde en mémoire le code qu'il a chargé. Compiler une nouvelle version ne change donc rien pour une session déjà ouverte, sauf si le serveur est prévu pour cela.

**`roo-state-manager` se remplace à chaud.** Chaque compilation est publiée dans un dossier neuf, dont le nom dépend du contenu, et qui n'est plus jamais modifié. Un petit fichier désigne la version courante. Le lanceur surveille ce fichier. Quand il change, il démarre la nouvelle version, lui rejoue la poignée de main, et prévient le client que la liste d'outils a pu changer. La session ne s'interrompt pas ; un appel en cours à ce moment-là reçoit une erreur explicite.

Mesuré sur le poste coordinateur le 31/12, dix minutes après une publication : 18 lanceurs sur 19 servaient la nouvelle version, sans qu'aucune session ait été relancée.

**Les serveurs Python (`jupyter-papermill`, `sk-agent`) n'ont pas ce mécanisme.** Après une mise à jour de leur code, il faut relancer leur processus.

## 4. Un outil manque : où regarder

Un serveur répond, ou il ne répond pas. « La session a démarré trop tôt » n'est pas un diagnostic, et « il reviendra à la prochaine session » non plus. On cherche la cause dans cet ordre :

1. **Le serveur est-il désactivé pour ce dossier ?** Regarder la liste du projet avant de réinstaller quoi que ce soit.
2. **Répond-il seul ?** Le lancer dans un terminal et lui envoyer `initialize`, puis `tools/list`.
   - Il répond seul, mais pas dans la session : la configuration est en cause (commande, arguments, dossier de travail).
   - Il ne répond pas non plus seul : le serveur est en panne. Regarder la compilation, le fichier d'environnement, puis la dernière erreur écrite.
3. **La version en mémoire est-elle la bonne ?** Comparer la date du processus à celle de la dernière compilation.
4. **Le premier appel d'un outil échoue sur un schéma absent ?** Claude Code ne charge pas d'avance les paramètres de tous les outils. Le message le dit ; l'agent charge le schéma, puis refait le même appel.
5. **La session passe-t-elle par un relais ?** Voir la section suivante.

Une sortie obtenue pendant une panne se rapporte avec la panne. Un contournement silencieux finit par devenir l'usage.

La procédure complète, commandes comprises, est dans [mcp-diagnosis-procedure.md](https://github.com/jsboige/roo-extensions/blob/main/docs/harness/reference/mcp-diagnosis-procedure.md).

## 5. Les agents en conteneur passent par un relais

Les agents hébergés ([Claw Systems](../../MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/README.md)) ne peuvent pas lancer un programme sur le poste Windows. Un relais HTTP protégé par jeton leur donne accès aux mêmes outils : il reçoit leurs appels et les transmet au serveur.

Un relais ajoute ses propres pannes. Deux ont été mesurées :

- **La liste d'outils périmée.** Le relais lit la liste de chaque serveur à son démarrage, puis sert cette copie. Un serveur mis à jour derrière lui reste donc annoncé avec ses anciens paramètres, et toutes les sondes restent vertes. Un surveillant compare maintenant les deux listes et relance le relais quand elles diffèrent deux fois de suite.
- **Les deux surveillants qui se gênent.** Deux programmes redémarraient la même chaîne, chacun voyant l'arrêt causé par l'autre comme une panne. Avant tout redémarrage, le surveillant interroge maintenant le serveur directement : s'il répond, il n'y touche pas.

## 6. Ajouter ou modifier un serveur

- **Les noms et les descriptions sont l'interface.** L'agent choisit un outil en les lisant. Une famille d'actions tient dans un seul outil avec un paramètre `action`, pour garder la liste courte.
- **Aucun secret dans un fichier versionné.** La configuration nomme des variables, et leurs valeurs restent hors du dépôt : [secrets-management.md](../genai/secrets-management.md).
- **Vérifier par un appel réel.** Un serveur « connecté » peut servir une version ancienne, ou rendre une erreur à chaque appel. La preuve est un appel qui rend ce qu'on attend.

---

## Annexe — l'extension Roo, analyse d'origine

Cette analyse porte sur l'extension Roo pour VS Code. Elle est conservée pour ceux qui l'utilisent. Dans les exemples, `<roo-extensions>` est le dossier du dépôt et `<env-mcp-jupyter>` celui de l'environnement Python du serveur.

### A.1 Architecture des Processus

L'architecture de gestion des MCPs dans Roo repose sur trois composants principaux :

- **`McpServerManager.ts`**: Il s'agit d'un **singleton** qui garantit qu'une seule instance du `McpHub` est active pour toute l'extension VS Code. Il gère le cycle de vie global du hub.

- **`McpHub.ts`**: C'est le **cœur orchestral** du système. Une instance unique de cette classe est responsable de :
    - Lire et fusionner les configurations MCP depuis le fichier global (`mcp_settings.json`) et le fichier de projet (`.roo/mcp.json`).
    - Gérer le cycle de vie de chaque serveur MCP : démarrage, arrêt et redémarrage.
    - Établir la communication (via `stdio`, `sse`, ou `streamable-http`) avec les processus serveur.
    - Capturer les logs (`stderr`) des serveurs.

- **`ClineProvider.ts`**: C'est la couche de communication entre la logique de l'extension (le "backend") et l'interface utilisateur (la webview). Elle interagit avec le `McpHub` pour afficher l'état des serveurs et transmettre les actions de l'utilisateur (ex: redémarrer un serveur).

### A.2 Cycle de Vie d'un Serveur MCP Python (`stdio`)

Le cycle de vie d'un serveur configuré avec le transport `stdio` est le suivant :

1.  **Démarrage** :
    - La méthode `connectToServer` dans `McpHub.ts` est appelée.
    - Elle lit la configuration du serveur (`command`, `args`, `env`, etc.).
    - **Sous Windows**, la commande est systématiquement encapsulée dans `cmd.exe /c ...`. Ceci est fait pour assurer la compatibilité avec des exécutables qui ne sont pas des `.exe` (comme les scripts PowerShell ou les batchs utilisés par certains gestionnaires de versions de Node.js).
    - Un nouveau processus enfant est lancé en utilisant les informations de la configuration.
    - Le `McpHub` attache des "listeners" aux flux `stdout` et `stderr` du processus pour établir la communication et capturer les logs.

2.  **Redémarrage ("Hot Reload")** :
    - Le redémarrage n'est **pas** automatique par défaut. Il doit être explicitement activé en ajoutant une propriété `"watchPaths": ["/chemin/vers/votre/code"]` à la configuration du serveur dans `mcp_settings.json`.
    - Si `watchPaths` est configuré, la méthode `setupFileWatcher` utilise la bibliothèque `chokidar` pour surveiller les changements dans les chemins spécifiés.
    - Lorsqu'un changement est détecté, la méthode `restartConnection` est invoquée.
    - `restartConnection` appelle `deleteConnection` (qui tue le processus enfant) puis `connectToServer` (qui en relance un nouveau).

3.  **Problème du Cache Python (`.pyc`)** :
    - Le cycle de redémarrage de Roo **ne nettoie pas les fichiers de bytecode Python (`.pyc`)**.
    - Si Python, lors du redémarrage, estime qu'un fichier `.pyc` existant est encore valide (ce qui peut arriver en cas de désynchronisation de l'horloge ou d'autres facteurs), il le chargera au lieu de recompiler le fichier `.py` modifié.
    - **C'est une cause très probable du problème de "code non mis à jour"**.

### A.3 Configuration et Logs

- **Configuration** :
    - Le système utilise une configuration hiérarchique : les serveurs définis dans le fichier `.roo/mcp.json` du projet surchargent ceux définis dans le fichier global `mcp_settings.json`.
    - La configuration permet de définir des variables d'environnement (`env`), y compris le `PYTHONPATH`, qui influence directement la manière dont Python importe les modules.

- **Logs** :
    - Les logs sont exclusivement capturés depuis le flux `stderr` du processus MCP.
    - La méthode `connectToServer` dans `McpHub.ts` attache un listener à `stderr`.
    - Toute sortie sur `stderr` est stockée dans la propriété `errorHistory` de l'objet serveur, avec un timestamp.
    - Il n'existe pas de mécanisme simple pour visualiser ces logs depuis l'interface, ni de fichier de log centralisé dédié aux MCPs. Le `console.error` de l'extension VS Code reste le principal canal de débogage.


### A.4 Stratégie de Diagnostic et Recommandations

Basé sur cette analyse, voici une procédure fiable pour le développement itératif de MCPs Python.

#### Procédure Fiable de Redémarrage pour MCPs Python

Pour garantir que les modifications du code Python sont toujours prises en compte, la procédure suivante doit être suivie :

1.  **Activer le Rechargement Automatique (Hot-Reload)** :
    Modifiez votre fichier `mcp_settings.json` pour inclure la propriété `watchPaths` dans la configuration de votre serveur. Le chemin doit pointer vers le répertoire racine de votre code MCP.

    **Exemple pour `jupyter-papermill-mcp-server`** :
    ```json
    "jupyter-papermill-mcp-server": {
      "command": "<env-mcp-jupyter>/python.exe",
      "args": [ "-m", "papermill_mcp.main_fastmcp" ],
      "env": { "PYTHONPATH": "<roo-extensions>/mcps/internal/servers/jupyter-papermill-mcp-server" },
      "watchPaths": [ "<roo-extensions>/mcps/internal/servers/jupyter-papermill-mcp-server/papermill_mcp" ],
      ...
    }
    ```
    Avec cette configuration, Roo redémarrera automatiquement le serveur à chaque modification d'un fichier Python dans le répertoire `papermill_mcp`.

2.  **Forcer le Nettoyage du Cache `.pyc`** :
    Pour contrer le problème de cache, la meilleure solution est de modifier la commande de démarrage pour qu'elle nettoie les fichiers `.pyc` avant de lancer le serveur. Étant donné que Roo sur Windows utilise `cmd.exe`, nous pouvons chaîner les commandes.

    La solution la plus propre est de créer un **script de lancement**.

    **a. Créez `start_jupyter_mcp.bat`** dans `<roo-extensions>/mcps/internal/servers/jupyter-papermill-mcp-server`:
    ```batch
    @echo off
    echo Cleaning Python cache...
    del /s /q __pycache__
    echo Starting MCP server...
    <env-mcp-jupyter>/python.exe -m papermill_mcp.main_fastmcp
    ```

    **b. Mettez à jour `mcp_settings.json`** pour utiliser ce script :
    ```json
    "jupyter-papermill-mcp-server": {
      "command": "<roo-extensions>/mcps/internal/servers/jupyter-papermill-mcp-server/start_jupyter_mcp.bat",
      "args": [],
      "watchPaths": [ "<roo-extensions>/mcps/internal/servers/jupyter-papermill-mcp-server/papermill_mcp" ],
      ...
    }
    ```
    *Note : `env` avec `PYTHONPATH` peut ne plus être nécessaire si le script est lancé depuis le bon répertoire de travail (`cwd`), mais il est plus sûr de le conserver.*

### A.5 Ce que sont devenues les recommandations

La première version de cette page proposait deux outils pour `roo-state-manager`.

- **`get_mcp_server_state`** (état, configuration, outils et dernières erreurs d'un serveur) n'a pas été créé sous ce nom. `roosync_mcp_management` lit la configuration, et `read_vscode_logs` lit les journaux de l'éditeur.
- **`rebuild_and_restart_mcp`** est devenu l'action `rebuild` de `roosync_mcp_management`. Elle lit le dossier du projet dans la configuration du serveur et refuse un dossier sans `package.json`. La détection des projets Python et le nettoyage des `.pyc` n'ont pas été faits.
