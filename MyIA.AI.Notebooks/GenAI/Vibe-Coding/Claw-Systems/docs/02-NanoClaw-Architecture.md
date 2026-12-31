# NanoClaw v2 — Architecture technique

[← Claw-Systems](../README.md) | [↑ ..](../README.md)

> Ce chapitre décrit le **NanoClaw v2 réel**, tel qu'il tourne en production sur le
> cluster CoursIA (le bot **ClusterManager** sur la machine `ai-01`, accessible par
> Telegram). Le *principe fondateur* — « tout est message » — est raconté en récit
> dans [M1 — Le modèle « tout est message »](M1-tout-est-message.md) ; ce document-ci
> en donne l'**architecture technique** : les processus, les bases de données, et le
> cycle de vie d'une requête. Lire M1 d'abord si vous voulez le « pourquoi » ; ce
> chapitre est le « comment ».
>
> **Relu le 31 décembre 2026** contre le code et l'installation en service. Une
> première version datée du 28 juin 2026 décrivait v2 d'après le dépôt amont ; six
> mois d'exploitation et quatorze synchronisations amont ont ajouté des étages et
> démenti quelques détails. Ce qui a changé est nommé dans le tableau ci-dessous,
> puis au fil du texte ; les épisodes qui l'ont produit sont datés dans
> [J1 — Journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md).

## Ce qui a changé depuis juin 2026

| Point | Cette page disait (28 juin) | Vérifié le 31 décembre 2026 |
|---|---|---|
| Dossier d'une session | `data/v2-sessions/<session_id>/` | `data/v2-sessions/<agent_group_id>/<session_id>/` — un dossier par groupe d'agents, qui porte aussi l'état partagé par ses sessions (`.claude-shared/`) |
| Tables de `inbound.db` | messages entrants, routage, `destinations`, `pending_questions`, `processing_ack` | `messages_in`, `delivered`, `destinations`, `session_routing` — ni `pending_questions` (une table de la base **centrale**) ni `processing_ack` |
| Tables de `outbound.db` | `messages_out`, `session_state` | `messages_out`, `processing_ack`, `session_state`, `container_state` — **`processing_ack` vit ici**, pas dans `inbound.db` |
| Requête ad hoc sur une base de session | via `scripts/q.ts` | outil valable pour la base **centrale** seulement : `scripts/q.ts` ouvre en lecture-écriture, ce qu'il ne faut jamais faire sur une base de session vivante (voir « Points de vigilance ») |
| Providers non-Claude | « installés depuis la branche `providers` » | dans le `payload/` de chaque skill `/add-<provider>` sur `main` (OpenCode, Codex, Cursor) ; la branche `providers` est verrouillée |
| Modèle du bot | GLM-5.2, condensation plafonnée à 250 000 tokens | `ANTHROPIC_MODEL=glm-5.3` dans `.env` au 31/12 ; le plafond `CLAUDE_CODE_AUTO_COMPACT_WINDOW=250000` est inchangé |
| Secrets | « injectés dans le conteneur au moment de la requête » | c'est le dessin de l'amont : injection **à la frontière réseau**, à la requête, par une passerelle de crédits (seam `src/gateway-providers/` ; OneCLI est celle installée ici). **Le fork s'en écarte** : une liste de préfixes d'environnement est recopiée de l'hôte vers le conteneur au lancement (correctif #1), plus un jeton GitHub par défaut (#6) — un écart documenté, et la racine de l'exposition du 25/12/2026 |

## De la v1 à la v2 : pourquoi une réécriture

Les premières versions de NanoClaw suivaient le modèle classique des bots LLM : **une
seule boucle agentique**, dans **un seul conteneur**, qui écoute Telegram, appelle un
LLM (via OpenRouter ou un modèle local), exécute des outils, et répond. Simple, mais
fragile dès qu'on veut **plusieurs conversations isolées**, **plusieurs agents** aux
personnalités distinctes, ou une **frontière de sécurité** nette entre ce que voit un
utilisateur et ce que voit un autre.

NanoClaw **v2** est une réécriture *from scratch* qui inverse la structure : au lieu
d'un agent monolithique, on a **un hôte Node unique** qui orchestre des **conteneurs
d'agents éphémères, un par session**. L'hôte ne raisonne pas — il route. Les agents ne
routent pas — ils raisonnent. Et entre les deux, **rien ne circule qui ne soit un
message** écrit dans une base SQLite.

| | v1 (modèle conceptuel antérieur) | v2 (production réelle) |
|---|---|---|
| **Topologie** | 1 conteneur = 1 agent | 1 hôte Node + N conteneurs (1 par session) |
| **Communication hôte↔agent** | en-process (même boucle) | **uniquement** via 2 bases SQLite par session |
| **Isolation** | aucune (un seul espace) | par session + par groupe d'agents |
| **Plateformes** | Telegram | adaptateurs de canal (Telegram, Discord, Slack, …) installés par skill |
| **Secrets** | variables d'environnement | injectés à la requête par une passerelle de crédits |

La production sur `ai-01` tourne en v2 depuis le **26 avril 2026** (première PR v2
du fork, qui restaure les briques d'exploitation perdues dans la réécriture).

## Le principe fondateur : « tout est message »

La décision structurante de la v2 tient en une phrase : **il n'y a ni IPC, ni file
watcher, ni pipe stdin entre l'hôte et le conteneur.** Les **deux bases SQLite** d'une
session sont la **seule** surface d'entrée/sortie entre les deux mondes.

Un message Telegram entrant devient une ligne dans une base. La réponse de l'agent
devient une ligne dans une autre base. Le « réveil » d'un conteneur est un message. Un
redémarrage planifié est un message. Une question en attente d'approbation est un
message. Cette uniformité est ce qui rend le système **observable** (tout est dans
SQLite, inspectable à froid), **rejouable**, et **robuste aux crashs** (un conteneur
qui meurt ne perd rien — l'état durable est dans les bases, pas dans sa mémoire).

> Le récit de *pourquoi* ce choix — et ce qu'il coûte — est dans
> [M1 — Le modèle « tout est message »](M1-tout-est-message.md).

## Le modèle d'entités

Avant de router un message, il faut savoir **qui** parle, **où**, et **à quel agent**.
La v2 modélise cela par une chaîne d'entités, du concret (un humain sur une plateforme)
vers l'abstrait (une session de conteneur) :

```
users                 «<canal>:<handle>» — une identité de plateforme (kind, display_name)
  ↓  appartiennent à
messaging_groups      un chat / canal sur une plateforme (instance = adaptateur)
  ↕  reliés N-à-N via messaging_group_agents (session_mode, engage_mode/engage_pattern, sender_scope, priorité)
agent_groups          un agent : workspace, mémoire, CLAUDE.md, personnalité, config conteneur
  ↓  produisent
sessions              (agent_group + messaging_group + thread_id) → un conteneur dédié
```

Le **privilège** est porté par l'utilisateur (`owner` / `admin`, global ou *scopé* à un
groupe d'agents, table `user_roles`), pas par le groupe d'agents ; l'accès non
privilégié passe par `agent_group_members`. Trois niveaux d'isolation sont possibles
entre canaux : `agent-shared`, `shared`, ou agents séparés. Une **session** est
l'intersection d'un agent, d'un canal, et d'un fil de discussion : c'est **l'unité de
conteneur** et, de fait, l'unité d'isolation à l'exécution.

## Vue d'ensemble du flux

Le trajet complet d'un message, de la plateforme à la réponse :

```
  Utilisateur Telegram
        │  (message texte / vocal)
        ▼
  Adaptateur de canal  ──────────────►  HÔTE (un seul process Node)
        │                                     │
        │                              router.ts : messaging_group → agent_group → session
        │                                     │
        │                                     ▼   écrit
        │                              ┌──────────────┐
        │                              │  inbound.db  │  messages_in (+ réveille le conteneur)
        │                              └──────┬───────┘
        │                                     │  lit (poll)
        │                                     ▼
        │                       CONTENEUR (par session, runtime Bun)
        │                         agent-runner : poll → Claude Agent SDK → outils → réponse
        │                                     │  écrit
        │                              ┌───────▼──────┐
        │                              │ outbound.db  │  messages_out, processing_ack, session_state
        │                              └──────┬───────┘
        │                                     │  lit (poll)
        ◄─────────────────────────────  delivery.ts : livre via l'adaptateur
  Réponse Telegram
```

Points-clés : **l'hôte ne parle jamais directement au conteneur** (il écrit dans
`inbound.db` et lit `outbound.db`) ; **le conteneur ne parle jamais directement à
l'hôte** (il lit `inbound.db` et écrit `outbound.db`). Le réveil lui-même n'est pas un
signal système : c'est une nouvelle ligne dans `messages_in`.

## Le split two-DB par session

Chaque session possède **deux** fichiers SQLite sous
`data/v2-sessions/<agent_group_id>/<session_id>/` :

| Fichier | Écrit par | Lu par | Contenu principal |
|---------|-----------|--------|-------------------|
| `inbound.db` | **hôte** | conteneur (lecture seule) | `messages_in`, `delivered`, `destinations`, `session_routing` |
| `outbound.db` | **conteneur** | hôte | `messages_out`, `processing_ack`, `session_state`, `container_state` |

Le dossier lui-même porte aussi `.heartbeat`, `inbox/<id>/` (pièces jointes reçues) et
`outbox/<id>/` (pièces jointes produites).

La règle invariante : **exactement un écrivain par fichier**. C'est ce qui évite toute
contention de verrou entre deux montages (l'hôte et le conteneur voient les mêmes
fichiers via des montages séparés). Trois garde-fous concrets en découlent :

- **Parité des `seq`** : l'hôte numérote ses messages avec des `seq` **pairs**, le
  conteneur avec des `seq` **impairs**. Impossible de collisionner sur un numéro de
  séquence, même en écriture concurrente sur des fichiers distincts. La parité sert
  aussi au routage des éditions : un `seq` impair désigne un message sortant, un pair
  un message entrant.
- **L'accusé de traitement vit chez le conteneur.** Quand l'agent prend un message de
  `messages_in`, il n'écrit pas dans `inbound.db` : il pose une ligne dans
  `processing_ack` (`processing` → `completed` ou `failed`) dans **`outbound.db`**,
  et c'est l'hôte qui recopie ce statut dans `messages_in` au passage de réconciliation.
  Le conteneur ne touche donc jamais le fichier de l'hôte, même pour acquitter.
- **Le heartbeat est un *touch* de fichier**, pas une écriture en base. Le conteneur
  prouve qu'il est vivant en touchant `/workspace/.heartbeat` ; l'hôte lit la *mtime*.
  Aucune transaction SQLite n'est nécessaire pour le battement de cœur — donc aucune
  contention parasite.

Cette séparation est *load-bearing* : elle est aussi ce qui rend le système
inspectable. Pour une requête ad hoc sur la base **centrale**, on passe par le wrapper
en arbre plutôt que par le binaire `sqlite3` :

```bash
pnpm exec tsx scripts/q.ts data/v2.db \
  "SELECT id, folder, name FROM agent_groups ORDER BY id LIMIT 5"
```

Ce même wrapper **ouvre en lecture-écriture** : il ne doit pas être pointé sur une base
de session vivante. Pour lire `inbound.db` ou `outbound.db` d'une session en service, un
ouvreur en lecture seule (`{ readonly: true }`) — voir « Points de vigilance ».

## La base centrale

Tout ce qui n'est **pas** par-session vit dans une base centrale unique,
`data/v2.db` : les identités et leurs rôles (`users`, `user_roles`,
`agent_group_members`, `user_dms`), les agents (`agent_groups`), les conversations
(`messaging_groups`), le câblage entre les deux (`messaging_group_agents`), les
destinations autorisées (`agent_destinations`), les sessions, les questions et
approbations en attente (`pending_questions`, `pending_approvals`,
`pending_sender_approvals`, `pending_channel_approvals`), les politiques de message,
la configuration des conteneurs (`container_configs`), les tables du pont Chat SDK, et
`schema_version`. Les migrations sont versionnées sous `src/db/migrations/` ; les tables
des modules vivent dans `src/modules/*/db/`. Deux tables centrales sont **projetées**
dans chaque `inbound.db` au réveil (`destinations`, `session_routing`), pour que le
conteneur lise localement sans traverser le montage.

On a donc un **modèle à trois bases** : une base centrale (l'état partagé) et, par
session, une paire entrée/sortie (le flux de messages). Aucune de ces bases n'est
partagée en écriture entre deux processus.

Les tâches planifiées n'ont pas de table à part : une occurrence est une ligne de
`messages_in` (`kind='task'`, `recurrence` = expression cron, `series_id` = série,
`process_after` = heure due).

## Le runtime : deux mondes, un seul canal

L'hôte et le conteneur n'exécutent **pas le même runtime**, et ne partagent **aucun
module** :

| | Hôte | Conteneur (agent-runner) |
|---|---|---|
| **Runtime** | Node | Bun |
| **Gestionnaire de paquets** | pnpm | bun |
| **Rôle** | routage, livraison, *sweep*, cycle de vie des conteneurs | poll, appel LLM, exécution d'outils |
| **LLM** | — | via le **Claude Agent SDK** (abstraction de provider) |

Le conteneur est piloté par le **Claude Agent SDK**, derrière une abstraction de
provider (le provider `claude` est intégré ; OpenCode, Codex et Cursor s'installent
chacun depuis le `payload/` de son skill `/add-<provider>`). Le **modèle** est
configurable par groupe d'agents (config conteneur en base, ou `.env`) : en production
sur `ai-01`, ClusterManager tourne au 31/12/2026 sous `glm-5.3`
(`ANTHROPIC_MODEL`), avec une fenêtre de condensation plafonnée à 250 000 tokens
(`CLAUDE_CODE_AUTO_COMPACT_WINDOW`) et une rotation de transcript à 3 Mio
(`CLAUDE_TRANSCRIPT_ROTATE_BYTES`). La config runtime par groupe (provider, modèle,
paquets, serveurs MCP, montages) vit dans la table `container_configs` et est
**matérialisée** en `groups/<folder>/container.json` au moment du *spawn*, pour que le
*runner* de conteneur puisse la lire.

> Hôte et conteneur ne communiquent **que** par les bases de session. Il n'y a aucun
> appel de fonction, aucun socket, aucun module commun entre les deux arbres de code —
> c'est la traduction concrète de « tout est message ».

Le code de l'agent-runner n'est **pas copié** par groupe : `container/agent-runner/src`
est monté en lecture seule dans chaque conteneur. Une modification de ce code prend
effet au respawn suivant sans reconstruction d'image ; une modification du `Dockerfile`,
d'une dépendance ou de `cli-tools.json` exige `./container/build.sh`.

## Les secrets : une passerelle de crédits à la frontière réseau

Dans le dessin de l'amont, aucune clé d'API, aucun jeton OAuth, aucun credential ne
transite par une variable d'environnement du conteneur ni par le contexte de chat.
Chaque copie installe **une** passerelle de crédits depuis son skill (`/add-onecli`,
`/add-iron-proxy`) ; `NANOCLAW_GATEWAY_PROVIDER` dit laquelle — ou, si une seule est
enregistrée, c'est elle (`src/gateway-providers/index.ts`). Sans passerelle enregistrée
l'hôte refuse de démarrer : pas de défaut implicite, pas de sortie libre. Les secrets
sont **injectés à la frontière réseau, au moment de la requête** ; le seam
`src/gateway-providers/` porte le contrat — ce que le cœur possède (le coordinateur
d'approbations, la disponibilité, le montage `gateway-trust`) et ce que la passerelle
possède (son coffre, sa politique, les droits de chaque agent). Le conteneur apprend le
comportement de *sa* passerelle par le skill conteneur que l'installation a copié : un
conteneur n'est jamais instruit d'un proxy derrière lequel il n'est pas.

**L'écart du fork.** Pour que des réglages de l'hôte parviennent à l'agent, le fork
recopie au lancement les variables d'environnement dont le nom commence par un préfixe
autorisé (correctif #1 : `ANTHROPIC_`, `GH_TOKEN_`, `MCP_`, `ASR_`, `LOCAL_MEDIUM_`,
`LOCAL_MINI_`) et pose un jeton GitHub par défaut (#6). Des secrets se trouvent donc
dans l'environnement du conteneur. L'écart est documenté, avec sa condition de sortie
(une liste d'environnement par groupe d'agents, côté amont), et il a un coût mesuré : le
25 décembre 2026, des valeurs de secrets ont été trouvées dans des transcripts de
session — sorties par des vidages d'environnement, par des lignes de processus et par
une configuration MCP développée en clair sur une ligne de commande ; onze jetons
vivants, exposés depuis juin. Trois règles en découlent, en service depuis le 26
décembre : une référence `${VAR}` se transmet telle quelle à l'exécution de l'agent, qui
la développe lui-même — jamais dans un argument de processus (#57) ; une garde d'outil
bloque chez l'agent les vidages d'environnement et les listes de processus (elle n'est
pas une sandbox) ; et une sonde lit les transcripts à chaque cycle de surveillance.

Conséquence pratique : un `401` depuis un conteneur sur une API dont le crédit est
pourtant dans le coffre signale en général que les droits de cet agent ne sont pas
connectés — la passerelle transmet alors au bot un lien de reconnexion.

## Les canaux : des adaptateurs installés par skill

Le tronc commun NanoClaw ne livre **aucun** adaptateur de canal spécifique : le dépôt
est l'**infrastructure** (registre, pont Chat SDK), et les adaptateurs réels
(Telegram, Discord, Slack, WhatsApp, …) vivent sur une branche `channels` et sont
copiés en place par des skills `/add-<canal>` idempotents. Même logique pour les
providers non-Claude (leur `payload/` sur `main`). On garde ainsi un tronc minimal et
on n'embarque que ce dont une installation a besoin.

## Ce que six mois de production ont ajouté à l'architecture

Ces étages ne figurent pas dans la première version de cette page ; ils sont dans le
code au 31/12/2026.

- **La décision gardée (`guard`).** `src/guard/` : `guard(action, input)` rend `allow`,
  `hold` ou `deny`. Les actions privilégiées (ligne de commande `ncl`, agent-à-agent,
  auto-modification, permissions) passent chacune par un adaptateur de garde qui écrit
  la décision de cette action ; une approbation rejouée porte la ligne d'approbation
  comme *grant* et rejoue les vérifications. Un test de conformité
  (`src/guard/conformance.test.ts`) tient le contrat.
- **Les approbations humaines côté hôte.** `src/gateway-approval-coordinator.ts` porte
  le flux pour n'importe quelle passerelle : validation de la demande, choix de
  l'approbateur (`pickApprover` : admins scopés du groupe → admins globaux → owners,
  depuis `user_roles`), ligne `pending_approvals`, carte, autorisation du clic,
  expiration, balayage des restes d'un hôte précédent. L'abonnement de la passerelle
  est surveillé : s'il tombe, les demandes en cours sont refusées, les sessions
  actives s'arrêtent et l'admission de nouvelles sessions se ferme jusqu'à ce qu'une
  reconnexion prouve que le pont est revenu.
- **`ncl`, la CLI d'administration.** Sur l'hôte elle parle à un socket (nommé sous
  Windows) ; dans le conteneur elle passe par le transport des bases de session.
  Ressources : `groups`, `messaging-groups`, `wirings`, `users`, `roles`, `members`,
  `destinations`, `sessions`, `tasks`, `user-dms`, `dropped-messages`, `approvals`,
  `templates`. Le champ `cli_scope` d'un groupe d'agents règle ce que son agent peut
  en faire : `disabled` (rien, et `ncl` ne lui est pas enseigné), `group` (défaut : ses
  propres ressources, plus `wirings get/update` sur la conversation de sa session —
  `engage_mode` et `engage_pattern` seulement), `global` (tout, sauf les commandes
  réservées à l'hôte ; posé d'office sur le groupe d'agents du propriétaire par
  `/init-first-agent`). Une commande qui demande approbation attend toujours un admin.
- **Le plan de contrôle des tâches.** Une série de cron vit dans `inbound.db`
  (`messages_in.recurrence`, `series_id`) ; c'est l'hôte qui calcule l'occurrence
  suivante (`src/modules/scheduling/`) et l'écrit comme une ligne due. Depuis la
  synchronisation v2.1.54 (août 2026), l'amont a remplacé l'ancien outil de
  planification logé dans le conteneur par ce plan de contrôle côté hôte
  (`ncl tasks create/update/pause/resume/run`). Une série dont l'expression cron ne se
  lit pas est **mise en pause** avec son horaire intact et une note de réparation
  (amont #4738, décembre 2026).
- **Le sweep et la réconciliation.** `src/host-sweep.ts` bat au plancher de 60 s ;
  `src/reconcile-session.ts` fait la passe d'une session (synchro des `processing_ack`
  vers `messages_in`, détection des messages bloqués, réveil d'un message dû,
  récurrence), sérialisée par session via `src/reconcile-queue.ts`. C'est la passe qui
  rattrape ce qu'un crash laisse derrière lui.
- **Le document de projet composé.** `src/project-doc-compose.ts` lit chaque source
  d'instruction sur l'hôte et les colle dans **un seul** fichier plat, réécrit à chaque
  spawn (`groups/<dossier>/CLAUDE.md` ou le fichier du provider) : aucune importation,
  aucun lien symbolique. Ces fichiers composés ne s'éditent jamais ; on édite
  `instructions.prepend.md` ou la configuration.
- **Les skills.** Quatre types (installation de canal ou de provider, utilitaires,
  opérationnels, conteneur). Un skill d'installation est un `SKILL.md` qui copie son
  module en place ; les étapes déterministes s'écrivent en directives `nc:` et
  s'appliquent par `scripts/skill-apply.ts` (idempotent, journalisé).
- **La seam de driver de session.** `src/drivers/` transforme un `SessionSpec`
  (montages, env, commande) en conteneur réel ; `NANOCLAW_RUNTIME_DRIVER` choisit le
  driver (seul intégré : `docker`).
- **Le contexte de réveil.** `src/wake-context.ts` : les modules déclarent des blocs de
  contexte écrits avant un message qui engage l'agent, sous un budget unique.
- **L'auto-modification de premier étage.** Deux outils MCP (`install_packages`,
  `add_mcp_server`) modifient la config conteneur du groupe ; une approbation admin
  suffit, et l'approbation reconstruit l'image si besoin, écrit un message `on_wake`,
  arrête le conteneur et le fait renaître.

## Ce que l'installation sur `ai-01` ajoute au tronc (le fork)

Le dépôt amont est `nanocoai/nanoclaw`. Le fork `jsboige/nanoclaw` tourne sur `main`,
avec pour base amont `93cbe0df` (synchronisation du 29 décembre 2026 ; étiquette amont
`v2026.12.0-beta.1`, paquet `nanoclaw@2026.12.0-beta.1`).

Chaque écart est marqué dans le code `[PATCH-myia #N]` et décrit dans `PATCHES.md`
(fichier du fork) avec sa raison et sa **condition de sortie** — la règle est qu'un
correctif qui n'a plus lieu d'être se retire, pas qu'il s'accumule ; `OVERLAY-STRATEGY.md`
dit lequel des deux côtés prendre quand un conflit s'ouvre (la prose : l'amont,
toujours). Les familles d'écarts assumés et durables :

- le passage de variables d'environnement de l'hôte vers le conteneur (#1, #6) ;
- les références `${VAR}` dans la configuration MCP (#2) ;
- les règles non négociables dans `container/CLAUDE.md` (#3) ;
- `gh` dans l'image (#4) ;
- le plafond de concurrence au réveil (#7) ;
- le préambule du bundle de certificats de la passerelle dans la commande de spawn
  (non numéroté).

S'y ajoutent, nés d'incidents datés dans [J1](J1-NanoClaw-Journal-Exploitation.md), les
correctifs de ténacité (chiens de garde de tour, claims orphelins, journal SQLite
orphelin d'un conteneur mort) et les éléments propres à un hôte Windows natif (socket
nommé, séparateur d'identifiant compatible NTFS, chemins). Quatre correctifs ont été
proposés à l'amont en octobre 2026 ; sa règle « core ou votre fork » — lue alors dans
son guide de contribution — réserve le tronc aux bugs d'une installation normale et
renvoie au fork tout ce qui n'existe que sous Windows natif : trois des quatre y sont
requalifiés « fork », un seul est « core ».

## Horodatage — deux règles

- **Stockage** : tout horodatage écrit depuis JS est `new Date().toISOString()` (UTC,
  suffixé `Z`), passé en paramètre au SQL central — jamais `datetime('now')` ni
  `strftime(...)` côté central, que SQLite seulement connaît et dont la forme naïve est
  relue en heure locale. Le SQL des bases de session peut utiliser
  `strftime('%Y-%m-%dT%H:%M:%fZ','now')` et compare les deux côtés en `datetime()`.
- **Affichage** : `formatLocalTime` pour la prose, `formatLocalStamp` pour les lignes
  de journal ; la sortie opérateur est dans le fuseau de l'installation, un message
  dans celui de la session. Un groupe d'agents peut fixer son fuseau
  (`ncl groups config update --timezone <IANA>`), qui prime sur celui de
  l'installation ; une tâche garde le sien (`scheduleTimezone`) et affiche son
  `next_run_local`.

## Points de vigilance

- **Un seul écrivain par base.** Ne jamais faire écrire l'hôte dans `outbound.db` ni le
  conteneur dans `inbound.db` — c'est l'invariant qui tient tout le modèle.
- **Ne jamais ouvrir une base de session vivante en lecture-écriture depuis l'hôte.**
  Les verrous SQLite ne traversent pas le montage Docker Desktop : un lecteur-écrivain
  de l'autre côté du montage rejoue le journal de l'écrivain sous ses pieds. Mesuré le
  24 novembre 2026 sur une base jetable — base détruite. Toute sonde de lecture ouvre
  `{ readonly: true }`.
- **Les logs du conteneur sont éphémères** (`--rm`). Si un agent échoue silencieusement
  *dans* le conteneur, il n'y a pas de log persistant : c'est `messages_in` /
  `messages_out` qu'on inspecte pour savoir où la chaîne s'est interrompue.
- **`journal_mode=DELETE`** sur les bases de session est *load-bearing* pour la
  visibilité cross-montage — ne pas le passer en WAL.
- **Le nom d'un conteneur d'agent est `ncl-<slug>-sess-<session-id>`** depuis v2.3.0
  (septembre 2026) : chercher « telegram » dans `docker ps` ne trouve plus rien.
- **Un secret ne passe jamais par une ligne de commande.** La config MCP porte
  `${VAR}` ; l'expansion se fait dans le processus de l'agent.
- **Sécurité.** Aucun jeton ne se committe, et le `.env` reste hors dépôt. Puisque le
  fork recopie une partie de l'environnement de l'hôte dans le conteneur, tout outil qui
  imprime l'environnement ou une ligne de commande est une fuite potentielle.

## Pour aller plus loin

- [03-NanoClaw-Deploy.md](03-NanoClaw-Deploy.md) — déployer NanoClaw v2 (service hôte,
  conteneurs par session, passerelle de crédits, montages) ; la recette v1 par Compose
  y survit comme annexe historique.
- [04-ASR-Integration.md](04-ASR-Integration.md) — la transcription vocale (Whisper
  auto-hébergé, côté hôte).
- [J1 — Journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md) — les épisodes
  datés de juillet à décembre 2026 : synchronisations amont, pannes, correctifs, mesures.
- [08-Multi-Bot-Coordination.md](08-Multi-Bot-Coordination.md) — comment plusieurs
  Claws coexistent (intercom, mentions, anti-collision).
- [09-Patterns-Anti-Patterns.md](09-Patterns-Anti-Patterns.md) — les leçons de
  production (incidents réels → correctifs).

## Liens

- [M1 — Le modèle « tout est message »](M1-tout-est-message.md) — le récit du principe fondateur
- [Architecture Hermes](05-Hermes-Architecture.md) — le second Claw system du cluster
- [Claw-Systems (README)](../README.md)
