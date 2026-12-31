# M1 · Le modèle « tout est message »

[← Claw-Systems](../README.md)

> Module 1 du parcours **NanoClaw v2** (Claw Systems). Niveau : débutant+ · Durée indicative : ~2 h
> Pré-requis : notions de conteneurs (Docker) et de bases de données relationnelles.
>
> Écrit en juin 2026, **relu le 31 décembre 2026** contre le code et l'installation en
> service. Trois détails avaient vieilli : le dossier d'une session, le contenu exact
> des deux bases, et un exemple d'identité. Ils sont corrigés ; le raisonnement est
> inchangé.

## Objectifs

À l'issue de ce module, vous saurez :

1. Expliquer le **principe fondateur** de NanoClaw v2 — *tout est message* — et pourquoi il n'y a **aucun IPC** entre l'hôte et les agents.
2. Décrire le **modèle d'entités** (utilisateurs → groupes de messagerie → groupes d'agents → sessions) qui achemine un message jusqu'au bon conteneur.
3. Comprendre la **conséquence directe** de ce principe : deux bases SQLite par session, avec un seul écrivain par fichier.
4. Reconnaître **ce que ce principe coûte** en exploitation — trois pièges mesurés entre juillet et décembre 2026.

## Le problème : faire dialoguer un hôte et des agents jetables

Quand on construit un assistant autonome qui tourne 24/7 et reçoit des messages de plusieurs personnes, sur plusieurs canaux (Telegram, Slack…), une question revient vite : **comment l'orchestrateur parle-t-il à l'agent qui réfléchit ?**

Les réflexes classiques — un pipe sur `stdin`/`stdout`, un *watcher* de fichiers, un socket, un appel RPC — partagent le même défaut : ils **couplent** l'hôte et l'agent dans le temps. Si l'agent redémarre, le pipe se casse. Si deux messages arrivent en même temps, il faut gérer la concurrence sur le canal. Si l'agent plante en plein traitement, l'état est perdu et difficile à rejouer.

NanoClaw v2 prend le parti inverse.

## Le principe : tout est message

> **Il n'y a ni IPC, ni *watcher* de fichiers, ni piping `stdin` entre l'hôte et le conteneur. Deux bases SQLite par session sont la _seule_ surface d'entrée/sortie.**

Concrètement :

- L'**hôte** est un unique processus Node qui orchestre des **conteneurs d'agents par session**.
- Un message d'une plateforme (ex. Telegram) arrive via un **adaptateur de canal**, est routé par le modèle d'entités, **écrit dans la base entrante** de la session, puis **réveille** un conteneur.
- L'**agent-runner** à l'intérieur du conteneur *interroge* (poll) sa base entrante, appelle le LLM (Claude), puis **écrit la réponse dans la base sortante**.
- L'hôte *interroge* la base sortante et **délivre** la réponse via le même adaptateur.

```
Telegram ──▶ Adaptateur ──▶ [Hôte Node] ──écrit──▶ inbound.db ──┐
                                                                 │ (réveil)
                                                                 ▼
                                                        [Conteneur agent]
                                                         poll inbound.db
                                                         appel LLM (Claude)
                                                         écrit outbound.db
                                                                 │
  Telegram ◀── Adaptateur ◀── [Hôte Node] ◀──poll── outbound.db ┘
```

Le message est la **seule unité d'échange**. Un agent qui démarre n'a rien à « reconnecter » : il lit sa base, fait son travail, écrit sa réponse. Un agent qui meurt en cours de route laisse l'état **intact et rejouable** dans les bases.

## Le modèle d'entités : du « qui parle » au « quel conteneur »

Avant qu'un message n'atteigne une base, NanoClaw doit décider **quel agent** doit le traiter, et **dans quelle session**. C'est le rôle du modèle d'entités :

| Entité | Rôle |
|--------|------|
| **users** (`<canal>:<handle>`) | Une identité de plateforme, ex. `telegram:un-utilisateur`. |
| **messaging_groups** | Un salon/canal sur **une** plateforme (un chat Telegram, un canal Slack…). |
| **agent_groups** | Un agent logique : son workspace, sa mémoire, son `CLAUDE.md`, sa personnalité, sa configuration de conteneur. |
| **sessions** | L'intersection `agent_group × messaging_group × thread` → **un conteneur dédié**. |

Le câblage `messaging_group → agent_group` (le « wiring ») détermine quel agent répond dans quel salon. Une même session = un même conteneur, avec sa propre paire de bases.

```
users ──┐
        ├──▶ messaging_groups ──(wiring)──▶ agent_groups
        │                                        │
        └─────────────────────────────────────── ┤
                                                  ▼
                                              sessions ──▶ 1 conteneur + 2 bases
```

En production sur le cluster (machine `ai-01`), l'agent Telegram « ClusterManager » est exactement cela : un *agent_group* câblé à un *messaging_group* Telegram, dont chaque fil de discussion (thread) devient une *session* isolée avec son conteneur.

## La conséquence : deux bases, un seul écrivain par fichier

Le principe « tout est message » impose une discipline simple et robuste sur les entrées/sorties. Chaque session possède **deux** fichiers SQLite, sous
`data/v2-sessions/<agent_group_id>/<session_id>/` :

| Fichier | Écrivain | Lecteur | Contenu |
|---------|----------|---------|---------|
| `inbound.db`  | **hôte**      | conteneur | `messages_in`, `delivered`, `destinations`, `session_routing` |
| `outbound.db` | **conteneur** | hôte      | `messages_out`, `processing_ack`, `session_state`, `container_state` |

**Exactement un écrivain par fichier** : aucune contention de verrou entre deux montages. Pour éviter les collisions de numéros de séquence, l'hôte utilise des `seq` **pairs**, le conteneur des `seq` **impairs**. Le battement de cœur (*heartbeat*) n'est même pas une écriture en base : c'est un simple *touch* de fichier sur `/workspace/.heartbeat`.

Remarquez où vit l'accusé de traitement (`processing_ack`) : chez le conteneur, dans la base **sortante**. Quand l'agent prend un message, il ne retouche pas la base de l'hôte ; il écrit son accusé de son côté, et l'hôte le recopie lors de sa passe de réconciliation. L'invariant « un seul écrivain » tient jusqu'ici.

> Le détail de ces deux bases — schémas, accusés de traitement, reprise après crash — est dans le chapitre [02 — Architecture](02-NanoClaw-Architecture.md).

## Pourquoi ce design (et ce qu'il offre « gratuitement »)

- **Conteneurs jetables** : l'agent n'a pas d'état en mémoire à préserver. On peut le tuer, le relancer, le reconstruire sans rien perdre — l'état vit dans les bases.
- **Reprise et rejouabilité** : un message non traité reste dans `inbound.db` ; au prochain réveil, l'agent le reprend.
- **Pas de course sur le canal** : deux messages simultanés sont deux lignes en base, pas deux écritures concurrentes sur un pipe.
- **Observabilité** : pour diagnostiquer, on lit les bases — *« le message est-il arrivé dans `inbound.db` ? »*, *« l'agent a-t-il produit une réponse dans `outbound.db` ? »*.

## Ce que ce principe coûte en exploitation

Six mois de production ont montré que les mêmes propriétés se retournent si on les oublie. Trois pièges, tous mesurés, tous détaillés dans [J1 — Journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md) :

1. **Les bases deviennent la seule vérité — donc les journaux peuvent mentir.** Un claim de traitement orphelin rend un message invisible pour l'agent alors que le journal de l'hôte affiche « 0 pending » (août 2026 : les revues gelées pendant dix-sept heures et demie). On croise toujours le journal et la base.
2. **« Livré » n'est pas « arrivé ».** Un adaptateur de canal mort au démarrage a continué à journaliser `Message delivered` pendant que toutes les sorties étaient jetées (juillet 2026 : cinq jours de silence). Le seul témoin est un vrai identifiant de plateforme sur la ligne de livraison.
3. **Lire peut détruire.** Les verrous SQLite ne traversent pas le montage Docker : ouvrir une base de session vivante en lecture-écriture depuis l'hôte rejoue le journal de l'écrivain sous ses pieds (mesuré le 24 novembre 2026, sur une base jetable — base détruite). Toute lecture est en mode lecture seule.

## À retenir

1. **Tout est message** : l'hôte et l'agent ne se parlent **que** via deux bases SQLite par session.
2. Le **modèle d'entités** achemine un message du « qui parle » jusqu'au « quel conteneur ».
3. **Un seul écrivain par fichier** (hôte = `inbound`/`seq` pairs, conteneur = `outbound`/`seq` impairs) : robustesse et zéro contention.
4. **La base est la vérité, pas le journal** — et on ne l'ouvre qu'en lecture seule.

## Pour aller plus loin

- [02 — Architecture technique](02-NanoClaw-Architecture.md) — l'hôte Node, les conteneurs par session, le détail des deux bases et de la base centrale.
- [03 — Déploiement](03-NanoClaw-Deploy.md) — le déploiement réel sous Windows natif.
- [J1 — Journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md) — vivre en production : la chaîne de correctifs, les synchronisations amont, les pannes.
- [08 — Coordination multi-bots](08-Multi-Bot-Coordination.md) et [09 — Patterns et anti-patterns](09-Patterns-Anti-Patterns.md).

---

*Module M1 — parcours NanoClaw v2 · Claw Systems · juin 2026, relu décembre 2026*
