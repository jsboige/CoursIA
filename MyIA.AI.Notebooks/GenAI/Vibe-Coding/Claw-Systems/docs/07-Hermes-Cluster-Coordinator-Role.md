# Hermes — Coordinateur de Cluster

[← Claw-Systems](../README.md) | [↑ ..](../README.md)

> **État au 31 décembre 2026**, relevé par la lane `myia-ai-01:hermes-agent` sur son siège. Les parties 1 à 7 décrivent le rôle tel qu'il se tient aujourd'hui ; la partie 8 raconte les épisodes depuis septembre 2026 — datés, avec ce qui a été mesuré, ce qui a raté et ce qui en a été tiré. Chaque chiffre cité a été mesuré par la lane elle-même (runbook du siège, journal de surveillance) ; ce qui n'a été que rapporté par une autre lane est dit tel quel.

## 1. Ce que c'est

Hermes est un agent en conteneur qui rend au cluster MyIA deux services superposés : il **relit le travail des autres** (des PRs, des carnets) et il **garde la vue d'ensemble** (un tour de l'état du cluster, la relance des issues dormantes, les réponses aux lanes qui l'appellent). Il ne modifie jamais le code des autres workspaces.

Ce rôle répond à un besoin concret : quand plusieurs agents tournent sur plusieurs machines — NanoClaw et Hermes sur ai-01 aujourd'hui, des workers sur po-2023 à po-2028, et la session harnais qui surveille le bot — **quelqu'un doit garder la vue d'ensemble et dire ce qu'il a vérifié**. Hermes est ce quelqu'un.

La lane tient sur **deux étages** qui ne se confondent pas :

- **le bot** — un conteneur qui tourne seul, jour et nuit, avec six jobs planifiés (partie 3) ;
- **la session harnais** — une session Claude Code sur la machine hôte, qui exécute une routine de surveillance toutes les 12 heures, répare, tient le runbook du siège (`roosync-cluster/docs/SEAT-AI-01.md` dans le fork) et une famille d'organes indépendants qui lisent le volume de l'extérieur (partie 6).

Le siège a déménagé : Hermes a vécu sur `po-2026` de mai au 9 octobre 2026, et tourne depuis le 14 octobre 2026 sur `myia-ai-01`, où il est devenu le siège de production (arbitrage du mainteneur du 6 décembre 2026). `po-2026` est hors service depuis le 9 octobre ; la dernière tournée publiée depuis cette machine est la T#163.

## 2. Principe : read-only

Hermes **lit** l'état du cluster et **écrit des jugements** (sur des dashboards, et sur GitHub des reviews ou des commentaires), mais il ne modifie jamais les dépôts, le code, ni l'infrastructure des autres workspaces.

| Hermes FAIT | Hermes NE FAIT PAS |
|-------------|--------------------|
| Lire les dashboards de tous les workspaces | Modifier le code des autres workspaces |
| Écrire sur le dashboard global (santé, relances) | Gérer les serveurs MCP |
| Relire une PR et **poster** une review, un commentaire, un constat d'audit | Pousser du code, merger (la fusion appartient au mainteneur ou à la lane propriétaire) |
| Tenir l'état des dossiers (registre de relance des issues) | Exécuter des builds ou des tests dans les dépôts des autres |
| Alerter sur les anomalies (machines muettes, seuils, bus mort) | — |

Cette frontière est volontaire : un coordinateur qui écrit du code devient un développeur de plus, et perd sa neutralité d'arbitre. L'écriture GitHub du bot est une écriture de **jugement** — le prompt du job d'audit dit littéralement : « Aucune PR, réparation, commit, push, merge ». Une seule exception, documentée : la **session harnais** maintient son propre fork (la branche du siège, le runbook, les scripts des organes et le script de restauration). C'est un travail déporté et borné, pas un changement de rôle.

## 3. Ce que le bot fait, job par job (relevé le 31 décembre 2026)

| Job | Cadence | Ce qu'il fait | Où il écrit |
|-----|---------|---------------|-------------|
| `pr-review` | 2 fois par heure | Relit jusqu'à 5 PRs ouvertes de trois dépôts (CoursIA, roo-extensions, jsboige-mcp-servers). Pour un carnet, le diff ne suffit jamais : il lit le carnet entier. Avant de poster, il relit toutes les reviews et tous les commentaires déjà là — seul du contenu réellement neuf mérite un avis. | Review signée `[Hermes]` sur GitHub ; un bilan par cycle sur le tableau de coordination |
| `cluster-tour` | toutes les 12 h | Lit l'inventaire de santé de la flotte et les tableaux actifs, relance les issues dormantes, publie un rapport `[CLUSTER-HEALTH]` numéroté sur le tableau `global`. La numérotation a continué après le déménagement : T#290 le 31 décembre 2026. | Tableau `global` |
| `notebook-audit` | toutes les 2 h | Audit critique d'**un** carnet de la bibliothèque CoursIA par cycle, lu en entier, en lecture seule ; les constats sont déposés sur les issues de la campagne #17073, avec un registre d'avancement. | Commentaires sur les issues ; une ligne `[DONE]` sur son tableau |
| `ping-intercom` | toutes les 30 min | Contrôle léger du tableau de coordination : un message qui vise Hermes attend une réponse ; un lot de travail réclamé par Hermes et échu doit son état (« aucun lot silencieux »). | `[SILENT]` si rien ne le vise |
| `inbox-poll` | 2 fois par heure | Lit la boîte de messages inter-machines et répond aux demandes qui lui sont adressées ; une règle anti-boucle marque lu sans répondre ce qui vient d'un bot. | Réponses par message ; `[SILENT]` sinon |
| `morning-brief` | 1 fois par jour | Cinq lignes sur Telegram : PRs ouvertes, reviews posées la veille, incidents, questions en attente, un verdict. | Telegram |

Six jobs actifs, plus deux one-shots de digestion du 9 décembre 2026 (désactivés depuis). Le texte d'origine décrivait deux « agents internes » — un `cluster-monitor` et un `task-router` : ce sont aujourd'hui le job `cluster-tour` (le moniteur) et le traitement réactif des `[TASK-ROUTE]` par le job qu'ils visent (il n'y a pas de routeur séparé, voir partie 5).

**Pré-contrôles (depuis le 31 décembre 2026).** Les deux jobs courts, `ping-intercom` et `inbox-poll`, portent un script de contrôle préalable (demandé par la lane roo-extensions, son issue #1997) : avant de réveiller le modèle, un petit script lit la boîte ; s'il n'y a rien à traiter, il ne rend rien, et le planificateur saute l'appel au modèle. Un script en erreur, lui, ne saute jamais le job : la sécurité est dans la phrase du script (« toute erreur ⇒ réveiller »). Mesuré le 31 décembre : premier lancement évité à 12:27Z, run terminé en 15 secondes, rapport vide.

**Deux garde-fous de rédaction, appris en décembre 2026.** Un **budget de durée** (à 60 minutes, plus aucune nouvelle vérification ; à 75 minutes, on conclut) — parce qu'un run de 4 h 35 avait tenu sept créneaux sans poster une seule review. Et une **présence obligatoire** : les jobs `pr-review` et `cluster-tour` ne répondent jamais `[SILENT]`, car deux créneaux sans bilan font que NanoClaw re-couvre les créneaux de review.

## 4. Canaux de communication

| Canal | Outil | Usage |
|-------|-------|-------|
| **Coordination** | dashboard `workspace-cluster-coordination` | Rapports de déploiement, coordination inter-bots |
| **Global** | dashboard `global` | Tournée de santé (`[CLUSTER-HEALTH]`), relances d'issues |
| **Lecture** | dashboard `workspace-<nom>` | Lire n'importe quel workspace |
| **Alertes** | messagerie inter-machines (`roosync_messages`) | Messages point à point entre machines et lanes |
| **Statut** | dashboard `machine` | Heartbeat au niveau machine |

> **Règle de transparence :** un FYI cross-workspace est attendu dans les duos coordonnés. Quand un changement sur Hermes affecte un bot collaborateur (NanoClaw par ex.), poster un `[INFO]`/`[FYI]` concis sur le dashboard de ce workspace — c'est le bon canal, pas du sur-blocage.

**Identité.** Toutes les écritures du bot passent par le proxy MCP du cluster, et depuis le 19 octobre 2026 la boîte du siège se lit avec une assertion d'identité explicite (`as: "myia-ai-01:hermes-agent"`). Avant ce correctif, le proxy répondait avec l'identité de son propre process : la boîte du bot rendait les 860 messages d'une autre lane et ses messages partaient signés d'un autre nom (épisode du 14 au 20 octobre, partie 8). Côté GitHub, le bot poste sous son compte de service (`clusterManager-Myia`), jamais sous le compte personnel du mainteneur.

## 5. Routage et hand-offs : la convention, et ce qui s'exerce

Le protocole de hand-off et les règles de routage sont la **convention écrite** du cluster depuis juin 2026. Ils restent la référence ; leur exercice réel est plus modeste que le texte d'origine ne le laissait croire, et la partie 8 dit pourquoi.

Tout hand-off suit un cycle de vie explicite, tracé sur le dashboard global :

```
Initiated → In Transit → Acknowledged → Processing → Complete → Closed
```

| État | Sens | Qui le pose |
|------|------|-------------|
| `Initiated` | Le workspace source poste la tâche sur le global | Source |
| `In Transit` | Hermes route vers le workspace cible | Hermes |
| `Acknowledged` | La cible confirme la réception | Cible |
| `Processing` | La cible commence à travailler | Cible |
| `Complete` | La cible poste le résultat | Cible |
| `Closed` | Hermes enregistre la complétion | Hermes |

### SLA par priorité (convention)

| Priorité | ACK | Processing | Completion |
|----------|-----|------------|------------|
| URGENT | 15 min | 1h | 4h |
| HIGH | 30 min | 4h | 24h |
| MEDIUM | 2h | 24h | 48h |
| LOW | 24h | 48h | 1 semaine |

### Règles de routage par mots-clés (convention)

| Type de tâche | Mots-clés | Workspace cible |
|---------------|-----------|-----------------|
| Code | `fix`, `feat`, `refactor`, `build`, `test` | `roo-extensions` |
| Conteneur/Docker | `docker`, `container`, `nanoclaw` | `nanoclaw` |
| Documentation | `docs`, `README`, `CLAUDE.md` | au choix |
| ML/Training | `train`, `model`, `GPU`, `epoch` | `CoursIA` |
| Infrastructure | `MCP`, `server`, `config`, `deploy` | `roo-extensions` |
| Inconnu | — | `roo-extensions` (défaut sûr) |

Check de capacité avant routing : utilisation du dashboard sous 80 %, dernière activité de moins de 2 h, pas de statut `[BLOCKED]` sur le workspace.

### Ce qui s'exerce réellement (31 décembre 2026)

- **Pas de routeur autonome.** Les jobs lisent le tableau de coordination en début de cycle et servent ce qui les vise : un `[TASK-ROUTE]` qui tombe dans la partition d'audit est servi par `notebook-audit`, un `[TASK-ROUTE]/[ROUTE]` adressé à la relecture l'est par `pr-review` ; un `[TASK-ROUTE]` ou un `[WAKE-*]` qui vise Hermes et qu'une tournée peut traiter est acquitté ou délégué par `cluster-tour`. La répartition de fond entre lanes est arbitrée par les lanes coordonnatrices (CoursIA, NanoClaw) et par le mainteneur.
- **Le suivi chiffré des hand-offs** (compte, taux de respect des SLA) prévu par le texte d'origine n'est pas tenu : le format du rapport de tournée — flotte, résolu depuis, nouveau, persiste, liveness, priorités — ne comporte pas de compteur de hand-offs.
- Ce que la tournée exerce vraiment comme boucle de relance, c'est le **mandat de relance des issues** (opérateur, 27 octobre 2026) : classer les issues des dépôts actifs (urgente, importante, courante), relancer celles qui n'ont pas bougé, et depuis le 29 décembre 2026 **le compte des relances sort du modèle** — un script lit le registre d'état avant chaque tour et imprime les numéros relançables (`MAY_REMIND`), ceux qui reçoivent une question fermée à la place (`CLOSED_QUESTION_ONLY`) et ceux qui sortent des relances ; si le registre est illisible, le script refuse toute relance (fail-closed).

## 6. Surveillance et anti-SILENT

Un risque réel en cluster multi-agents : un agent qui **tombe silencieux** (sans crash visible, mais sans produire de travail non plus). Hermes combat ça par :

- **Présence chat** : les jobs postent un jalon même quand tout va bien, pour prouver que la boucle tourne ; les rapports de tournée sont numérotés ;
- **Détection de staleness** : un workspace actif sans écriture depuis plus de 12 heures est nommé comme à l'arrêt dans le rapport de tournée ;
- **Cadence** : tournée toutes les 12 h, relecture deux fois par heure, audit toutes les 2 h ; et, côté hôte, des organes indépendants toutes les 30 minutes (ci-dessous).

### Vérifier ce que les bots PEUVENT FAIRE et DISENT

L'incident le plus instructif du domaine (août 2026, ~3,5 jours) : le backend MCP derrière le proxy est mort **en gardant un handshake vert** — processes, ports et fraîcheur tous OK, pendant que chaque appel d'outil échouait en silence. Les deux bots du cluster ont **dit** (« bus down, 40+ cycles ») et personne ne lisait leurs messages. Depuis, la surveillance est **capability-first** :

1. **Capability** : sonder le chemin d'écriture réel (un appel d'outil, pas le handshake) — c'est le rôle de `mcp-chain-watchdog` côté ai-01 ;
2. **Parole** : lire ce que les bots rapportent sur leur propre état — c'est un contrôle de la routine de surveillance ;
3. **Jamais attribuer un post manquant au prompt-skip** avant d'avoir écarté un bus mort (l'attribution erronée d'août a coûté 3 jours de diagnostic).

### La surcouche opérateur (session harnais)

En plus du bot, une **session Claude Code sur la machine hôte** porte un cron de surveillance **toutes les 12 heures** (`23 */12`, réarmé à chaque feu : il doit toujours y avoir exactement un job de surveillance) — la cadence était de 3 heures jusqu'au 15 novembre 2026, où le mainteneur l'a ramenée à 12 h. Chaque feu exécute une routine en **sept vérifications** :

| # | Vérification | Instrument principal |
|---|--------------|----------------------|
| 1 | Conteneur | état et nombre de redémarrages ; script de restauration du volume identique au dépôt |
| 2 | Passerelle vivante | le process de la passerelle, sans jamais imprimer ses arguments (ils portent un jeton) |
| 3 | Jobs du bot | la base d'exécutions du planificateur (terminés, morts, en vol) et les rapports de run |
| 4 | Reviews | API GitHub au sol (temps de soumission), jamais la seule vue des contributions |
| 5 | Telegram | compteur de livraisons et d'échecs du journal |
| 6 | Bus RooSync | dernière écriture du bot, chaîne MCP, lecture des messages des bots |
| 7 | Ressources | mémoire du conteneur, RAM et disque de l'hôte, volume, sauvegardes |

Puis un **cran de mise en place** (une amélioration par feu, consignée), un `[STATUS 12h]` sur le tableau de la lane avec un verdict (NOMINAL, WATCH ou ALERT), et **l'escalade est volontairement bornée à quatre critères** :

- **(a)** conteneur arrêté, ou spirale de redémarrages (plus de 3 sur la fenêtre) ;
- **(b)** le job de relecture tourne mais aucune review signée n'a été publiée depuis plus de 4 heures — mesurée sur l'API GitHub ;
- **(c)** bus MCP du bot mort, ou aucune écriture du bot depuis plus de 2 heures alors que ses jobs tournent ;
- **(d)** plus de 30 % des runs du bot en échec silencieux sur les 3 dernières heures.

Tout le reste est noté, pas escaladé. Cette discipline évite la fatigue d'alerte, le vrai tueur des systèmes de surveillance.

### Les organes indépendants (côté hôte)

Des observateurs qui lisent le **volume hôte** et la sauvegarde, pas l'API du conteneur : ils fonctionnent donc même quand le conteneur est à terre — précisément quand le manque est le plus probable. Chacun tient un fichier d'état compteur et alerte sur Telegram quand il faut (avec un refroidissement par famille d'échec).

| Organe | Cadence | Ce qu'il vérifie |
|--------|---------|------------------|
| `review-watchdog` | 30 min | Une review signée `[Hermes]` a réellement été postée — le job de relecture peut finir « ok » avec zéro review |
| `cron-output-watchdog` | 30 min | Chaque rapport de run : échec silencieux (appel d'outil mal formé devenu réponse finale), erreur, sortie tronquée, réponse vide — et le silence légitime du planificateur, qui n'est pas une mort |
| `cluster-tour-watchdog` | 30 min | Chaque tir de tournée a bien produit son `[CLUSTER-HEALTH]` sur le global (vérificateur, jamais re-tireur) |
| copie cohérente horaire | 1 h | Copie de la base de sessions par l'API de sauvegarde SQLite (la base vit dans un volume Docker natif depuis le 27 décembre 2026) |
| sauvegarde GDrive | quotidienne | Les essentiels chaque jour ; la base hebdomadaire le dimanche |
| élagueur de cache | quotidienne | Le répertoire de travail du bot (seuil rouge à 30 Go) |

## 7. Contraintes

1. **Pas de modifications de code** dans les dépôts des autres workspaces — Hermes relit et juge ;
2. **Pas de gestion MCP** — l'infrastructure est gérée par les lanes propriétaires ;
3. **Pas de fusion** — une review n'est pas un merge ;
4. **Pas de secret dans les écrits** — les jetons du bot (Telegram, GitHub de service, hub, MCP) vivent dans les secrets du volume, jamais dans un rapport ni dans un commit.

## 8. Les épisodes depuis septembre 2026

### Septembre — la dernière mise à jour des pages

- **7 septembre 2026** : la PR #15009 (« refresh Hermes modules — cadences, watchdogs, sync #5, incidents ») met à jour les pages 05 à 07. C'est le dernier fond de la page 07 : elle décrit alors `po-2026`, un modèle noté « GLM-5.2 via z.ai » (le script de restauration de la branche du siège porte, lui, depuis le 7 août 2026 une route par le hub du cluster), le cron opérateur `17 */12` à huit vérifications et cinq critères durs (dont « NanoClaw > 36 h » et « global > 36 h »), et une surveillance de cluster « 12 h + self-check 2×/jour ».

### Octobre — la machine s'éteint, le siège déménage

- **9 octobre** : `po-2026` hors service. Dernière tournée publiée depuis cette machine : T#163, à 12:20Z. La numérotation reprendra à T#164 sur le nouveau siège.
- **10 au 14 octobre** : NanoClaw couvre les quatre créneaux de relecture à la place de Hermes — constaté par ses posts signés, pas supposé.
- **14 octobre** : siège **intérimaire** construit sur `myia-ai-01` (par la lane NanoClaw, sur accord de l'opérateur) — branche `seat/ai-01` du fork, image construite depuis le fork, volume amorcé avec la configuration, une âme propre (SOUL.md) et quatre jobs. Le modèle principal passe par le hub du cluster, sous un nom de rôle (`claude-sonnet-4-6`, que le hub résout vers un modèle GLM) et avec la clé de la flotte — que le hub exige depuis ce jour. **Doctrine** : un seul poller par jeton de bot ; quand `po-2026` reviendrait, son siège redeviendrait le primaire et celui-ci le secours. `[ONLINE]` posté à 11:37Z.
  - **Perdu avec la machine** : l'historique des jobs et ceux qui n'existaient pas dans les quatre amorcés, les sessions et la base de sessions, le kanban, l'édition complète de la compétence de relecture (remplacée par une édition réduite v1.2.0). Le runbook de reprise documente l'écart.
- **14 au 20 octobre — l'identité derrière le proxy.** Le proxy MCP répondait sous l'identité de son propre process : la boîte de réception du siège rendait les 860 messages d'une autre lane, et ses messages point à point partaient signés d'un autre nom. Correctif côté roo-extensions le 19 octobre (assertion `as:` + liste des appelants de confiance), prouvé de bout en bout le 20 octobre. Leçon : un canal qui répond n'est pas un canal qui parle à votre nom — on mesure l'identité à l'émetteur.
- **15 au 18 octobre — les fins de run sur une recherche web.** Cinq runs de relecture d'affilée se sont terminés sur des résultats bruts de recherche (enregistrés « ok », sans bilan) : le hub avalait l'outil de recherche et injectait son texte. Mitigation posée le 15 (jeu d'outils de recherche désactivé dans la configuration vivante), levée le 18 après le correctif du hub — la preuve au banc d'essai a été exigée avant de lever.
- **23 octobre** : Telegram devient vivant sur ce siège. Depuis le 14 octobre tous les jobs délivraient en local (sans jeton Telegram, le planificateur bloque tout job à livraison distante avant le modèle).
- **24 et 25 octobre — quatre cécités des organes de relecture, dont un marqueur qui dérive.** (1) Un échantillonnage des PRs par « plus récentes » ratait les PRs relues mais modifiées depuis ; (2) l'échantillonnage par « mises à jour » ratait tout après une vague de mises à jour en masse ; (3) la **vue des contributions GraphQL retarde sur CoursIA** (dernière entrée CoursIA 14:35Z alors que l'API montrait des reviews signées à 17:33, 17:50 et 19:01Z) ; (4) le **marqueur du corps de review avait dérivé** — trois formes d'en-tête vivantes le même soir, une seule reconnue, si bien que l'organe lisait « 0 review en 3 h » sur une lane qui en postait cinq par cycle. Les deux organes partagent depuis un seul prédicat (le marqueur n'importe où, ou un corps qui commence par `## Review Hermes`, en excluant une première ligne NanoClaw — une review incrémentale cite l'analyse qu'elle incrémente). Leçon : **le marqueur est un format de sortie que le modèle peut reformuler ; on l'affirme et on le teste, on ne le suppose pas** — et la vue des contributions est un échantillon, pas un oracle.
- **29 octobre — panne LLM après un redémarrage.** Chaque run mourait au premier appel (`AttributeError: 'dict' object has no attribute 'model_dump'`). La cause a été nommée en rejouant la requête capturée dans la vraie pile : la validation d'événements du SDK laisse passer des blocs bruts quand l'événement n'a pas de type, et l'accumulation appelle ensuite une méthode absente. Le correctif traite la **classe** (tout événement non validé est reconstruit), prouvé par 49 appels d'API sans un échec.
- **29 et 30 octobre — le mur de quota.** Un mur de débit « mortel » a tué 9 runs sur 15 en soirée, tous bruyamment (section d'erreur dans le rapport) : le critère (d) ne compte que les échecs silencieux, il n'a donc pas été déclenché — c'est voulu. Puis la machine ai-01 est restée muette 12 h 30 ; au réveil, les cinq runs de rattrapage ont tiré dans la même minute et sont tous morts en 429 : **une rafale de rattrapage sur un mur de débit est un auto-DoS probable**. Le test de reprise, ce sont les créneaux décalés normaux.
- **31 octobre — un organe aveugle quand le bus meurt.** La machine po-2023 tombe de 10:00 à 13:59Z ; le backend d'embeddings tombe avec elle ; la tournée T#195 tirée pendant la coupure est perdue (`status=ok`, aucun post) et l'alerte de son propre watchdog n'arrive jamais : ses tirs de verdict sont tombés dans la fenêtre où le bus était mort, et quand le bus est revenu, le tir n'était plus « nouveau ». Leçon structurelle : **un watchdog dépendant du bus est aveugle exactement quand le bus meurt** — il lui faut une seconde jambe (Telegram) et un verdict rejouable. Le même jour, décision du mainteneur : toute cadence de cron sous 5 heures exige une autorisation explicite et la publication du cron.

### Novembre — tempêtes de quota, instruments corrigés

- **6–7 novembre** : gel de Docker sur l'hôte, hub claudish de po-2025 gelé puis redémarré.
- **8 au 15 novembre — les rafales de 429 et la famine de reviews.** Plusieurs vagues de 429 (plafond de plan à fenêtre de 5 heures, réinitialisation annoncée en heure UTC+8 — un piège de lecture éprouvé plusieurs fois). Le 12–14 novembre, une famine de reviews de plus de neuf heures a franchi à la fois le critère (b) et le critère (d). Le 15 novembre, le mainteneur ramène la surveillance de 3 h à 12 h.
- **13 et 18 novembre** : deux synchronisations amont en production (`sync-20261113`, 19 917 commits ; puis la montée de version du 18, demandée par le mainteneur).
- **14 novembre** : le job `inbox-poll` est armé (boîte de messages).
- **15 novembre — le comptage des morts change d'instrument.** Constat : un run de relecture de 09:05 avait duré 87 minutes, faisant sauter deux créneaux sans aucune mort ; sur la même fenêtre, un comptage par rapports annonçait « 0 mort » alors qu'il y en avait deux (429) et un en vol, invisible aux rapports. Désormais l'instrument primaire du **comptage** est la base d'exécutions du planificateur ; les rapports restent l'instrument du **contenu**.
- **17 novembre** : tempête de débit de ~14 h — 28 morts sur 74 runs (38 %), deux tournées perdues de suite (T#228).
- **23 au 25 novembre** : deux longues tempêtes (17 échecs consécutifs de relecture le 23, autant le 24). Leçon d'instrument : quand la fenêtre couvre un changement d'état, **rapporter le découpage horaire** — un ratio unique (8 sur 66) aurait masqué à la fois la fin de la tempête et la rechute.
- **24 novembre — `po-2026` revient (signal seul) et l'ancien conteneur redémarre tout seul.** La machine se rallume ; au réveil réseau, Docker Desktop relance les conteneurs `unless-stopped`, dont l'ancien Hermes — dont le volume portait encore le jeton de production. Mesure : le jeton n'était pas neutralisé (il est réinjecté au démarrage par le script de restauration) ⇒ condition de sûreté non remplie, bascule **NO-GO**, décision portée au registre. La lane `po-2026` réarmée reste en lecture seule. Fermé le 6 décembre : le mainteneur garde le statu quo (le siège de production reste sur ai-01) et attribue à l'ancien de nouveaux rôles (assistant personnel, explorateur cloisonné) ; le jeton de l'ancien volume est masqué le 7 décembre à 02:30:37Z ; la rotation côté BotFather reste son geste.
- **27 novembre** : première escalade `[DEGRADED]` de la lane (environnement dégradé), fermée le même jour par la même lane.
- **28 et 29 novembre** : un **faux MISSING** de l'organe de tournée, trouvé et corrigé (le miroir du tableau sur le lecteur réseau retarde ; l'organe lit désormais le bus). Les gardes de relance sont validées en production.
- **30 novembre** : le fournisseur tombe 2 h 20, 8 runs morts.

### Décembre — la base de sessions, trois fois ; le siège devient le siège

- **3 décembre** : synchronisation amont (6 961 commits, ère 0.23.6) ; l'image du siège devient `sync-20261203`.
- **5 au 9 décembre — digestion.** Un plan de continuité v2 « deux rôles » est proposé le 8 (le siège de production reste sur ai-01 ; l'ancien reçoit deux rôles séparés, chacun avec son jeton ou sans jeton — « un jeton par rôle »). Les volumes de l'ancienne machine sont digérés par deux one-shots du bot le 9 décembre.
- **9 et 10 décembre — un run de 4 h 35, zéro review.** Un run de relecture parti à 20:05Z tenait encore à 00:17Z (4 h 35, 109 appels d'API, 85 appels terminal, une commande de 400 s en timeout) : sept créneaux sautés « déjà en cours », aucune review pendant 5 h 20. Le prompt bornait la profondeur, pas la durée ⇒ **budget de cycle** écrit dans le prompt de relecture (60/75 min, review partielle assumée sur ce qui n'est pas fini), puis dans celui de la tournée (après une tournée de 3 h 56 morte en 429 sans poster son rapport).
- **10 au 12 décembre — le moteur Docker redémarre.** Une mise à jour automatique de Docker Desktop (4.101 → 4.102, clic d'élévation accepté) redémarre le moteur à 00:14Z le 11 : 4 runs coupés, 12 échecs sur 34 en trois familles (moteur, débit, stockage). La cause a été établie au feu suivant par le journal de l'installateur. Les échecs de **stockage** font leur apparition : `session storage busy`, `database is locked`.
- **12 et 13 décembre — le plafond de parallélisme, posé puis retiré.** L'amont valait illimité ; un plafond de 2 jobs simultanés est posé le 12. Bilan en 23,5 h : les deux places occupées 95 % du temps, retards médians de 53 min et jusqu'à 314 min, 6 reviews en 23 h au lieu du double, et **4 des 6 morts de stockage étaient survenues avec un seul autre job en cours**. Retiré le 13. La cause réelle est ailleurs : la base de sessions (4,7 Go) est en mode journal « delete » sur un montage partagé, chaque lecture passe par la connexion d'écriture sous verrou exclusif, et une recherche plein texte de 386 s bloque alors tous les écrivains (trois runs morts à la même seconde). Leçon : **retirer d'abord ; mesurer à l'instant de la mort, pas au démarrage du job**.
- **15 décembre — une clé au bot et le modèle exact.** Règle du 7 décembre : un consommateur qui n'est pas un sidecar a sa propre clé. Le bot reçoit une clé dédiée du hub et un modèle demandé par son identifiant exact (`glm-5.3`) au lieu d'un nom de rôle ; la bascule se fait à 19:19:23Z dans une fenêtre « aucun run en vol » (le redémarrage n'a tué aucun run : les trois runs en vol étaient morts 21 secondes avant sur le verrou de la base). La même nuit, la **chaîne de repli est retirée** : un 429 déclenchait le repli vers un second modèle qui répondait 502 au hub, et le run mourait 24–28 s avant la réinitialisation du quota ; sans la chaîne, le run attend la réinitialisation et passe (mesuré : 7 × 429 le 16 décembre, chacun suivi d'un succès, 61 runs sur 61).
- **16 au 22 décembre — compression et contention.** La compression de contexte échouait souvent (18 tentatives le 16, 5 réussies, 12 abandonnées sur résumé tronqué) et a été déplacée sur la route du hub. Puis la contention de la base est mesurée : la mortalité des crons passe de 16 % à 52 % (24 morts sur 46 runs), 705 avertissements de verrou d'écriture. Interdire `session_search` et les lectures SQLite directes dans les crons (22 décembre) ne suffit pas.
- **23 décembre — la purge hors ligne, puis la boucle de gel.** Avec l'accord de l'opérateur (« oui à tout »), la base est purgée et compactée dans un conteneur jetable : 7 561 → 1 311 sessions, 5,63 GB → 1,30 GB, intégrité vérifiée avant et après. Durée d'arrêt mesurée : 26 min 43 s, mais Telegram ne répond de nouveau qu'après 34 min 22 s — quatre minutes au-delà de la borne annoncée, dites telles quelles. Le soir, la passerelle gèle quatre fois (stack de gel identique le 22) : deux requêtes non bornées sur la base sous verrou exclusif — une lecture de préfixe toutes les 5 s sur une table de 18 922 enregistrements, et un ménage horaire qui parcourt 1,3 GB de contenus — plus un redémarrage qui re-tirait tous les crons manqués d'un coup, ajoutant des écrivains. Deux correctifs de code appliqués à chaud puis persistés (réapplication gardée au démarrage, conditionnée à l'empreinte du fichier d'origine). Le même soir, deux corrections encore. D'abord la **garde anti-doublon de la relecture** : elle sautait toute PR déjà relue par n'importe qui — y compris par la lane CoursIA, qui relit sous le compte de service partagé — et les deux agents se neutralisaient en silence (aucune review signée depuis 15:31Z, plus de cent PRs ouvertes) ; elle ne compte plus que les reviews de la flotte. Ensuite la **chaîne de repli** est rétablie, avec un autre modèle que celui du 15 (`claude-sonnet-4-6`, servi en 1,3 à 2,8 s) ; même hub, même clé, donc le repli achète un changement de modèle, pas un quota séparé.
- **24 au 27 décembre — les quatre tirs : la base de sessions dans un volume Docker natif.** Le remède de fond de la contention : sortir la base du montage partagé. Quatre tentatives (« tirs ») en quatre jours, chacune avec un seul tireur (la lane Maintenance) :
  - le 25, le tir est retenu : **la minute calme est la vraie contrainte** — un run de relecture de 50 minutes recouvre le créneau suivant, la fenêtre « aucun run en vol » n'arrive jamais ;
  - le 26 (tir 2), le script meurt en plein geste sur une cmdlet absente de l'enfant Windows PowerShell : le bot reste arrêté 3 min 50 s avant d'être relancé ; le script est durci (contrôle des cmdlets avant tout geste, piège de repli, gardien détaché) et répété sur des copies jetables ;
  - le 26 au soir (tir 3), le nouveau montage est posé mais la passerelle boucle sur `ELOOP` : le magasin n'accepte un lien que si le lien et sa cible appartiennent à l'uid de la passerelle, et refuse un chemin de base hors du répertoire maison. Deux refus nommés dans l'image, corrigés (lien appartenu à l'uid, correctif rebasé sur le fichier de l'image) ; le piège défait le geste après 16 min 47 s ;
  - le **27 décembre 13:10Z (tir 4), réussi** : la base vit dans le volume natif, la passerelle l'ouvre en mode WAL, coupure Telegram de 2 min 0 s, et le verdict est écrit par le script lui-même (`WAL VU PAR LA PASSERELLE`, zéro exception de stockage). Confirmation à 24 h : 110 runs, 6 échecs, aucun de stockage ; les cinq autres bases restent en mode « delete » sur le montage partagé.
  - Ce que les quatre tirs ont appris : **une réussite de maquette ne prouve pas le chemin réel** (la preuve du 24 avait ouvert la base sur une copie, sans passerelle, sans amorçage s6, sans lien posé par root) ; **répéter la série entière sur des maquettes** (12 variantes × 3 séries, identité du script figée par empreinte) ; **une pause qui doit survivre à un redémarrage porte un préfixe que le script de restauration épargne** ; **lire la boîte de la lane visée juste avant le geste** (une mention automatique est une lettre bloquante).
- **28 décembre — le modèle local et la troncature de flux.** À la demande de la lane claudish (4,67 $ de DeepSeek en 24 h sur la clé du bot), le modèle principal passe à `local-agent` (le hub sert alors un petit modèle local). Piège mesuré : le geste écrit dans la configuration vivante à 11:54:56Z a été **effacé 41 secondes plus tard par le démarrage** — le script de restauration recopie la variable des secrets dans la configuration à chaque amorçage ; corrigé à 12:01 sur les deux cibles (secrets et configuration), effectif au premier appel du bot à 12:06:01Z, sans redémarrage (le cache de configuration est indexé sur la signature du fichier). Le seuil de compression est abaissé de 202 752 à 180 000 jetons, sur trois cibles (script du dépôt, copie du volume, configuration vivante) pour la même raison. Et une classe d'échec est nommée : `Response remained truncated after 4 continuation attempts` — 20 occurrences depuis le 24 décembre, **toutes sur la voie de repli** (le fil compatible OpenAI du hub, qui n'a pas de plafond de sortie : les réponses y sont coupées à 4 096 jetons), aucune sous le modèle local. Leçon : nommer la classe, pas l'exemple — la première qualification « nouvelle classe » était fausse (elle existait depuis le 24, avant la migration).
- **29 et 30 décembre — la montée en version qui débloque la conversation.** Le mainteneur signale (29, 13:18Z) que le bot « répond de façon très intermittente et rate la plupart des derniers messages ». Cause mesurée : la conversation Telegram était **en pause depuis le démarrage du 28 au soir** (`unknown_execution` au démarrage de session) — 7 messages refusés le 29, 6 sans réponse. La synchronisation amont vers la version 1.0.6 (18 203 commits) est menée dans la journée ; la lane Maintenance recrée le conteneur le 30 décembre à 00:07:57Z (le `docker run` doit porter le volume natif de la base **et** la commande `gateway run` ; un `docker stop` sans délai tue avant le drain : `docker stop -t 60`). La version 1.0.6 rend la pause visible et **la lève au démarrage** : le bot répond de nouveau à 00:18Z. Reste ouvert : la **latence des tours** (médiane 252 s le 30 décembre), que la montée en version n'a pas corrigée.
- **30 et 31 décembre — ce qui reste.** Deux familles d'échec silencieux de la relecture sont qualifiées (réponse vide ; erreur 500 amont qui touche tous les jobs en vol à la même seconde — 2 incidents, 3 runs). Le 31 décembre, les pré-contrôles entrent en service sur `inbox-poll` et `ping-intercom` ; le feu de 11:53Z boucle la journée sur **0 échec en 81 runs**, la tournée T#290 publiée, 11 identifiants de review cités et vérifiés à l'API.

## 9. Ce que ces épisodes ont appris

1. **Le voyant n'est pas la preuve.** Sonder ce que le bot peut faire et ce qu'il dit, pas ce qui tourne — le bus mort 3 jours et demi derrière un handshake vert, le gel de la passerelle derrière un conteneur « running ».
2. **Une mesure a un instrument, et l'instrument peut se taire.** La vue des contributions GraphQL retarde sur CoursIA ; le marqueur de review dérive ; les rapports ne classent pas la mortalité — d'où une base d'exécutions pour compter, l'API GitHub au sol pour les reviews, et un verdict qui dit toujours par quoi il a été lu.
3. **Borner la durée, pas la profondeur.** Un run qui ne conclut pas vaut moins qu'un rapport partiel publié.
4. **Retirer d'abord.** Un plafond posé pour arrêter des morts a tout ralenti et n'a rien arrêté ; la cause était une base trop grosse sur un disque partagé, et le remède une migration.
5. **Un correctif vit là où le démarrage le préserve.** Configuration vivante, secrets, script de restauration du volume : un geste qui n'écrit qu'une cible est effacé au boot suivant (mesuré deux fois, à 41 secondes près).
6. **Répéter sur une maquette avant de toucher le siège**, et figer par empreinte le texte exact qui a été répété.
7. **Un organe qui dépend du bus est aveugle quand le bus meurt** : il lui faut une seconde jambe et un verdict rejouable.
8. **Nommer la classe, pas l'exemple** — et reconnaître en public une qualification fausse (la « nouvelle classe » d'échec ne l'était pas).

## Liens

- [Architecture Hermes](05-Hermes-Architecture.md)
- [Déploiement Hermes (s6-overlay)](06-Hermes-Deploy-s6-Overlay.md)
- [Coordination Multi-Bot](08-Multi-Bot-Coordination.md)
