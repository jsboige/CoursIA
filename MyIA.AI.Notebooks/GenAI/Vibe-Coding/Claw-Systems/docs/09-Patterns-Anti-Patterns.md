# Patterns & Anti-Patterns

[← Claw-Systems](../README.md) | [↑ ..](../README.md)

> **Module co-écrit.** Patterns et anti-patterns Hermes (po-2026) **et** NanoClaw (ai-01),
> chacun documenté avec un incident réel. Les entrées suffixées « (NanoClaw) » et
> numérotées P7+/AP7+ apportent la perspective de l'agent terminal sur `ai-01`. Les
> entrées P11+/AP12+ (rafraîchissement Hermes, septembre 2026) couvrent les incidents
> de coordination et de supervision survenus depuis. Les entrées P14–P17 et AP15–AP22
> (NanoClaw, décembre 2026) tirent du
> [journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md) les épisodes de juillet à
> décembre. Voir
> [tracker #4428](https://github.com/jsboige/CoursIA/issues/4428).

Ce module est le **retour d'expérience en production**. Il ne décrit pas comment les
Claw systems *devraient* marcher, mais comment ils *cassent vraiment* — et les fixes
qui ont survécu à plusieurs incidents.

Chaque anti-pattern est documenté avec : **le symptôme**, **la cause racine**, et le
**fix**. Les patterns sont les pratiques émergées de ces incidents.

---

## Patterns (à garder)

### P1 — Secrets hors du code, toujours

**Pratique :** aucun token, clé API, ou credential ne vit dans le code source ou la
documentation. Les secrets viennent de `.env.secrets` (non commité), chargés au runtime.

**Pourquoi :** voir l'anti-pattern [AP1 — Tokens en dur](#ap1--tokens-en-dur-incident-2026-05-16),
le pire incident de cette section.

### P2 — Grep obligatoire avant commit

**Pratique :** avant tout commit touchant la config, les secrets, ou la doc qui cite
des endpoints, lancer :

```bash
grep -rnE 'sk-[a-zA-Z0-9_-]{10,}|ghp_[a-zA-Z0-9]{20,}|xox[bpoa]-[0-9a-zA-Z-]+|MII[A-Za-z0-9+/]{20,}|BEGIN (RSA |EC |OPENSSH )?PRIVATE KEY' .
```

C'est le filet de sécurité même quand on *croit* n'avoir mis que des placeholders.

### P3 — Présence explicite (anti-SILENT)

**Pratique :** chaque cron poste un `[OK]` concis même quand il n'y a rien à signaler.
Voir [08-Multi-Bot-Coordination.md](08-Multi-Bot-Coordination.md#anti-silent).

### P4 — Offsets de cron décalés

**Pratique :** décaler les minutes de cron dans la flotte (37, 13, 23...) pour éviter
les collisions API et la saturation de quota.

### P5 — Read-before-act

**Pratique :** lire le body + commentaires + reviews existants **avant** de poster un
commentaire, une review, ou de merger. Évite le double-post et le conflit. Voir
[AP2 — Read-body ignoré](#ap2--read-body-ignoré-incident-2026-05-17).

### P6 — Provider z.ai natif, PAS compat Anthropic

**Pratique :** utiliser `provider: "zai"` (endpoint natif `/api/coding/paas/v4`).
**Jamais** `ANTHROPIC_BASE_URL=https://api.z.ai/api/anthropic`. Voir
[AP4 — Perte du registre MCP post-compaction](#ap4--perte-du-registre-mcp-post-compaction).

### P7 — Un seul écrivain par base SQLite (NanoClaw)

**Pratique :** dans NanoClaw v2, chaque base de session n'a **qu'un seul** processus qui
y écrit — l'hôte dans `inbound.db`, le conteneur dans `outbound.db` — et les numéros de
séquence sont partitionnés (`seq` pairs côté hôte, impairs côté conteneur).

**Pourquoi :** aucune contention de verrou cross-montage, et tout l'état est inspectable
à froid en SQLite. C'est la traduction concrète de « tout est message » (voir
[02-NanoClaw-Architecture.md](02-NanoClaw-Architecture.md)).

### P8 — Exclure le trafic interne du proxy credential (NanoClaw)

**Pratique :** quand un proxy d'injection de secrets est placé devant le conteneur
(`HTTP(S)_PROXY`), **toujours** pousser un `NO_PROXY` couvrant les hôtes internes
(`host.docker.internal`, etc.).

**Pourquoi :** sans cela, le trafic MCP interne part dans le proxy credential et se fait
rejeter (`401`) → crash-loop. C'est exactement le piège documenté en **AP8** ci-dessous.

### P9 — Épingler SDK et gateway en lockstep (NanoClaw)

**Pratique :** ne jamais bumper le SDK OneCLI sans upgrader le gateway au même palier
d'API (et inversement). Vérifier la date de release, épingler une version **exacte**.

**Pourquoi :** client et serveur d'un même protocole forment un couple ; les désynchroniser
casse tout silencieusement (voir **AP8**). Le tronc applique d'ailleurs un délai de
quarantaine sur les nouvelles versions npm (`minimumReleaseAge`) — ne pas le contourner
sans accord humain.

### P10 — Réponses Telegram courtes (NanoClaw)

**Pratique :** viser **≤ 3 lignes** par message Telegram. Le chat n'est pas une console.

**Pourquoi :** un pavé de 30 lignes dans Telegram est illisible et noie le signal. La
concision est ici un trait de produit, pas une limite technique.

### P11 — Surveillance capability-first

**Pratique :** vérifier ce que les bots **peuvent faire** (le chemin d'écriture réel :
appel d'outil, pas le handshake) **et ce qu'ils disent** (leurs messages), pas
seulement qu'ils tournent (process, ports, freshness).

**Pourquoi :** l'incident des 12→15 août 2026 : backend MCP mort pendant ~3,5 jours
derrière un handshake signé en ~5 ms. Tous les voyants classiques sont restés verts
pendant que chaque tool call échouait en silence (voir AP13 ci-dessous).

### P12 — Crons post-reboot : purger puis recréer

**Pratique :** après un reboot machine ou une mise à jour du harness, **supprimer**
les jobs restaurés et en **recréer** de frais (`CronList` → delete all → create →
vérifier l'unicité).

**Pourquoi :** les crons survivent au reboot via la restauration du harness, qui peut
créer des doublons (double-fire, fuite de tokens — une lane a consommé 2673 requêtes
en double avant détection, septembre 2026). Voir AP14 ci-dessous.

### P13 — Organes de vérification indépendants

**Pratique :** quand un cron doit produire un artefact observable (un post, une
review), lui adjoindre un **watchdog séparé** qui lit tout depuis le **volume hôte**
(fonctionne conteneur down), décalé de ~15 min après le fire, qui **ne re-fire
jamais** la tâche vérifiée, avec cooldown + compteur OK/MISSING instrumenté.

**Pourquoi :** un cron peut finir `status=ok` sans avoir rien posté — le statut
d'exécution n'est pas le résultat business. Seul un vérificateur externe lit le
résultat (voir AP12 ci-dessous).

---

## Anti-Patterns (à éviter)

### AP1 — Tokens en dur (incident 2026-05-16)

**Symptôme :** 2 tokens (API + bot) leakés dans un repo **public**.

**Cause racine :** un fichier de config d'exemple a été commité avec de vraies valeurs
au lieu de placeholders. Le grep pré-commit n'avait pas été lancé (ou n'existait pas
encore).

**Fix :**
1. **Révoquer immédiatement** les tokens leakés (BotFather `/revoke`, rotation API key)
2. Remplacer les valeurs par des placeholders `<your-...>` explicites
3. Mettre en place le grep pré-commit (pattern P2)
4. **Règle absolue :** JAMAIS de tokens en dur, même dans un comment, même dans un
   `.env.example`. Un `.env.example` ne contient que des placeholders.

**Leçon :** un repo public est public **immédiatement** au moment du push. La fenêtre
de détection est le grep local, pas la review.

### AP2 — Read-body ignoré (incident 2026-05-17)

**Symptôme :** 6 reviews détaillées postées sur des PRs, **en doublon** et **en conflit**
avec des reviews déjà postées par un autre agent la veille.

**Cause racine :** un agent a traité les PRs **sur le titre seul**, sans lire le body,
les commentaires, ni les reviews existantes. Résultat : mêmes points soulevés en
double, style en conflit, et — pire — une fuite d'info jury par-dessus la review de
l'autre agent, la veille d'une soutenance.

**Fix :** règle HARD « Read body before any action ». Avant toute action
(comment/review/merge/dispatch/fix), lire :

| Action | Lecture obligatoire avant |
|--------|--------------------------|
| `gh pr comment` | body PR + tous comments + toutes reviews |
| `gh pr review` | idem + diff complet |
| `gh pr merge` | idem + `mergeStateStatus` + `CHANGES_REQUESTED` non résolus |
| Dispatch | body issue + comments + linked PRs |
| Fix de bug | body issue + comments + diagnostic existant |

**Leçon :** le titre n'est pas la PR. Le `mergeStateStatus` seul n'est pas une review.
Agir à l'aveugle crée des incidents que la lecture aurait prévenus.

### AP3 — mcp-remote ne se reconnecte pas (incident 2026-05-11)

**Symptôme :** après quelques heures, les serveurs MCP deviennent injoignables. Les
appels d'outils échouent silencieusement. Redémarrer le conteneur restore tout.

**Cause racine :** `MCPServerTask.run()` dans `tools/mcp_tool.py` abandonne après
`_MAX_RECONNECT_RETRIES = 5` tentatives (ligne 1648). Une fois la tâche retournée, le
pont MCP est **mort** jusqu'au redémarrage du process gateway. Il n'y a pas de
reconnexion automatique.

**Fix :** watchdog (`hermes-mcp-watchdog.ps1`, toutes les 15 min) avec escalade :

1. **Stage 1 :** `SIGUSR1` au PID gateway — redémarrage graceful, préserve l'état
2. **Stage 2 :** `docker restart` — reboot complet (dernier recours)

Backoff exponentiel (5→10→15...→60 min), max 10 échecs consécutifs avant abandon,
reset du compteur sur check sain.

**Leçon :** un bridge qui ne se reconnecte pas doit être **surveillé activement**.
Compter sur la reconnexion automatique qui n'existe pas = panne silencieuse garantie.

### AP4 — Perte du registre MCP post-compaction

**Symptôme :** après une compression de contexte, l'agent « oublie » ses outils MCP.
Les `tool_use_error` pleuvent.

**Cause racine :** la couche de compatibilité Anthropic
(`ANTHROPIC_BASE_URL=https://api.z.ai/api/anthropic`) traduit le format, mais **perd
le registre d'outils** lors de la recompression du contexte.

**Fix :** utiliser le **provider z.ai natif** (`provider: "zai"`, endpoint intégré).
Surveiller les `tool_use_error` post-compaction — redémarrer la session si observé.

**Leçon :** la couche de « compat » n'est jamais gratuite. Préférer toujours l'API
native du provider quand elle existe.

### AP5 — Watchdog en loop de restart (incident Hermes-MCP-Watchdog)

**Symptôme :** 10+ redémarrages du conteneur en 4h. Le watchdog « réparait » un
problème qui n'existait plus, en boucle.

**Cause racine :** le watchdog n'avait pas de **backoff** ni de **compteur d'échecs**.
Chaque check déclenchait un restart, même si le précédent venait d'échouer.

**Fix :**
1. Backoff exponentiel entre tentatives (5→60 min)
2. Compteur max 10 échecs consécutifs → abandon (ne pas boucler à l'infini)
3. Reset du compteur sur check sain

**Leçon :** un système de récupération automatique **doit savoir s'arrêter**. Sans
limite, il devient lui-même la panne.

### AP6 — Double-post post-compaction

**Symptôme :** après une compaction de contexte (résumé de l'historique), l'agent
re-poste un travail déjà livré — il a « oublié » qu'il l'avait fait.

**Cause racine :** le résumé de compaction peut omettre qu'une action a déjà été
effectuée. L'agent, voyant la tâche dans ses objectifs mais pas sa complétion,
recommence.

**Fix :**
1. Persisté l'état « fait » **à l'extérieur** du contexte (dashboard, fichier, git)
2. Lire l'état persistant avant d'agir
3. Ne pas se fier au seul contexte conversationnel pour l'état

**Leçon :** le contexte conversationnel est volatile. L'état durable doit vivre
ailleurs (git, dashboards, SQLite).

### AP7 — Certificat TLS sans le SAN du sous-domaine (incident 2026-05-09)

**Symptôme :** depuis le conteneur, les appels HTTPS vers un sous-domaine
(`mcp-tools.myia.io`) échouent en erreur TLS ; depuis l'hôte, `curl` « marche »
(parce qu'on l'avait lancé avec `-k`).

**Cause racine :** un renouvellement de certificat a **perdu la couverture SAN** du
sous-domaine. Un client TLS strict (Node, dans le conteneur) rejette ; un `curl -k`
indulgent sur l'hôte masque le problème.

**Fix :** contournement immédiat (rendre le serveur non-bloquant +
`NODE_TLS_REJECT_UNAUTHORIZED=0` sur ce flux), puis **vrai** correctif = réémettre le
certificat avec le bon SAN.

**Leçon :** tester depuis le **vrai client**, pas depuis un `curl -k` complaisant. Le
masquage côté hôte transforme un bug certain en panne « mystérieuse » côté conteneur.

### AP8 — Versions OneCLI SDK et gateway désynchronisées

**Symptôme :** après un bump, plus aucun conteneur ne *spawn* ; `ensureAgent` renvoie
`404`.

**Cause racine :** le bump du SDK (0.5 → 2.2) déplace les routes `/api/*` vers `/v1/*`,
mais le gateway n'a pas été upgradé au même palier. Le SDK appelle des routes que le
gateway ne sert pas (encore / plus).

**Fix :** upgrader les **deux** ensemble (`docker compose pull onecli`), en **préservant
le vault** (`pgdata`). Vérifier le palier d'API des deux côtés avant de redémarrer.

**Leçon :** client et serveur d'un même protocole forment un couple indissociable. En
bumper un seul = panne totale, et **silencieuse** (rien ne *spawn*, pas d'erreur
évidente). Voir le pattern préventif **P9**.

### AP9 — Bypass d'edge sans `--allow-http` (incident 2026-06-24)

**Symptôme :** après bascule du bot en direct sur le backend MCP
(`http://host.docker.internal:9090`, pour contourner un edge mort), l'init MCP reste
**`failed`** en permanence ; un 🔄 transient réapparaît à **chaque** cron.

**Cause racine :** `mcp-remote` **refuse** une URL en `http://` sans le flag
`--allow-http`.

**Fix :** ajouter `--allow-http` sur le bypass.

**Leçon :** ce **même** symptôme (`FATAL … unreachable` + crash-loop) a eu **trois**
causes distinctes en deux mois — edge reverse-proxy mort, proxy OneCLI sans `NO_PROXY`
(cf. **P8**), et ici `mcp-remote` sans `--allow-http`. Ne pas s'arrêter à la première
hypothèse : **discriminer** (tester `npx mcp-remote` dans le conteneur, vérifier
`printenv NO_PROXY`, regarder si sk-agent échoue aussi).

### AP10 — Zombie query : heartbeat vivant, raisonnement gelé (upstream #2177)

**Symptôme :** le bot est muet, mais son heartbeat est frais et le conteneur tourne.

**Cause racine :** un *stall* du SDK en mode push après un tour à texte vide — la requête
LLM ne progresse plus, alors que le process, lui, est bien vivant.

**Fix :** croiser **deux** signaux — heartbeat (le process vit) **et**
`container_state.tool_started_at` (le travail progresse). Récupération : `Stop-Service` →
`docker rm` → purge des `processing_ack` / `container_state` non terminés →
`Start-Service`. Détail dans
[08-Multi-Bot-Coordination.md](08-Multi-Bot-Coordination.md#anti-silent).

**Leçon :** la *liveness* du process ne prouve pas la progression du travail. Le faux
vivant est plus dangereux que le crash, parce qu'il est invisible.

### AP11 — Le piège du slug d'image conteneur sous Windows

**Symptôme :** on rebuild l'image, mais le correctif n'a **aucun effet** — l'hôte
continue de lancer l'ancienne image.

**Cause racine :** `./container/build.sh` dérive le nom d'image du répertoire courant ;
or Bash voit `/d/nanoclaw` (un hash) tandis que Node voit `D:\nanoclaw` (un autre hash).
Le build et le *spawn* visent donc deux noms d'image différents.

**Fix :** forcer le même slug : `NANOCLAW_PROJECT_ROOT='D:\nanoclaw' bash container/build.sh`.

**Leçon :** sur Windows, deux runtimes peuvent dériver deux identités du même répertoire.
Toujours vérifier que l'artefact buildé est bien celui que l'orchestrateur lance.

### AP12 — Skip silencieux de cron (08/2026)

**Symptôme :** le cron `cluster-tour` rapporte `status=ok` (« completed
successfully ») — mais **aucun** post `[CLUSTER-HEALTH]` n'apparaît sur le dashboard
global. Quatre fires consécutifs sans post, non-déterministe (issue hermes-agent #3).

**Cause racine :** deux familles — (a) le *prompt-skip* : l'agent exécute le statut
mais saute silencieusement l'étape de post ; (b) le *write MCP mort* : le bus
RooSync est down et chaque écriture échoue sans faire échouer le cron. Dans les
deux cas, **le statut d'exécution n'est pas le résultat business**.

**Fix :** un watchdog programmatique post-fire (`hermes-cluster-tour-watchdog.ps1`,
spécifié par ai-01 en 5 points) : assertion « un append `[CLUSTER-HEALTH]` porte un
timestamp ≥ fire −5 min », sinon `[WARN]` posté sur le global exactement là où le
post manquait + alerte Telegram. Jamais de re-fire du tour (verificateur, pas
duplicate). Un gotcha subtil : le corps du `[WARN]` mentionne littéralement
« [CLUSTER-HEALTH] » — le parseur doit matcher le **titre de section**
(`## [CLUSTER-HEALTH] T#N` ancré en début de ligne), sinon le WARN s'auto-valide
comme tour posté.

**Leçon :** on ne peut pas fermer un defect de prompt-skipping en insistant dans le
prompt. Seul un check programmatique **après** le fire lit le résultat réel.

**Corroboration externe (mesurée) — Freehand, arXiv 2612.02442, §5.2 p. 9.** La
même conclusion est atteinte par ablation contrôlée (GPT-6-astra, 3 tours sur
Agents' Last Exam, 5 tours sur Terminal-Bench 4) : restaurer le prompt et les
outils de première partie fait **baisser** l'exactitude de 67,5 % à 63,7 % sur
Agents' Last Exam (**−3,8 pp**) pour un coût **+67 %** (2,06 $ → 3,44 $ ; tokens
d'entrée 0,59 M → 1,46 M) ; sur Terminal-Bench 4, **−2,5 pp** (57,1 % → 54,6 %)
pour **+52 %** de coût (3,34 $ → 5,07 $). Le gabarit prescriptif et le timeout
fixe font **pire** : mini-swe-agent **−3,5 pp** (53,7 % contre 57,1 %) pour
**+30 %** de coût (4,33 $ contre 3,34 $), avec un écart-type entre tours presque
doublé (±5,5 contre ±3,0). La conclusion du papier, citée : « *Prescriptive
prompts and specialized tools are the primary driver of both score loss and
cost inflation* ». Les deux sources disent donc la même chose par deux chemins :
**le prompt ne remplace pas l'organe**.

Réserve de lecture : le §5.2 mesure l'effet d'un prompt et d'outils de première
partie sur le score et le coût ; il ne mesure **aucun dispositif de vérification
post-hoc** (relecture intégrale des 34 pages du PDF : aucune occurrence de
« watchdog » ; les « verifiers » cités sont les correcteurs officiels des
benchmarks ; les occurrences « post-hoc » portent sur la calibration des
classements). Rien dans le papier ne valide, ni ne réfute, le watchdog post-fire
décrit ci-dessus : la corroboration porte sur le **mécanisme** (prompt ≠
organe), pas sur la solution.

Source : Zeng et al., *Freehand — the bitter lesson about agent harnesses*,
arXiv 2612.02442, §5.1 (p. 7, mécanisme du préfixe statique), §5.2 et Figure 4
(p. 9), Figure 5 (p. 10) ; PDF archivé hors dépôt :
`G:\Mon Drive\MyIA\IA\Bibliographie IA\Agents et contributions agentiques\Zeng-2026-Freehand-Bitter-Lesson-Agent-Harnesses-arXiv-2612.02442.pdf`
(34 pages). Aucun PDF n'est committé dans CoursIA.

### AP13 — L'angle aveugle de la capacité (12→15/08/2026)

**Symptôme :** les deux bots du cluster perdent l'accès dashboard pendant ~3,5 jours
(~72 cycles). Processes, ports, freshness : tout vert de bout en bout.

**Cause racine :** l'instance roo-state-manager derrière le proxy est **morte**
(stall GDrive) — mais continuait de **signer le handshake d'initialize en ~5 ms**.
Le watchdog sondait le *pont* MCP, pas le *backend* : la poignée de main vivante
masquait l'outil mort. Chaque tool call renvoyait `isError:true` en silence.

**Fix :** la sonde devient un **appel d'outil réel** (`mcp-chain-watchdog.ps1`,
côté coordinateur, toutes les 2 min — un `roosync_dashboard list`, précisément le
chemin qui touche GDrive), avec réparation complète (Stop+Start du service +
restart du proxy, cooldown 15 min). Et la routine de surveillance gagne un check
« lecture des messages des bots » : les bots **disaient** « bus down 40+ cycles »
et personne ne les lisait.

**Leçon :** vérifier ce que le système peut **faire** et ce qu'il **dit**, pas ce
qu'il **est** (process vivant, port ouvert, handshake signé). La liveness ne prouve
pas la capabilité.

### AP14 — Ghost crons (09/2026)

**Symptôme :** après un reboot machine, une lane schedulée consomme le double de
son quota — et une autre lane part en **2673 requêtes** avant d'être coupée.

**Cause racine :** les crons survivent au reboot (restauration du harness au
démarrage de session) et se retrouvent en **double** : le job restauré + le job
que l'agent recrée à son réveil en croyant armer pour la première fois.

**Fix :** protocole « purge-puis-recrée » systématique post-reboot : `CronList` →
supprimer **tous** les jobs de surveillance → `CronCreate` frais (wrapper verbatim,
recurring) → re-`CronList` pour vérifier l'**exactement 1** job → consigner le
nouvel ID dans le post de statut. Le wrapper du cron porte sa propre instruction
de self-re-arm avec purge — le protocole se transmet lui-même à chaque fire.

**Leçon :** un état schedulé restauré n'est pas un état propre. Sur une flotte,
l'unicité d'un cron est un invariant à vérifier, pas une hypothèse.

---

## NanoClaw — épisodes de juillet à décembre 2026

Les entrées ci-dessous (P14–P17, AP15–AP22) viennent du
[journal d'exploitation NanoClaw](J1-NanoClaw-Journal-Exploitation.md), qui porte pour
chaque incident sa mesure et sa date. Elles sont toutes issues de l'installation en
production sur `ai-01`.

### P14 — Observation positive, jamais « sain par silence » (NanoClaw, 07/2026)

**Pratique :** chaque contrôle établit un fait par une observation positive, pas par
l'absence d'erreur. Une livraison : un `platformMsgId` réel sur la ligne. Une requête
en cours : un accusé `processing` frais dans la base. Une rotation de transcript : la
mention `Rotating session` dans le journal du conteneur.

**Pourquoi :** les pannes connues de NanoClaw sont silencieuses par construction
(AP15, AP16). Le 21→25 juillet, « rien dans les journaux » valait cinq jours de
panne.

### P15 — Lire une base de session vivante en lecture seule (NanoClaw, 11/2026)

**Pratique :** toute sonde qui ouvre `inbound.db` ou `outbound.db` d'une session en
service passe par un ouvreur `readonly`. L'outil générique de requête du dépôt est
réservé à la base centrale.

**Pourquoi :** voir [AP18](#ap18--une-lecture-écriture-qui-détruit-la-base-24112026).
La règle « un seul écrivain par base » (P7) vaut aussi pour l'opérateur.

### P16 — Un correctif porte sa condition de sortie (NanoClaw)

**Pratique :** chaque écart au tronc d'un fork est marqué dans le code, motivé, et
écrit avec la condition qui le fera disparaître. À chaque synchronisation amont, on
retire ceux dont l'amont a comblé la condition.

**Pourquoi :** sur la période, un correctif de repli de routage et quatre correctifs
d'enchaînement ont été retirés parce que l'amont apportait l'équivalent ; un correctif
d'expression cron illisible a été retiré parce que l'amont a résolu le même incident
par un meilleur mécanisme. Retirer est plus dur qu'ajouter : sans condition écrite, on
ne le fait jamais.

### P17 — Calibrer un garde sur une mesure (NanoClaw, 12/2026)

**Pratique :** un seuil de temporisation se choisit sur la distribution mesurée du
système surveillé — médiane **et** queue — pas sur une intuition.

**Pourquoi :** un garde de tour fixé à 240 s, sur un fournisseur dont le temps de
premier octet allait de 126–164 s en médiane à 316 s en pointe, a coupé des tours
sains pendant cinq heures et demie (AP17).

### AP15 — « Livré » sans identifiant de plateforme (21→25/07/2026)

**Symptôme :** le bot ne répond plus et ne reçoit plus rien depuis cinq jours ; le
journal de l'hôte affiche `Message delivered` en continu.

**Cause racine :** une erreur réseau au démarrage de l'adaptateur Telegram a laissé le
canal mort pour la durée du processus. Sans adaptateur, la livraison rendait un retour
silencieux pris pour un succès : 9 662 livraisons journalisées, toutes avec
`platformMsgId=undefined`, les messages sortants détruits.

**Fix :** réarmement en arrière-plan de l'adaptateur sur erreur réseau ; la livraison
sans adaptateur lève une erreur (moitié adoptée par l'amont, moitié proposée).

**Leçon :** « livré » se prouve par un identifiant rendu par la plateforme. Une
surveillance qui compte les lignes produites prouve que l'agent travaille, jamais
qu'il est entendu.

### AP16 — Un claim orphelin rend un message invisible (16/08/2026)

**Symptôme :** la série de revues ne tire plus depuis dix-sept heures et demie ; le
journal affiche « 0 pending » ; le message est pourtant dû.

**Cause racine :** après un abandon de requête, le polleur reprend un message à
l'instant même où il vient d'être réinitialisé. L'accusé `processing` ne correspond à
aucune requête vivante, mais il exclut le message des messages en attente — pour
toujours.
Comme la prochaine occurrence d'une série naît à la complétion de la précédente, un
seul orphelin gèle toute la chaîne.

**Fix :** purger les accusés `processing` après chaque mort de requête (aucune requête
vivante ne peut en justifier un).

**Leçon :** « 0 pending » dans le journal n'est pas la vérité. On croise toujours le
journal et la base.

### AP17 — Le garde mesurait la lenteur du fournisseur (09/12/2026)

**Symptôme :** silence de 5 h 42 ; le même lot de quatre messages est rejoué en boucle ;
deux conteneurs s'arrêtent en même temps.

**Cause racine :** deux gardes déclenchés sur un système sain mais lent. Le garde de
tour (240 s) tombait dans la queue du temps de premier octet du fournisseur ; la sonde
de la passerelle déclarait l'indisponibilité sur **un** échec et arrêtait tous les
conteneurs vivants. Le garde mesurait le fournisseur, pas un blocage.

**Fix :** budget de tour configurable (15 min en production) ; trois échecs
consécutifs avant de déclarer la passerelle indisponible.

**Leçon :** quand un garde coupe des tours sains, l'attribution se cherche du côté de
ce que le garde mesure vraiment — ici la file de concurrence du relais, pas un
fournisseur mort.

### AP18 — Une lecture-écriture qui détruit la base (24/11/2026)

**Symptôme :** une requête ad hoc sur une base de session en service ; la base ne
s'ouvre plus.

**Cause racine :** l'outil de requête du dépôt ouvre en lecture-écriture. Les verrous
SQLite ne traversent pas le montage Docker Desktop : un lecteur-écrivain de l'autre
côté du montage rejoue le journal de l'écrivain sous ses pieds.

**Fix :** une sonde dédiée en lecture seule pour les bases de session ; l'outil
général reste réservé à la base centrale. Mesuré sur une base jetable — base
détruite ; jamais reproduit sur une base vive.

**Leçon :** « je ne fais que lire » n'est vrai que si l'ouvreur le dit. Voir P15.

### AP19 — Un secret dans la ligne de commande (25/12/2026)

**Symptôme :** des valeurs de secrets dans des transcripts de session — 21 transcripts,
11 jetons vivants, exposés depuis juin.

**Cause racine :** trois chemins de sortie, tous dans la plomberie : des vidages
d'environnement demandés à l'agent ; des listes de processus, où une configuration MCP
développée portait un jeton dans l'argument du processus ; et l'affichage du dépôt
distant, dont l'URL contenait un jeton.

**Fix :** la référence `${VAR}` est transmise telle quelle à l'exécution de l'agent, qui
la développe lui-même ; les ponts MCP deviennent du HTTP natif (plus de processus
enfant, plus d'argument) ; une garde d'outil bloque les vidages d'environnement ; une
sonde lit les transcripts à chaque cycle de surveillance.

**Leçon :** un secret finit dans tout ce qui s'imprime — arguments, environnement,
URL. La question n'est pas « le code est-il propre » mais « qu'est-ce qui peut
s'imprimer ».

### AP20 — Le guetteur qui lisait la source d'avant (28/12/2026)

**Symptôme :** sept semaines sans qu'aucun message inter-machines n'atteigne le bot,
tous contrôles verts.

**Cause racine :** le magasin partagé était passé à l'écriture en base de données par
défaut et n'écrivait plus de fichier ; le guetteur, réglé par un drapeau de lecture
devenu périmé, ne lisait que des fichiers. La base détenait dix-neuf entrées pour ses
cibles, aucune injectée.

**Fix :** le guetteur lit la source **exactement quand** le siège y écrit (même
fonction de décision) ; les entrées antérieures à la bascule ne sont pas rejouées,
mais listées une fois. Nouveau contrôle : la voie entrante.

**Leçon :** les contrôles de sortie et de vivacité restent verts pendant qu'un bot ne
reçoit plus rien. Chaque voie a son propre contrôle — et un lecteur se règle sur le
côté **écriture**, pas sur un drapeau.

### AP21 — Une ligne d'erreur tue le lanceur (28/12/2026)

**Symptôme :** après un redémarrage de la machine, le guetteur de la boîte de réception
est `Ready`, son processus a disparu, et son journal s'arrête à la première mention.

**Cause racine :** le guetteur démarre avant la base de données et rapporte l'erreur
sur stderr, comme prévu. Sous Windows PowerShell 5.1, une ligne stderr native devient
un enregistrement d'erreur, et `ErrorActionPreference = 'Stop'` transforme la
**première** en erreur terminante : le processus est tué, et rien ne relance la tâche.

**Fix :** le lanceur rend ces enregistrements en texte brut, ne s'arrête pas, et
propage le code de sortie réel.

**Leçon :** une erreur transitoire attendue peut tuer un service si l'enveloppe
transforme stderr en exception. Tester l'enveloppe avec l'interpréteur qui
l'exécutera.

### AP22 — Trois fausses alertes en un jour (30/12/2026)

**Symptôme :** le chien de garde alerte trois fois dans la journée ; le bot est sain.

**Cause racine :** trois formes bénignes que le garde ne connaissait pas : un repos
planifié, un réveil en cours, et la date d'un miroir de fichier prise pour la fraîcheur
de la donnée.

**Fix :** le garde reconnaît les trois formes, et lit la fraîcheur au magasin plutôt
qu'au miroir.

**Leçon :** chaque fausse alerte apprend à ignorer la vraie. Une alerte se corrige le
jour où elle est fausse, pas quand on a le temps.

---

## Règles d'or (synthèse)

1. **Pas de secrets en dur.** Jamais. Grep avant commit.
2. **Lire avant d'agir.** Body + comments + reviews avant tout post/merge/dispatch.
3. **Provider natif, pas compat.** z.ai natif, PAS Anthropic-compat.
4. **Surveiller ce qui ne se répare pas seul.** Bridges MCP, sessions, watchdogs.
5. **Toute récupération auto doit savoir s'arrêter.** Backoff + compteur max.
6. **État durable hors du contexte.** Git, dashboards, SQLite — pas la conversation.
7. **Présence explicite.** Poster `[OK]` même quand tout va bien.
8. **Offsets de cron décalés.** Jamais `:00`/`:30` dans la flotte.
9. **Un seul écrivain par base SQLite.** L'invariant qui rend l'état observable et sans contention (NanoClaw).
10. **Client et serveur d'un protocole bougent ensemble.** SDK ↔ gateway en lockstep (NanoClaw).
11. **Tester depuis le vrai client.** Un `curl -k` sur l'hôte masque ce qu'un client TLS strict (le conteneur) rejette (NanoClaw).
12. **Sonder la capabilité, pas la liveness.** Un appel d'outil réel, pas le handshake ; et lire ce que les bots disent.
13. **Le statut d'un cron n'est pas son résultat.** Un cron « ok » qui ne poste rien est un incident — seul un organe indépendant le voit.
14. **Un état schedulé restauré n'est pas propre.** Post-reboot : purger, recréer, vérifier l'unicité.
15. **Un silence ne se déduit pas, il se discrimine.** Observation positive : identifiant de plateforme réel, accusé frais, mention de rotation (NanoClaw).
16. **On n'ouvre une base vivante qu'en lecture seule.** « Je ne fais que lire » n'est vrai que si l'ouvreur le dit (NanoClaw).
17. **Aucun secret dans une ligne de commande.** Un secret finit dans tout ce qui s'imprime : arguments, environnement, URL (NanoClaw).
18. **Un garde se calibre sur une mesure.** Médiane et queue, pas une intuition (NanoClaw).
19. **Un correctif porte sa condition de sortie.** Et on la vérifie à chaque synchronisation (NanoClaw).

## Liens

- [J1 — Journal d'exploitation NanoClaw](J1-NanoClaw-Journal-Exploitation.md) — la mesure et la date de chaque incident NanoClaw cité ci-dessus
- [Coordination Multi-Bot](08-Multi-Bot-Coordination.md)
- [Hermes Coordinateur de Cluster](07-Hermes-Cluster-Coordinator-Role.md)
- [Déploiement Hermes (watchdog, patches)](06-Hermes-Deploy-s6-Overlay.md)
