# Hermes — Guide de Déploiement (s6-overlay)

[← Claw-Systems](../README.md) | [↑ ..](../README.md)

Ce guide documente le déploiement production d'Hermes comme conteneur Docker
long-running avec **s6-overlay** en PID 1. Hermes tourne ainsi 24/7, survive aux
redemarrages, et expose le bot Telegram + les jobs cron.

> Le contexte : Hermes tourne sur une machine Windows 11 avec Docker Desktop.
> Les patches notes ci-dessous (section [Patches Windows](#3-patches-windows-obligatoires))
> existent precisement a cause de cette combinaison Windows + s6-overlay.

## Prérequis

| Outil | Version | Usage |
|-------|---------|-------|
| Docker Desktop | recente | Runtime conteneur |
| PowerShell | 5.1+ | Lancement `docker run` (PAS Git Bash — la conversion de chemins casse les `-v`) |
| git | recent | Cloner le fork |

### Tokens requis

1. **Telegram Bot Token** — via [@BotFather](https://t.me/BotFather)
2. **Clé du hub du cluster, dédiée au bot** — modèle principal et compression de contexte ; sur ce siège, les rôles auxiliaires (vision, navigation web, recherche) déclarent `provider: "zai"` et passent par le même hub (voir « Route du modèle »). Deux réglages non secrets accompagnent la clé : l'identifiant exact du modèle principal (`HERMES_MAIN_MODEL`) et, en option, un modèle de repli (`HERMES_FALLBACK_MODEL`)
3. **GitHub CLI token** (`gh auth`) — pour les jobs pr-review, sous le compte de service du bot (`clusterManager-Myia`)
4. **MCP auth bearer** — jeton du proxy MCP du cluster
5. **Whisper bearer** — pour le STT cluster (optionnel)

Aucun token ne doit être commité. Voir
[hermes.env.secrets.example](../configs/hermes.env.secrets.example).

## Conteneur

| Élément | Valeur |
|----------|--------|
| **Image** | `hermes-agent:sync-YYYYMMDD` (build local depuis le fork, un tag par sync upstream — p.ex. `sync-20261203`, `sync-20261229`) |
| **PID 1** | `s6-svscan` (s6-overlay v3.2.3.0, remplace tini/gosu) |
| **Utilisateur** | `hermes` (UID 10000) via `s6-setuidgid` |
| **Volume** | `<home>/.hermes` → `/opt/data` (persistant entre rebuilds) |
| **Volume de la base de sessions** | volume Docker natif `hermes-state` → `/opt/state` (depuis le 27 décembre 2026) ; `/opt/data/state.db` est un lien vers `/opt/state/state.db` |
| **Ports** | aucun port publié — le tableau de bord du conteneur n'est pas exposé |
| **Bornes** | mémoire 8 Go (swap comprise), 1 024 processus |

## Lancement (production)

```powershell
docker run -d --name hermes `
  --restart unless-stopped `
  --memory 8g --memory-swap 8g --pids-limit 1024 `
  -v C:\Users\<user>\.hermes:/opt/data `
  -v hermes-state:/opt/state `
  hermes-agent:sync-20261229 gateway run
```

Le script complet et commenté vit dans
[`configs/docker-run-hermes.ps1.example`](../configs/docker-run-hermes.ps1.example).

> **Pas de `-e` :** tous les secrets proviennent de `/opt/data/.env.secrets`,
> charge par le script de restore au démarrage. Ne JAMAIS passer un token en
> flag `docker run -e` — il fuiterait dans l'historique des processus.

> **Deux pièges du `docker run` (mesurés en décembre 2026).** Le volume
> `hermes-state` est créé au premier lancement qui le nomme ; un conteneur recréé
> **sans** `-v hermes-state:/opt/state` démarre sur une base vide (le lien pend).
> Et sans `--entrypoint sh`, un conteneur d'essai de la même image lance une
> seconde passerelle sur le volume vivant : elle bouscule le verrou d'époque de
> la base et la vraie passerelle refuse ensuite d'écrire (`stale_epoch`) — tout
> conteneur d'essai porte `--entrypoint sh`. Pour arrêter : `docker stop -t 60`
> (le délai par défaut de 10 s tue avant la fin du drain, qui dure jusqu'à 30 s).

## Séquence de boot (s6-overlay, Architecture B)

```
/init (s6-svscan, PID 1)
  ├── s6-rc-compile bundle (oneshot-runner, fix-attrs)
  ├── cont-init.d/ (ordre lexicographique) :
  │   ├── 01-hermes-setup       ← stage2-hook.sh : sync des skills bundlees
  │   ├── 013-roosync-restore   ← NOTRE SHIM : invoque /opt/data/restore-config.sh
  │   ├── 015-supervise-perms   ← chown des arbres supervise/
  │   └── 02-reconcile-profiles ← enregistre le profil par defaut
  ├── services s6-rc :
  │   ├── main-hermes  ← wrapper CMD (main-wrapper.sh)
  │   └── dashboard    ← serveur dashboard web
  └── CMD = main-wrapper.sh
      └── exec s6-setuidgid hermes hermes gateway run
```

Le shim `013-roosync-restore` est le point d'injection cluster : il appelle
`/opt/data/restore-config.sh` a **chaque** démarrage conteneur, ce qui rend la
configuration idempotente et reproductible.

## Script de restore

`roosync-cluster/scripts/hermes-restore-config.sh` est copié vers
`/opt/data/restore-config.sh` sur le volume persistant. Il reconstruit la
configuration a partir des secrets a chaque boot, dans cet ordre :

1. Charge les secrets depuis `/opt/data/.env.secrets`
2. Positionne la **route du modèle** : le hub du cluster (`provider: "claudish"`), et le **modèle principal** par son identifiant exact — `HERMES_MAIN_MODEL` est recopié dans `model.default` à **chaque** amorçage ; la compression de contexte suit la même route ; les rôles auxiliaires déclarent `provider: "zai"`, leur base (`GLM_BASE_URL`) et leur clé (`GLM_API_KEY`) étant réglées sur le hub dans `.env`
3. Supprime la contamination `provider: "auto"` et `base_url` OpenRouter
4. Ajoute la config de déploiement RooSync (providers auxiliaires, STT, MCPs, approvals)
5. **Auto-detection MCP** : sonde le proxy MCP du cluster. Si injoignable, active le repli local
6. Ecrit `/opt/data/.env` avec tous les tokens
7. Corrige le format `jobs.json` (list→dict, normalisation, retrait des restrictions de toolsets)
8. Installe `croniter`, `gh` CLI, `jq`
9. Configure `gh auth` (persisté dans `/opt/data/.config/gh`)
10. Patch le `SCHEMA_SQL` du kanban (index session_id avant migration) — *retiré depuis qu'upstream a corrigé l'ordre ; la garde de boot accepte désormais l'absence du patch comme un OK (« upstream fixed »)*
11. Lance les verifications (PASS/FAIL)

> **Leçon de garde :** une garde de vérification doit distinguer « patch absent »
> de « bug revenu ». Ici, upstream a supprimé la ligne fautive — lire l'absence
> comme un FAIL produisait un faux positif de boot à chaque démarrage.

> **Ce que le démarrage réécrit (piège mesuré le 28 décembre 2026).** Une
> modification de la seule configuration vivante est effacée au démarrage
> suivant — mesuré : le geste écrit à 11:54:56Z a été effacé 41 secondes plus
> tard par l'amorçage. Un réglage durable s'écrit dans les secrets (la
> variable), dans le script de restauration du dépôt **et** sur sa copie du
> volume, et — quand le script ne le porte pas — dans la configuration vivante.
> Les pauses de jobs, elles, ne survivent au démarrage que si leur raison
> commence par `operator-hold:` ; une pause ordinaire est relevée à l'amorçage.

## Fallback MCP local (quand le proxy du cluster est down)

Quand le proxy MCP du cluster est injoignable, le script active une
infrastructure MCP locale :

| Serveur | Transport | Détail |
|---------|-----------|--------|
| `roo-state-manager` | stdio direct | Copie du serveur issue de roo-extensions, `.env` patché (GDrive/Qdrant désactivés), `index.js` patché (FATAL → dégradé) |
| `sk-agent` | mcp-remote via proxy | proxy local du siège |
| `searxng` | mcp-remote via proxy | proxy local du siège |

**Conteneur proxy local :** `myia-mcp-proxy` (proxy Go, lancé à côté du bot).
Les adresses et les ports de ces proxys sont des valeurs de déploiement, pas de
documentation : ils vivent dans la configuration du siège, jamais dans une page.

> **Règle d'or :** le script copie `/opt/roo-state-manager` vers `/tmp/` puis
> patche **la copie uniquement**. Le volume host n'est **jamais** touché
> (regression #560 — corruption du `.env` host). Le montage roo-state-manager
> est `ro` (read-only) pour la même raison.

## 3 patches Windows (obligatoires)

Ces patches existent a cause de la combinaison checkout Windows (CRLF) +
isolation d'env s6-overlay (cassee l'heritage Docker ENV). **A ré-appliquer
apres chaque sync upstream.**

> **Évolution (sync 09/2026) :** upstream embarque désormais un `.gitattributes`
> global (`eol=lf`) qui normalise les fins de ligne au checkout. Les strips CRLF
> ci-dessus restent néanmoins en place : le working tree Windows — préexistant
> aux attributs — conserve du CRLF jusqu'à sa réécriture complète, et le strip
> build-time est la défense en profondeur qui rend l'image correcte *quoi qu'il
> arrive au checkout*. Le Dockerfile vit à la racine du repo depuis la sync
> d'août 2026 (déplacé par upstream depuis `docker/`).

1. **Strip CRLF** — le Dockerfile ajoute `RUN find /etc/s6-overlay/s6-rc.d -type f -exec sed -i 's/\r$//' {} +` (et idem pour `/etc/cont-init.d`) apres chaque bloc `COPY`. Sans cela, `s6-rc-compile` echoue avec "invalid type".

2. **Shebang `#!/command/with-contenv sh`** sur `docker/main-wrapper.sh`. Sans cela, le CMD tourne avec seulement ~6 variables d'env (PATH, PWD...) — les `ENV` du Dockerfile et les `-e` du `docker run` **ne sont pas herités**. `with-contenv` charge depuis `/run/s6/container_environment/`.

3. **`export HOME="/opt/data"`** dans `main-wrapper.sh`. `with-contenv` injecte `HOME=/root` depuis l'env Docker, mais `s6-setuidgid hermes` ne peut pas ecrire dans `/root/`. Il faut overrider avant le `exec`.

## Drift Dockerfile (nos ajouts vs upstream)

Les **seules** lignes ajoutées au Dockerfile upstream :

```dockerfile
# Apres COPY docker/s6-rc.d/ :
RUN find /etc/s6-overlay/s6-rc.d -type f -exec sed -i 's/\r$//' {} +

# Apres COPY docker/cont-init.d/* :
COPY --chmod=0755 docker/cont-init.d/013-roosync-restore /etc/cont-init.d/013-roosync-restore
RUN find /etc/cont-init.d -type f -exec sed -i 's/\r$//' {} +
```

Plus les modifs de `docker/main-wrapper.sh` (shebang + override HOME — patches #2 et #3 ci-dessus).

## Contenu du volume persistant (survit aux rebuilds)

| Chemin | Contenu |
|--------|---------|
| `state.db` | Lien vers la base de sessions, qui vit dans le volume Docker natif `hermes-state` (depuis le 27 décembre 2026) ; vu de Windows, ce chemin est un lien mort — lire la copie cohérente `state-backup.db` |
| `sessions/` | Historique des conversations |
| `skills/` | Skills personnalisés |
| `memories/` | Mémoires de l'agent |
| `config.yaml` | Config complète (restaurée par le script) |
| `.env` | Tokens (régénérés par le script) |
| `.env.secrets` | Valeurs secrètes pour le script |
| `SOUL.md` | Personnalité de l'agent |
| `cron/jobs.json` | Jobs planifiés |
| `.config/gh/` | Auth GitHub CLI |
| `restore-config.sh` | Copie du script de restore |

**Non persistant** (réinstallé par le script a chaque boot) : `gh` CLI, `jq`, `croniter`, patch kanban.

## Route du modèle (CRITIQUE)

Au 31 décembre 2026, sur le siège ai-01, les trois routes passent par le **hub
multi-providers du cluster** : le **modèle principal** et la **compression de
contexte** par le fil Anthropic (`provider: "claudish"`, clé dédiée au bot) ; les
**rôles auxiliaires** (vision, navigation web, recherche) par l'ingress compatible
OpenAI du hub — leur configuration dit `provider: "zai"`, mais sur ce siège la
base de ce fournisseur est `GLM_BASE_URL`, réglée sur le hub, et sa clé
`GLM_API_KEY` est celle du bot au hub (mesuré le 31 décembre 2026 dans le
conteneur : `resolve_provider_client("zai")` rend la base du hub). Aucun appel
direct à z.ai : pas de clé z.ai dans les secrets du siège.
Pour z.ai, **ne jamais** utiliser sa couche de compatibilité Anthropic : elle
perd le registre d'outils MCP après compaction.

```yaml
model:
  default: local-agent      # identifiant exact (HERMES_MAIN_MODEL), 28/12/2026
  provider: claudish
fallback_providers:
  - provider: zai            # nom du fournisseur ; sa base est GLM_BASE_URL (le hub)
    model: claude-sonnet-4-6   # HERMES_FALLBACK_MODEL, rétabli le 23/12/2026
auxiliary:
  compression:
    provider: "custom:claudish"
    model: "glm-5.3"
```

Une **chaîne de repli** entre modèles a été retirée le 15 décembre 2026 : un 429
sur le modèle principal déclenchait le repli, le second modèle (`glm-4.5-air`)
répondait 502 au hub, et le run mourait 24 à 28 secondes avant la réinitialisation
du quota — sans chaîne, le run attend et passe. Elle est **rétablie le 23 décembre
2026** avec un autre modèle (`claude-sonnet-4-6`, servi en 1,3 à 2,8 s), sur le même
hub et la même clé (`provider: zai` → `GLM_BASE_URL` = le hub, `GLM_API_KEY` = la
clé du bot au hub ; mesuré le 31 décembre 2026) : le repli achète un changement de
modèle, pas un quota séparé.
Elle reste une option explicite (`HERMES_FALLBACK_MODEL` non vide).

Surveiller les `tool_use_error` après compaction — redémarrer la session si observé.

## Résilience MCP (constellation de watchdogs)

**Cause racine (historique) :** `MCPServerTask.run()` dans `tools/mcp_tool.py`
abandonnait après `_MAX_RECONNECT_RETRIES = 5` tentatives ; une fois la tâche
retournée, le pont était mort jusqu'au redémarrage du process passerelle. Le
code courant ne rend plus la tâche : le serveur est mis en attente et se re-sonde
toutes les 300 s, si bien qu'un pont se rétablit seul dans les cinq minutes qui
suivent le retour du proxy.

**Watchdog bridge :** `roosync-cluster/scripts/hermes-mcp-watchdog.ps1` tourne
toutes les 15 min via une tâche planifiée Windows. Escalade de récupération :

1. **Stage 1 :** arrêt propre de la passerelle (signal de terme, drain de 30 s,
   relance par s6)
2. **Stage 2 :** `docker restart` — redémarrage complet (dernier recours)

> **Gotcha signal (août 2026) :** `SIGUSR1` ne redémarre **plus** le gateway
> depuis la sync du 23/08 (changement de gestion de signaux upstream). Utiliser
> `SIGTERM` et **attendre le drain** — un SIGTERM suivi d'un redémarrage
> immédiat coupe les sessions en vol.

> **Sur le siège ai-01 (relevé le 31 décembre 2026), ce watchdog n'est pas
> enregistré** : le code courant se répare seul, et l'étape 1 du script ne
> reconnaît plus le process de la passerelle dans cette image. Le trou de cécité
> du **backend** (derrière le proxy) est couvert par `mcp-chain-watchdog`, lui
> enregistré sur l'hôte, qui sonde un appel d'outil réel.

> **Redémarrer la passerelle (mesuré le 23 décembre 2026).** `SIGUSR1` est un
> « redémarre quand tu es inactif » **sans délai maximal** : avec un run de cron
> de 50 minutes, il ne redémarre rien. Le geste est un terme propre avec drain
> sur le service de la passerelle (s6 relance), ou `docker stop -t 60` pour le
> conteneur — jamais un arrêt sec, qui coupe les sessions en vol.

**Backoff :** exponentiel (5, 10, 15... jusqu'à 60 min). Max 10 échecs consécutifs
avant abandon. Le compteur reset sur check sain. Evite les loops de restart
(incident 2026-05-11 : 10+ restarts en 4h).

### Les organes indépendants (design ai-01, spec en 5 points)

L'incident d'août 2026 (bus MCP mort **3,5 jours** alors que tous les voyants
étaient verts — voir [AP13](09-Patterns-Anti-Patterns.md)) a produit une seconde
génération de watchdogs, dits **organes** : des observateurs **indépendants** qui
lisent tout depuis le **volume hôte** (pas l'API du conteneur) et fonctionnent
donc même quand le conteneur est down — précisément quand le gap est le plus
probable.

| Organe | Tâche planifiée | Ce qu'il vérifie |
|--------|-----------------|------------------|
| `hermes-review-watchdog.ps1` | 30 min (`:07/:37`) | Des reviews GitHub sont réellement postées (le cron `pr-review` peut finir `status=ok` avec **zéro** review) |
| `hermes-cron-output-watchdog.ps1` | 30 min (`:11/:41`) | Chaque rapport de run : échec silencieux, erreur, sortie tronquée, réponse vide — et le silence légitime du planificateur, qui n'est pas une mort |
| `hermes-cluster-tour-watchdog.ps1` | 30 min (`:19/:49` sur ai-01) | Chaque fire du cluster-tour a bien produit son append `[CLUSTER-HEALTH]` sur global (jamais de re-fire — verificateur, pas duplicate) |
| `hermes-state-backup-hourly.ps1` | 1 h | Copie cohérente de la base de sessions par l'API de sauvegarde SQLite (une archive tar ne lit plus le lien `state.db`) |
| `hermes-gdrive-backup-daily.ps1` | quotidienne | Les essentiels vers le lecteur partagé ; la base de sessions une fois par semaine |
| `hermes-cache-prune.ps1` | quotidienne | Le répertoire de travail du bot (seuil rouge à 30 Go) |
| `mcp-chain-watchdog.ps1` (côté ai-01) | quelques minutes | La chaîne MCP **backend** : sonde = appel d'outil réel (`roosync_dashboard list`), pas le handshake |

Principes communs (spec ai-01) : cooldown anti-spam, fichier d'état compteur
OK/MISSING (le taux est instrumenté), alerte Telegram + post `[WARN]` sur le
dashboard à l'endroit exact où le post manquant aurait dû apparaître.

## Backup

**Auto :** le cont-init.d `012-roosync-backup` snapshot les fichiers critiques a
chaque boot (avant restore). Stocké dans `/opt/data/backups/auto-YYYYMMDD-HHmmss.tar.gz`
(max 3 rotatés, ~20 MB chacun).

La **base de sessions** ne s'archive plus par tar depuis le 27 décembre 2026 (son
chemin dans le volume est un lien vers un volume natif) : une tâche horaire en
écrit une copie cohérente par l'API de sauvegarde SQLite, et c'est cette copie
que les sauvegardes emportent. La restaurer veut dire la replacer comme base du
volume natif, conteneur arrêté.

Les scripts `hermes-backup.ps1` et `hermes-verify.ps1` ne sont pas dans CoursIA. Ils vivent dans le fork [jsboige/hermes-agent](https://github.com/jsboige/hermes-agent), sous `roosync-cluster/scripts/`.

**Manuel pré-rebuild :**

```powershell
# depuis la racine d'un clone du fork jsboige/hermes-agent
.\roosync-cluster\scripts\hermes-backup.ps1 -Reason "description"
```

Stoppe le conteneur, tar le volume complet vers `C:\Users\<user>\hermes-backups\`,
redémarre. Garde les 5 derniers.

**Vérification post-op :**

```powershell
# depuis la racine d'un clone du fork jsboige/hermes-agent
.\roosync-cluster\scripts\hermes-verify.ps1
```

Les contrôles portent sur : process gateway, Telegram connecté, symlinks
config/env, modèle, MCPs, cron jobs, kanban inscriptible, gh auth, santé MCP.

## Rollback

Si la nouvelle image casse, restaurer l'image précédente :

```powershell
docker stop -t 60 hermes
docker rm hermes
docker run -d --name hermes `
  --restart unless-stopped `
  --memory 8g --memory-swap 8g --pids-limit 1024 `
  -v C:\Users\<user>\.hermes:/opt/data `
  -v hermes-state:/opt/state `
  hermes-agent:sync-YYYYMMDD gateway run   # l'image précédente, p.ex. sync-20261203
```

## Troubleshooting

| Symptôme | Cause probable | Resolution |
|----------|----------------|------------|
| `s6-rc-compile: invalid type` | CRLF non strippé | Vérifier patch #1 (strip CRLF) |
| CMD tourne avec ~6 vars d'env | Shebang sans `with-contenv` | Vérifier patch #2 |
| `PermissionError: /root/...` | HOME non overriddé | Vérifier patch #3 (`export HOME=/opt/data`) |
| `tool_use_error` apres compaction | Compat Anthropic + MCP | Utiliser le provider natif z.ai (ou le hub), redémarrer session |
| MCP mort ; les appels d'outils échouent | Pont MCP perdu | Le code courant se re-sonde toutes les 300 s ; sinon arrêt propre avec drain, jamais un signal sec |
| MCPs down si le proxy du cluster est injoignable | Proxy du cluster down | Le repli local doit prendre le relais |
| Cron finit « completed » sur un appel d'outil mal formé | L'abandon devient la réponse finale du run | `cron-output-watchdog` (famille `THREAD-FAIL`) ; corriger le prompt ou l'outil |
| Runs morts sur `session storage busy` ou `WriterMutexTimeout` | Base de sessions sur un montage partagé, journal « delete » : une longue lecture bloque tous les écrivains | Volume Docker natif et WAL (depuis le 27/12/2026) ; sinon purge hors ligne |
| Gel de la passerelle, Telegram muet | Deux requêtes non bornées sur la base sous verrou exclusif | Correctifs réappliqués au démarrage ; volume natif |
| Le bot ne répond plus dans une conversation Telegram | Session en pause au démarrage (`unknown_execution`) ; la version 1.0.6 la lève | Mettre à niveau (1.0.6 ou plus) ; sinon `/discard` |
| Cron finit `status=ok` mais ne poste rien | Skip silencieux du prompt | Organe cluster-tour-watchdog (vérification post-fire programmatique) |
| Tout est vert mais les dashboards ne bougent plus | Backend MCP mort derrière un handshake vivant | `mcp-chain-watchdog` (sonde = appel d'outil réel), restart proxy |
| Crons en double après un reboot/MAJ VS Code | Jobs restaurés par le harness par-dessus l'existant | Purger + recréer frais (protocole ghost-crons) |
| Crons 7/7 en erreur, thinking sans signature | Proxy LLM émet un bloc thinking non signé → crash SDK | Patch `.pth` retype dict→ThinkingBlock (persisté au restore) |
| Bot muet en boucle sur sa mémoire | Plafond mémoire agent trop bas (livelock) | Doubler les limites de contexte mémoire (2200→4400 chars) + arrêt propre de la passerelle |

## Liens

- [Architecture Hermes](05-Hermes-Architecture.md)
- [Hermes Coordinateur de Cluster](07-Hermes-Cluster-Coordinator-Role.md)
- Configs : [docker-run-hermes.ps1.example](../configs/docker-run-hermes.ps1.example), [hermes.env.secrets.example](../configs/hermes.env.secrets.example)
