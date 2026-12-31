# NanoClaw — Guide de déploiement

[← Claw-Systems](../README.md)

> **État de cette page (relue le 31 décembre 2026).** La production tourne en
> **NanoClaw v2**, sur un hôte **Windows natif** (la machine `ai-01` du cluster), sous
> la forme d'un service Windows, avec un conteneur d'agent par session. La recette
> « Docker Compose dans `/opt/nanoclaw` » qui occupait toute la page en juin 2026
> décrit **v1** : elle est conservée en fin de page, telle quelle, comme
> [annexe historique](#annexe--recette-v1-par-docker-compose-juin-2026). Tout ce qui
> précède l'annexe décrit le déploiement réel.
>
> Conventions de lecture : **vérifié** = lu dans le code ou mesuré sur l'installation
> le 31/12/2026 ; **rapporté** = consigné dans le journal des correctifs du fork
> (`PATCHES.md`), non remesuré ce jour-là. Les parties nouvelles de la page ne portent
> aucune adresse, aucun port, aucun secret.

## Vue d'ensemble du déploiement v2 sur `ai-01`

| Élément | Ce qui tourne | Mesuré le 31/12/2026 |
|---|---|---|
| Hôte | Un processus Node (`node dist/index.js`), lancé par le service Windows `NanoClaw` | `Running`, démarrage automatique, compte `LocalSystem` ; processus hôte lancé le 29/12 à 15:56 UTC |
| Code | Un checkout du fork `jsboige/nanoclaw` (amont `nanocoai/nanoclaw`, base `93cbe0df` du 29/12/2026) | — |
| Conteneurs | Un conteneur par session, éphémère, nommé `ncl-<slug>-sess-<id>`, image `nanoclaw-agent-v2-<slug>` | trois conteneurs d'agents actifs (18 à 46 heures de présence), sur une image étiquetée par groupe d'agents |
| Passerelle de crédits | OneCLI 1.45.0, dans WSL | l'endpoint de santé répond `"status":"ok"` |
| Canal | Telegram (adaptateur installé par le skill `/add-telegram`) | — |
| Modèle | Le proxy Claudish du cluster, modèle `glm-5.3` | `ANTHROPIC_MODEL` dans `.env` |
| Exploitation | Quatre tâches planifiées Windows (voir « Tâches planifiées ») | toutes `Ready` ou `Running`, dernier résultat 0 |

Le principe architectural qui découle de ce déploiement — un hôte qui route, des
conteneurs qui raisonnent, deux bases SQLite par session — est décrit dans
[02 — Architecture](02-NanoClaw-Architecture.md).

## Prérequis

| Outil | Rôle |
|---|---|
| Node et pnpm | Construire et lancer l'hôte |
| Git | Le code |
| Docker Desktop | Lancer les conteneurs d'agents |
| Git Bash | Les scripts `.sh` du dépôt (construction de l'image, redémarrage) |
| PowerShell | Le service et les tâches planifiées |
| WSL2 et Docker dans WSL | La passerelle de crédits OneCLI de cette installation |

Trois secrets sont nécessaires et ne se mettent jamais dans le dépôt : le jeton du bot
Telegram, l'accès au proxy modèle, et la clé de transcription vocale (facultative).

## Les étapes

1. **Récupérer le code et les dépendances.** `git clone`, puis
   `pnpm install --frozen-lockfile`. Le projet applique un âge minimal de trois jours
   aux nouvelles versions de paquets (`minimumReleaseAge: 4320`) : on ne contourne pas
   cette règle sans accord humain. L'agent-runner est un arbre à part, sous Bun, dont
   les dépendances sont cuites dans l'image.
2. **Construire.** `pnpm run build` compile l'hôte dans `dist/` ; `./container/build.sh`
   construit l'image des agents. Le nom de l'image dérive de la racine du projet
   (`setup/lib/install-slug.sh`) : sur Windows natif, Bash et Node ne rendent pas la
   même chaîne pour un même dossier, donc la reconstruction doit passer la racine
   *à la forme Windows* dans `NANOCLAW_PROJECT_ROOT` — sinon elle construit une image
   que l'hôte ne lance jamais, et la mise à jour paraît déployée sans l'être (constat
   de cette installation).
3. **Configurer `.env`** (voir « La configuration »).
4. **Installer la passerelle de crédits** par le skill `/add-onecli`, puis lancer
   OneCLI dans WSL par `docker compose up -d`. La version de la passerelle est
   épinglée : le code du fork et la passerelle se parlent par une API de version
   donnée.
5. **Installer le canal et le premier agent** par les skills `/add-telegram` et
   `/init-first-agent`.
6. **Installer le service** (PowerShell administrateur) :
   `.\scripts\service\install-service.ps1`, puis `Start-Service NanoClaw`. Ce script
   du fork enregistre le service par NSSM : démarrage automatique, redémarrage cinq
   secondes après un crash, arrêt propre avec un délai de grâce de dix secondes,
   journaux dans `logs/` avec rotation. L'amont, lui, ne documente que launchd et
   systemd.
7. **Vérifier.** `Get-Service NanoClaw` rend `Running` ; `logs/nanoclaw.out.log`
   montre l'adaptateur démarré, avec `telegram` dans la liste ; un message envoyé au
   bot obtient une ligne `Message delivered` dont le `platformMsgId` est un vrai
   identifiant — pas `undefined`.

## La configuration (`.env`)

Le lanceur du service (`scripts/service/start-nanoclaw.ps1`) charge `.env` dans
l'environnement du processus hôte, puis lance `node dist/index.js`. Un changement de
`.env` ne prend effet qu'au redémarrage du service.

Les réglages non secrets, tels que mesurés le 31/12/2026 :

| Clé | Valeur | Effet |
|---|---|---|
| `ANTHROPIC_MODEL` | `glm-5.3` | Le modèle de l'agent (passé de `glm-5.2` à `glm-5.3` depuis juin) |
| `CLAUDE_CODE_AUTO_COMPACT_WINDOW` | `250000` | Fenêtre de condensation du contexte |
| `CLAUDE_TRANSCRIPT_ROTATE_BYTES` | `3145728` | Taille à laquelle le transcript de session tourne (3 Mio) |
| `NANOCLAW_STALL_TIMEOUT_MS` | `900000` | Budget d'un tour avant que le chien de garde de tour le déclare bloqué (15 min) |
| `ASR_BASE_URL`, `ASR_API_KEY`, `ASR_LANGUAGE`, `ASR_PROMPT` | renseignés (`ASR_LANGUAGE=fr`) | Active la transcription vocale côté hôte — voir [04](04-ASR-Integration.md) |

Le reste du fichier est secret ou propre à la machine : jetons (Telegram, GitHub
multi-comptes, bearer du proxy MCP), clés de modèles locaux, chemins et identifiants
du cluster. On n'en recopie ni les valeurs ni les adresses.

**Ce que le conteneur reçoit.** Dans le dessin de l'amont, aucun secret n'entre dans
l'environnement d'un conteneur : tout crédit est injecté par la passerelle. Le fork
s'en écarte, délibérément : au lancement de chaque conteneur, il recopie les variables
de l'hôte dont le nom commence par un préfixe autorisé (correctif #1 :
`ANTHROPIC_`, `GH_TOKEN_`, `MCP_`, `ASR_`, `LOCAL_MEDIUM_`, `LOCAL_MINI_`), et pose un
jeton GitHub par défaut (#6). Les appels modèle partent ainsi vers le proxy Claudish
avec leurs en-têtes d'authentification recopiés depuis `.env`. Conséquence assumée :
un secret figure dans l'environnement du conteneur, donc toute sortie d'outil qui
l'imprime l'expose — c'est la racine de l'épisode du 25/12/2026, raconté dans
[J1](J1-NanoClaw-Journal-Exploitation.md).

## La passerelle de crédits (OneCLI)

La passerelle porte les crédits des fournisseurs que l'agent appelle et les injecte au
moment de la requête, à la frontière réseau. Elle tourne dans WSL, en deux conteneurs :
le service et sa base (le coffre). Elle doit être **levée avant** l'hôte : sans elle,
aucun conteneur d'agent ne démarre.

- **Santé** : l'endpoint de santé doit répondre `"status":"ok"` avec la version
  attendue (`1.45.0` au 31/12/2026).
- **Relancer** : `docker compose up -d --no-build`. **Jamais** `--pull` (le code du
  fork et la passerelle sont verrouillés ensemble sur une version d'API) et **jamais**
  `down -v` (cela détruit le coffre).
- **Changer de version** : passerelle d'abord, code ensuite ; sauvegarde du coffre avant
  tout mouvement (rapporté — guide `docs/onecli-upgrades.md` du dépôt).
- **Symptôme d'une passerelle tombée** : le journal de l'hôte répète
  `Waking container for due messages` sans `Spawning container` derrière, et le journal
  d'erreurs porte `onecli.ensureAgent … fetch failed`. Le service, lui, reste
  `Running`.

## Exploitation courante

```powershell
Get-Service NanoClaw            # état
Restart-Service NanoClaw        # redémarrer l'hôte
Get-Content .\logs\nanoclaw.err.log -Tail 50   # erreurs récentes
Get-Content .\logs\nanoclaw.out.log -Tail 50   # routage et livraisons
ncl groups list                 # CLI d'administration (socket de l'hôte)
```

`bash setup/lib/restart.sh` redémarre l'hôte de ce checkout et attend qu'il réponde.

- **Un redémarrage de l'hôte n'arrête pas les conteneurs déjà lancés** : l'hôte les
  reprend à son démarrage. Pour en arrêter un : `docker stop <conteneur>`.
- **`docker restart` sur un conteneur éphémère le supprime** ; il renaît au message
  suivant. Voir `No such container` juste après est normal.
- **Le nom d'un conteneur d'agent est `ncl-<slug>-sess-<id>`** : chercher le nom du
  canal dans `docker ps` ne trouve rien depuis v2.3.0 (septembre 2026). On le repère
  par l'identifiant de session, qui est stable.
- **Sous Git Bash, préfixer de `MSYS_NO_PATHCONV=1`** tout `docker exec` qui porte un
  chemin de conteneur (`/workspace/…`), sinon Bash réécrit le chemin en chemin Windows
  et la commande échoue en silence.

### Mettre à jour le code

| Ce qui change | Ce qu'il faut faire |
|---|---|
| Code de l'hôte (`src/`) | `pnpm run build`, puis redémarrer le service |
| Code de l'agent-runner (`container/agent-runner/src/`) | Rien à construire : la source est montée en lecture seule dans les conteneurs, le changement s'applique à la renaissance suivante |
| `Dockerfile`, dépendances de l'agent-runner, `container/cli-tools.json` | `./container/build.sh` (voir le piège du nom d'image, étape 2) |
| Version du paquet | Remettre le marqueur de mise à jour (`pnpm exec tsx scripts/upgrade-state.ts set`) **juste après** la construction et avant tout redémarrage |

Le marqueur de mise à jour (`data/upgrade-state.json`) est un piège que l'hôte vérifie
au démarrage : sa version doit être celle du paquet, sinon l'hôte sort en erreur à
chaque boot. Un `dist/` neuf laissé sans marqueur ne saute pas tout de suite — il
saute au premier redémarrage, programmé ou non (rapporté : six heures d'indisponibilité
le 22/08/2026, le service affichant `Running`).

Le fork se synchronise de l'amont par fusion sur une branche, avec une étiquette de
retour en arrière (`pre-sync-<version>-<sha>`) posée avant chaque fusion. La méthode,
les portes à franchir et le détail des synchronisations sont dans
[J1 — Journal d'exploitation](J1-NanoClaw-Journal-Exploitation.md).

## Tâches planifiées de l'installation

Le fork ajoute des tâches planifiées Windows autour du service, mesurées le 31/12/2026
à 14:13 UTC :

| Tâche | Cadence | Rôle | État mesuré |
|---|---|---|---|
| `NanoClaw-Watchdog` | toutes les 15 min | Surveillance hors session du bot : verdict, alerte Telegram | `Ready`, dernier résultat 0 |
| `NanoClawWatchdogTBXark` | toutes les 5 min | Sonde du bus MCP des bots par vrai appel d'outil, et réparation de la chaîne | `Ready`, dernier résultat 0 |
| `NanoClawRooSyncInboxWatcher` | à l'ouverture de session (processus continu) | Guetteur de la boîte de réception inter-machines : livre au bot les messages des autres lanes | `Running` depuis le 29/12 |
| `NanoClawBackup` | quotidien, la nuit | Sauvegarde | dernier passage du jour, résultat 0 |

Les scripts d'installation et de lancement sont dans `scripts/service/`
(`install-service.ps1`, `install-backup-task.ps1`, `install-roosync-watcher-task.ps1`,
et leurs lanceurs). Le chien de garde principal est un script d'exploitation local, non
versionné dans le fork.

## Journaux : où regarder

| Fichier | Contenu |
|---|---|
| `logs/nanoclaw.out.log` | Le journal de l'hôte : routage, réveils, livraisons (`Message delivered … platformMsgId=…`) |
| `logs/nanoclaw.err.log` | Les erreurs, dont les dix dernières lignes d'erreur d'un conteneur mort de lui-même |
| `logs/nanoclaw.out-<date>.log`, `nanoclaw.err-<date>.log` | Les archives de rotation (dix mégaoctets par fichier) |
| `logs/roosync-inbox-standalone.log` | Le guetteur de la boîte de réception |
| `logs/watchdog-tbxark.log`, `logs/backup.log` | Les tâches planifiées |

Le journal des conteneurs est éphémère : ils sont lancés avec `--rm`. Quand un agent
échoue *dans* le conteneur, on lit les bases de session
(`data/v2-sessions/<agent_group_id>/<session_id>/`), **en lecture seule** — jamais avec
un outil qui ouvre en lecture-écriture (voir les points de vigilance du chapitre 02).

Une rotation du journal de l'hôte remet ses compteurs à zéro : un total de livraisons
qui « chute » se lit après la date de première ligne du fichier courant.

## Dépannage (v2)

| Symptôme | Cause probable | Résolution |
|---|---|---|
| Le service est `Running`, mais le bot ne répond plus et aucun conteneur ne démarre | La passerelle de crédits est tombée | Relancer OneCLI (`up -d --no-build`), vérifier son endpoint de santé |
| `Message delivered` avec `platformMsgId=undefined` pour du texte | L'adaptateur de canal est mort au démarrage et les sorties sont jetées en silence (épisode du 21→25/07/2026) | Lire la ligne de démarrage de l'adaptateur dans le journal ; redémarrer l'hôte. Corrigé depuis (retry en arrière-plan et erreur levée) |
| Le conteneur sort avec le code 137 | Arrêt au plafond absolu | Bénin : l'hôte le fait renaître, tant que les livraisons continuent |
| `Agent halted: required MCP server(s) unreachable` au démarrage d'un conteneur | Un serveur MCP local ne répond pas au sondage de démarrage | Vérifier le bus MCP ; ne pas `docker stop` en rafale — depuis le 29/12/2026, un seul avis par incident |
| Une série de tâches ne tire plus | Un claim de traitement orphelin bloque la récurrence, ou l'expression cron est illisible | Lire `processing_ack` et la note de réparation de la série (`ncl tasks list`) ; corriger par `ncl tasks update` puis `resume` |
| `401` sur une API depuis un conteneur | La partition de crédits de cet agent n'est pas connectée | Reconnecter l'agent à son fournisseur par la passerelle |
| « The user doesn't want to take this action » | Étiquette d'un outil annulé, lue par le bot comme un refus de l'opérateur | Ce n'est pas un refus : répondre au bot pour lever la suspension |

## Ce que ce déploiement n'est pas

- **Il n'est pas l'installation « normale » de l'amont.** L'amont ne couvre Windows que
  par WSL2 ; cette installation est Windows natif. Les défauts qui n'existent que là
  (tube nommé, séparateur d'identifiant compatible NTFS, chemins) sont donc portés par
  le fork — voir la règle amont « core ou votre fork » dans
  [J1](J1-NanoClaw-Journal-Exploitation.md).
- **Il n'est plus v1.** La recette Compose ci-dessous décrit l'installation d'avant la
  réécriture.

## Annexe — recette v1 par Docker Compose (juin 2026)

> Texte d'origine de cette page, conservé pour la trace. Il décrit **v1** (un seul
> conteneur, Compose, `/opt/nanoclaw`), qui n'est plus ce qui tourne. Les commandes et
> noms de modèle (`glm-5.2`) sont ceux de l'époque ; les adresses sont celles qui
> étaient déjà publiées ici. Les seuls remaniements sont les niveaux de titre.

> **Backend LLM** : NanoClaw consomme le proxy **Claudish** (voir [`Vibe-Coding/Claudish/docs/Claudish-Proxy.md`](../Claudish/docs/Claudish-Proxy.md)), qui route vers 3 providers budgetés selon le tier — **pas** OpenRouter en direct. La configuration ci-dessous reflete cet agencement de production.

### Prérequis

| Outil | Version | Usage |
|-------|---------|-------|
| Docker | 20.10+ | Conteneurisation |
| Docker Compose | v2+ | Orchestration |
| curl | any | Tests API |

#### Tokens / acces requis

1. **Telegram Bot Token** : Créer via [@BotFather](https://t.me/BotFather) sur Telegram
2. **Acces Claudish** : `ANTHROPIC_BASE_URL` du proxy (ex. `https://models.myia.io`) + une clé d'auth (`ANTHROPIC_AUTH_TOKEN`). Claudish route ensuite vers le provider du tier demande — voir le guide Claudish pour les providers sous-jacents (GLM Coding Plan / vLLM Qwen / Anthropic natif).
3. **ASR Bearer Token** (optionnel) : Si `whisper-api.myia.io` requiert une authentification

### Installation

#### 1. Preparer le repertoire

Copiez les deux fichiers fournis dans [`configs/`](../configs/) vers le répertoire de déploiement. Selon les droits de `/opt`, les premières commandes demandent `sudo`.

```bash
# depuis la racine du dépôt
mkdir -p /opt/nanoclaw
cp MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/configs/docker-compose.nanoclaw.yml /opt/nanoclaw/
cp MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claw-Systems/configs/nanoclaw.env.example /opt/nanoclaw/nanoclaw.env
cd /opt/nanoclaw
```

#### 2. Configuration

Editer `nanoclaw.env`, le fichier que lit le service Compose, avec vos acces :

```env
# OBLIGATOIRE
TELEGRAM_BOT_TOKEN=123456:ABC-DEF...

# Backend LLM = Claudish (proxy Anthropic-compatible multi-providers)
ANTHROPIC_BASE_URL=https://models.myia.io
ANTHROPIC_AUTH_TOKEN=<claudish-token>
# Tier cible (Claudish remappe vers le provider budgete du tier) :
MODEL_NAME=glm-5.2

# OPTIONNEL
ASR_ENDPOINT=https://whisper-api.myia.io/v1/audio/transcriptions
SYSTEM_PROMPT=Tu es NanoClaw, un assistant autonome.
```

> **Note sur `MODEL_NAME`** : NanoClaw parle le wire Anthropic via Claudish. Envoyer un nom de modèle du tier voulu (`glm-5.2` = Sonnet-tier via GLM, `claude-opus-4-8` = Opus-tier Anthropic natif, `qwen3.6-35b-a3b` = Haiku-tier vLLM). Claudish gere la traduction vers le provider réel — NanoClaw n'a pas a connaitre GLM, vLLM ou Anthropic en direct. Voir la section « Connecter un bot » de `Claudish-Proxy.md`.

#### 3. Lancer le service

Le fichier Compose attend une image locale `nanoclaw:latest`. Ce dépôt ne fournit ni le code qui la construit, ni Dockerfile, ni commande `docker build`. L'origine de cette image n'est pas documentée ici : obtenez-la avec le projet NanoClaw que vous déployez, construisez-la sous le nom `nanoclaw:latest`, puis lancez le service.

```bash
# depuis /opt/nanoclaw
docker compose -f docker-compose.nanoclaw.yml up -d
```

#### 4. Vérifier le déploiement

```bash
# Health check
curl http://localhost:8080/health

# Logs
docker logs -f nanoclaw
```

#### 5. Tester via Telegram

Envoyer un message texte au bot Telegram. Vérifier dans les logs que :
1. Le message est recu
2. Le LLM repond
3. La réponse est envoyee sur Telegram

### Test de la transcription vocale

Envoyer un message vocal au bot. Le flux attendu :

```
[Telegram] Voice message received (duration: 5s, format: ogg)
[ASR] Transcribing via whisper-api.myia.io...
[ASR] Result: "Bonjour, quelle est la meteo a Paris ?"
[LLM] Processing: "Bonjour, quelle est la meteo a Paris ?"
[LLM] Response: "A Paris, il fait actuellement..."
[Telegram] Reply sent
```

Si la transcription echoue :
- Vérifier la connectivite vers `whisper-api.myia.io`
- Tester manuellement : `curl -X POST https://whisper-api.myia.io/v1/audio/transcriptions -F "file=@test.ogg" -F "model=large-v3-turbo"`

### Configuration avancee

#### Changer de tier / de modèle

Le tier se change en une ligne via `MODEL_NAME`, sans toucher au transport :

```env
# Sonnet-tier (GLM via Claudish) — defaut, bon rapport qualite/cout
MODEL_NAME=glm-5.2

# Haiku-tier (vLLM Qwen self-hoste) — leger, rapide
MODEL_NAME=qwen3.6-35b-a3b

# Opus-tier (Anthropic natif) — reflexion lourde
MODEL_NAME=claude-opus-4-8
```

#### Bypass Claudish (provider en direct)

En dev, on peut court-circuiter Claudish et pointer un provider compatible Anthropic en direct (ex. la couche de compat z.ai, même pattern que le module [06-Hermes-Deploy](06-Hermes-Deploy-s6-Overlay.md)) :

```env
ANTHROPIC_BASE_URL=https://api.z.ai/api/anthropic
ANTHROPIC_AUTH_TOKEN=<zai-api-key>
MODEL_NAME=glm-5.2
```

> En production, préférer Claudish : il ajoute le contrôle de concurrence, le never-hang (priorité #1), la conversion overload 529 + Retry-After, et l'observabilité (captures, surveillance trafic). Voir `Claudish-Proxy.md` §6.

#### Subdomain et HTTPS

Pour exposer NanoClaw via un sous-domaine :

```nginx
server {
    listen 443 ssl;
    server_name nanoclaw.myia.io;

    ssl_certificate /etc/letsencrypt/live/nanoclaw.myia.io/fullchain.pem;
    ssl_certificate_key /etc/letsencrypt/live/nanoclaw.myia.io/privkey.pem;

    # Authentification par bearer token
    location / {
        proxy_pass http://localhost:8080;
        proxy_set_header Authorization $http_authorization;
    }
}
```

#### Monitoring

```yaml
# Ajouter au docker-compose
services:
  nanoclaw:
    # ...
    environment:
      - LOG_LEVEL=info
    logging:
      driver: json-file
      options:
        max-size: "10m"
        max-file: "3"
```

### Troubleshooting

| Symptome | Cause probable | Resolution |
|----------|---------------|------------|
| Bot ne repond pas | Token Telegram invalide | Vérifier via BotFather |
| Erreur LLM 401 | Clé Claudish / `ANTHROPIC_AUTH_TOKEN` | Vérifier la clé + que `ANTHROPIC_BASE_URL` pointe le proxy |
| Erreur LLM 404 sur `/chat/completions` | NanoClaw envoie du wire OpenAI au lieu d'Anthropic | Claudish ne sert que le wire Anthropic — vérifier que NanoClaw utilise le transport Anthropic (voir `Claudish-Proxy.md` §5, lecon Hermes) |
| Slug modèle 404 (`glm-5-2`) | Tiret au lieu du point | Utiliser `glm-5.2` (point), pas `glm-5-2` |
| Timeout ASR | whisper-api down | `curl whisper-api.myia.io/health` |
| Container restart loop | `nanoclaw.env` manquant | Vérifier `docker logs nanoclaw` |

### Mise a jour

L'image `nanoclaw:latest` est locale : il n'y a rien à télécharger. Reconstruisez-la, puis relancez le service.

```bash
# depuis /opt/nanoclaw
docker compose -f docker-compose.nanoclaw.yml up -d
```
