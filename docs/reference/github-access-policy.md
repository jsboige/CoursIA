# Politique d'accès GitHub — comptes, Apps et quotas

> REFERENCE — vivante — dernière révision 2026-12-23

**Source :** #27124 (conception, arbitrage user 17/11) · parent #17315 (saturation du quota GraphQL, incident du 21/09).
**Statut :** PROPOSITION. Ce document conçoit la politique ; il n'accomplit aucun geste d'administration. Les points qui engagent le mainteneur sont listés en §6 et restent au registre des questions user jusqu'à tranchage.

## 1. État mesuré — les identités qui existent aujourd'hui

| Identité | Nature | Usage réel mesuré |
|---|---|---|
| `jsboige` | compte partagé | **toute l'écriture courante des workers** (PR, commentaires, push) — toutes les lanes, toutes les machines ; **exception mesurée** : reviews et fusions du coordinateur sous son identité propre `myia-ai-01`, et levées de réserves de bot par l'adjoint via l'App `coursia-lane-po-2025[bot]` (Q185) |
| comptes par machine (ex. `myia-po-2023`) | comptes distribués aux sièges | lecture/navigation locale ; écriture sur les dépôts où le siège a une identité propre ; recommandation registre en cours = rester sur `jsboige` pour CoursIA (option (a), plus courte) |
| GitHub Apps du dépôt | apps (dependabot, clusterManager-Myia, lane-bots tel `coursia-lane-po-2025[bot]`) | CI/workflows, bots reviewers, levées de réserves de bot (Q185) |

Le constat fondateur (#27124) : **on a les deux** — comptes par machine distribués **et** Apps désignées comme le « vrai bon geste » par le coordinateur. L'enjeu n'est pas d'empiler, mais de décider **qui utilise quoi, dans quel but, avec quelle conséquence sur le quota partagé**.

## 2. Coût d'appel par organe — le raisonnement de quota

Faits mesurés (source #17315, sauf mention) :

| Organe | Coût par appel | Surface |
|---|---|---|
| Gate de prévalidation (`check_adjoint_prevalidation.py`) | **3+ opérations** (`_pr_metadata` ×2 + `reviewThreads` paginé) | GraphQL → REST partiellement migré par #19966 ; `reviewThreads` reste GraphQL sans équivalent REST |
| Organe B.0 (`check_unaddressed_nits.py`) | reviews + comments + **threads inline paginés** (3e surface) | `reviewThreads` GraphQL sans équivalent REST (`scripts/check_unaddressed_nits.py:5141`) |
| Tapis rapide (`tapis_rapide.py`) | **13 appels** par tirage | REST (mesuré 17/11 16:22Z, affiché par l'organe) |
| Folds légers (`check_run_state.py`) | 1–2 appels par PR | REST |

**L'incident qui fait foi** (21/09) : une passe de 200 appels de gate a rendu **110 `rc=2` consécutifs** — organe injoignable une heure **pour toute la flotte**, PR #17206 perdue au passage. Et la mesure clé : ce jour-là, **469 dossiers produits pour 24 consommés** — c'est la **péremption** qui brûle le quota, pas le coût unitaire du gate. Deux correctifs déjà livrés réduisent le risque à la source : #19966 (gate 100 % REST côté `_pr_metadata`, threads batchés) et le passage au **dossier à la demande** (05/11) qui supprime la production en masse de dossiers.

Piège d'instrument (rappel #17315) : `gh api rate_limit` rendait 5000/5000 **au moment du rejet** — le compteur REST n'est jamais une preuve d'autorisation ; seul l'appel qui passe en est une. Les quotas GitHub Apps sont **par installation** et donc structurellement séparés de ceux des comptes (documenté GitHub) : c'est la propriété que la politique exploite ci-dessous.

## 3. L'arbre des usages (décision recommandée par branche)

| Usage | Aujourd'hui | **Cible recommandée** | Raison de quota |
|---|---|---|---|
| Lecture / navigation (tapis, folds, `gh issue view`) | compte du siège | **compte du siège** — inchangé | coût unitaire 1 appel REST ; 13 appels/tirage très en dessous du plafond ; aucune écriture → aucun risque d'attribution |
| Écriture courante (PR, commentaires, reviews, push) | **état observé** (13/12, 48 h) : 173 PR taguées sur 236 encore ouvertes sous `jsboige` | **identité du siège** — décision du mainteneur du 09/12 (#31403, règle 10 de `git-workflow.md`) : compte du siège s'il est sain, sinon App du siège ; exemption écrite `myia-ai-01:CoursIA-2` (§3.2) | le seau GraphQL de `jsboige` a été mesuré à sec le 13/12 entre 20:59Z et 21:59Z, lanes en `[DEGRADED]` ; la recommandation antérieure (« statu quo `jsboige` ») est caduque depuis la décision du 09/12 |
| **Passes de masse** (sweeps de PRs, census, audits 100+ issues) | `jsboige` partagé pour les lectures unitaires ; le **mode lecture** existe (§3.1) et alimente la couche de lecture partagée | **GitHub App lecture-seule dédiée** | la seule classe d'usage **mesurée** ayant tué le gate flotte-entière (110 `rc=2`) ; une App = quota installation **séparé** + permissions bornées lecture ; un second compte humain ajouterait une identité d'écriture à gouverner pour un usage qui n'écrit pas |
| CI / workflows | Apps bots existantes | **inchangé** | quotas par App déjà séparés ; rien à gagner à y toucher |
| Gates (B.0, prévalidation) | `jsboige` | **`jsboige` + plafond organisationnel** | le goulot mesuré = péremption (469/24), pas l'identité ; #19966 a réduit le coût unitaire, le dossier-à-la-demande a supprimé la production en masse ; changer d'identité ici déplacerait le problème sans le réduire |
| Attribution (qui a fait quoi) | tag `lane <machine:workspace>` (bodies/claims) | **inchangé + trailer de commit optionnel** (§5) | seul canal fiable sous login partagé |

### 3.1 Le mode lecture — une App par lane, portée par `gh_identity`

Le point d'entrée est **unique** : `scripts/ci/gh_identity.py`.

- `lecture_token()` — forge le jeton d'installation de l'App **de la lane** (le slug est dérivé du nom de la machine ; la clé privée vient du trousseau partagé, jamais d'un fichier versionné ni de l'environnement). Le jeton vit en mémoire : il n'est **jamais affiché** et **jamais écrit**. L'absence d'App est mémorisée — l'organe ne rouvre pas le coffre à chaque appel.
- `read_env()` — copie de l'environnement dans laquelle `GH_TOKEN` porte le jeton App : la forme qui convient à un sous-processus (un appel `gh` ponctuel).
- `lecture()` — contexte qui pose `GH_TOKEN` pendant un bloc et **restaure** l'environnement à la sortie : la forme qui convient à une séquence d'appels.

`scripts/coordination/gh_bulk.py` est la **couche de lecture partagée** : ses appels `gh` sortent désormais sous le jeton App quand il existe. C'est par elle que le tapis rapide et la couverture de visite consomment le seau d'installation.

**L'écriture n'est pas concernée.** La résolution du jeton d'écriture (`post_dossier.resolve_write_token()`) isole `jsboige` en **retirant** `GH_TOKEN` de l'environnement qu'elle construit : un jeton App ne peut donc pas se substituer à l'écriture par accident. C'est pourquoi le jeton App est posé **par appel** ou **par bloc**, jamais dans l'environnement global d'un processus qui écrit aussi.

**Le cas d'un organe qui écrit aussi** — `check_lane_claim.py` (#17437). Ses **dix** sites de lecture (fil d'issue en GraphQL et son repli REST, fichiers et état d'une PR, comptage de commentaires sur les deux transports, `owner/name` du dépôt, requête GraphQL, liste paginée des fichiers, activité d'une lane) passent `read_env()` ; ses **deux** sites d'écriture (`gh issue comment`, `gh api --method POST`) passent un `_write_env()` qui rend une copie de l'environnement et en **écarte** le jeton App s'il s'y trouvait. Le choix est fait site par site, et il est délibéré : une bascule globale donnerait un 403 au geste central de l'organe (poser son `[CLAIMED]`). Le contrat est tenu par un test qui énumère les appels `gh` sur l'**AST** du module — un site ajouté sans choisir son seau fait échouer la suite au lieu de retomber silencieusement dans le seau partagé — et les deux fonctions sont **muettes en cas de panne** de la couche de lecture : le quota se dégrade, jamais le verdict.

**Mesure** (24/11, `myia-ai-01`) : une passe de lecture faite à travers la couche partagée fait baisser **le compteur de l'App d'exactement une unité** (`core` 4998 → 4997) et laisse le seau `jsboige` inchangé par cette passe. La lecture est donc bien facturée à l'installation, et non au compte partagé.

**Le sweep B.0** (`check_unaddressed_nits --audit`, 22/12, #17437) est branché sur la même couche. Son chemin de lecture est **court et mesurable** : `gh_json` → `gh_app_failover.call` → (`gh_etag.conditional_get` | `gh` en sous-processus). Le seau y est déclaré **site par site**, comme dans `check_lane_claim` : le point d'entrée passe `env=gh_identity.read_env` — une **fabrique**, résolue à chaque tentative, pour que la bascule de quota du funnel reste visible au rejeu — et le funnel comme le transport **reçoivent** ce seau au lieu d'en choisir un (`gh_app_failover.call(env=…)`, `gh_etag.conditional_get(env=…)`). `check_run_state.py`, qui lit l'état des runs, est branché de la même façon. Le contrat est tenu par une énumération sur l'**AST** du chemin (`scripts/tests/test_check_unaddressed_nits_read_layer.py`) : chaque transport doit déclarer son seau, un contrôle positif en compte les sites exacts, et un **témoin rouge** vérifie qu'une lecture ajoutée hors couche est détectée.

**Mesure de la passe B.0** (22/12, `myia-ai-01:CoursIA-2`) : une passe `--audit` réelle fait baisser le compteur GraphQL de l'App de **2 points** (4876 → 4874) et laisse son compteur `core` intact — le seul appel `gh` de la passe est la requête GraphQL du `pr list`, les lectures REST suivantes sont servies par le cache ETag. Le jeton **porté** par ce sous-processus est l'App (`ghs_50…`) : l'instrumentation du `subprocess.run` de la passe relève **1 appel `gh`, 1 jeton, celui de l'App**. Le seau `jsboige` n'est pas consommé par la passe — mais il **bouge tout seul** (temoin : −2 à −3 points GraphQL par 40 s sans qu'aucune passe ne tourne, activité ambiante de la flotte) ; l'imputation est donc portée par la preuve du jeton, pas par le seul compteur.

**Limite connue** : un jeton d'installation ne peut pas appeler `/user` (GitHub répond `Resource not accessible by integration`). Un organe qui a besoin de l'identité du porteur **ne doit pas** tourner en mode lecture.

### 3.2 L'identité par défaut d'une lane — `scripts/ci/gh_seat_config.py`

`gh_identity` épingle le compte du siège **organe par organe**. Les appels `gh` tapés à la main, `gh pr create` et le `git push` (assistant d'identification `gh auth git-credential`) suivent eux le **compte actif** du trousseau, état global de la machine : sans geste, ils sortent sous `jsboige`.

| Siège (mesure du 13/12) | Geste | Effet |
|---|---|---|
| compte public sain : `myia-ai-01`, `myia-po-2023`, `MyIA-Web1` | `gh_seat_config.py setup --workspace-settings .claude/settings.local.json --apply` | dossier `GH_CONFIG_DIR` propre à la lane (`~/.config/coursia-gh/<workspace>`), compte actif = compte du siège ; `env.GH_CONFIG_DIR` posé dans les réglages locaux de la lane. **Tous** les appels de la session sortent sous le compte du siège, sans toucher au compte actif de la machine ni écrire de secret (le jeton reste dans le trousseau du système) |
| compte collaborateur invisible publiquement (404 anonyme) : `myia-po-2024`, `myia-po-2025`, `myia-po-2026` ; pas de compte visible : `myia-po-2027`, `myia-po-2028` | `gh_seat_config.py setup … --apply` puis `gh_seat_config.py run -- gh …` | **défaut fail-closed** : le dossier de siège est installé **sans aucun hôte déclaré** et `env.GH_CONFIG_DIR` y pointe ; un `gh` simple **échoue bruyamment** (rc 4) au lieu de sortir sous `jsboige` ; seul `run -- gh …` sort sous l'App du siège (`coursia-lane-<siège>[bot]`, seau d'installation séparé), jeton forgé par `gh_identity.lecture_token`, posé dans l'environnement de l'enfant seul. Le `git push` suit le même chemin : `gh_seat_config.py run -- git push …` |

`setup` mesure avant d'écrire : login attendu, seau GraphQL d'au moins 5 000 points (un compte bridé au tarif anonyme est refusé et renvoyé vers `run`), droit de push sur le dépôt. `gh_seat_config.py check` dit sous quel compte sort la session courante et rend un **code non nul** dès qu'une fuite est constatée (sortie sous le login partagé, sortie sous un compte qui n'est pas celui du siège, siège non configuré dans la session).

**La forme du fail-closed est mesurée, pas supposée** (#32062, 14/12). Trois variantes, même commande `gh api user --jq .login` :

| Dossier de siège | Sortie mesurée |
|---|---|
| aucun `hosts.yml` | `gh` refuse : « To get started with GitHub CLI, please run: gh auth login », **rc=4** |
| `hosts.yml` avec `users: {}` | **rc=0, sortie sous `jsboige`** |
| `hosts.yml` avec un utilisateur déclaré sans jeton | **rc=0, sortie sous `jsboige`** |

Dès que le `hosts.yml` du dossier de siège **déclare** `github.com`, `gh` va chercher le jeton dans le trousseau du système et la session sort sous le compte partagé — même avec `users: {}`. Le seul état fail-closed est donc un dossier **sans** bloc hôte : `gh_seat_config.py` retire le `hosts.yml` (y compris un reste d'une installation précédente) et décrit l'état du siège dans un descripteur `seat.json`.

**Le chemin nommé vers un compte de la machine** reste possible, jamais par défaut : `gh_seat_config.py run --as-account jsboige -- gh …`. Le jeton de ce compte est lu dans le trousseau de la machine et posé dans l'environnement de l'enfant seul ; il n'est jamais affiché ni écrit. C'est le chemin documenté des gestes rares qui doivent passer par le login partagé (levée de réserve sous login partagé, règle B.0).

Exemption maintenue : `myia-ai-01:CoursIA-2` (décision #19308, table `EXEMPT_LANES` de `scripts/ci/check_lane_pr_identity.py`). Le coordinateur `myia-ai-01:CoursIA` sort sous `myia-ai-01` pour ses lectures, reviews et fusions, mais ouvre ses rares PR sous `GH_TOKEN=$(gh auth token -u jsboige)` : GitHub interdit à un compte d'approuver sa propre PR.

## 4. Qui révoque quoi

| Identité | Qui révoque | Temps mesurable | Portée de la révocation |
|---|---|---|---|
| Compte du siège (token local) | mainteneur, sur le siège | **minutes** (retrait du token local — confinement du siège, **pas** une révocation : voir ci-dessous) | 1 siège |
| GitHub App (passe de masse) | owner du dépôt, Settings > Developer settings | **minutes** | l'usage entier de l'App, sans toucher aucun siège |
| `jsboige` partagé | mainteneur, GitHub | **heures** (rotation + re-provision des N sièges, gel des merges pendant l'opération) | **toute la flotte** — dernier recours uniquement |

**Retrait local ≠ révocation ≠ vérification.** Sortir le jeton du poste est un **confinement** : ce siège cesse de le servir, mais le jeton **reste valide chez GitHub** — toute copie déjà exfiltrée resterait utilisable. La **révocation côté émetteur** (rotation ou suppression du jeton sur GitHub) est la seule qui invalide toutes les copies ; pour un compte de siège, elle se fait **en sus** du retrait local, sans toucher les autres sièges. La **vérification** qu'un retrait est effectif passe par un appel authentifié qui doit **échouer** (§2 : l'appel qui passe fait foi) — sans jamais publier de valeur de jeton pour la vérifier.

**Corollaire de coût de révocation :** les pouvoirs étendus (admin du dépôt, accès aux secrets, force-push) ne vivent **jamais** sur le compte partagé — une révocation flotte-entière est le scénario le plus cher, il ne doit exister que pour l'identité la moins dangereuse (écriture courante sous protection de branche, déjà `allow_force_pushes: false`).

## 5. Attribution — la signature `machine:workspace`

Sous login partagé, l'attribution ne peut pas venir du compte GitHub : elle vient des **marqueurs de lane**.

- **Canal existant et obligatoire** : le tag `Grain: <TIER>/<GENRE> — lane <machine:workspace> — prev: …` en première ligne de tout `[CLAIMED]` et de tout body de PR ([variation-protocol.md](../../.claude/rules/variation-protocol.md)), et la clause `lane <machine:workspace>` des marqueurs de claim ([lane-claim-protocol.md](../../.claude/rules/lane-claim-protocol.md)). **Ce document les désigne comme le canal d'attribution canonique de la flotte.**
- **Option proposée (à trancher, §6)** : trailer git `Lane: <machine:workspace>` dans chaque commit, posé par hook — rend l'attribution lisible dans `git log` sans ouvrir les bodies. Changement normatif (nouvelle obligation) → PR de gouvernance + sign-off user si GO.

## 6. Points à trancher par le mainteneur

1. **App lecture-seule pour les passes de masse** : GO / NO-GO. Si GO, issue fille = création de l'App + branchement des sweeps existants (`check_unaddressed_nits.py --audit`, census) sur son token via le trousseau partagé. — **GO technique posé par le coordinateur** (dispatch du 24/11) : les Apps par lane existent déjà (`coursia-lane-<lane>`) et le mode lecture est en service (§3.1) ; le basculement des derniers organes reste à faire, et reste réversible — il suffit de ne pas installer le jeton App.
2. **Trailer `Lane:` dans les commits** : GO / NO-GO (normatif → sign-off).
3. **Écriture courante** : ce document recommande le statu quo (`jsboige`) — valide ou infirmé en une ligne, ce qui clôt aussi l'entrée (a)/(b) ouverte au registre.

## 7. Plan de migration mesuré

| Phase | Contenu | Prérequis | Ce qui change concrètement |
|---|---|---|---|
| P0 | **ce document** | — | rien : la politique est écrite, les arbitrages sont posés |
| P1 | App lecture-seule (passe de masse) | GO §6.1 — **posé** (dispatch du 24/11) | **en cours** : le mode lecture existe (`gh_identity`, §3.1) ; **branchés** — la couche de lecture partagée (`gh_bulk`, qui porte le tapis rapide et la couverture de visite), le tirage central (`belt_queues`), l'organe « approuvée sans dossier » (`approved_without_dossier`), `check_lane_claim` (lectures seules, écritures sur le compte — §3.1) et, depuis le 22/12, **le sweep B.0** (`check_unaddressed_nits --audit`, avec `check_run_state` sur le même chemin — §3.1). Objectif inchangé : les sweeps basculent sur un quota installation séparé ; `jsboige` ne paie plus les fan-out |
| P2 | trailer `Lane:` | GO §6.2 | hook commit-msg + une ligne au §E du CLAUDE.md (PR gouvernance) |
| — | **Ce qui reste sur `jsboige`** : toute l'écriture courante des workers et les gates par PR (le coordinateur review et fusionne sous `myia-ai-01`, §1) | — | inchangé — mesuré non-goulot après #19966 et le dossier-à-la-demande |

Aucun secret ne transite par ce document ni par ses issues filles : toute identité de service vit dans le trousseau partagé (`MyIA-Keys`) ou dans une App, jamais dans un fichier versionné ([secrets-hygiene.md](../../.claude/rules/secrets-hygiene.md)).

## Voir aussi

- #17315 — le parent : saturation GraphQL, tableau des coûts fichier:ligne, census des dossiers
- #19966 — correctif de coût livré (gate 100 % REST côté `_pr_metadata`, threads batchés)
- [lane-claim-protocol.md](../../.claude/rules/lane-claim-protocol.md) — la prémisse « une lane = un agent actif » que la révocation §4 préserve
- [secrets-hygiene.md](../../.claude/rules/secrets-hygiene.md) — trousseau partagé, jamais de fichier versionné
