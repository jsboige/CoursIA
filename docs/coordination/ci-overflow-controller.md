# Controleur de debordement CI (phase B) — `CI_OVERFLOW_LOCAL`

> REFERENCE — vivante — dernière révision 2026-12-24

Volet 1 de [#22937](https://github.com/jsboige/CoursIA/issues/22937) : la **phase B** de la repartition hebergee / local.

## Ce que la variable decide

La **phase A** ([#22921](https://github.com/jsboige/CoursIA/pull/22921)) a pose la **forme hybride** des workflows de garde : une seule variable de depot, `CI_OVERFLOW_LOCAL`, decide si un job part sur le parc local (legende Linux) ou sur l'offre GitHub-hosted.

```yaml
runs-on: ${{ (github.event.pull_request.head.repo.full_name == github.repository && vars.CI_OVERFLOW_LOCAL == 'true') && fromJSON('["self-hosted","coursia-ephemeral","coursia-linux"]') || 'ubuntu-latest' }}
```

- variable a `true` -> PR meme-depot : jambe **locale** ;
- variable absente ou a `false` -> **GitHub-hosted** ;
- les forks, le `workflow_dispatch` et les crons restent heberges (la garde est liee a l'evenement `pull_request`).

La phase A est **manuelle** (un operateur pose la variable). La phase B, decrite ici, la **pilote**.

## La regle de decision

| etat mesure | decision |
|---|---|
| offre hebergee **saturee** (au moins `--saturation-jobs` jobs `ubuntu-latest` en file depuis plus de `--saturation-minutes`) **et** parc local libre (au moins `--min-free-slots` slots en ligne **et libres**) | variable a `true` |
| **charge rendue de la cohorte dans la marge hebergee** : l'offre hebergee n'attend pas, la marge (`--hosted-cap` moins les jobs heberges en file et en cours) est strictement positive, et la charge que la **cohorte** rend tient dans cette marge -- confirmee sur une **seconde** lecture | variable a `false` |
| parc local **lui-meme affame** (des jobs `coursia-linux` attendent) | variable a `false` (on rend la main a l'heberge) |
| **cohorte non etablie** (liste derivee du depot vide ou illisible) | **UNREADABLE** (aucune ecriture) |
| sinon (1 ou 2 jobs ages : bande morte) | **HOLD** (rien n'est ecrit) |

### La liberation mesure la COHORTE dans la MARGE hebergee (#22937 vague 3)

La liberation rend la **cohorte** a l'offre hebergee : les jobs dont le workflow lit
`vars.CI_OVERFLOW_LOCAL`, et eux seuls. Deux grandeurs, une comparaison :

1. **charge rendue** : les jobs **en file et en cours** sur le parc local dont le run
   appartient a un workflow de la cohorte (le chemin du workflow est deja dans la
   reponse des runs : le filtre ne coute aucun appel de plus) ;
2. **marge hebergee** : le plafond de l'offre (`--hosted-cap`, 20 ; mesure : 19 jobs
   heberges en concurrence au pic du 2026-10-16) moins les jobs heberges **en file et
   en cours** ;
3. **liberation** quand la charge rendue **confirmee** est **au plus egale** a la
   marge -- c'est-a-dire quand les **deux** lectures de la charge rendue tiennent dans
   la marge. C'est la lecture la plus haute qui decide, jamais la plus basse.

Les jobs **statiques** du parc n'entrent dans **aucun** des deux cotes : ils portent le
meme jeu de labels que la cohorte (`[self-hosted, coursia-ephemeral, coursia-linux]`)
mais leur workflow ne lit pas la variable, et ils ne reviendront jamais sur l'offre
hebergee. Les compter comme charge rendue etait le defaut de la vague 2 : des trois
jobs statiques en cours -- le regime normal d'une journee de PRs -- la liberation
n'avait plus jamais lieu, la variable restait a `true` et la cohorte tournait en local
meme quand l'heberge etait vide. Le pendule de la version precedente etait devenu un
**verrou** (review du coordinateur, 28/10 : les workflows qui lisent
`CI_OVERFLOW_LOCAL` gardent un `runs-on` statique sur le pool local).

#### D'ou vient la liste de la cohorte

Elle est **derivee du depot a chaque passage** (`derive_cohort_workflows`) : un fichier
de `.github/workflows/` est de la cohorte quand son contenu lit
`vars.CI_OVERFLOW_LOCAL` -- la forme que
`scripts/ci/check_self_hosted_runner_policy.py` enumere
(`HYBRID_RUNS_ON_OVERFLOW_GUARD`). Rien n'est recopie : un workflow qui rejoint la
forme hybride entre dans le calcul, un workflow qui la quitte en sort.

Le marqueur porte le prefixe `vars.` a dessein : le simple nom de la variable apparait
aussi dans la prose, et ranger son propre workflow dans la cohorte compterait un job
**statique** du parc comme charge rendue. Les lignes entierement commentaires sont
retirees avant la recherche, pour la meme raison : un en-tete qui cite la forme exacte
(`vars.CI_OVERFLOW_LOCAL`) ne fait pas du workflow un membre de la cohorte. Le job de
ce workflow, dont le `runs-on` est statique sur le pool des waiters
(`[self-hosted, coursia-waiter]` depuis le 2026-11-23), n'est donc jamais dans
la cohorte qu'il mesure -- verifie sur le depot : les workflows derives excluent le
controleur lui-meme, qui cite la variable sans la lire.

Une liste **vide** ou **illisible** (repertoire absent, fichier non lisible) n'est pas
« une cohorte qui ne rend rien » : c'est une mesure **illisible**, et le verdict est
`UNREADABLE`, jamais une liberation. Le `sparse-checkout` du workflow garde donc
`.github/workflows` : sans ces fichiers, la liste serait vide a chaque passage.

#### La lecture locale est CIBLEE (vague 4)

La question que pose la lecture locale est « le parc local est-il **affame** ? ». Elle ne
peut repondre que sur les runs qui **peuvent** porter un job `coursia-linux`. La lire
sans cibler la consomme sur des runs qui n'en portent pas : sous saturation de l'offre
hebergee, les runs anciens de la file sont presque tous des runs qui attendent
`ubuntu-latest`, et ils mangeaient seuls le budget de 120 lectures -- la lecture se
tronquait avant d'etablir quoi que ce soit, et la soupape se fermait exactement dans le
regime ou elle devait s'ouvrir (mesure du coordinateur, 2026-10-28 16:55Z, run
40730110344 : `129 job(s) heberge(s) en file`, `16 slot(s) local(aux) libre(s)`, et
lecture locale TRONQUEE).

Le ciblage se fait par `run.path`, le chemin du workflow porte par la reponse des runs :
un run dont le workflow ne peut pas porter un job local est **ecarte sans lecture**, et
son exclusion ne retire rien a la mesure. La liste des workflows concernes est **derivee
du depot a chaque passage** (`derive_local_capable_workflows`), jamais recopiee :

- les workflows **statiquement locaux** -- un `runs-on` qui porte le label du parc local ;
  c'est l'organe de politique des runners (`local_capable_workflows`) qui possede cette
  connaissance, le controleur ne la reecrit pas ;
- la **cohorte hybride**, deja derivee par le marqueur ;
- les **appelants** de workflows reutilisables : le `run.path` d'un run designe le
  workflow **appelant**, donc un appelant d'un workflow local est concerne lui aussi.

Un `runs-on` dynamique **non audite** est traite comme **capable** : une expression qu'on
ne sait pas lire peut atterrir n'importe ou, et l'ignorer cacherait une affamescence.
Un run dont le `path` est **absent** est de meme lu, et compte a part. Seule la
**lecture du fichier** peut faire echouer la derivation -- une liste **vide** ou
**illisible** rend alors `UNREADABLE` : « le parc local n'est pas affame » ne peut pas
etre affirme, donc le controleur ne peut pas enclencher.

#### La confirmation

Une seule lecture peut tomber sur un instant vide (le parc vient de finir un lot) : la
charge rendue est relue **par la meme methode**, espacee de `--confirm-seconds` (30 s).
Une confirmation absente, illisible ou tronquee bloque la liberation (fail-CLOSED).

#### Pourquoi la seule lecture « l'offre hebergee n'attend pas » ne suffit pas

Pendant que la cohorte tourne en local, l'offre hebergee ne porte **que** les jobs
hors debordement (CodeQL en setup par defaut, Lean CI, les advisories de starvation).
Elle parait donc **allegee**, meme quand la charge de la cohorte est enorme. Liberer
sur cette seule lecture rend la cohorte entiere a une offre qui s'etouffe derriere,
et le dwell de 90 min interdit ensuite de revenir a `true` : **on rejoue la nuit du
27/10** (reserve du coordinateur, 28/10). La lecture de l'offre ne suffit donc pas :
il faut celle de la charge rendue, qui est la seule a la borner.

C'est aussi pour cela que la premiere version (file hebergee **videe**) etait
inatteignable : le depot porte toujours des jobs heberges hors debordement, donc la
variable ne pouvait plus jamais revenir a `false` une fois posee -- le controleur
etait un **commutateur a sens unique**.

#### Le dwell : oppose a la liberation, deroge pour la re-absorption

Un **dwell** de `--dwell-minutes` (90 par defaut) interdit deux bascules rapprochees :
une variable qui oscille est pire qu'une variable stable. Le dwell est **coherent
avec la cadence** : il la depasse (90 > 60 min), sinon il ne peut jamais opposer quoi
que ce soit -- deux passages consecutifs d'un cron horaire sont toujours a plus de
60 min, et un dwell de 30 min etait donc inerte (point Hermes du 2026-10-27, 12:53Z).

La **liberation** n'echappe jamais au dwell : c'est elle qui fait revenir la cohorte,
donc c'est elle qui doit rester freinee.

La **re-absorption** (offre hebergee -> parc local) y echappe quand le backlog
heberge est **dur** : le plus ancien job attend depuis plus de `--panic-minutes`
(30 min par defaut). La nuit du 27/10, la liberation a rendu la cohorte a une offre
qui s'etouffee ensuite, et le dwell de 90 min a interdit de revenir a `true` : la
file a starve pendant toute la fenetre. Attendre 90 min devant une starvation
etablie prolonge la panne.

Cet echappement ne peut pas creer d'oscillation : il exige un backlog **dur** (le
plus ancien job attend), ce qui est **incompatible** avec la premise de liberation
(« l'offre hebergee n'attend pas ») -- les deux ne peuvent pas etre vraies a la meme
lecture.

L'organe est **fail-CLOSED** : une mesure illisible (listing incomplet, inventaire des runners inaccessible, liste de la cohorte vide ou illisible) ne produit **aucune** ecriture.

Une lecture **tronquee** (budget de lecture atteint) n'est pas une mesure illisible : c'est une mesure **partielle**, dont les comptes sont des bornes **inferieures**. La regle appliquee est **directionnelle** -- une borne inferieure etablit une affirmation **positive** (« au moins N jobs ages ») mais **n'etablit aucune affirmation negative** (« aucun job en file », « le parc local n'est pas affame », « la charge rendue tient dans la marge ») :

| lecture tronquee | conclusion bloquee | conclusion conservee |
|---|---|---|
| offre hebergee | « l'offre hebergee **n'attend pas** » -> pas de bascule vers `false` · une **marge** tiree d'un compte en cours borne -> pas de bascule vers `false` | « l'offre hebergee est **saturee** » -> la bascule vers `true` reste possible |
| parc local | « le parc local **n'est pas affame** » -> pas de bascule vers `true` | « le parc local **est affame** » -> la bascule vers `false` reste possible |
| charge rendue de la cohorte | « la charge rendue **tient dans la marge** » -> pas de bascule vers `false` | aucune : cette mesure ne sert qu'a liberer |

### La lecture **partielle par echec** (et non par budget) -- meme regle directionnelle

Une lecture peut avoir **ECHEC** (listing ou appel en echec) sans avoir consomme son budget. Elle porte alors les memes **bornes inferieures** que la troncature : les jobs lus restent comptes, mais la lecture n'a pas vu tout.

Avant le 2026-12-19, l'organe rendait `UNREADABLE` des que la lecture hebergee echouait, et le verdict `UNREADABLE` ne bascule **jamais**. Consequence mesuree : pendant l'inondation CI du 2026-12-18 (396 runs en file, 331 sur des tetes de PR courantes), le passage de 22:58Z a rendu `UNREADABLE` -- et la variable `CI_OVERFLOW_LOCAL` est restee a `false` de 21:29Z a 00:32Z, pendant que la file debordait et que l'API runners montrait des slots locaux libres.

Le correctif aligne l'echec sur la troncature : l'echantillon hebergee porte `partial=True` quand des jobs ont ete lus malgre l'echec, et la decision applique la **meme** regle directionnelle :

- l'**ABSORPTION** (bascule vers `true`) a des premises **toutes positives** -- « au moins N jobs affames de plus de X min », « K slots de cohorte en ligne et inoccupes, mesures par l'API runners » : elle se rend sur une lecture partielle ;
- la **LIBERATION** (bascule vers `false`) exige une affirmation **negative** -- « l'offre hebergee n'attend pas » : elle reste bloquee sur une lecture partielle (fail-CLOSED) ;
- une lecture **hebergee** echouee **sans aucun job lu** reste `UNREADABLE` : il n'y a pas de borne inferieure a invoquer.

Le rapport nomme la cause : le motif de la lecture partielle dit explicitement que les compteurs lus sont des bornes inferieures.

Mesure du 2026-10-27 sur la file reelle, avant correction : lecture hebergee complete (`budget_unread = 0`) mais lecture **locale tronquee a 15 runs**, ages de 15 a 20 min -- donc **au-dessus** du seuil de 15 min, donc desertes par une lecture complete. Le compte `starved = 0` etait alors une **borne inferieure** : « le parc local n'est pas affame » n'etait pas etabli, et la garde de securite s'ouvrait en faux. Le budget local a ete aligne sur le budget hebergee (40 -> 120) pour que la lecture locale soit complete dans le regime nominal : a 40, le parc local (44 a 55 runs eligibles mesures) etait a la limite exacte du plafond, donc la troncature etait une loterie.

## Usage

```bash
# verdict seul (defaut : dry-run, aucune ecriture)
python scripts/ci/ci_overflow_controller.py --repo jsboige/CoursIA --json

# application effective (le jeton d'ecriture est obligatoire)
ACTIONS_VARIABLES_PAT=... python scripts/ci/ci_overflow_controller.py \
  --repo jsboige/CoursIA --apply --json
```

Codes de retour : `0` nominal (HOLD ou bascule), `1` mesure illisible ou **etat de la variable illisible** (`UNREADABLE`), `2` refus (`REFUSED` : jeton de mesure absent, ou ecriture refusee par le depot).

### Les seuils de la liberation

| option | defaut | role |
|---|---|---|
| `--hosted-cap` | 20 | plafond de concurrence de l'offre hebergee (mesure : 19 jobs en concurrence au pic du 2026-10-16). La **marge** est ce plafond moins les jobs heberges en file et en cours ; la liberation exige que la charge rendue de la cohorte tienne dans cette marge |
| `--confirm-seconds` | 30 | pause avant la **seconde** lecture de la charge rendue de la cohorte, qui la confirme |
| `--panic-minutes` | 30 | age du plus ancien job heberge au-dela duquel le backlog est **dur** : la re-absorption n'est alors plus differee par le dwell |

## Jeton d'inventaire du parc (`RUNNERS_READ_PAT`)

`github.token` **ne porte pas** le droit de lire `/actions/runners` : aucune portee de `permissions:` ne le donne (la lecture d'inventaire exige un jeton d'administration). Le workflow expose donc `RUNNERS_READ_PAT` a cote de `GH_TOKEN`, **exactement la forme des six workflows freres** (`linux-runner-starvation-advisory.yml:107-109`, `coursia-waiter-starvation-advisory.yml:89`, `runner-starvation-advisory.yml:115`, `runner-coresidence-advisory.yml:97`, `quarto-pages-deploy.yml:149`) : secret de depot **read-only** (`Administration:read`, incapable de minter un registration-token, par design). L'organe accepte un jeton dedie via `--runners-token-env` (defaut `RUNNERS_READ_PAT`).

Cet usage est un **troisieme canal**, distinct des deux autres : il ne mesure ni la file ni la variable, il ne porte aucun droit d'ecriture.

En **local**, l'operateur n'a rien a poser : le jeton `jsboige` a le droit sur l'inventaire, et l'organe retombe sur le jeton courant quand aucun jeton dedie n'est present. **Secret absent** : le verdict vaut `UNREADABLE` et la raison nomme « jeton d'inventaire des runners absent (RUNNERS_READ_PAT) » -- jamais un `OK` par defaut (test `test_cli_sans_jeton_d_inventaire_sort_unreadable_nomme`).

### Jeton dedie REJETE : un repli DECLARE (canal de l'inventaire)

Un secret d'inventaire **perime** est **REJETE** par l'API (`gh: Bad credentials (HTTP 401)`) -- et l'echec etait muet pour l'organe : il rendait `UNREADABLE`, n'ecrivait rien, et laissait `CI_OVERFLOW_LOCAL` figee. Mesure du 2026-12-01 : la variable etait figee a `true` depuis 06:29:35Z (le `RUNNERS_READ_PAT`, pose le 2026-09-02, est perime) alors que la sonde **locale** rendait deja `SWITCH_FALSE` -- le parc local etait lui-meme affame (108 jobs `coursia-linux` en file), et les jobs qui demandent ce label restaient en file.

Depuis le correctif du 2026-12-03, un jeton dedie **rejete** ne se traite plus comme un jeton **absent** : il retombe sur le jeton de **MESURE** -- exactement comme le cas deja documente de l'operateur en local, qui n'a rien a poser. La mesure reste un fait mesure, mais elle est **portee par un autre jeton** : le repli est donc **DECLARE** dans le rapport (`local.inventory_fallback`), avec la cause du rejet. Si les **deux** jetons sont rejetes, le verdict reste `UNREADABLE` et la raison nomme les **deux** echecs (fail-CLOSED, jamais un `OK` par defaut).

Ce repli ne touche **que** le canal de l'**inventaire**. La doctrine « aucun repli » du canal d'**ecriture** reste inchangee : un jeton sans le droit d'ecrire n'est pas un jeton de secours.

Temoins (`scripts/tests/test_ci_overflow_controller.py`) : `test_un_jeton_dedie_rejete_retombe_sur_le_jeton_de_mesure` · `test_un_jeton_dedie_accepte_ne_declare_aucun_repli` (la declaration est liee au rejet, pas toujours presente) · `test_un_jeton_dedie_ET_le_jeton_de_mesure_rejetes_nomment_les_deux_causes` · `test_le_temoin_meurt_avec_la_regle` (falsification) · `test_le_rapport_json_expose_le_repli`.

## Qui ecrit — arbitrage (a) du user (c.6441695482, 27/10)

**Le workflow automatise ecrit la variable.** Option (a) de l'arbitrage user du 2026-10-27 : le secret `ACTIONS_VARIABLES_PAT` existe dans Actions (pose le 2026-10-27T17:05:48Z) et porte le droit fin `Variables: read-write` sur `jsboige/CoursIA` **seul** (expiration **2027-10-27**, valeur regeneree le 2026-10-27T17:24:12Z ; la date 2027-01-25 citee precedemment etait anterieure a la regeneration). Cette expiration n'est **pas exposee par l'API Actions** sur ce depot — `expiration_timestamp` y vaut `null` pour les trois secrets du depot — : elle est tenue par le coordinateur, qui en assure le renouvellement. Il est expose **au seul pas qui ecrit la variable** : ni le checkout ni le `setup-python` ne le voient.

Les portees du job restent `actions: read` + `contents: read` : la portee `variables` **n'existe pas** dans la liste des portees admises sous `permissions:` (reference de syntaxe des workflows GitHub : actions, attestations, checks, contents, deployments, discussions, id-token, issues, packages, pages, pull-requests, security-events, statuses). Une cle hors liste rend le fichier entier invalide : la porter ici aurait suffi a empecher le workflow de demarrer. C'est donc un **PAT** qu'il faut, pas une portee.

### Deux canaux, jamais le meme

| canal | variable | droit | sert a |
|---|---|---|---|
| mesure | `GH_TOKEN` (= `github.token` dans le workflow) | `actions: read` | files de jobs, liste des runs |
| **ecriture** | `ACTIONS_VARIABLES_PAT` | `Variables: read-write` | lire et ecrire la variable de depot |
| inventaire | `RUNNERS_READ_PAT` | `Administration: read` | `/actions/runners` |

**Aucun repli.** Si le secret d'ecriture est absent ou vide, le controleur **rend son verdict, n'ecrit rien**, et le resume du job **nomme la cause** (ligne `DEGRADE:`). Il ne se rabat jamais sur le jeton de mesure : un jeton sans le droit n'est pas un jeton de secours, c'est une faute d'outillage. Idem si l'etat de la variable est illisible (ni l'etat courant ni le dwell ne sont verifiables) : le verdict est rendu, l'ecriture est refusee, la cause est nommee (tests `test_secret_absent_verdict_seul_et_aucune_ecriture`, `test_etat_inconnu_bloque_l_ecriture_meme_avec_le_secret_present`).

Le verdict est **toujours** rendu dans ces deux cas : c'est la difference entre un mode degrade **visible** et une panne muette. Le resume du job porte le verdict, la raison, l'etat des deux lectures et les degrades nommes ; le workflow emet une annotation `::warning::` des que le resume contient une ligne `DEGRADE:`.

### La bascule en local

La meme voie, pour l'operateur qui veut agir hors du workflow -- le jeton d'ecriture est pose par commande :

```bash
ACTIONS_VARIABLES_PAT=$(gh auth token --user jsboige) \
  python scripts/ci/ci_overflow_controller.py --repo jsboige/CoursIA --apply --json
```

### Ou cette commande tourne (point 2 de la review ai-01 du 2026-10-27)

Sur le **siege du coordinateur, `D:\CoursIA\.tmp\wt-merge-ready`** : un worktree detache, ramene sur `origin/main` avant chaque tour. Le checkout interactif `D:\CoursIA` est souvent sur une branche de travail et ne doit pas executer un organe de branche. Le siege est un scratch : il vit sous le clone principal, pas a la racine du disque (le 24/12, #34120 ; l'ancien chemin `D:\CoursIA-wt-merge-ready` n'est plus vise par defaut).

Le porteur est **la tache planifiee qui porte deja `merge_ready`** : `CoursIA\merge_ready`, toutes les 20 minutes (mesure du 2026-10-27 : tics a `:16`, `:36`, `:56`), lanceur masque `%LOCALAPPDATA%\CoursIA\merge_ready\run_hidden.vbs`, journal `%LOCALAPPDATA%\CoursIA\merge_ready\logs\merge_ready_AAAAMMJJ.log`. Forme PowerShell pour ce siege Windows, la variable ne vivant que le temps de la commande :

```powershell
$env:ACTIONS_VARIABLES_PAT = (gh auth token --user jsboige)
python D:\CoursIA\.tmp\wt-merge-ready\scripts\ci\ci_overflow_controller.py --repo jsboige/CoursIA --apply --json
Remove-Item Env:\ACTIONS_VARIABLES_PAT
```

Le cablage n'est **pas pose dans cette PR** : `scripts/coordination/install_merge_ready_task.py` ne lance aujourd'hui que `merge_ready.py --apply` (sa fonction `task_command`). Attacher la bascule a ce tour est l'ajout d'une commande dans son mode `--run` ; c'est un droit d'ecriture, donc une decision du coordinateur, pas une evidence a prendre dans une PR de controleur.

Ce qui est automatise et public : la **mesure** (file hebergee, inventaire du parc local, etat de la variable), la **decision** (HOLD / `true` / `false`) et l'**ecriture**. Ce qui reste humain et trace : le choix de poser le secret, son perimetre et son expiration.

Le job planifie rend son verdict dans le resume de chaque passage (horaire, minute 31) ; une bascule non effectuee **apparait** dans ce resume, elle n'est jamais silencieuse.

## Mesure de reference (2026-10-27T13:31Z, `origin/main`)

```json
{
  "verdict": "HOLD",
  "reason": "deja a true -- offre hebergee saturee (134 job(s) en file depuis plus de 15 min, plus ancien 74 min) et parc local libre (26 slot(s)) -- le local absorbe",
  "current": "true",
  "written": false,
  "mode": "dry-run",
  "hosted": {"queued": 136, "old": 134, "oldest_age_min": 74.5, "complete": true},
  "local": {"online": 32, "free": 26, "starved": 0, "complete": true}
}
```

Cette mesure est anterieure aux deux corrections de la premise de liberation (« la charge rendue », puis « la charge rendue de la cohorte ») : elle a ete produite par la regle qui lisait la seule file hebergee. Le **verdict** reste identique sous la regle actuelle (la file etait saturee, donc la saturation prime et l'etat etait deja au bout) ; ce qui change est la **premise de liberation**.

Lecture : au moment de la mesure, l'offre hebergee portait **136 jobs en file** (dont 134 de plus de 15 min, le plus ancien a 74 min) pendant que le parc local availait **26 slots libres sur 32 en ligne**. La variable etait deja a `true` : le controleur **n'ecrit rien** (etat deja au bout). C'est cette meme execution qui a servi a compter les 313 appels `gh` ci-dessous.

Le rapport **porte desormais** les etats de troncature des deux lectures (`hosted.truncated`, `local.truncated`, `in_progress_unread`), la **charge rendue de la cohorte** sur ses deux lectures (`cohort`, `cohort_confirm`, avec le compte de workflows derives et le motif de derivation), la **marge hebergee** (`hosted_margin`, `hosted.in_progress`, `thresholds.hosted_cap`) et l'etat du canal d'ecriture (`write_token_env`, `write_token_present`, `write_blocked`, `state_known`, `state_reason`). Le resume du job (`--summary-out`) les restitue en clair, avec une ligne `DEGRADE:` par cause.

## Cout de l'organe (mesure, point 2 de la review ai-01 du 2026-10-27)

**~295 appels `gh` pour une execution.** Mesure du 2026-10-27T18:40Z, compteur pose sur les deux points d'appel de l'organe (`ci_overflow_controller._gh_api` et `check_runner_starvation._gh_json`), sur la file reelle, **budgets 120 / 120** :

| appels | famille |
|---|---|
| 164 | lectures de jobs d'un run (120 heberges + 44 locaux) |
| 125 | re-verification d'un run (residuel « vu au seul listing queued ») |
| 4 | listings de runs (`queued` + `in_progress`, 2 par label) |
| 1 | lecture de la variable de depot |
| 1 | inventaire des runners |

La reference anterieure (**313 appels**, mesure du 2026-10-27T13:31Z) correspondait au **budget local de 40** sur une file plus profonde (160 lectures de jobs). Le passage de 40 a 120 coute **+4 appels** et debloque la lecture locale (44 runs eligibles mesures contre un plafond de 40 : le parc local etait a la limite exacte du budget, donc la troncature y etait une loterie).

Le terme dominant n'est pas le budget de jobs mais la **re-verification du residuel** : chaque entree vue au seul listing `queued` coute une requete `runs/{id}`, et une file hebergee profonde en produit une par job affame (143 pour 136 jobs en file au moment de la mesure de 13:31Z). Ce chiffre n'est pas un plafond theorique, c'est le cout observe d'un passage -- et il **varie avec la profondeur de la file**, pas avec le budget.

**La charge rendue de la cohorte ajoute une troisieme lecture du label local** (vague 3). Elle n'est payee que lorsque la liberation est autrement candidate -- l'offre hebergee n'attend pas et le parc local n'est pas affame -- exactement comme la seconde lecture de confirmation qu'elle remplace ; hors de ce regime, le passage garde le cout ci-dessus. Son volume est borne par `--local-job-budget`, comme la lecture locale, mais le compteur du 27/10 n'a **pas** ete rejoue depuis cet ajout : le surcout n'est pas mesure a ce jour, et il est justifie par le gating, pas par une mesure.

## Cadence et tolerance

### Le declencheur : une cadence LOCALE, pas `workflow_run` (#22937, volet declencheur)

Le `schedule` reste en filet, mais il ne peut pas etre le seul declencheur : mesure du
coordinateur du 28/10, le cron `'31 * * * *'` n'a ete servi que **3 fois** le 28/10
(00:39, 07:10, 14:19Z), et la livraison des crons du depot est, plus generalement, tardive
et irreguliere (22 % des tics horaires servis, mediane 289 min de retard).

Deux options etaient ouvertes. **`workflow_run` sur la fin du PR gate est impossible ici**,
pour deux raisons mesurees :

1. la **politique d'isolation du depot** refuse `workflow_run` sur un runner self-hosted
   (`scripts/ci/check_self_hosted_runner_policy.py`, code `WORKFLOW_RUN` : « workflow_run
   artifacts must never reach a self-hosted runner »). Or le controleur tourne sur le parc
   local : le mettre sur l'offre hebergee le ferait faire la queue dans l'offre qu'il
   observe (review ai-01 du 27/10). Les deux precedents du depot qui portent ce
   declencheur (`linux-runner-starvation-advisory.yml`,
   `coursia-waiter-starvation-advisory.yml`) sont sur `ubuntu-latest` ;
2. un declencheur place sur `ubuntu-latest` ferait la queue dans l'offre **saturee** : le
   coordinateur a mesure le 28/10 des gardes de quelques secondes, crees entre 15:56 et
   16:21Z, qui n'ont demarre qu'entre 17:03 et 17:10Z -- **environ une heure de file**.
   Le declencheur arriverait donc apres que la saturation se soit evacuee.

Reste la **cadence locale sur ai-01**, le siege qui heberge le parc de debordement. Elle
ne traverse aucune file. Depuis E2/2, la forme retenue est **(b)** : la tache planifiee
**execute le controleur sur le siege** (avec le jeton du siege), et la decision comme
l'ecriture se font la. La forme `dispatch` -- ou le siege declenche le workflow du
depot, qui mesure et decide avec les secrets du depot -- reste le **filet**, selectable
par `--mode dispatch`.

Le declencheur est cable par `scripts/ci/install_overflow_trigger_task.py` (meme forme que
`scripts/coordination/install_merge_ready_task.py`, qui tourne deja sur ce siege) :

| | |
|---|---|
| tache | `CoursIA\overflow_trigger`, toutes les **60 min**, depart `00:07` (phase decalee du cron `:31` du depot) |
| action | forme (b), **par defaut** : `python scripts/ci/ci_overflow_controller.py --repo jsboige/CoursIA --apply --min-interval 30 --local-marker <marqueur>` ; forme `dispatch` (filet) : `gh workflow run ci-overflow-controller.yml -f min_interval=30` |
| identite | `gh auth token --user jsboige` lu **au moment du tir** -- aucun jeton n'est ecrit sur disque |
| fenetre | masquee (lanceur VBS), comme le geste de l'audit de flotte du 24/09 |
| journal | `%LOCALAPPDATA%\CoursIA\overflow_trigger\logs\overflow_trigger.log` |
| discipline UAC | `--dry-run` par defaut : il imprime la commande `schtasks` exacte et le contenu exact des deux lanceurs, **sans rien ecrire** |

L'**intervalle minimal entre deux decisions** est porte par l'organe lui-meme
(`--min-interval`) : un passage dont le precedent est trop recent rend `SKIPPED` **avant
toute mesure** -- il ne lit rien, ne consume ni appel API ni slot du parc local (le
controleur tourne SUR ce parc). L'ecart dont la garde se sert vient du **marqueur local**
en mode `local` (`--local-marker`), et de l'API des runs du controleur en mode
`dispatch`. Un ecart **non etabli** (marqueur absent ou illisible, listing illisible) ne
bloque pas le passage : eteindre la soupape parce qu'on n'a pas su lire un ecart serait
l'inverse du sens. Un passage **manuel** de diagnostic passe `min_interval=0`
(`--run --ignore-cadence`) : la decision de l'operateur est immediate.

L'ecart au **dernier passage** est mesure avant la garde et **rapporte dans tous les
cas** -- y compris quand aucune garde n'est posee (le passage manuel, le cron horaire du
depot). Le resume affiche donc toujours `dernier passage : N min` : c'est l'instrument
qui rend visible la mort du declencheur local (un ecart qui grandit) au lieu de la
laisser silencieuse, et son cout est d'UN appel dans un passage qui en compte 313 -- ou
de ZERO, en mode `local`, ou l'ecart se lit dans le marqueur.

### Le cron horaire reste en filet

Le workflow tourne **une fois par heure, minute 31** (`31 * * * *`) : hors `:00`/`:30` (jitter de la flotte) et distincte des autres crons horaires du depot. Le `23,53` d'origine etait **exactement** le cron de `linux-runner-version-pin-advisory.yml`, que ce dernier avait choisi pour ne pas collisionner (point 3 de la review du 27/10).

Le controleur est desormais inscrit dans le registre de `scripts/ci/check_scheduler_liveness.py`, avec la cadence declaree lue dans ce fichier : un cron qui meurt se **mesure** (`LATE` / `DEAD`), il ne se suppose pas.

L'horaire suffit, et c'est le cout qui le fixe : une mesure coute **313 appels `gh`** (mesure du 2026-10-27) et le jeton du depot (`github.token`) plafonne a **1 000 appels/h pour le repo**, partage avec les autres jobs. Le cron horaire consomme 313 appels/h ; la minuterie locale sur ai-01 en ajoute **un passage par heure** -- soit **~630 appels/h, soit 63 % du plafond**. Une cadence locale a 15 min aurait porte le seul declencheur local a ~1 250 appels/h : au-dessus du plafond, l'organe se serait affame lui-meme, et son etat rendu serait devenu illisible (sur mais muet). Ce que la minuterie locale apporte n'est donc pas de la frequence mais de la **fiabilite** : la livraison des crons du depot est d'ailleurs tardive et irreguliere (mesure : 22 % des tics horaires servis, mediane 289 min pour une cadence declaree de 60 min sur `pr-gate-stale-sweep` -- cf volet 6 de [#22937](https://github.com/jsboige/CoursIA/issues/22937)). A l'inverse, une cadence plus lente ne coute rien en justesse : le controleur est **une machine a etat sur une variable**, un passage tardif agit sur l'etat courant et n'accumule aucun retard.

Le dwell est passe de 30 a **90 min** (point Hermes du 2026-10-27, 12:53Z) : le dwell n'est opposable que s'il **depasse la cadence**, sinon il ne peut jamais bloquer quoi que ce soit. Deux passages consecutifs d'un cron horaire sont a 60 min : un dwell de 30 min etait donc **inerte**, et l'anti-oscillation qu'il pretendait assurer n'existait pas. A 90 min, une bascule peut encore etre revoquee au tic suivant (60 min < 90 min) mais pas au tic d'apres (120 min > 90 min) : l'oscillation rapide est arretee, la machine a etat reste lente. La coherence se **mesure** (`test_dwell_du_controleur_depasse_la_cadence_du_cron`), elle ne se suppose pas.

Le dwell amortit l'oscillation entre deux passages ; il ne cadenche pas, et il ne doit pas faire croire qu'une file revenue a la normale reste gouvernee par une decision d'il y a deux heures.

## Le siege du controleur (E2 de #25510) — mesure, forme retenue, ce qui manquait a l'instrument

Le controleur a besoin d'un siege qu'aucun job de PR ne peut prendre. Deux formes
etaient ouvertes : **(a)** un runner persistant a label dedie (`coursia-control`) que
aucun workflow de PR ne vise, **(b)** le controleur lance par la minuterie locale
d'ai-01 elle-meme. Le choix demandait **une mesure**, pas une preference.

### Ce que la mesure dit (2026-11-12, ai-01)

**Le siege actuel est une file d'attente.** Delai entre la creation du run et le
demarrage de son job, sur le pool `coursia-ephemeral`, sur 12 declenchements
horaires consecutifs (minutes) :

```
19,0   49,0   81,8   42,8   0   0   0   2,0   51,0   105,0
```

Le controleur agit donc sur un etat vieux de 40 min dans le cas median, et de
pres de 2 h dans le pire cas mesure ; **4 runs sur 30 ont ete annules avant meme
que leur job demarre**. Le cron horaire du depot (`31 * * * *`) est livre tard
lui aussi (13:06, 04:01, 22:56, 16:28Z) — c'est le scheduler muet mesure en
#15332.

**La minuterie locale, elle, tient sa cadence.** Les passages horaires
consecutifs ont tous cree un run (05:07 -> 19:07). Le passage de **19:07Z a
bien cree un run** : `43286829366`, cree a 19:07:03Z, dont le job a tourne
de 19:07:08 a 19:11:20Z en succes. La premiere mesure, qui concluayait a un
passage sans run, etait **fausse sur deux points** : le filtre
`event=workflow_dispatch&created=>18:30Z` ne porte **pas de date** (le
comparateur n'a donc rien borne), et le journal est tenu en **heure locale
UTC+1** -- sa ligne de 20:07 correspond a 19:07Z. Une mesure d'absence
tient donc autant qu'une preuve : elle se refait sur la source, avec le
filtre qui borne.

Ce que la premiere version de l'instrument avait reellement montre, c'est
que l'effet n'etait pas **verifie** : le lanceur regardait son **propre code
de sortie**, et rien ne garantissait qu'un run ait ete cree. C'est ce
defaut -- et non l'absence de run -- qu'E2/1 a corrige.

**L'artefact installe etait en retard sur son generateur.** Le lanceur
`dispatch_overflow.cmd` installe ne passait pas `-f min_interval` (que le
generateur ecrit depuis) et chacune de ses lignes portait un CR
supplementaire (`\r\r\n`, Heritage de `write_text` sans `newline=""`). Rien ne
le signalait.

### Forme (b) : viable, avec trois prerequisites

Le passage **local** du controleur a ete execute sur ai-01 avec le jeton du
siege : il lit les 41 runners du parc et la variable du depot, et rend
**HOLD (rc 0)** — c'est bien le chemin de decision, pas une erreur. La forme (b)
ne demande donc **aucune infrastructure nouvelle**. La forme (a), elle,
suppose un runner persistant a label dedie qui **n'existe pas** sur le parc :
elle n'est pas livrable par une lane, elle est une decision d'equipement.

Trois prerequisites, dont chacun est traite dans cette tranche ou signale :

| # | prerequisite | etat |
|---|---|---|
| 1 | un **marqueur local** : l'organe mesure l'ecart au dernier passage sur les runs **GitHub** du controleur ; un passage local serait invisible pour lui, et la mort du declencheur local redeviendrait muette | **fait (E2/2)** : `--local-marker`, la garde lit le marqueur, et l'appel API des runs n'a plus lieu |
| 2 | un lanceur qui **verifie l'effet** du declenchement (id de run avant/apres) et qui **signale l'ecart** entre l'artefact installe et son generateur | **fait ici** |
| 3 | la **reinstallation** de l'artefact (geste UAC) | a faire par le coordinateur, apres le merge, en **une seule fenetre** : elle porte les deux changements (verification de l'effet + forme (b) avec le marqueur) |

### Ce que cette tranche change

1. **Le lanceur verifie l'effet.** Il releve l'id du plus recent run du workflow
   avant et apres le declenchement : si l'id n'a pas change, le declenchement
   n'a produit **aucun** run, et le lanceur sort en **3** avec le motif
   « EFFET NON CONSTATE ». Un refus de l'API reste distinct (code de sortie
   d'origine propage) : « je n'ai pas pu declencher » n'est pas « j'ai declenche
   sans effet ».
2. **L'ecart entre l'artefact installe et son generateur est detectable.**
   `--status` compare les deux lanceurs installes a ce que le generateur
   ecrit et sort en **3** avec la premiere ligne divergente et le remede.
   L'ecart de fins de ligne est distingue de l'ecart de contenu.
3. **`newline=""` a l'ecriture.** Le fichier ecrit est byte-identique a ce que
   le generateur declare.

### E2/2 : la forme (b), le marqueur de cadence, et un defaut de parsing

**La forme retenue est (b) : le passage est LOCAL.** L'arbitrage du
coordinateur (2026-11-12, 20:45Z) : « forme (b), declencheur local sur ai-01
-- retenue ; (a) est une decision d'equipement, et je ne la prends pas sur
une mesure de file d'attente ». Le parc self-hosted fait la queue (mesure
ci-dessus : mediane 40 min, pire cas 2 h, 4 runs sur 30 annules avant
demarrage) ; le controleur y agirait sur un etat vieux de deux heures.

Trois consequences, chacune **mesuree** sur le siege (ai-01, 2026-11-12) :

1. **Le marqueur local devient la source de l'ecart.** `--local-marker PATH` :
   la garde lit l'ecart dans le marqueur, et n'appelle plus l'API des runs du
   controleur -- un etat **mort** pour un passage local (aucun run n'est
   cree). Une garde qui lit un etat mort ne garde rien : elle coutait un
   appel pour ne rien dire. Le marqueur est ecrit **seulement apres un
   passage mesure** : ecrit aussi sur un passage ecarte, la garde se
   verrouillerait elle-meme (un passage ecarte repousserait le suivant, qui
   serait ecarte a son tour, et la mesure n'arriverait plus jamais).
2. **L'effet se lit dans le marqueur.** Le passage local est synchrone : son
   effet est l'ecriture du marqueur. Le lanceur releve l'etat du marqueur
   avant et apres ; s'il n'a pas bouge, il sort en **3**
   (« EFFET NON CONSTATE »). Un passage **ecarte** par la garde n'est pas un
   echec : le resume le dit (`verdict : SKIPPED`) et le lanceur rend 0.
3. **Un defaut de parsing cmd.exe, mesure puis corrige.** Le parseur de
   `cmd.exe` compte les parentheses d'un bloc `if (...)` : un `(` dans le
   texte echoe ouvre un groupe que le `)` du texte referme, et la
   parenthese de FIN du bloc se retrouve orpheline. Le parseur abandonne
   alors le lancement sur « -- etait inattendu » (RC 255) -- **meme quand
   la condition du `if` est fausse**, car le bloc est parse avant d'etre
   execute. Mesure : le lanceur rendait 255 a chaque tir, et le journal ne
   montrait que le passage du controleur. Aucun test ne l'avait vu : la
   suite ne lisait que le TEXTE du lanceur. Un test le voit maintenant
   (`test_aucune_parenthese_dans_un_echo_situe_dans_un_bloc`).

**Les trois canaux du controleur sont servis par le jeton du siege.** Les
secrets du depot ne sont pas lisibles depuis le siege : le lanceur pose
`ACTIONS_VARIABLES_PAT` (jeton d'ecriture) et `RUNNERS_READ_PAT` (inventaire
des runners) **explicitement**, a partir du jeton lu dans le trousseau. Le
controleur ne fait aucun repli sur un autre jeton -- c'est la pose
explicite qui tient la place du secret.

**La forme `dispatch` reste disponible** (`--mode dispatch`) : c'est elle que
decrit la review du 2026-11-12 20:56Z (attente bornee, filtre
`--event workflow_dispatch`, echec ferme sur un id illisible). Elle reste le
**filet** : si le passage local echoue, le declencheur peut redeclencher le
workflow du depot.

### Ce que cette tranche ne change pas

Le declencheur, sa cadence (60 min, depart `00:07`), son identite (`gh auth token
--user jsboige` lu au moment du tir) et son journal restent inchanges. Le
canal de la decision, lui, **change** avec la forme (b) : le siege decide
(avec le jeton du siege), le cron horaire du depot reste le filet qui
mesure avec les secrets du depot.

## La reorientation de la file de cohorte deja constituee (volet (c))

Le `runs-on` d'un job se resout **a la creation du job** : un run de cohorte cree avant
le basculement de la variable reste sur l'offre hebergee, meme apres le basculement.
Mesure du coordinateur (28/10 17:15Z) : **155 runs de cohorte en file, tous crees avant
le flip de 16:55Z** -- le debordement ne sert que les jobs neufs.

Le levier est la **relance**, et il est **mesure** (28/10 17:48Z, run `40707135271` de
`docs-transients-guard`, sur la PR #23041 de la lane) :

| etape | job d'origine (cree a 14:33Z, variable a `false`) | job recree par la relance (17:48Z, variable a `true`) |
|---|---|---|
| `labels` | `["ubuntu-latest"]` | `["self-hosted", "coursia-ephemeral", "coursia-linux"]` |
| runner | `GitHub Actions 1000742860` | `myia-ai-01-wsl-4` |

Une **relance relit `vars.*`** : le job recree est resolu avec la valeur COURANTE de la
variable. L'organe applique donc ce geste, dans ses bornes :

| garde | regle |
|---|---|
| variable | le levier n'a de sens qu'a `true` : a `false`, le job recree retombait sur l'heberge |
| slots | la lecture des slots doit etre **complete et non tronquee** -- on ne borne pas par une borne qu'on n'a pas mesuree |
| borne | **au plus le nombre de slots locaux libres** : chaque run reoriente occupe un slot ; 155 runs d'un coup sur 22 slots, c'est le symptome que l'organe combat |
| age | un run en file depuis moins de `--reorient-min-age` (15 min) n'est pas reoriente : il se reparait tout seul |
| fantome | un run de plus de `--reorient-max-age` (6 h) est **exclu** : sa PR a disparu. Mesure du 28/10 : sur 51 runs de cohorte en file, 45 avaient **45 jours** -- ils faussent le compte de file et consommeraient la borne des slots pour une PR qui n'existe plus |
| perimetre | **seulement** les runs dont le workflow appartient a la cohorte (liste derivee du depot) : un workflow statique heberge n'entre pas dans la file de cohorte |
| dry-run | `--apply` absent -> les cibles sont **annoncees**, aucune n'est executee |

Le geste est **annulation puis relance** : un run encore en file n'accepte pas la
relance. Il a droit `actions: write` (portee du job du controleur) ; le jeton
d'ecriture de la variable (`ACTIONS_VARIABLES_PAT`) n'est **pas** utilise pour lui --
ce sont deux canaux distincts, comme pour tout le reste.

Chaque run vise est **journalise** dans le rapport JSON (`reorientation.reoriented`,
`reorientation.failed` avec le motif) et dans le resume du job : un echec partiel est
nomme, jamais masque.

## Census des consommateurs du quota d'installation (#26739)

Le quota d'installation du depot est de **1 000 appels/h** sur le seau partage de
`GITHUB_TOKEN`. Le controleur de debordement est l'un de ses consommateurs (il
paye ~300 appels par passage), et son cout a change de seau le 2026-11-16 :
l'action `.github/actions/gh-app-token` le fait passer sur le **jeton de l'App**,
de seau distinct (mesure du 2026-11-25 : `api-quota: source=app` dans le
journal du controller). Le seau d'installation ne paye donc plus ce passage.

Ce qui reste a mesurer, c'est **qui paie quoi** sur le seau d'installation.
L'organe `scripts/ci/census_installation_quota.py` rend cette mesure
reproductible :

```
python scripts/ci/census_installation_quota.py --hours 24 --sample 3
```

Trois colonnes, trois instruments :

| colonne | instrument | ce qu'elle dit |
|---|---|---|
| runs/24 h | `total_count` par workflow | le nombre de passages (mesure exacte) |
| appels payes/passage | lignes `api-quota:` des journaux | les appels **payes** -- les 304 sont gratuits pour GitHub |
| appels visibles/passage | lignes `##[command]gh api` des journaux | borne inferieure : les appels faits par un script Python (sortie capturee) n'apparaissent pas |

Un passage dont l'organe ne publie pas de ligne `api-quota:` est rendu `n.m.` :
une valeur inventee serait pire qu'un trou.

**Un zero n'est pas une mesure indisponible.** Quand la lecture echoue (403,
erreur de transport, JSON invalide), le workflow est **conserve** avec le
statut `indisponible` et un volume `inconnu` -- jamais rendu 0, jamais
supprime du tableau (y compris au-dela de la limite `top`). Un 403 sur le plus
gros consommateur le ferait sinon disparaitre du classement sans que
l'incompletude soit signalee. La liste des workflows est lue **page par
page** (100 par page, la queue etant celle des plus sollicites) ; une page
interrompue est signalee par `pagination_complete: false`. Le rapport porte
donc une **couverture** (`complet`, `workflows_indisponibles`, `erreur`), et le
classement n'est annonce exact que si elle est complete : le code de sortie
vaut alors `2` (le rapport est malgre tout produit). `0` signifie « j'ai
mesure zero », `None` signifie « je ne sais pas » -- les deux ne se
confondent jamais.

**Deux pieges de mesure, deja payes.** Le listing global
`GET /repos/{owner}/{repo}/actions/runs` est **plafonne a 1 000 resultats**
(mesure du 2026-11-25 : la page 11 rend `total_count: 0` sur une fenetre de 24 h
qui en produit plusieurs milliers) : le census compte donc workflow par
workflow, ou `total_count` ne depend pas de la pagination. Et le census
consomme **le seau du jeton utilisateur** (~120 appels : la liste des workflows,
puis un compte par workflow, puis un journal par passage echantillonne), pas le
seau d'installation : il peut donc tourner pendant que la CI souffre, mais il
n'est pas gratuit pour la machine qui le lance.

## Voir aussi

- [#22921](https://github.com/jsboige/CoursIA/pull/22921) — phase A, la forme hybride des 25 workflows ;
- `scripts/ci/check_self_hosted_runner_policy.py` — l'instrument qui enumere les formes de `runs-on` auditees, et l'allowlist fail-closed ou ce workflow doit figurer pour tourner en self-hosted (pool des waiters) ;
- `scripts/ci/check_scheduler_liveness.py` — le registre de cadence, ou le controleur est desormais inscrit : son extinction se mesure ;
- `scripts/coordination/install_merge_ready_task.py` — la tache `CoursIA\merge_ready`, siege ou la bascule locale a vocation a tourner ;
- `scripts/ci/check_runner_starvation.py` — l'organe de sante du parc, dont le controleur reutilise la mesure de file et l'inventaire des slots ;
- `scripts/ci/census_installation_quota.py` — le census des consommateurs du quota d'installation (volet B de #26739) : volumes de passages, appels payes par passage, bornes de mesure ;
- [volet 5 — debit DNS vers api.github.com](https://github.com/jsboige/CoursIA/pull/22948) — l'autre moitie du cout de la CI. Renvoi vers la PR et non vers le fichier : le document `docs/transients/2026-10-31-dns-rate-measurement.md` est livre par cette PR encore ouverte, et un lien fichier casserait `check-links` sur toute branche ne la contenant pas.
