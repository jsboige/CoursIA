# Préparation des runners GitHub Actions auto-hébergés

> REFERENCE — vivante — dernière révision 2026-12-26

Cette page décrit les mesures et les garde-fous du chantier #12704. **État au 2026-09-01 : activation partielle sur po-2024, volet Linux conteneurisé en ligne** (2 slots Docker, preuve d'identité `RUNNER_OS = Linux` rendue — cf section Runner Linux conteneurisé ; runner `fast-guards` live, tool-cache seedé, ré-enregistrement sans UAC opérationnel), les autres profils du registre restant en préparation. Le dépôt `jsboige/CoursIA` est public : une PR de fork peut contenir du code non fiable. Toute exécution auto-hébergée reste réservée aux branches du dépôt lui-même, avec une garde YAML explicite en plus des réglages GitHub.

## Mesurer avant de dimensionner

La mesure du débit de requêtes UDP des runners éphémères (compteur `Udp.OutDatagrams`, volet 5.1 de Maintenance#196 / chantier #22937) est figée dans [`docs/transients/2026-10-31-dns-rate-measurement.md`](../transients/2026-10-31-dns-rate-measurement.md).

Le collecteur `scripts/ci/measure_runner_demand.py` mesure une cohorte de runs créés dans une fenêtre UTC :

```powershell
python scripts/ci/measure_runner_demand.py `
  --repo jsboige/CoursIA `
  --since 2026-08-24T09:00:00Z `
  --until 2026-08-24T10:00:00Z `
  --output C:/chemin/runner-demand.json
```

La sortie contient le snapshot minimal et son analyse. Elle se rejoue sans accès réseau :

```powershell
python scripts/ci/measure_runner_demand.py `
  --input C:/chemin/runner-demand.json `
  --output C:/chemin/runner-demand-replay.json
```

Les snapshots live datés sont des preuves de session : ils restent hors du dépôt et leurs chiffres, fenêtre et dénominateurs sont cités dans la PR ou sur le dashboard. Le dépôt conserve l'instrument et les définitions durables, pas un rapport d'état.

## Définitions

Pour chaque job disposant de timestamps cohérents :

- **attente** = `started_at - created_at` ;
- **travail runner** = `completed_at - started_at` ;
- **minutes-runner par heure murale** = somme du travail des jobs / durée de la fenêtre ;
- **équivalents runners moyens** = somme du travail / durée de la fenêtre, les deux exprimées en minutes.

L'analyse publie aussi les distributions d'attente et de travail (`p50`, `p90`, `max`) dans `by_label` et `by_runner`. Un job qui porte plusieurs labels contribue une fois à chacun d'eux ; les groupes sont triés lexicalement pour rendre les replays déterministes. La demande de runners ne compte que les objets qui portent un `runs-on` : un objet sans label n'est pas un job. L'endpoint des jobs d'un run expose en effet, à côté des vrais jobs, les check-runs publiés par l'API (`app: github-actions`, aucun runner, `started_at == completed_at`) ; ils sont comptés dans `denominators.published_check_runs` et exclus des groupes. Un objet sans label qui porterait un runner ou une durée strictement positive fait échouer la mesure (`exit 2`) au lieu d'être classé en silence. Les jobs sans runner restent visibles sous `<unassigned>`. L'invariant `jobs = timed_jobs + incomplete_or_untimed_jobs + timestamp_skew_jobs` porte sur les jobs de runner ; les check-runs publiés s'ajoutent à part. Chaque groupe expose `jobs`, `timed_jobs`, `incomplete_or_untimed_jobs`, `timestamp_skew_jobs`, `skipped_jobs`, `cancelled_without_runner` et `timing_coverage` : un percentile sans job temporisable vaut `null`, jamais zéro.

`run_started_at` n'est pas utilisé pour l'attente : l'API peut le rendre égal au `created_at` du run alors que ses jobs attendent encore. Un job annulé après avoir démarré a consommé un runner et compte dans le travail. Un job `skipped` ou encore en file ne devient jamais une durée zéro : il apparaît dans `incomplete_or_untimed_jobs` et réduit `timing_coverage`. Il en va de même d'un job annulé avant qu'un runner ne le prenne (`started_at == created_at`, `runner_name` nul) : compté dans `denominators.cancelled_without_runner`, son séjour en file est publié à part dans `unrun_jobs.cancelled_without_runner_sojourn_minutes` et n'entre ni dans le travail ni dans l'attente des jobs temporisés. GitHub peut aussi inverser des timestamps adjacents à cause de leur précision : ces jobs sont exclus du calcul et comptés dans `timestamp_skew_jobs`, sans transformer l'anomalie en durée négative ou nulle.

La provenance est classée en trois catégories :

- `same_repo` : `head_repository.full_name` égale le dépôt mesuré ;
- `fork` : le nom diffère ;
- `unknown` : provenance absente.

Un résultat avec `unknown > 0` ne prouve pas « 100 % same-repo ».

## Exhaustivité et zéros

L'API Actions plafonne certaines recherches filtrées à 1 000 runs. L'instrument bissecte automatiquement la fenêtre temporelle dès que `total_count >= 1000`, déduplique les runs aux frontières, puis pagine tous les jobs de chaque run. Il refuse la mesure (`exit 2`) si une sous-fenêtre d'une seconde reste plafonnée ou si une page disparaît avant le dénominateur annoncé. Un job dont les timestamps donnent une durée négative est exclu des distributions et compté dans `timestamp_skew_jobs`.

Une fenêtre réellement vide est valide et imprime explicitement `runs: 0`, `jobs: 0` et `timing_coverage: null`. Elle est donc distincte d'un instrument cassé. Ne jamais citer un zéro sans son dénominateur et son code retour.

## Lecture de la baseline

Avant toute bascule, relever au minimum :

1. la fenêtre UTC et sa durée ;
2. le nombre de runs, de jobs et de jobs temporisés ;
3. la couverture temporelle ;
4. les minutes-runner/heure ;
5. le détail par workflow et par conclusion ;
6. les p50/p90/max d'attente et de travail par label et par runner, avec leurs dénominateurs ;
7. les comptes `same_repo`, `fork` et `unknown` ;
8. les rafales `runs_created_per_minute`.

Le détail par workflow sépare la capacité réellement consommée de l'auto-contention. En particulier, le `PR gate` peut occuper un runner pendant qu'il sonde des checks eux-mêmes en file : dimensionner sur la demande brute financerait ce temps d'attente au lieu de le corriger. Les distributions par label et runner localisent une saturation observée ; elles ne révèlent pas à elles seules combien de runners partagent un hôte physique, son plafond de concurrence, ni la politique de capacité à retenir. Ces décisions exigent une mesure de topologie distincte.

## Co-résidence : hôte, concurrence, slots (#15574)

Les deux nombres que le paragraphe précédent laisse ouverts sont mesurables, mais **côté API, pas côté machine** : `actions/runners` rend les slots enregistrés, et les horodatages des jobs rendent le recouvrement. `scripts/ci/measure_runner_demand.py` les produit en deux blocs, à lire ensemble — le premier dit ce qui s'est passé, le second la capacité qui l'a produit.

| Bloc | Question | Source | Nature |
|---|---|---|---|
| `runners_inventory` | Combien de runners partagent un hôte ? | `actions/runners` (`--runners`) | STATIQUE |
| `co_residence` | Combien de jobs un hôte a-t-il portés simultanément, et à quelle durée ? | horodatages des jobs | DYNAMIQUE |

**L'hôte est présumé du nom du runner.** Le pool nomme ses slots `<hôte>-<n>` (`myia-po-2024-linux-docker-1/-2`), donc le regroupement par préfixe reconstitue l'hôte. Un nom sans suffixe numérique n'est **pas** attribué : l'inventer fabriquerait un hôte d'un seul slot, c'est-à-dire exactement le chiffre qu'on cherche à mesurer. Les jobs et runners non attribuables sont comptés séparément (`jobs_unplaced`, `unplaced_runners`).

**Deux statistiques de concurrence par job**, parce qu'elles répondent à deux questions distinctes :

- le **pic** — combien de jobs l'hôte a portés simultanément pendant ce job ; c'est lui qui dit le plafond atteint ;
- la **moyenne** — quelle part de la durée s'est faite en compagnie.

Le pic est calculé sur les **bornes** des intervalles : entre deux bornes le compte ne peut pas changer, et un échantillon unique au point médian rate un job qui chevauche un autre sur la moitié de sa durée (constaté en écrivant la suite de tests).

**Bornes et honnêteté de la mesure.** La concurrence observée est une **borne inférieure** : seuls les jobs de la fenêtre collectée sont connus, un job hors fenêtre qui tournait en parallèle est invisible. Elle peut donc montrer qu'un hôte est sur-souscrit, jamais prouver qu'il ne l'est pas. Les caveats sont émis **dans la sortie JSON**, pas seulement dans ce document, et une corrélation durée↔concurrence n'y est pas présentée comme une cause : une durée plus longue en concurrence peut venir du job lui-même. L'inventaire distingue trois états — `measured`, `unavailable` (droit de lecture manquant, raison incluse) et `not_collected` — dont **aucun** ne rend un parc vide.

**Pourquoi un runner de workflow et pas une commande locale.** La collecte coûte environ un appel API par run (la lecture des jobs), plus la pagination. Un poste de travail épuise son quota REST avant de couvrir une fenêtre utile — mesuré le 2026-09-21 : quota épuisé avant la fin d'une fenêtre d'**une heure**, l'instrument rendant alors `BROKEN INSTRUMENT` (exit 2) plutôt qu'un zéro propre, ce qui est le comportement voulu. `runner-coresidence-advisory.yml` porte donc la mesure sur `ubuntu-latest` (l'observateur ne consomme pas ce qu'il observe), en advisory — `schedule` + `workflow_dispatch` seulement, jamais `pull_request`, donc un run rouge ne peut pas bloquer une PR.

```bash
# après merge (workflow_dispatch exige le fichier sur la branche par défaut)
# hours se calcule sur le rythme MESURE du dépôt (voir ci-dessous), pas sur le
# défaut 6 : au rythme du 2026-09-23 (~780 runs/h), 1 h est le maximum qui
# tient sous le plafond de 1 000 requêtes/h du jeton de workflow.
gh workflow run runner-coresidence-advisory.yml -f hours=1 -f runner_inventory=true
# ou en local, quand le quota REST est disponible
python scripts/ci/measure_runner_demand.py --repo jsboige/CoursIA \
    --since <ISO8601Z> --until <ISO8601Z> --runners --output coresidence.json
```

**État de la mesure — premiers chiffres (2026-09-23).** Les deux nombres sont écrits ci-dessous, datés, avec leur véhicule et leurs limites.

*Inventaire statique — `actions/runners`, mesuré le 2026-09-23T14:44Z :*

| Hôte | slots | occupés à l'instant | labels de pool |
|---|---:|---:|---|
| `myia-po-2024-linux-docker` | 7 | 7 | `coursia-ephemeral`, `coursia-linux` |
| `myia-ai-01-wsl` | 3 | 3 | `coursia-ephemeral`, `coursia-linux` |
| `myia-po-2024-lean-docker` | 2 | 0 | `coursia-ephemeral`, `coursia-lean` |
| `myia-po-2024-linux-waiter` | 12 | 0 | `coursia-waiter` |
| `myia-ai-01-linux-waiter` | 16 | 0 | `coursia-waiter` |

- **Le pool `coursia-ephemeral` compte 12 slots, dont 9 (75 %) sur le seul hôte physique `myia-po-2024`** (7 `linux-docker` + 2 `lean-docker`) ; les 3 autres sont sur `myia-ai-01-wsl`. Au moment de la mesure, **les 7 slots `linux-docker` de po-2024 étaient occupés simultanément** : le plafond de concurrence observé sur cet hôte est donc d'au moins 7.
- Les slots `po-2024-linux-docker-9` et `-10`, cités par le diagnostic fondateur du 2026-09-11 (les deux runners tués à 71 % des tests), **sont absents de tous les inventaires relevés** (14:44Z à la rédaction ; contrôle du 2026-09-23 18:31Z). Le reste de la composition est daté et volatile : `-7` absent de l'inventaire de 14:44Z est relevé en ligne à 18:31Z — une absence n'est pas un retrait, aucune trace de désenregistrement n'est citée ; le point durable est la paire {-9, -10}.
- Les profils `coursia-fast-guards` de `self_hosted_runner_profiles.json` ne portent aucun runner enregistré à cet instant — c'est leur état nominal : le cycle est éphéméral (un slot s'enregistre à la demande pour un job, puis se désenregistre ; cf `windows-self-hosted-tests.yml`).

*Co-résidence dynamique — premier run de l'organe `runner-coresidence-advisory.yml`, fenêtre 1 h (2026-09-23T14:08Z → 15:08Z, run 35877355222) :*

| Hôte | identités de slots vues sur la fenêtre | jobs portés | pic de concurrence | concurrence moyenne |
|---|---:|---:|---:|---:|
| `myia-ai-01-wsl` | 10 | 180 | 9 | 5.30 |
| `myia-po-2024-linux-docker` | 8 | 99 | 7 | 4.09 |

- **279 jobs placés** sur les deux hôtes, et **274 des 279 (98 %) ont tourné en concurrence** avec au moins un autre job du même hôte — la co-résidence est le régime nominal du parc, pas un cas limite. Les 439 autres jobs de la fenêtre restent sans attribution à un hôte self-hosted reconnu par l'instrument.
- **Les deux hôtes culminent quasiment à leur capacité observée** : ai-01-wsl à 9 jobs simultanés (10 identités de slots vues), po-2024-linux-docker à 7 (8 identités). Les identités vues sur la fenêtre excèdent l'inventaire statique de 14:44Z (10 contre 3 sur ai-01-wsl, 8 contre 7 sur po-2024 ; 41 runners contre 40 à l'instant du run) : des slots éphémères se sont enregistrés pendant l'heure chargée — le parc auto-scale, la photo statique n'en montre qu'une tranche.
- **Aucune dégradation médiane détectée** : p50 seul 0.367 min, p50 partagé 0.267 min (ratio 0.727). À ne pas sur-lire : la population « seule » ne compte que 5 jobs — c'est l'absence de signal **au médian**, pas l'absence de coût de co-résidence sur les jobs longs. Le rapport partagé/seul porte désormais **p50, p90 et max** (`shared_over_solo_runtime_ratio`), parce que c'est la queue qui fait mourir un job au timeout : un rapport médian proche de 1 peut coexister avec une queue qui double. Les effectifs (`solo_jobs`, `shared_jobs`) restent publiés à côté du rapport — un quantile de queue sur une population mince n'est pas une mesure. Le relevé du 2026-09-23 est antérieur à ce champ : sa queue n'est pas recalculable (la mesure JSON du run n'est pas conservée), elle viendra du prochain relevé.

**Le sizing nominal de l'organe est périmé d'un ordre de grandeur.** La fenêtre par défaut de 6 h était calibrée sur « ~60-80 runs/heure » (≈500 appels, plafond 1 000/h du jeton de workflow). Mesuré : **1 433 runs sur 6 h le 2026-09-11** (≈240/h) et **781 runs sur la dernière heure le 2026-09-23** (≈780/h) — le rythme a plus que triplé entre les deux. À ce rythme, une fenêtre de 6 h exige ~5 800 appels, hors de portée du jeton de workflow comme d'un poste de travail ; le premier dispatch (fenêtre 6 h) a été annulé au profit d'une fenêtre de 1 h (≈780 appels, sous le plafond). Toute fenêtre future se calcule sur le rythme mesuré du dépôt au moment du run, pas sur la constante de conception.

**Vérifiabilité des deux blocs.** La lecture `actions/runners` a été prise sous le compte `myia-ai-01`, détenteur de la permission fine-grained `runners` sur ce dépôt : un reviewer qui ne l'a pas obtient un `403` (constaté depuis `clusterManager-Myia` le 2026-09-23T20:28Z), donc ce contrôle précis se demande à ce compte, ou se rejoue via l'organe lui-même (`runner_inventory=true`) sur un inventaire frais — il ne se lit pas de l'extérieur du dépôt. Les chiffres de co-résidence se rejouent par un dispatch de `runner-coresidence-advisory.yml` (commande ci-dessus, `hours=1`) : c'est une photo datée d'une heure, pas un relevé continu, et le run qui l'a produite (35877355222) est cité avec sa fenêtre.

Les deux nombres étant versés et datés ci-dessus, la caractérisation est complète ; reste ouverte la décision de capacité (plafond de concurrence par hôte, retrait ou renfort documenté des slots), qui relève du coordinateur et n'est pas prise dans ce document.

### Ce que l'OS local peut dire d'une topologie — et ce qu'il ne peut pas

La mesure d'un hôte depuis son propre système d'exploitation (`scripts/ci/measure_po2024_topology.py`) répond à une autre question que l'inventaire API ci-dessus, et les deux ne se substituent pas. Ce qu'elle établit durablement :

1. **Deux des nombres qui bornent la concurrence ne sont pas des propriétés de la machine.** Le plafond de jobs d'un hôte et le nombre de slots qui le partagent vivent dans l'enregistrement `self-hosted runner` côté GitHub et dans `actions/runners` — jamais dans l'OS. Un rapport qui les déclare « restant à mesurer » depuis la machine ne signale donc pas une lacune de mesure : il signale que **la machine n'est pas l'instrument**. Ces deux-là se lisent par l'API (bloc `runners_inventory` ci-dessus), ou ne se lisent pas.
2. **La borne Docker/WSL2 n'est un plafond que sous hypothèse.** Le daemon local plafonne vCPU et mémoire de la VM qui le porte ; ce plafond borne réellement la concurrence **si** les conteneurs éphémères de GitHub s'exécutent dans cette VM. Sur un hôte où Actions monte une VM dédiée, le chiffre mesuré localement ne dit rien de la CI. Il s'écrit donc comme une **borne supérieure conditionnelle**, jamais comme la capacité de l'hôte.
3. **Une propriété stable et une lecture instantanée ne se mélangent pas sans être nommées.** Modèle, cœurs, RAM installée et plafond du daemon sont reproductibles ; charge CPU et mémoire libre changent à chaque relecture. L'instrument suffixe les seconds d'`instant` dans son JSON pour qu'un re-run qui les voit bouger ne se lise pas comme une dérive de la mesure.

Une absence de ce type n'est pas un zéro (cf. §« Exhaustivité et zéros ») : « non mesurable depuis l'OS » et « mesuré à zéro » sont deux verdicts distincts, et les confondre est l'erreur que cette section existe pour empêcher.

Le relevé de topologie de l'hôte po-2024 — propriétés stables, lectures instantanées, complémentarité avec les deux nombres côté API — est un rapport figé : [`2026-09-15-po2024-topology-baseline.md`](../transients/2026-09-15-po2024-topology-baseline.md).

## Topologie retenue

`jsboige/CoursIA` appartient à un compte GitHub personnel. Les groupes de runners personnalisés sont réservés aux organisations et ne constituent donc pas une barrière disponible ici. La frontière activable repose sur deux contrôles complémentaires :

1. une allowlist statique de workflows ;
2. les labels exacts `self-hosted`, `coursia-ephemeral`, `coursia-fast-guards`.

La capacité est distribuée sur les machines des workers `myia-po-2023` à `myia-po-2026`, pas centralisée sur ai-01. Il n'existe pas d'affinité entre auteur du push et machine d'exécution : GitHub choisit un runner disponible portant les labels. Chaque machine utilise le même compte Windows local dédié et un profil distinct. ai-01 reste hors du pool initial afin de préserver ses charges de coordination, vLLM et entraînement.

Un runner ne doit jamais utiliser un label GitHub-hosted (`ubuntu-latest`, `windows-latest`, etc.) : cela contournerait la classification statique. Il ne doit pas non plus hériter du compte interactif du worker.

## Gestionnaire Windows, à blanc par défaut

Le registre `scripts/ci/self_hosted_runner_profiles.json` épingle pour chaque worker : dépôt, identité locale, chemins possédés, labels, version, URL officielle et SHA-256 du runner. Il ne contient aucun secret.

```powershell
python scripts/ci/manage_self_hosted_runner.py install `
  --profile myia-po-2025-fast-guards
python scripts/ci/manage_self_hosted_runner.py register `
  --profile myia-po-2025-fast-guards
python scripts/ci/manage_self_hosted_runner.py verify `
  --profile myia-po-2025-fast-guards
python scripts/ci/manage_self_hosted_runner.py teardown `
  --profile myia-po-2025-fast-guards
```

Sans `--apply`, ces commandes observent l'état local et impriment un plan JSON déterministe. Elles ne téléchargent rien, ne créent aucun compte, n'écrivent aucun fichier, ne contactent pas GitHub et ne modifient aucun service. Codes retour : `0` plan/état valide, `1` précondition de sécurité refusée, `2` profil ou état illisible.

### Installation ultérieure

`install --apply` est réservé à une session d'activation autorisée et élevée. Il exige `COURSIA_RUNNER_ACCOUNT_PASSWORD` dans l'environnement, puis :

- télécharge uniquement l'archive Windows x64 officielle épinglée ;
- compare son SHA-256 au pin committé avant extraction ;
- refuse les chemins absolus, traversals, symlinks et flux alternatifs NTFS dans le ZIP ;
- extrait dans un staging puis renomme atomiquement ;
- crée un compte local standard dédié et refuse tout compte préexistant/non possédé ;
- retire l'héritage ACL du répertoire runner ;
- ajoute des refus de lecture explicites sur tout le répertoire `.secrets/`, SSH et `GitHub CLI/hosts.yml` ;
- écrit un manifeste local qui borne les ressources que le teardown peut retirer.

Un hash faux, un chemin sensible absent, un compte administrateur ou un état partiel fait échouer l'installation. Aucun fallback vers `LocalSystem`, `NetworkService` ou le compte interactif n'est admis.

### Bouton d'enregistrement — ne pas presser pendant la préparation

`register --apply` est le geste d'activation. Il exige :

- une installation conforme ;
- `GITHUB_RUNNER_REGISTRATION_TOKEN` ;
- `COURSIA_RUNNER_ACCOUNT_PASSWORD`.

Le gestionnaire transmet les secrets via les entrées upstream `ACTIONS_RUNNER_INPUT_*` du runner, et jamais via `--token` ou `--windowslogonpassword` dans la ligne de commande. L'environnement enfant est construit depuis une allowlist et n'hérite ni de `GH_TOKEN`, ni de `GITHUB_TOKEN`, ni du profil interactif. L'invocation fixe `--unattended --ephemeral --replace --runasservice` et les trois labels exacts.

Le token d'enregistrement ne transite jamais par un commit, une PR, un commentaire GitHub ou un dashboard. Le canal éventuel est un DM RooSync privé avec autodestruction adaptée. La commande `register --apply` ne doit être exécutée qu'après un geste explicite du user ou du coordinateur.

### Vérification de l'isolation

Le mode à blanc vérifie manifeste, version, labels et état. `verify --apply`, lors de l'activation contrôlée, exécute sous le compte runner un probe réel qui exige quatre résultats :

1. lecture d'un fichier de contrôle placé dans `.secrets/` refusée ;
2. lecture SSH refusée ;
3. lecture de la configuration/keyring `gh` interactive refusée ;
4. écriture puis suppression dans le workdir réussie.

`whoami` ne suffit pas. Un fichier absent ou une erreur ambiguë n'est jamais assimilé à un refus d'accès réussi. Le probe et son résultat temporaire sont supprimés dans tous les cas.

### Teardown symétrique

`teardown --apply` n'agit que si le manifeste prouve la propriété du chemin et du compte. Pour un runner enregistré, il exige `GITHUB_RUNNER_REMOVAL_TOKEN`, transmis lui aussi par l'environnement upstream. Il arrête et désinstalle le service, désenregistre le runner, copie `_diag` hors workdir, refuse de continuer si un secret fourni apparaît dans les logs, retire les ressources possédées, les ACE et le compte dédié. Un second passage sur un état absent est un succès explicite sans action.

Les logs conservés restent locaux et hors du dépôt. Le contrôle distant « zéro runner enregistré » et la preuve d'un job réel appartiennent à la tranche d'activation, car ils nécessitent l'API GitHub.

## Limite des runners éphémères — et le contrôleur de ré-enregistrement

Un runner `--ephemeral` traite au plus un job puis doit être ré-enregistré : chaque job consomme l'inscription. Le gestionnaire prépare une invocation unique ; il ne crée ni boucle permanente, ni broker de tokens. **La décision est prise** (ai-01, DM 2026-08-28T14:33Z) : un contrôleur de ré-enregistrement supervise l'invocation unique — pas de JIT (il exigerait le broker de tokens que cette page refuse), pas de one-shot (ce n'est pas de la capacité). L'éphémère est préservé : chaque job garde une inscription fraîche, donc un token négocié à chaud à chaque cycle. Un runner persistant n'est pas un raccourci acceptable.

Le contrôleur est `scripts/ci/runner_controller.py` :

| Commande | Effet |
|---|---|
| `status` | État distant + plan, aucun effet de bord. |
| `ensure --apply` | **Idempotent** : runner online → no-op ; absent → token frais via `gh` + `register` + `verify` du gestionnaire. Sans `--apply`, imprime le plan JSON. |
| `deregister --apply` | Arrêt propre : `config.cmd remove` avec token de retrait. L'installation demeure ; l'état redevient « préparé, pas activé ». |
| `task-install --apply` | Enregistre la tâche planifiée `CoursIA-Runner-Controller` (tick 60 s, limite d'exécution 10 min, `IgnoreNew`) qui déclenche `ensure --apply`. **C'est le bouton** — exige une session élevée. L'action passe par un lanceur `wscript.exe` masqué, réécrit à chaque installation dans `<racine>/launchers/controller-task.vbs` : une action de tâche modifiée à la main serait annulée au prochain `task-install` (#24706). |
| `task-remove --apply` | Retire la tâche (retour arrière du bouton). Second passage sur une tâche absente = succès explicite. |

Le tick ne fait quasiment rien quand le runner est online (une lecture d'API) : autant de passages que de minutes, un seul état stable. L'action de la tâche lit le mot de passe du compte dédié dans le fichier machine local conventionnel (`<racine-parent>\secrets\runner_pwd.txt`, jamais dans le dépôt), négocie tout le reste à chaud et journalise dans `<racine-parent>\logs\controller.log`. Le token d'enregistrement ne transite jamais par argv, commit, PR, commentaire ou dashboard, et est retiré de l'environnement après chaque cycle.

**Geste d'activation** (ai-01 ou user, session élevée) : `python scripts/ci/runner_controller.py task-install --profile <profil> --apply`, puis observer `logs\controller.log` et `gh api repos/jsboige/CoursIA/actions/runners`.

**Geste de retour arrière** : `task-remove --apply` (la machine cesse de ré-enregistrer), puis laisser le job courant consommer l'inscription — ou `deregister --apply` pour l'arrêt immédiat. Le teardown complet du gestionnaire (compte, ACL, arborescence) reste disponible en dernier recours.

**Nom de route (2026-08-28, mesuré firsthand sous `myia-ai-01`)** : la route de retrait est `POST /actions/runners/remove-token`, **pas** `removal-token`. Les trois mesures sous une même identité non-admin lèvent l'ambiguïté : `registration-token` → **403**, `remove-token` → **403** (la route existe, seul le droit manque), `removal-token` → **404** (la route n'existe pas). Il n'y a donc **aucune asymétrie d'API** entre l'enregistrement et le retrait — le 404 initialement observé venait du nom de route erroné, corrigé ici. L'élévation reste requise pour l'appel réel (201 sous identité admin, cf. `registration-token` mesuré par po-2024) : `deregister --apply` échoue fail-closed sous identité non-admin, ce qui est le comportement voulu.

## Provisionnement Python du tool-cache (option a2)

`windows-self-hosted-tests.yml` conserve `actions/setup-python`. Les deux alternatives ont été écartées sur preuve (arbitrage #13217, 2026-08-27) :

- **Python machine sans `setup-python`** (PR #13233, fermée) : le compte dédié `.\coursia-runner` n'a aucun `python` dans son PATH — les installations per-user de `C:\Users\<worker>\AppData\Local\Programs\Python` sont hors PATH système et hors ACL du compte service. Mesuré au run 33087876304 : « The term 'python' is not recognized » (`Install test dependencies`, 2 s).
- **Install all-users + PATH** (option a1) : fonctionnelle mais exige une passe UAC ; non retenue tant que l'alternative sans UAC existe.

Sur un runner éphémère sans provisionnement, le premier `setup-python` télécharge l'interpréteur et son `setup.ps1` est bloqué par l'ExecutionPolicy du compte service (défaut fondateur de #13217). La voie retenue, déployée et mesurée sur po-2024 : **seeder le tool-cache du runner avec un Python épinglé et son stamp de complétude**, pour que `setup-python` trouve l'interpréteur en cache local et n'exécute jamais `setup.ps1` — zéro téléchargement, zéro script d'installation.

### Le stamp est la pièce critique

Un seed sans stamp échoue en détruisant le seed. Sans fichier `x64.complete`, `tc.find()` répond « was not found in the local cache » ; `setup-python` télécharge, et son `setup.ps1` **trouve le dossier seedé, le supprime, puis copie uniquement l'installeur** — l'archive `actions/python-versions` embarque un exécutable, pas un arbre — et échoue en l'exécutant sous le compte service (`0x80070005`, reproduit hors job). Avec le stamp : cache hit immédiat.

### Procédure (mesurée sur po-2024)

1. Installer Python 3.11.9 **per-user** (python.org, hors UAC) sur le compte interactif du worker.
2. Peupler le tool-cache par `robocopy` vers `<work>\_tool\Python\3.11.9\x64\` sous le compte `.\coursia-runner` (2820 fichiers) — si le compte interactif peut écrire sous `_work\_tool` (ACL par profil), le robocopy direct suffit ; sinon l'exécuter as `coursia-runner`.
3. Écrire le stamp vide `<work>\_tool\Python\3.11.9\x64.complete` — **frère** du répertoire `x64\`, jamais dedans. `@actions/tool-cache` compose `<cache>/<tool>/<version>/<arch>` puis teste ce **même** chemin suffixé de `.complete` : `find()` évalue `fs.existsSync(cachePath) && fs.existsSync(cachePath + '.complete')`, et `_completeToolPath()` écrit `markerPath = folderPath + '.complete'`. Un marqueur placé *dans* `x64\` n'est donc jamais lu — `tc.find()` répond « not found », et le seed est détruit au premier job par le `io.rmRF(folderPath)` de `_createToolPath()`.
4. Vérifier sous le compte service : `python --version` → `3.11.9` et `pip --version` → 24.0 (le témoin `TOOL_PYOK 3.11.9` des runs de preuve).

Le tool-cache et le stamp persistent sous `_work` entre jobs éphémères : les ré-enregistrements suivants gardent le cache hit.

### Preuves mesurées (po-2024, 2026-08-27)

- run 33092567324 (main, 16:19Z) : `setup-python` **success** (cache hit), pip success, pytest 39 passed / 1 failed — l'échec résiduel était le bug d'invariant #13238, sans rapport avec le provisionnement ;
- run 33093119578 (branche, 16:25Z) : **42 passed**, conclusion success ;
- run de contrôle sans stamp : `0x80070005`, le dossier seedé détruit par `setup.ps1` (mécanisme ci-dessus).

### Ré-enregistrement sans UAC (chaîne po-2024)

Chaque `workflow_dispatch` consomme l'enregistrement éphémère (un job, un runner) : la chaîne de ré-enregistrement doit donc tourner sans intervention élevée. Mise au point sur po-2024 (2026-08-27) :

- **tâche planifiée `CoursIA-Runner-Activate`** : exécute périodiquement le `register --apply` du gestionnaire (les secrets d'enregistrement restent transmis par l'environnement upstream, jamais en ligne de commande) ;
- **listener interactif lancé sous le compte dédié** : le service runner démarre dans la session du compte `.\coursia-runner`, sans élévation ;
- résultat mesuré : dispatch 16:00Z pris par un runner ré-enregistré automatiquement — « la machinery vit » sans passe UAC par cycle.

Le stamp `_work\_tool` (section précédente) persiste à travers ces cycles : le cache hit survit aux ré-enregistrements.

Diagnostic complet et arbitrage : #13217. Chantier runners : #12704.

## Runner Linux conteneurisé (po-2024, mission #13378)

Le volet Linux du chantier passe par **Docker plutôt que WSL nu** (décision user relayée par ai-01, dispatch 2026-08-31) : isolation (conteneur jetable vs compte Windows sous ACL), éphémérité native (cycle de vie porté par `docker run --rm`, pas de ré-enregistrement à orchestrer côté service), plafonnement ressources par le daemon.

**Contexte** : `scripts/ci/docker/linux-runner/` (Dockerfile — runner 2.336.0 linux-x64 épinglé par SHA-256 officiel, utilisateur non-root, aucun montage hôte ; entrypoint — enregistrement via `ACTIONS_RUNNER_INPUT_*` uniquement, jamais `--token` en argv).

**Lancement cappé** (contraintes user : la machine sert aussi de workstation GPU + interactive — l'hôte prime sur la CI) :

```bash
TOKEN=$(gh api repos/jsboige/CoursIA/actions/runners/registration-token --jq .token)
docker run --rm -d --name coursia-linux-runner \
  --cpus=3 --memory=4g --pids-limit=384 \
  --security-opt=no-new-privileges \
  -e ACTIONS_RUNNER_INPUT_TOKEN="$TOKEN" \
  -e ACTIONS_RUNNER_INPUT_URL=https://github.com/jsboige/CoursIA \
  -e ACTIONS_RUNNER_INPUT_NAME=myia-po-2024-linux-docker \
  -e ACTIONS_RUNNER_INPUT_LABELS=self-hosted,coursia-ephemeral,coursia-linux \
  coursia-linux-runner:2.336.0
```

Pas de `--gpus` (aucun passthrough GPU, par design). Le runner `--ephemeral` traite **au plus un job** puis se désenregistre et le conteneur `--rm` disparaît : un dispatch = un job = un conteneur.

**Ce cycle mono-job est le facteur limitant nommé par le census #13378** — pas la compatibilité des workflows. Un `docker run` isolé plafonne donc la concurrence à 1, ce qui ne débraye rien : c'est le superviseur ci-dessous qui lève ce plafond.

### Superviseur — le plafond de 1 job se lève par N boucles

`scripts/ci/docker/linux-runner/supervise.sh` (livré 2026-09-01, finalisation du volet laissé en conception). Un slot = une boucle `while` qui relance un conteneur dès que le précédent meurt ; **N slots = N jobs concurrents**. C'est toute la différence entre le conteneur et le service Windows : côté Windows, chaque ré-enregistrement est une tâche planifiée à orchestrer ; ici c'est un `docker run` de plus, gratuit et parallélisable.

```bash
scripts/ci/docker/linux-runner/supervise.sh pin        # epingle le contexte hors arbre (#16134)
docker build -t coursia-linux-runner:2.338.0 "$COURSIA_RUNNER_PINNED_CTX"
scripts/ci/docker/linux-runner/supervise.sh start 2   # 2 slots concurrents
scripts/ci/docker/linux-runner/supervise.sh status
scripts/ci/docker/linux-runner/supervise.sh stop      # gracieux : les jobs en cours finissent
```

Le **build se fait depuis l'épingle** (`pin`, défaut `$STATE_DIR/image-context`), pas depuis le checkout : le garde de fraîcheur #14801 compare l'image à cette copie épinglée, et un checkout de branche ou une édition non commitée n'invalident plus le parc (#16134 — l'incident du 2026-09-14 : 1 h 15 de flotte morte parce que le garde comparait l'arbre vivant). Après un merge qui touche `entrypoint.sh` ou `work_cache_health.sh` : `pin` (qui publie le diff d'empreintes), rebuild, restart.

Trois points de conception qui ne sont pas négociables :

- **La boucle vit sur l'hôte, jamais dans l'image.** Le `registration token` vaut 1 h et est jetable : il en faut un neuf à chaque démarrage de conteneur. Le fetch exige `gh` authentifié avec droit admin sur le dépôt — ces credentials ne descendent jamais dans le conteneur, qui ne reçoit que le token par `-e`, comme l'exige déjà `entrypoint.sh`.
- **L'arrêt est gracieux par défaut** (sentinel `~/.coursia-runner/stop`) : plus aucun conteneur n'est lancé, mais le job en cours va à son terme. Tuer un job en vol produirait un rouge qui ne veut rien dire.
- **N appartient à po-2024, pas à ai-01.** Le défaut est 2, volontairement bas. La clause de souveraineté ci-dessous prime sur toute décision d'élargissement.

**Labels dédiés** : le jeu `{self-hosted, coursia-ephemeral, coursia-linux}` (second jeu admis par `check_self_hosted_runner_policy.py`) route uniquement vers le conteneur — un dispatch Windows ne peut jamais y atterrir, un job Linux ne peut jamais atterrir sur un runner Windows. Mélanger les deux jeux reste une violation (`RUNNER_LABELS`).

**État déployé le 2026-09-01 (po-2024, inventaire GitHub firsthand ~20:27Z)** : 2 slots `myia-po-2024-linux-docker-1/-2` `[online]`, labels `{self-hosted, coursia-ephemeral, coursia-linux}`, image 2.336.0, lancés par `supervise.sh start 2`. **Preuve d'identité rendue** : run 33554804211 — `Runner name: 'myia-po-2024-linux-docker-1'`, `runner.os=Linux`, job 1 m 51 s, conclusion success. Empreinte au repos mesurée sur les deux conteneurs : ~40,5 MiB / 4 GiB chacun, CPU ~0 %, PIDS 14-18. **Empreinte sous charge** (deux jobs organiques concurrents, ~21:55Z) : CPU 113 % et 161 % (cap 300 %), MEM 187 MiB et 498 MiB (cap 4 GiB), PIDS 52 et 50 (cap 384) — la jambe tient N=2 concurrent sans approcher les caps. La boucle de supervision est prouvée : après la mort éphémère du conteneur post-job, ré-enregistrement automatique observé et runners repassés `[online]`.

La leçon qui a fondé cette preuve reste écrite noir sur blanc : cette page a déjà décrit une conception comme un état déployé — l'inventaire du matin même (2026-09-01) montrait un registre à **un seul** runner Windows, label `coursia-linux` orphelin nulle part, image jamais construite. Tant qu'aucun job n'a rendu la preuve d'identité (`RUNNER_OS = Linux` dans les logs), aucun vert de cette chaîne ne prouve quoi que ce soit — leçon po-2024 du run 33178577527, où l'échec s'était produit *pour la mauvaise raison* (ACE manquante) et aurait pu passer pour un succès de routage.

L'image expose `python` nu (`python-is-python3`) pour les workflows stdlib-only (le `check-navlinks` du job 100021313259 avait échoué `exit 127 "python: not found"` avant cela), et les slots montent le volume `coursia-runner-toolcache` sur `/opt/hostedtoolcache` (`RUNNER_TOOL_CACHE`) pour que les actions `setup-*` ne re-téléchargent pas leurs outils à chaque conteneur éphémère. Après toute modification du Dockerfile : rebuild (même tag), puis roulement des slots — `docker kill` des conteneurs vérifiés `busy=false` (la boucle relance sur la nouvelle image ; les slots occupés se soignent seuls au tour suivant). **Le check `busy=false` échoue en silence par deux chemins mesurés** : `jq` est absent de l'hôte Ubuntu (il vit dans l'image), et `gh api` ne supporte pas `--arg`. Forme canonique — côté Windows (gh embarque jq), nom littéral interpolé, **fail-closed** :

```bash
busy=$(gh api repos/jsboige/CoursIA/actions/runners --jq ".runners[] | select(.name==\"$name\") | .busy")
rc=$?; [ $rc -eq 0 ] && [ -n "$busy" ] || { echo "check FAILED rc=$rc busy='$busy'"; exit 1; }
```

Re-vérifier **par slot juste avant chaque kill** : un job peut être pris entre l'inventaire et le geste. Un `busy` vide capturé sans contrôle de `rc` n'est pas une vérification — l'égalité `!= "true"` passe et le kill part non vérifié.

**Cache de dépôt persistant (#14285, 2026-09-02)** : chaque slot monte en plus un volume dédié `coursia-runner-work-<slot>` sur `/home/runner/_work`. Sans lui, `--rm` détruisait le clone avec le conteneur et `actions/checkout` re-clonait le dépôt **entier à chaque job** — mesure #14285 : checkout 80-148 s (contre 40-51 s sur `ubuntu-latest`), ~97 % du temps du job, pour un pack de 3,54 GiB. Avec le volume, checkout trouve un clone existant et fait un `git fetch` incrémental ; son `clean` par défaut nettoie l'arbre entre jobs. Un volume **par slot** (jamais partagé : deux jobs concurrents se battraient sur le même `.git`), ~4 GiB par slot sur le disque hôte. **Contrôle d'acceptance** : le premier job après création du volume paie encore le clone complet (attendu) ; si le **second** job paie le même prix, le volume n'est pas pris en compte et le correctif est inerte. **Garde liée** : la persistance de `_work` n'est sûre que tant qu'aucun code de fork n'atteint ces runners (~95 forks étudiants) — si la garde fork saute, ce volume devient un vecteur inter-jobs et la persistance doit être retirée **avant** d'ouvrir un trigger `pull_request`.

**Pool d'attente PR-gate — `waiters [N]` (#13363, 2026-09-02)** : le PR gate agrège jusqu'à 35 min en polling, occupant un slot d'exécution pendant que les jobs réels attendent derrière. `supervise.sh waiters [N]` (défaut 24) lance N slots sur le label dédié `{self-hosted, coursia-waiter}` — **jamais `coursia-linux`**, aucun job d'exécution ne doit leur atterrir (aucun workflow ne demande ce label aujourd'hui ; la bascule du gate dessus est l'item B, ai-01). Caps volontairement légers (1 cpu / 1g / 128 pids), pas de volume toolcache/_work : un slot d'attente ne coûte rien, il sur-provisionne le gate par design. L'organe d'extinction #13378 compte par label `coursia-linux` : les waiters lui restent invisibles (les offline de la famille n'y figurent pas). Registre : ~24 runners de plus (le plafond de runners par dépôt GitHub peut refuser l'enregistrement au-delà de la limite du plan — mesurer le compte réel à l'acceptance post-déploy). Roll : `stop` → `waiters 24` → ai-01 bascule le gate.

Routage (décision coordinateur) — **tranche 1 portée par #14148, MERGED le 2026-09-02 (merge `9bac9cd5d`)** : 11 workflows passent désormais sur les labels `coursia-linux`, sous la règle « allowlist du checker `check_self_hosted_runner_policy.py` + garde universelle de fork/payload + timeout + `permissions: read` ». Le reste des 93 jobs `ubuntu-latest` du census #13378 demeure sur GitHub-hosted tant que l'empreinte n'a pas été mesurée sur des jobs réels — l'élargissement (tranche 2, N slots) reste décision coordinateur après 24 h de vert sur la tranche 1.

> **Geste d'urgence (écrit le 2026-09-02, po-2024, AVANT d'en avoir besoin).** Si les 11 workflows routés restent **queued indéfiniment** (superviseur mort, plus aucun runner `coursia-linux` `[online]`, le `PR gate` agrégeur ne complète jamais — en particulier si `supervise.sh` tournait dans une session et que la session a expiré, cf. §persistance), le **repli d'urgence** ramène les 11 workflows sur GitHub-hosted en un geste :
>
> ```
> git revert 9bac9cd5d    # revert du merge de #14148 : les 11 workflows repartent sur ubuntu-latest
> ```
>
> **N'est PAS un traitement du fond** : il republie la tranche 1, il ne répare pas la persistance. C'est une sortie de crise, à faire quand le service CI est coupé et que le fix de persistance n'est pas encore en place — après quoi la tranche 1 sera re-routée à nouveau une fois la persistance validée. Le revert est préférable à un `workflow_dispatch` manuel : il restaure l'état antérieur connu, et il est lui-même revertable une fois le superviseur relancé.

**Le gestionnaire ne bloque pas.** `manage_self_hosted_runner.py` et `self_hosted_runner_profiles.json` sont Windows-only *par validation* (« must pin an official Windows x64 archive ») : ils ne peuvent pas porter un profil Linux aujourd'hui. Ce n'est pas un blocage — `supervise.sh` fonctionne sans eux, sans aucune PR préalable. Étendre le gestionnaire aux profils Linux est une **PR de suivi**, jamais la condition du débrayage.

Si l'empreinte mesurée pendant un job gêne la workstation (training GPU, sessions interactives), on **réduit les caps ou on arrête**, et on le signale à ai-01.

### Persistance du POOL D'ATTENTE — `coursia-waiters.service`, déployée sur ai-01 (#14612, #14846)

La section ci-dessous décrit la persistance de la jambe d'**exécution** (`start N`, label `coursia-linux`). La jambe **d'attente** (`waiters N`, label `coursia-waiter`) n'en avait aucune, **sur aucune machine** : ni unité installée, ni même copie de référence dans `persist/`. Elle était lancée à la main dans une session et mourait avec elle — la panne que la section suivante existe pour supprimer, restée entière sur l'autre jambe.

**Ce que ça a coûté, mesuré le 2026-09-07.** Les 12 waiters d'ai-01 étaient morts depuis 15:40Z la veille (dernier `Listening for Jobs`, zéro conteneur sur l'hôte, 12 inscriptions `offline` fantômes côté GitHub). po-2024 était donc **fournisseur unique** du label. Quand ses conteneurs se sont mis à être fauchés à ~10 min, le `PR gate` — check **requis** — a échoué **6 fois sur 6** entre 00:06Z et 00:40Z : gel de tous les merges de la flotte. C'est très exactement le point unique de défaillance que **#14612** nomme, et la deuxième occurrence du gel décrit par **#14846**.

**L'unité.** `coursia-waiters.service` est la jumelle de `coursia-runner.service` (mêmes `Wants=docker.service`, `Restart=always`, `Nice=10`), avec trois écarts délibérés :

| | Jambe d'exécution | Jambe d'attente |
|---|---|---|
| Commande | `supervise.sh start N` | `supervise.sh waiters N` |
| Label servi | `coursia-linux` | `coursia-waiter` |
| `STATE_DIR` | `/var/lib/coursia-runner` | **`/var/lib/coursia-waiters`** |
| `TimeoutStopSec` | 900 s (un `lake build` en vol) | 120 s (un slot d'attente ne porte pas de build long) |

**Le `STATE_DIR` dédié n'est pas cosmétique — c'est la seule subtilité du montage.** `supervise.sh` pose sa sentinelle d'arrêt gracieux en `"$STATE_DIR/stop"`, et `cmd_waiters` **refuse de démarrer** tant qu'elle est présente (`sentinel STOP pose -- arreter d'abord`). Partager le state dir aurait donc fait qu'un `systemctl stop coursia-runner` empêche le pool d'attente de redémarrer : deux jambes conçues comme indépendantes, couplées en silence par un fichier, et un couplage qui ne se serait manifesté qu'au pire moment — pendant un arrêt de maintenance de l'autre jambe.

**Acceptance — elle se mesure au registre, jamais au service.** `systemctl is-active` rend `active` dès que la boucle tourne, y compris si aucun conteneur ne s'enregistre (token illisible, mauvais `DOCKER_HOST`, plafond de runners du plan atteint). Le seul contrôle qui répond est le compte de runners **en ligne** :

```bash
GH_TOKEN=$(gh auth token --user jsboige --hostname github.com)   gh api "repos/jsboige/CoursIA/actions/runners?per_page=100"   --jq '[.runners[] | select(.name|startswith("myia-ai-01-linux-waiter"))]
        | "online=\([.[]|select(.status=="online")]|length)"'
```

Mesure au déploiement (2026-09-07T00:39Z) : **`online=12`**, 12 conteneurs `Up` sur l'hôte, et deux slots `busy` dans la minute suivante.

**Déploiement sur une autre machine** : copier les deux fichiers de `persist/` vers `/usr/local/bin/` et `/etc/systemd/system/`, ajuster `COURSIA_RUNNER_WAITER_NAME_PREFIX` (défaut `myia-ai-01-linux-waiter`) et le `N` de l'`ExecStart`, puis `systemctl enable --now`. Ne **pas** relancer `supervise.sh waiters` à la main en session : c'est précisément ce que cette unité remplace.

### Persistance du superviseur — déployée sur po-2024 (systemd dans Ubuntu + holder WSL)

`supervise.sh` vit dans une session : si elle meurt, les slots en ligne consomment leur inscription au prochain job et rien ne les relance. Le déploiement durable est **posé et mesuré sur po-2024** (2026-09-02, mandat user « Il faut du persistant !!! ») : les slots ont quitté Docker Desktop pour la distro **Ubuntu sous systemd**, et le réveil de la distro est **tenu** par un processus holder Windows. Copies de référence committées dans `scripts/ci/docker/linux-runner/persist/`.

**Architecture (3 étages)** :

1. **Étage Linux (systemd)** — la distro Ubuntu tourne avec systemd en PID 1. `docker-ce` (pas Docker Desktop) est épinglé sur `/var/run/docker-ce.sock` via un drop-in `docker.service.d/coursia-socket.conf`. L'unité système `coursia-runner.service` (`Requires=docker.service`, `Restart=always`, `TimeoutStopSec=900`) exécute le wrapper `/usr/local/bin/coursia-runner-start.sh start 4` : il relit le token admin GitHub à **chaque invocation** depuis `master.env` côté Windows (`/mnt/c/...` via `sed` + `tr -d '\r'` — un CRLF tuerait la valeur ; le token ne vit jamais dans la distro ni dans un argv), exporte `DOCKER_HOST`/`GH_TOKEN`/`COURSIA_RUNNER_STATE_DIR=/var/lib/coursia-runner`, puis `exec supervise.sh start N`. `ExecStop` passe par l'arrêt gracieux (sentinel) : un job en vol va à son terme.
2. **Étage pont (tâche planifiée)** — `CoursIA-LinuxRunners` (`InteractiveToken`, `LeastPrivilege`, logon) exécute `launch-runner.sh` : il ne fait rien lui-même, il invoque le holder et rend son rc.
3. **Étage holder (la pièce non négociable)** — `hold-runner.ps1` spawn un processus `wsl.exe` **détaché** qui exécute `systemctl start coursia-runner.service && exec sleep infinity`. Tant que ce processus vit, une session client WSL existe et **la distro ne peut pas être reapée**.

#### Nombre de slots au démarrage sur ai-01

L'unité ai-01 lance `coursia-runner-start.sh` sans nombre codé dans `ExecStart`. Le wrapper lit `COURSIA_RUNNER_SLOTS` au démarrage : **1 slot par défaut**, **2 au maximum**. L'override à 2 n'est à poser qu'après que la porte mémoire de Maintenance est VERTE ; la valeur prudente de 1 évite que le prochain démarrage WSL ressuscite le pool à 8, 10 ou 14 slots. Une valeur supérieure à 2 est refusée par le wrapper.

Cette configuration ne lit pas encore automatiquement le fichier de la sonde mémoire. Le script de sonde est piloté côté Windows, et son interprétation fraîche/fail-closed dans le superviseur WSL demande un contrat dédié ; le garde de budget existant ne remplace pas la porte de marge disponible. Pour l'instant, toute augmentation reste un choix explicite de configuration après mesure VERTE, jamais un redémarrage automatique du pool éphémère.

Les runners réservés `myia-ai-01-linux-main-2` et `-3` sont distincts du pool du service : `docker stop` les laisse arrêtés malgré `restart: unless-stopped`. Ils ne sont remis en service que par une action explicite (`docker start` ou la procédure `create-main-slot.sh --apply`), pas par le démarrage de `coursia-runner.service`. Le runner `linux-main-1` et les waiters ne sont pas modifiés par ce réglage.

La pose de cette configuration sur la machine est préparée par `scripts/ci/docker/linux-runner/persist/ai-01/pose-runner-slots.sh` : son `--dry-run` rend le `diff -u` des cinq fichiers — le wrapper d'abord, puis l'unité, puis les trois drop-ins — sans rien écrire, et son `--check-effective` refuse un `ExecStart` numérique qui subsisterait dans `systemctl cat coursia-runner.service`. L'installeur `install-coursia-units.sh` porte le même refus : il n'installe pas les deux drop-ins que la famille `start` portait encore, et il ne conclut pas sur un `ExecStart` numérique résiduel. Le geste de pose reste à Maintenance ; aucun de ces instruments ne l'exécute.

**Pourquoi le holder est obligatoire — mesure décisive du 2026-09-02** : un appel `wsl.exe` one-shot ne suffit **jamais**. Séquence mesurée : 4 slots `[online]` → sortie du dernier client wsl → **moins de 3 minutes plus tard, distro morte** (`wsl -l --running` : Ubuntu absente ; GitHub : `online: 0`) — avec systemd en PID 1, le service actif et les conteneurs lancés. WSL reape la distro au départ du dernier client, quel que soit son état interne. Ce constat **unifie** tous les échecs de réveil one-shot observés : le pont logon qui « rend rc=0 » sans jamais remonter les slots, et la tâche S4U d'un autre hôte « rc=0 sans rien démarrer » — le rc=0 dit que la demande a été acceptée, pas que la distro a survécu au client. `wsl -l --running` (listage pur, qui ne réveille pas les distros) est le seul instrument de liveness qui ne confonde pas la mesure.

**Mesures d'appoint** :

- **Guerre de flap name-replace** : enregistrer un runner sous un nom existant **remplace** l'entrée (« Successfully replaced the runner »). Deux superviseurs sur les mêmes noms → boucle auto-entretenue `Error: Conflict / Retrying until reconnected` (cadence ~2 min < TTL session ~3 min : ça ne converge jamais). Correctif mesuré : arrêt complet **~5 min** (purger TOUTES les sessions), puis start unique → 4/4 online en 20 s. Corollaire : la bascule Docker Desktop → Ubuntu **remplace** les entrées, elle ne les duplique pas.
- **S4U exige l'élévation** : `Register-ScheduledTask -LogonType S4U` est refusé sans admin (« Accès refusé », même `RunLevel Limited`). La tâche boot `CoursIA-LinuxRunners-Boot` (S4U + `AtStartup`, script prêt) attend **un clic UAC** du user — le pont logon couvre le cas nominal en attendant. Limite connue du pont `InteractiveToken` : le holder meurt à la fermeture de session ; la tâche S4U boot la relance avant le logon.

**Recette de réplication** (un autre worker) : installer docker-ce dans la distro + drop-in socket → poser le wrapper et l'unité (`persist/coursia-runner-start.sh`, `persist/coursia-runner.service`, en adaptant `NAME_PREFIX` et N) → `systemctl enable --now coursia-runner` → créer la tâche logon qui appelle `persist/launch-runner.sh` (elle appelle le holder local) → valider par le protocole de mesure ci-dessus (tuer la distro, déclencher la tâche, **attendre 3+ min sans aucun appel wsl**, puis lister). L'installation d'un mécanisme permanent d'enregistrement reste un geste explicite (coordinateur ou user), jamais silencieux.

### Cache d'archives d'actions — le rouge « Set up job » n'était pas un défaut du dépôt (#14853)

Un job qui meurt sur `Set up job` **avant le moindre checkout** porte un rouge requis que rien dans le dépôt n'explique — et qu'aucune PR ne peut réparer. La cause est en amont du dépôt : codeload sert les archives d'actions à un débit qui oscille (mesure #14853 du 2026-09-06 : **1 936 à 39 530 o/s**). Sous ~16 Ko/s, l'archive de `actions/setup-python` (**1 569 541 octets**, mesurés) demande plus de 100 s, le runner abandonne ses trois tentatives, et le job échoue sur `Set up job`.

Ces archives sont par construction **identiques à chaque run**. Le runner sait les lire depuis un répertoire de cache : l'image les embarque donc une fois, au build, au lieu de les re-télécharger à chaque job.

**La convention de nommage se lit dans le source du runner, elle ne se devine pas** — `src/Runner.Worker/ActionManager.cs`, `PrepareRepositoryAsync`, vérifié au pin `v2.337.0` (prédécesseur du `RUNNER_VERSION` courant) et sur `main` :

```
$ACTIONS_RUNNER_ACTION_ARCHIVE_CACHE/<owner>_<repo>/<sha_resolu>.tar.gz
```

Deux pièges font échouer un cache écrit « au feeling » :

- le `/` de `owner/repo` devient `_`, et le nom s'arrête au **dépôt** : `github/codeql-action/init@v4` et `.../analyze@v4` sont deux entrées `uses:` mais **une seule** archive, sous `github_codeql-action/` ;
- la clé est le **SHA résolu**, jamais le tag : `actions/setup-python@v5` ne se cache pas sous `v5.tar.gz`.

`scripts/ci/docker/linux-runner/seed_action_cache.py` résout donc tag → SHA **au build**, avec le même mécanisme que le runner (`git ls-remote`, deref `^{}` des tags annotés), pour que la clé écrite au build soit exactement celle que le runner cherchera au run. Il échoue si une seule action manque : un cache partiel serait un fix qui a l'air fait et ne l'est pas (`--allow-partial` existe pour l'assumer explicitement).

**Preuve mesurée** (build local du 2026-09-13, `docker run --rm --entrypoint sh` sur l'image construite) : 11 dépôts, 13 actions, toutes en `runner:runner`, et notamment

```
/opt/actions-cache/actions_setup-python/a26af69be951a213d495a4c3e4e4022e16d87065.tar.gz   1 569 541 o
```

— soit **le SHA même** présent dans le log d'échec de #14853, à la taille qu'il y mesurait : la clé écrite au build est bien celle que le runner recompute au run. L'image lean (`Dockerfile.lean`, `FROM coursia-linux-runner`) hérite du répertoire et des deux `ENV` par héritage de couche — aucun doublon.

**A4 de #14853 nomme une variable qui n'existe pas.** `ACTIONS_RUNNER_HTTP_TIMEOUT` n'est déclarée nulle part (`Constants.cs` du runner au pin `v2.337.0` ne porte que `ACTION_ARCHIVE_CACHE` et `SYMLINK_CACHED_ACTIONS`). Le levier réel est **`GITHUB_ACTIONS_RUNNER_HTTP_TIMEOUT`** (`Runner.Sdk/Util/VssUtil.cs`, deux sites), exprimé en **secondes**, clampé à **[100, 1200]**, valeur par défaut 100 — c'est cette valeur-là qu'il faut battre. Posé à 420 s, il sert de filet pour les actions **hors** cache : 1,5 Mo passe encore à ~3,7 Ko/s.

**Le garde** — `scripts/tests/test_action_cache_seed_guard.py` — rejoue la mesure sur `.github/workflows/*.yml` et compare l'ensemble obtenu à la liste `ACTIONS` du script. Sans lui, le trou est silencieux : un workflow ajoute `uses: actions/foo@v1`, personne ne touche la liste, et ce job continue de télécharger à la volée. Le scanner se valide par ses **faux négatifs** autant que par ses hits — deux pièges sont épinglés par un test chacun : la **négation du mot** (`# uses: actions/checkout@v4` commenté n'est pas une action) et les **deux formes YAML d'une étape** (`uses:` aligné sous un `name:` — 224 occurrences dans le corpus — et la forme en ligne de liste `- uses:` — 133 occurrences) : un motif qui n'en couvre qu'une laisse toute action écrite dans l'autre hors du cache sans que rien ne rougisse.

**Ce que cette tranche ne fait pas** : `ACTIONS_RUNNER_SYMLINK_CACHED_ACTIONS` (forme « dossier déployé » du même cache) n'est **pas** activée — elle exige d'extraire chaque archive selon une disposition stricte, et le runner retombe silencieusement sur le téléchargement en cas d'écart. C'est un second levier, pas A1 ; l'archive est la forme que A1 demande.

**Résiduel honnête** : A2/A3 (contrôles positif et négatif sur un **log de job** réel) ne sont pas satisfaits par cette tranche. Ils exigent une image **reconstruite et redéployée**, puis un job réel : la preuve qu'on peut apporter sans déploiement s'arrête au contenu de l'image, et c'est ce qui est mesuré ci-dessus.

#### A2/A3 — les contrôles positif et négatif, mesurés sur jobs réels (#16654)

Le résiduel ci-dessus est refermé le 2026-10-03 : image reconstruite (`docker build` du `linux-runner`, seed à 11 archives, `setup-python` à `a26af69be951a…` — le SHA même de la preuve A1) et **deux jobs réels** exécutés dessus (run `37093241932`, jobs `111117851523`/`111117939237`, tous deux succès), depuis un slot éphémère à **label unique** `seed-a23` enregistré par `ACTIONS_RUNNER_INPUT_*` puis désenregistré nativement après un job — aucun job de la flotte (pools `coursia-*`) ne peut atterrir sur ce label, et la flotte de production n'a pas été touchée : le contrôle démontre le comportement de l'image reconstruite, pas un redéploiement des slots po-2024.

**Où la preuve se lit** — pas dans le libellé du journal de job : « Download action repository » y figure **même sur hit** (c'est le nom d'étape, pas un événement réseau). La preuve vit dans le **journal de diagnostic du runner** (`/opt/runner/_diag/Worker_*.log`, niveau INFO) et dans l'état du répertoire de cache mesuré après le job (`docker cp` du conteneur mort, comparé à la baseline du build) :

| contrôle | diagnostic du runner (INFO, horodaté) | `/opt/actions-cache` après le job |
|---|---|---|
| **A2 — hit** : `actions/setup-python@<SHA seedé>` | `Found action archive '/opt/actions-cache/actions_setup-python/a26af69….tar.gz' in cache directory` ; **zéro** requête codeload, zéro « Save archive » | byte-identique à la baseline — aucune écriture |
| **A3 — miss** : `actions/setup-java@v4` (absent du seed) | cache consulté, non trouvé → `Save archive 'https://codeload.github.com/actions/setup-java/tar.gz/cf277c60…'` → `Request URL: … Http Status: OK` (~1 s) | **inchangé** |

**Le « cache enrichi » attendu par #16654 est réfuté par la mesure.** Sur miss, l'archive téléchargée atterrit dans `_work/_actions/_temp_<guid>/`, jamais dans le répertoire de cache : `ACTIONS_RUNNER_ACTION_ARCHIVE_CACHE` est **en lecture seule au runtime** — seule l'image (le seed au build) y écrit. Une action absente du seed se télécharge donc **à chaque job**, sans exception ni apprentissage. C'est le renfort de fait du garde zéro-trou (`test_action_cache_seed_guard.py`) : puisque rien ne peut enrichir le cache au run, seul le build ferme la porte.

Le workflow de contrôle vit sur une branche jetable (`ci/16654-seed-a23-control`, supprimée après capture) : le garde seed interdit par design la présence de `setup-java` sur `main`, ce qui est exactement le contrôle négatif voulu. Pour rejouer : reconstruire l'image, pousser une branche portant deux jobs `runs-on: [self-hosted, <label unique>]` (action seedée épinglée au SHA du build / action absente du seed), enregistrer un conteneur éphémère avec ce label, puis lire `Worker_*.log` et comparer le cache avant/après.

### Magasin d'objets partagé — le miroir du volume toolcache (#18225)

Le volume `_work` persistant par slot (#14285) a rendu le slot **chaud** nominal, mais il ne dit rien du **retour au froid** : un clone purgé, un slot neuf, un `_work` écarté par le garde d'intégrité redescendent l'historique entier en HTTPS — **5,49 Gio mesurés** par retour au froid, et ~2 353 `_work` écartés en neuf jours sur le pool persistant de po-2026. Le miroir bare local casse ce coût : l'historique traverse le réseau **une fois pour N slots**.

La recette vient de `persist/po-2026/pool.sh` (où elle tourne sur l'hôte) ; ici le volume est un **volume docker**, que l'hôte ne voit pas — donc les gestes git s'exécutent dans un conteneur jetable de la **même image** (git y est, l'uid est `runner` comme les slots, et le volume toolcache lui appartient déjà). Deux moitiés :

| Moitié | Où | Ce qu'elle fait |
|---|---|---|
| **Productrice** | `supervise.sh` (`mirror_loop`, lancé par `start` et `lean`) | `bootstrap` une fois (geste **hors bande**), puis refresh incrémental (`fetch --prune`), throttle 300 s tenu par un horodatage **dans le volume** + `flock` non bloquant — deux boucles (pool docker, pool lean) ne font donc qu'un fetch par période |
| **Consommatrice** | `entrypoint.sh` (bloc `TEST-ENTRYPOINT-MIRROR`, avant le garde `work_cache`) | `alternates` sur chaque clone présent, puis semis du `_work` quand il n'existe pas : `clone --shared --no-checkout` (zéro objet copié, instantané) puis `origin` **remis sur HTTPS** |

Trois propriétés qui ne sont pas des détails :

- **Fail-open, y compris après un semis.** Miroir absent et bootstrap désactivé (défaut) : le bloc consommateur rend 0, n'ajoute rien, et **retire** les lignes d'`alternates` qui désignent un miroir disparu. Sans ce retrait, un slot semé **avant** la disparition gardait un `alternates` pendant et toutes ses commandes git rendaient `rc=128` (`unable to normalize alternate object path`) — le garde `work_cache` ne le voit pas, car il lit les refs et jamais la résolvabilité des objets, et son repack `-adl` rend `rc=0`. Après retrait, `alternates` vide → `wch_repack_flags` retombe sur `-ad` : l'état exact d'avant #18225.
- **`--prune` ne supprime aucun objet — mais pas par « absence de gc ».** Mesure (#22326, revue 5637796595) : `git fetch` **déclenche bien** `git maintenance run --auto --detach` sur le miroir (3 occurrences dans un `GIT_TRACE`). La sûreté vient de la **fenêtre de grâce de 30 jours de `gc --auto`** : même forcé à `gc.auto=1`, il **conserve** un objet injoignable vieux de 30 jours, alors qu'un `git gc` **complet** le prune dans le même dépôt au même objet. Conséquence opérateur : **ne jamais** lancer `git gc` ni `maintenance --schedule` sur le miroir — c'est ce geste-là qui casserait les slots emprunteurs, pas le `fetch --prune`.
- **Le repack de maintenance ne rapatrie pas les objets empruntés.** `work_cache_health.sh` choisit ses drapeaux (`wch_repack_flags`) : `-adl` dès qu'un alternates est posé, `-ad` sinon. Sans le `-l`, un `repack -a` parcourt les objets joignables *alternates compris* et les **copie** dans le volume du slot — le miroir deviendrait un coût fixe au lieu d'une économie. Le couple est prouvé par un témoin : même fixture, `-adl` ne copie pas, `-ad` copie (`test_work_cache_health.sh`).

**Garde de débit git.** Le superviseur propage `GIT_HTTP_LOW_SPEED_LIMIT=1024` / `GIT_HTTP_LOW_SPEED_TIME=90` à **tous** ses conteneurs (slots, waiters, miroir). Un transfert qui s'effondre à quelques centaines d'octets par seconde ne rend pas la main : il stalle jusqu'au timeout du job, qui meurt sans qu'aucune ligne ne nomme le réseau. Ces deux variables transforment le stall en échec **rapide**, que le retry du runner sait traiter. Le seuil est sous le plancher mesuré de codeload (1 936 à 39 530 o/s), donc il ne coupe pas un débit normal.

**Bootstrap — geste explicite, une fois par machine.** Le clone intégral est lourd : il est refusé en dessous de `COURSIA_RUNNER_MIRROR_MIN_FREE_MB` (défaut 8192) et ne part jamais tout seul.

```bash
supervise.sh mirror bootstrap   # une fois, hors bande (copie integrale)
supervise.sh mirror status      # taille, refs, dernier refresh, emprunteurs
supervise.sh mirror refresh     # forcage ponctuel (le throttle s'applique)
```

`COURSIA_RUNNER_MIRROR_BOOTSTRAP=1` laisse le premier tick le faire à la place, sous la même garde d'espace. `COURSIA_RUNNER_MIRROR=0` coupe la boucle (ni l'entrypoint ni `mirror` ne sont concernés).

**Déploiement.** `entrypoint.sh` change : l'image doit être **reconstruite** (le garde de fraîcheur compare l'épinglé à l'embarqué, cf #16134) et les slots roulés par **drain** — jamais un restart du superviseur avec des jobs en vol. Le miroir lui-même n'est pas nécessaire au premier démarrage : sans lui, le parc est exactement dans son état d'avant.

#### Hôte éphémère tiers — installer le miroir, et le prouver

Le mécanisme n'a de valeur que si un hôte qui **n'est pas ai-01** l'active. Mesure du 25/10 sur po-2025 (`workspace-CoursIA`, 22:17Z) : les 9 slots ouverts cette nuit (po-2023 ×3, po-2025 ×2, po-2027 ×4) n'avaient ni miroir ni alternates, donc clonaient à froid — 8,34 Gio / 494 804 objets pour le dépôt, 0,72 à 1,09 Mo/s depuis WSL, et le job `latex-control-chars` (run 40129451003) **annulé à 621 s** en plein `actions/checkout` sous `timeout-minutes: 10` + `fetch-depth: 0`. 75 workflows visant `coursia-linux` déclarent ce `fetch-depth: 0` : sur un hôte froid, ce n'est pas un cas isolé, c'est la classe.

Trois étapes, dans cet ordre :

```bash
# 1. l'image de l'épinglé (elle porte git et l'entrypoint consommateur)
supervise.sh pin                      # vérifie l'image attendue

# 2. le miroir, une fois par machine -- refusé sous COURSIA_RUNNER_MIRROR_MIN_FREE_MB
supervise.sh mirror bootstrap
#    ou, pour laisser le premier tick le faire :
#    COURSIA_RUNNER_MIRROR_BOOTSTRAP=1 supervise.sh start N

# 3. le CONTRÔLE POSITIF -- ce que l'installation doit rendre vrai
supervise.sh mirror probe
```

`probe` fait exactement ce que fait un slot : `clone --shared --no-checkout` du miroir, puis checkout de `COURSIA_RUNNER_MIRROR_HEAD` — et rend trois faits dans une seule ligne : **la durée**, la **présence des alternates** (sans elles on aurait mesuré un clone froid, pas le miroir) et le **compte d'objets locaux**, qui doit rester à 0. C'est ce dernier chiffre qui distingue « le checkout a marché » de « le checkout a emprunté » : un clone qui recopie les objets réussit aussi.

| Sortie | Signification |
|---|---|
| `0` — `probe OK` | le checkout à historique complet servi par le miroir tient dans le budget |
| `3` | clone `--shared` impossible, ou **pas d'alternates** (le probe ne mesurerait pas le miroir) |
| `4` | checkout de la tête impossible (miroir sans la branche attendue) |
| `5` | durée **au-delà du budget** — un job à timeout court casserait |
| `6` | miroir absent : `bootstrap` d'abord |

Le budget est `COURSIA_RUNNER_MIRROR_PROBE_MAX_S` (défaut **300 s**, soit la moitié d'un `timeout-minutes: 10` : le job garde sa marge pour ses propres étapes après le checkout). Contrairement aux autres gestes du miroir, `probe` **n'est pas fail-open** : son code de sortie atteint l'opérateur, parce qu'un contrôle qui rend toujours 0 ne contrôle rien.

Ce que cette recette **ne** fait pas : réduire `fetch-depth: 0` dans les workflows. Le miroir rend ce `fetch-depth` tenable ; le supprimer casserait les diffs contre la base, et c'est une décision qui appartient au coordinateur.

### Mode persistent — le conteneur qui retire le maillon superviseur (#14329)

Le superviseur hôte n'existe que parce que les runners sont `--ephemeral` : un runner éphémère traite **au plus un job** puis se désenregistre, donc un processus hôte doit reminter un token et relancer un conteneur à chaque job — et ce processus hôte est exactement le maillon qui meurt au logoff (mesure du reboot 2026-09-02 : flotte retombée à 1 runner, tous les `PR gate` gelés en STARVED). L'idée user : « un conteneur en autorestart qui fait le polling tout seul ».

**Le design livré dans l'image** (`RUNNER_MODE=persistent`, `--ephemeral` reste le défaut — rétro-compatible) :

- **Volume de config par slot** monté sur `/opt/runner` : il porte le layout complet du runner (`.runner` + `.credentials` + binaires). L'image extrait le tarball vers `/opt/runner-dist` (source vierge) **et** copie vers `/opt/runner` ; si le volume est créé vide, l'entrypoint restaure les binaires depuis `runner-dist` au boot — monter un volume sur `/opt/runner` ne masque donc jamais les binaires.
- **Enregistrement une seule fois** : `token`/`url`/`name`/`labels` ne sont exigés que si `.runner` est absent (premier boot). Aux restarts suivants, l'entrypoint détecte `.runner`, journalise « reprise sans ré-enregistrement » et lance `run.sh` directement — **aucune variable requise**, le token (valable 1 h) ne sert plus jamais.
- **Pas de teardown** : le `trap 'config.sh remove'` du mode éphémère est absent — désenregistrer au EXIT tuerait la propriété même du mode. `--replace` reste posé à l'enregistrement : un slot recréé remplace son entrée offline.

Lancement type (slot N) :

```
docker run -d --restart unless-stopped \
  -v coursia-runner-cfg-N:/opt/runner \
  -v coursia-work-N:/home/runner/_work \
  -e RUNNER_MODE=persistent \
  -e ACTIONS_RUNNER_INPUT_TOKEN=... -e ACTIONS_RUNNER_INPUT_URL=https://github.com/jsboige/CoursIA \
  -e ACTIONS_RUNNER_INPUT_NAME=myia-po-2024-linux-docker-N \
  -e ACTIONS_RUNNER_INPUT_LABELS=self-hosted,coursia-linux \
  coursia-linux-runner
```

Docker relance le conteneur à chaque démarrage du daemon (donc de la distro) ; le volume `_work` de #14288 se **combine** avec celui de config, il ne s'y substitue pas.

**Crochet job-started — le retour au pool `coursia-ephemeral` des slots persistants (#20174).** Sans lui, la couverture de désarmement est boot-seule (point 2 ci-dessus) et tout retour au pool des slots persistants referme le cycle de contamination mesuré en octobre 2026. Pose, par slot (l'ordre est idempotent, aucun token requis — `.runner` est présent, la branche persistent ne rejoue pas `config.sh`) :

1. copier `scripts/ci/docker/linux-runner/persist/job-start-disarm.sh` dans le volume de config du slot (`docker cp <fichier> <slot>:/opt/runner/job-start-disarm.sh` puis `chmod +x` dans le conteneur) — le volume survit aux re-creates, la pose est une fois pour toutes ;
2. re-creer le conteneur avec, en plus des variables existantes : `-e ACTIONS_RUNNER_HOOK_JOB_STARTED=/opt/runner/job-start-disarm.sh` (les variables d'env ne s'ajoutent pas à chaud : c'est un `docker rm` + `docker run` remontant les **mêmes volumes** `coursia-runner-cfg-N` et `coursia-work-persist-N`) ;
3. **annoncer le roll sur le dashboard AVANT le geste** (il retire de la capacité le temps du restart) ;
4. contrôle de non-régression : un job complet sur le slot, puis `git -C <_work>/<repo>/<repo> config --get core.sparseCheckout` rend **vide** après le job — c'est le critère de sortie écrit sur #20174.

**Ce que la non-éphéméralité coûte — écrit, pas supposé** :

1. **État persistant entre jobs.** C'est précisément ce que `--ephemeral` achetait (#13378) : workspace, tool-cache et processus résiduels survivent d'un job au suivant. Le troc est accepté parce que la contrainte « le code des forks étudiants ne touche jamais le self-hosted » tient **par ailleurs** : aucun `pull_request_target` auto-hébergé, garde universelle fork/payload (`github.event.pull_request.head.repo.full_name == github.repository`, tranche 4), et « Require approval for all outside collaborators » côté dépôt. Retirer la persistance avant tout trigger `pull_request` reste la règle.
2. **Sémantique des hooks entrypoint.** En éphémère, les blocs de désarmement (sparse-checkout résiduel, refs dangling) et `work_cache_health` s'exécutent **à chaque job** (conteneur `--rm` par job). En persistent, ils s'exécutent **au boot du conteneur** seulement : le runner enchaîne les jobs sans relancer l'entrypoint. Le nettoyage inter-jobs repose alors sur le `clean` par défaut du checkout ; le hook de boot reste en première ligne à chaque restart Docker. Ce n'est pas un renforcement : c'est une couverture **moins fréquente**, assumée — **sauf si le crochet job-started est posé** (ci-dessous) : `ACTIONS_RUNNER_HOOK_JOB_STARTED` rend au mode persistent la couverture par job, avec la même sémantique exacte que les blocs d'entrypoint. C'est ce que l'incident #20174 a mesuré : sans crochet, un job déposant `core.sparseCheckout` (ex. catalog-cron en checkout partiel) arme le suivant, qui hérite d'un arbre amputé au `git status` pourtant propre — la famille de rouges qui a bloqué ~20 PRs et vidé le catalogue deux jours durant.
3. **Un slot offline consomme son inscription.** Un runner non-éphémère arrêté reste enregistré « idle/offline » sur GitHub jusqu'à son retour — contrairement à l'éphémère qui se désenregistre seul. Sans incident tant que le conteneur revient ; c'est le compteur GitHub à lire après un long arrêt.

**Validation au déploiement (po-2024 uniquement, jamais ai-01)** : la preuve du mode est un `systemctl restart docker` qui voit les slots revenir **sans intervention** — geste destructif réservé à la machine qui ne porte ni vLLM, ni Qdrant, ni ComfyUI. La mesure avant/après du temps de checkout se prend au même moment (volumes `_work` + config combinés).

## Pools spécialisés par labels — la règle (#14337)

**La règle : on ajoute un pool, on n'épaissit plus l'image commune.** Mandat user du 2026-09-02 : *« avoir des runners spécialisés avec par exemple certains qui ont des cache mathlib prêt à l'emploi, tandis que d'autres font du quarto ou je ne sais quoi, sans obliger tous les workers à avoir tous les outils »*. La raison est mécanique : chaque outil ajouté à l'image commune est payé par **tous** les jobs au `docker run`, pour satisfaire le plus exigeant — l'image unique ne passe pas à l'échelle (quatre instances de la même classe en deux jours ont fondé #14337 : `python` nu inexistant, `gh` absent — organe muet sous `|| true` —, `lsb_release` manquant tuant `setup-python` avec `cache: pip`).

La primitive de routage est le **jeu de labels dédié** : `DEDICATED_LABEL_SETS` dans `scripts/ci/check_self_hosted_runner_policy.py` porte un jeu par pool, et c'est le label distinct qui garantit le routage — jamais une convention de nommage.

**La règle jumelle, mesurée le 2026-11-04 : un pool qui sort de la flotte sort de la liste d'autorisation.** `DEDICATED_LABEL_SETS` est une liste de jeux **servis**, pas une liste de jeux **planifiés** : y laisser un pool éteint ouvre un trou *fail-open* — le garde certifie un routage qu'aucun runner ne peut prendre, et le job attend en file d'attente indéfiniment. Le retrait s'oppose donc à l'oubli : le jeu retiré est conservé, renommé, dans `RETIRED_LABEL_SETS`, et un test interdit sa ré-admission silencieuse.

### Inventaire des pools (mesuré sur `main`, octobre 2026 ; re-mesuré les 2026-11-04 et 2026-11-05)

| Pool | Jeu de labels | Support | Rôle |
|---|---|---|---|
| `coursia-fast-guards` | `REQUIRED_LABELS` | hôte Windows | gardes Windows (po-2024) |
| `coursia-linux` | `LINUX_RUNNER_LABELS` | conteneur, image minimale + python/gh/jq | gardes PR pure-Python |
| `coursia-waiter` | `WAITER_LABELS` | label distinct sans slot de travail | laisser un gate **attendre** sans consommer de CPU (arbitrage ai-01 2026-09-02 : « attendre ne coûte pas de CPU ») |
| `coursia-lean` | `RETIRED_LEAN_RUNNER_LABELS` — **retiré**, pool éteint | conteneur, image `Dockerfile.lean` (elan + toolchain), `.lake` tenu chaud dans le volume par slot | scans et builds Lean ; **pool éteint** — extinction mesurée le 2026-10-23 par la sonde du dépôt, confirmée le 2026-11-04 (48 runners) et re-mesurée le 2026-11-05 (49 runners) — **zéro** porteur de `coursia-lean` dans les deux mesures ; les jambes Lean sont passées à `[self-hosted, coursia-ephemeral, coursia-linux]` |
| `coursia-persistent` | jeu **non autorisé** par le garde | conteneur, slots persist de po-2024 | 7 slots **enregistrés mais offline** à la mesure du 2026-11-04 ; leur jeu de labels n'est pas dans `DEDICATED_LABEL_SETS`, donc aucun workflow ne peut y router ; ils portent `coursia-ephemeral` alors que leur spécification versionnée (`scripts/ci/docker/linux-runner/persist/po-2024/create-persist-slots.sh`) impose l'inverse (« un slot persist porte `coursia-persistent` et **NE porte PAS** `coursia-ephemeral` ») — arbitrage de composition de flotte, pas de lane |

Les pools `coursia-docs` (quarto/pandoc) et `coursia-browser` (npm + navigateurs Playwright) restent des **candidats non livrés** : leur déploiement touche le conteneur runner porté par po-2024 — l'infra d'un autre workspace se demande au workspace qui la porte, elle ne s'applique pas depuis l'extérieur.

**Le tiroir ne s'arrête pas au garde.** La jambe Lean reste portée par deux autres organes, et l'écart est intentionnel plutôt qu'un oubli : le budget mémoire (`scripts/ci/assert_memory_budget.py`, jambe `lean : 1 x 6.0 GiB`) et l'épinglage d'image (`check_runner_version_pin.py` → `supervise.sh:LEAN_IMAGE`) conservent la jambe Lean jusqu'à sa ré-admission ou son démontage explicite. Tant que les slots existent sur le parc, la CI ne peut pas prétendre que le coût Lean a disparu ; le garde dit seulement que le **routage** vers le pool éteint est refusé. Le retrait du jeu de labels et la ré-admission du pool sont deux gestes distincts : le premier est fait, le second attend la mesure du parc.

### La gate mémoire de la migration des builds Lean

La ligne de migration qui déplace le coût réel est le `runs-on` de `lean-build.yml` / `lean-axiom.yml` (workflows réutilisables : leurs builds s'exécutent **chez les callers**, une seule bascule déplace tout le monde). Elle est **gated sur l'arbitrage mémoire** : le pic d'élaboration de `HashlifeCorrectness.lean` dépasse 16 GB alors que le pool est budgété à 12 GB/slot (VM 24 GB max) — migrer avant l'arbitrage garantit l'OOM sur les gros modules, une régression CI pour gagner du temps de file. Chiffres mesurés (2026-09-21, cf #14337) : builds 9 224–12 302 s sur GitHub-hosted à `.lake` froid, contre 10–83 s pour les scans sur pool à `.lake` chaud. Un pool lean à slots ≥ 32 GB débloque la migration et fait de ces chiffres le « avant » de la mesure avant/après.

### Ajouter un pool — la procédure

1. un nouveau jeu de labels dans `DEDICATED_LABEL_SETS` ;
2. une image dédiée — jamais un ajout à l'image commune ;
3. l'entrée correspondante dans `scripts/tests/test_check_self_hosted_runner_policy.py` ;
4. **la mesure du parc** : `gh api repos/jsboige/CoursIA/actions/runners` rend les runners **en service** et leurs jeux de labels — c'est cette mesure, et non la présence du jeu dans la liste, qui dit si un routage est servi. Le symétrique est obligatoire : quand un pool s'éteint, son jeu sort de `DEDICATED_LABEL_SETS` et passe dans `RETIRED_LABEL_SETS` (constante conservée, test de non-ré-admission à l'appui), faute de quoi le garde certifie une file d'attente éternelle.

## Tranches suivantes, activation partielle

La préparation complète reste découpée :

1. **Mesure** — instrument de cette page.
2. **Isolation statique** — scanner fail-closed, allowlist et labels dépôt.
3. **Cycle de vie local** — gestionnaire, profils, probes et teardown décrits ci-dessus.
4. **Commutation** — un seul point de bascule et garde **universelle** de fork/payload sur chaque workflow routé : `github.event.pull_request.head.repo.full_name == github.repository` ; aucun `pull_request_target` auto-hébergé. C'est la forme appliquée par #14148 aux 11 workflows de la tranche 1.
5. **Preuve contrôlée** — autorisation explicite, une exécution légère réussie, contrôle négatif fork/payload (livré : garde #13387, simulation run 33185586681), puis teardown et preuve que l'état initial est restauré.
6. **Capacité** — le contrôleur ci-dessus ; son test de bout en bout (tâche posée → tick → job consommé → ré-enregistrement observé → tâche retirée) exige une session élevée : c'est la checklist de la session d'activation, le bouton appartient au coordinateur ou au user.

État au 2026-08-28 : les tranches 1-3 sont livrées ; la tranche 4 est active sur po-2024 (jobs réels consommés par le pool `coursia-fast-guards`, ex. runs 33092567324 et 33093119578) ; la preuve contrôlée complète (5) et l'extension du pool aux autres machines restent à faire. Chaque extension machine exige le provisionnement Python de la section dédiée avant le premier job.

| Profil du registre | État — inventaire GitHub firsthand du 2026-09-01 |
|---|---|
| `myia-po-2023-fast-guards` | en préparation (aucun runner enregistré) |
| `myia-po-2024-fast-guards` | **actif** — seul runner du dépôt ; Windows ; tool-cache seedé (a2), ré-enregistrement sans UAC, jobs réels consommés |
| `myia-po-2025-fast-guards` | en préparation (aucun runner enregistré) |
| `myia-po-2026-fast-guards` | en préparation (aucun runner enregistré ; profil vérifié dans le registre) |
| `coursia-linux` (conteneur) | **en ligne + persistant** — 4 slots conteneurisés sur po-2024 (`myia-po-2024-linux-docker-1..4`) sous systemd dans Ubuntu (holder WSL, cf section Persistance), preuve d'identité run 33554804211 (`RUNNER_OS = Linux`) |

La colonne est datée d'une **mesure**, pas d'une intention : le tableau précédent portait « actif » et « en préparation » sans dire ce qui avait été compté, ce qui a laissé lire une conception comme un déploiement.

Le réglage GitHub « Require approval for all outside collaborators » complète la garde YAML ; il ne la remplace jamais (non exposé par l'API `/actions/permissions` — capture à faire côté admin, UI Settings → Actions). L'activation finale reste un geste explicite du user ou du coordinateur, après validation des tranches précédentes.
