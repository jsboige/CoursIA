# Git workflow — détail : verbatim force-push, incidents, rationale

> REFERENCE — vivante — dernière révision 2027-01-01

Détail durable de [`.claude/rules/git-workflow.md`](../../.claude/rules/git-workflow.md) (harness-hygiene tier 2). La règle porte le périmètre opératoire ; ce fichier porte les verbatims et les incidents qui le fondent.

## 1. Force-push — décision user 2026-08-08 (verbatim)

> « *Je ne suis pas fan des force-pushs, on a déjà perdu pas mal de contenu dans le passé à cause de ça, et il existe généralement une alternative à base de merge. Mais pour une branche de feature qui n'est pas manipulée par plusieurs agents de front, ça n'est pas la même histoire. Donc en gros si on interdit sur main et on permet sur des branches de PRs, ça me va.* »

### Pourquoi un périmètre plutôt qu'un interdit global

L'ancienne rédaction interdisait `--force` **partout**, urgence-user comprise. Elle a été remplacée par un périmètre parce que les deux cas n'ont pas la même conséquence :

| Cible | Ce qu'un force-push y détruit |
|---|---|
| `main` | du contenu **partagé et déjà consommé** par ~95 forks étudiants — incident **2026-03-13**, commits potentiellement perdus |
| branche de feature à lane unique | uniquement le travail **non mergé de cette lane** |

Un interdit global avait donc un coût réel (rebases impossibles, branches abandonnées) pour une protection que `allow_force_pushes: false` assure déjà côté serveur sur la seule cible qui compte.

### `allow_force_pushes` n'est pas lisible sans droit admin (#9991)

Une version antérieure de la règle donnait `gh api repos/jsboige/CoursIA/branches/main/protection -q .allow_force_pushes` comme preuve à portée de main. Cet endpoint renvoie **404 sans droit admin sur le dépôt** (constaté sous `myia-ai-01`) : le compte admin `jsboige` est requis pour **lire** la protection, alors qu'il ne l'est pas pour merger.

Un 404 y est donc **une question, pas une absence mesurée**. Un agent qui l'interprète comme « pas de protection configurée » conclut l'inverse de la vérité. Ce que chaque lane peut vérifier sans droit admin, c'est le **comportement** : un `git push --force` sur `main` est rejeté par le serveur. La règle ne dépend pas de la lisibilité de la config. Cf [[protection-404-is-ambiguous]].

## 2. L677-L4 — pourquoi ★★ et pas ★★★

La leçon « body de PR hors worktree » est opérationnelle, mais son incident fondateur (corps de PR committé dans le worktree → revert + recommit) reste **rare et recoverable** : le coût est de ~5 min de rebase. Les leçons `★★★` (L898 collision cross-lane, L721 stale tracker) coûtent des **heures** et produisent des rétractations publiques — d'où l'écart de cotation.

Réutilisations enregistrées : c.680 (fondatrice), puis c.683 à c.690.

## 3. Auto-close prématuré — incident #2211

GitHub ferme une issue sur `Refs #N`, `Fixes #N`, `Closes #N` dans un **message de commit** comme dans un body de PR. Trois issues (#1943, #2048, #2158) ont été fermées automatiquement par des PRs **partielles** qui utilisaient `Refs #N` en croyant à une simple référence.

D'où la syntaxe sûre : `See #N` / `Part of #N` pour lier sans fermer, `Closes #N` réservé au cas où **tous** les critères d'acceptation sont atteints. Piège associé : le champ `prev:` du tag `Grain:` peut lui aussi contenir un `#N` dans un message de commit — cf [[grain-prev-field-can-autoclose]].

## 4. DWELL — pourquoi `update-branch` ne re-arme plus le plancher (#16962)

La règle a porté jusqu'au 2026-09-21 l'affirmation « `gh pr update-branch` remet le plancher DWELL à zéro (#15859) ». Le défaut a été **réel** : avant #16149, le plancher se mesurait depuis la date de committer de la **tête**, et `update-branch` en crée une. #16149 a remplacé cette mesure par `last_authoritative_committed_at` (`scripts/ci/merge_dwell.py`), qui remonte la chaîne first-parent au-delà d'une fusion de base **prouvée content-free**.

Le prédicat est **conjonctif**, et c'est ce qui le rend sûr : deux parents, second parent **ancêtre de la base**, et arbre du merge **identique à l'auto-merge** (`git merge-tree --write-tree`). La troisième condition vient d'une CR ai-01 du 2026-09-16 — la forme des parents n'exempte pas une résolution manuelle de conflit. Tout ce qui n'est pas prouvé reste mesuré : **fail-closed**.

### La vérification, et pourquoi elle n'était pas une lecture

L'affirmation de la règle a été **confrontée à l'organe** avant d'être corrigée :

| Ce qui a été lu | Ce qu'il établit |
|---|---|
| `last_authoritative_committed_at` — docstring + boucle `current = first ; continue` | le prédicat et les trois conditions, cités à la source |
| `scripts/tests/test_merge_dwell.py` — **6** tests `#16149` + **9** tests CR-2026-09-16 (37 au total) | la propriété est **épinglée**, dont des cas sur dépôt git réel et sur checkout superficiel |
| `git grep` sur les surfaces normatives | **une seule** portait l'affirmation périmée — la ligne de règle |
| `merge_dwell.py` (message du gate) | la cadence du balayage est mesurée **2 h 33 – 5 h 18**, « pas horaire » — alors que la règle l'appelait « horaire » |

Le défaut était donc **documentaire** : la règle contredisait un organe correct et testé. Le second écart (« balayage horaire ») a été trouvé par la même passe et corrigé dans le même geste — les deux vivaient sur la même ligne.

### Le rouge `DWELL` n'est pas un défaut de la PR — c'est le balayage qui le lève

Le gate **nomme lui-même** la cause dans son message : la tête est trop récente pour le plancher, rien n'est à corriger dans le code. Un `DWELL` rouge se résorbe donc **sans geste de la lane**, quand le balayage repasse et re-mesure la tête. C'est la raison pour laquelle un rouge de cette classe peut rester affiché des heures sans que personne ne soit en faute.

La cadence réelle du balayage est **lente et irrégulière** : la mesure de **#15197** la situe entre **178 et 341 minutes** — le message du gate, sur une autre fenêtre, annonce « 2 h 33 – 5 h 18 ». Les deux lectures s'accordent sur ce qui compte ici : ce n'est **pas** horaire, et une PR peut légitimement attendre plusieurs heures avant que la jambe repasse au vert. Attendre n'est donc pas un échec de lane ; c'est le fonctionnement nominal.

### Pourquoi un rejeu de jambe est gratuit

`gh run rerun <run_id> --job <job_id>` ne crée **aucun commit** : la tête ne bouge pas, donc le plancher non plus. C'est le remède que le message du gate nomme lui-même, et il est préférable à `update-branch` quand le seul rouge est `DWELL` — ce dernier n'est pas nuisible, mais il déclenche une rafale CI complète sur un pool de runners partagé.

### Le plancher ne retient pas la livraison générée du catalogue (#34401)

La branche `chore/catalog-refresh-pending` est réécrite par l'automate chaque jour, et à chaque fusion qui touche `_quarto.yml` ou `docs/curriculum/`. Un délai de 120 min compté depuis sa tête repartait donc de zéro avant d'arriver au bout : trois fois dans la seule journée du 2026-12-24, avec un catalogue vieux de quinze jours sur `main`.

Le plancher laisse à la CI et à un relecteur le temps d'observer du contenu d'auteur, et cette livraison n'en porte pas. Elle en est donc dispensée, à deux conditions que `merge_dwell.check` vérifie à chaque passage : la PR part de cette branche dans ce dépôt, et **chacun** de ses fichiers est écrit par l'automate (`DELIVERY_GENERATED`, ou un README dont seuls les champs du bloc `CATALOG-STATUS` changent). Un seul fichier d'auteur, une liste illisible, et le plancher revient pour toute la PR. Les autres contrôles restent exigés, ainsi que l'approbation à la tête exacte.

### La leçon de méthode

Une règle du harnais est **datée de sa rédaction, pas de sa lecture**. Quand une règle interdit un geste et que l'organe qui l'implémente est lisible, lire l'organe coûte trente secondes — c'est [verify-before-claiming.md](../../.claude/rules/verify-before-claiming.md) appliqué au harnais lui-même : **une règle est une claim comme une autre**.

## 5. Worktree cleanup (#14195) — problème, mesures datées et contrôle positif

**Problème mesuré (2026-09-02)** : chaque review de PR notebook / build Lean crée un worktree ; sans organe de retrait, ces worktrees s'accumulent — **265 sur po-2026 en 36 h**, **103 sur ai-01** (précédent #8924). Le mécanisme est nommé depuis le 2026-08-05, mais l'organe n'avait jamais été construit (`scripts/ci/prune_merged_worktrees.py`).

**Pourquoi une tâche planifiée et pas la règle seule** : la prose d'une règle ne s'exécute pas seule — les règles sont injectées au démarrage de session et perdues en cas de crash, si bien qu'une consigne « purger en fin de cycle » ne s'applique que si la session se termine proprement. La tâche planifiée est donc le mécanisme, et l'appel manuel de fin de cycle le filet.

**Refus ≠ échec — mesure (roo-extensions #3895, 27/09)** : sur 3 machines, **86-100 %** des worktrees vus sont REFUSE (worktrees de cycle nés HEAD-détachés ou sales par construction — po-2023 a saturé ses disques dessus). Un REFUS est une **décision** de l'organe (exit 0), pas une panne : la règle qui en découle reste dans `.claude/rules/git-workflow.md`.

**Mesure 2026-09-03 (po-2027, cycle #14195)** :

| | Avant | Après `--apply` |
|---|---:|---:|
| Worktrees enregistrés | 5 | 4 |
| … REMOVE | 1 (test-prune-merged, PR #14403 MERGED) | — |
| … REFUSE | 4 (main + 3 PR OPEN) | 4 |

Le worktree de test créé sur `fix/14142-qc40-followup-state` (PR #14403 mergée par squash 2026-09-02) a été retiré — c'est le **contrôle positif** manquant à tout prédicat d'ascendance : un squash-merge efface l'ascendance, mais `gh pr list --state all --search` retrouve la PR par le nom de branche.

**Lire une comparaison de patchs sans conclure trop vite.** L'[audit des branches de mai 2026](../archive/dette-branches-audit-2026-05-27.md) utilisait `git cherry main origin/<branche>` pour distinguer les patchs déjà présents des commits sans équivalent. Ce témoin compare les patchs **commit par commit** : après un squash de plusieurs commits, chacun peut apparaître sans équivalent alors que leur effet combiné est livré. À l'inverse, une équivalence de patchs ne prouve pas à elle seule qu'une branche ou un worktree peut être supprimé : état non commité, fichiers non suivis, PR et autres usages restent à vérifier. L'organe [`prune_merged_worktrees.py`](../../scripts/ci/prune_merged_worktrees.py) complète la comparaison par commit par une comparaison du patch de la branche entière ; ses refus et ses autres vérifications restent distincts. L'audit archivé conserve ses listes comme photographie datée, pas comme autorisation de suppression.

**L'ancre PR passe au listing REST par branche (2026-11, #23636)** : `gh pr list --state all --search "head:<branche>"` consomme le chemin de recherche GraphQL, refusé sous le login partagé alors même que le compteur horaire du seau `search` reste positif (plafond de points propre au chemin de recherche ; mesure firsthand 2026-10-31 : 3 échecs consécutifs `GraphQL: API rate limit already exceeded` alors que `gh api rate_limit` rendait `core: 4950` — le compteur ne prédit pas ce refus, seul le log de l'appel tranche). L'ancre autoritative est désormais `gh api "repos/<owner>/<repo>/pulls?state=all&head=<owner>:<branche>&per_page=5"` : seau `core`, filtre sur la tête **exacte** — le qualificatif `head:` de `--search` matche par sous-chaîne, donc moins précis pour l'intention « la PR dont `headRefName == branche` ». Le repli `--search` reste réservé aux branches de fork dont le propriétaire du head est inconnu : le filtre `head=` accepte bien `<fork-owner>:<branch>`, mais la voie REST de l'organe ne connaît que le propriétaire du dépôt courant. Ce n'est **pas** l'ancre interdite `commits/<oid>/pulls` (faux négatifs mesurés sur PRs OPEN) : le listing par branche n'a pas ce défaut. Fail-closed conservé dans l'organe : une erreur `gh` reste un `RuntimeError` → verdict `no_gh_unverifiable`, jamais un « 0 worktree » silencieux. Correctif appliqué dans `anchor_search_pr_for_branch` de `scripts/ci/prune_merged_worktrees.py` ; récurrence fondatrice #15369, mesure #23636, déploiement #23642.


### 5.1 « Worktree cleanup » — ce que la règle portait encore (déport du 2026-11-24, base `28b990d13d`)

Le verdict du 2026-10-27 (ligne 8, #11554) nommait cette section « une procédure opérationnelle déjà adossée à un script ». La tranche #23763 (2026-11-02) en a déclaré les commandes inchangées ; la section est donc restée entière dans la règle. Les blocs ci-dessous quittent la règle **sans réécriture** — seules les cibles de liens relatifs sont rebasées. La règle garde l'énoncé du problème, les commandes de fin de cycle et « Refus ≠ échec ».

| Ligne de la règle (base `28b990d13d`) | Bloc déplacé |
|---|---|
| L102–104 | commandes du prune — dry-run, `--apply`, `--json` (seul `--json` quitte la règle) |
| L107 | câblage quotidien #14473 — tâche planifiée, journal, filet |
| L109–112 | commandes d'installation — `--install` et sa garde #14476, `--status`, `--install --dry-run` |
| L115–119 | critères de retrait REMOVE / REFUSE / SKIP_CURRENT, artefacts tolérés |
| L121 | ancre PR autoritative |
| L123 | rapport par classe, `--warn-threshold 20`, attribution `.lane-owner` |
| L125 | mesure datée et contrôle positif — pointeur vers la présente section, sans objet ici |

#### L102–104 — commandes du prune

```bash
python scripts/ci/prune_merged_worktrees.py             # dry-run : liste ce qui serait retiré
python scripts/ci/prune_merged_worktrees.py --apply     # applique
python scripts/ci/prune_merged_worktrees.py --json      # sortie structuree pour sweep dashboard
```

#### L107 — câblage quotidien (#14473)

**Cablage quotidien (#14473)** : `scripts/ci/install_prune_task.py` installe la tache planifiee locale (schtasks DAILY 03:17, journal `%LOCALAPPDATA%\CoursIA\prune_task\logs\`) qui execute la purge en `--apply` — l'appel manuel fin de cycle reste le filet (pourquoi une tache et pas la regle seule : [détail §5](#5-worktree-cleanup-14195--problème-mesures-datées-et-contrôle-positif)). Une fois par machine :

#### L109–112 — commandes d'installation

```bash
python scripts/ci/install_prune_task.py --install   # garde : REFUSE tant que le fix #14476 n'est pas merge
python scripts/ci/install_prune_task.py --status    # etat de la tache
python scripts/ci/install_prune_task.py --install --dry-run  # afficher argv schtasks sans installer
```

#### L115–119 — critères de retrait (cf issue #14195 acceptance)

**Critères de retrait (cf issue #14195 acceptance)** :
- **REMOVE** : PR MERGED ou CLOSED, branche sans unpushed, pas d'édition source untracked.
- **REFUSE** : branche `main`/`master` (jamais le worktree de travail) · PR OPEN (l'itération continue) · commits non poussés vs upstream spécifique (`@{u}` non-`main`) · édition source untracked non tolérée (`.py`, `.ipynb`, `.lean`, `.md`, etc.).
- **SKIP_CURRENT** : le worktree depuis lequel le script est lancé.
- **Artefacts untracked tolérés** (`slides/images/`, `**/scripts/results/`, `.claude/agent-memory/*`, `*_output.ipynb`, `node_modules/`, `.cache/`, `.pytest_cache/`, `__pycache__/`, `_measurements/`, `.mypy_cache/`, `.ruff_cache/`, `dist/`, `build/`, `.eggs/`, `.tox/`) — d'après le dernier commentaire de #8924.

#### L121 — ancre PR autoritative

_« le scan L576 ci-dessus » : la section « Orphan-branch scan (L576 ★★) » de la règle, qui précède « Worktree cleanup » dans `.claude/rules/git-workflow.md`._

**Ancre PR autoritative** : l'endpoint REST par branche du scan L576 ci-dessus (seau `core`, #23636) ; repli `--search head:` forks (rationale et détail : git-workflow-detail.md §5).

#### L123 — refus ≠ échec, observabilité, attribution lane

**Refus ≠ échec + observabilité** : un REFUS est une **décision** de l'organe : exit 0, le rapport porte le décompte par classe (`refusals:` en texte, `refusal_reasons` en JSON) ; rc≠0 = panne gh/git ou échec d'application, uniquement. La tâche planifiée relaie `--warn-threshold 20` : au-delà, une ligne `[WARN][prune-task]` vit dans le journal (`%LOCALAPPDATA%\CoursIA\prune_task\logs\`). Attribution lane : un spawn peut poser `.lane-owner` (une ligne : `machine:workspace`) à la racine du worktree — l'organe l'affiche (`lane=...`) et l'agrège (`lane_refusals`) ; le fichier est toléré au nettoyage et n'influence AUCUNE décision (mesure : [détail §5](#5-worktree-cleanup-14195--problème-mesures-datées-et-contrôle-positif)). La création attribuée s'effectue avec `python scripts/coordination/lane_worktree.py add <path> <ref> --lane <machine:workspace> [-b <branch>]` : l'outil refuse avant création une lane malformée, un chemin déjà existant ou une référence qui contient déjà `.lane-owner`, puis pose le marqueur après la création du worktree.

### 5.2 — Quand la garde disque **interdit** le worktree : extraire le commit sans worktree

La garde de disque (D: sous le seuil de 20 % libre) peut interdire la création d'un worktree — et il ne reste alors aucun support pour relire un delta distant, rejouer un lac Lean ou vérifier une levée. Voie **réversible, sans worktree, sans toucher l'arbre de travail** : extraire du commit les seuls chemins utiles dans `.tmp/`, et travailler là.

```bash
mkdir -p .tmp/xxx_a
git archive <commit> <chemins…> | tar -x -C .tmp/xxx_a     # ex. un lac, un module, un test
cd .tmp/xxx_a && python -m pytest <tests> -q
```

Deux mesures à connaître avant de conclure (19/12/2026, D: à 13,7 % libre, relecture du delta `5095427a..c432c15b` de la PR #32344) :

- **un test qui lit un fichier du dépôt doit avoir ce fichier dans l'extraction** — premier essai : 1 échec sur 47 (`FileNotFoundError: docs/reference/scripts-reference.md`), c'était un **artefact d'extraction**, pas un défaut du commit ; seconde extraction de ce chemin → **47 passed** ;
- **la preuve d'une levée B.0 est le rejeu des tests neufs contre l'ancien code** : le même fichier de tests (extrait de la tête corrigée) lancé contre les modules de `5095427a` → **11 failed, 36 passed**, exactement les 11 tests qui portent les réserves. Un « 47 passed » seul ne prouve rien.

`git checkout -- <fichier>` ne remplace pas cette voie : il restaure depuis l'**index** et efface tout le non-commité.

## 6. Le scope avale le mot-clé — la mesure sur 500 commits (#23348)

Détail déporté de la puce « Safe reference syntax » de la règle. Le mandat `type(scope): subject` a une place invite pour le numéro d'issue — `type(scope,#N): subject` — et cette forme ne ferme rien : `(` et le scope s'assoient entre le mot-clé de fermeture et le numéro.

Mesuré sur `origin/main` sur 500 commits : **299 numéros d'issues distincts cités de cette façon, 186 encore ouverts** ; parmi les **162** cités par un verbe de correction, **95 encore ouverts** — des issues dont le fix est déjà sur `main`, qui gonflent le tapis de travail déjà fait. GitHub ne ferme que si le mot-clé **précède immédiatement** la référence ; tout ce qui s'intercale est du texte.

L'organe de triage : `python scripts/ci/list_scope_swallowed_issues.py` (`--json`, `--all-forms`) nomme les paires (issue ouverte, commit de correction). Il ne ferme rien, ne commente rien : triage et fermeture reviennent au coordinateur (G.9).

## 7. Identité d'ouverture des PR — qui ouvre, qui apparaît sur `main` (#31403)

**Le constat.** Une PR fusionnée en squash porte l'auteur du **compte qui a ouvert la PR**, pas l'identité git des commits. Mesuré dans #31403 sur 400 commits de `main` : **86 %** portaient l'identité personnelle du mainteneur. La provenance de la flotte n'était pas lisible de l'extérieur — l'historique affichait un auteur unique pour des dizaines de grains produits par des sièges distincts.

**La décision du mainteneur** (sign-off du 2026-12-09 22:13Z, « Je suis d'accord » ; précision du 2026-12-10) :

- **option (b) d'abord** — une lane dont le **siège** a un compte ouvre sous `GH_TOKEN=$(gh auth token --user <compte-siège>)` ;
- **option (a) en repli** — une lane dont le siège n'a pas de compte ouvre sous son **App de siège** (`coursia-lane-<siège>[bot]`).

**Ce qui existe déjà, et qu'il ne faut pas réinventer.** `scripts/ci/gh_identity.py` est la source de vérité unique des identités de la flotte : `HOST_ACCOUNTS` (les comptes de siège, mesurés le 2026-09-22), `APP_LOGIN_PREFIX` + `APP_DOSSIER_LANES` (les Apps de siège), `SHARED_LOGIN` (le compte partagé). L'organe les **lit** ; il n'en dérive aucune. `scripts/coordination/detect_shared_login.py` mesure, lui, l'**usure locale** du compte partagé (par qui les appels sont passés) : c'est une sonde d'ambiance, pas une mesure d'identité d'ouverture — les deux ne se recouvrent pas.

**L'organe advisory** : `scripts/ci/check_lane_pr_identity.py --pr N [--json] [--strict]`.

- Il ne classe **pas une personne** : la seule question posée est « *le compte qui ouvre est-il celui de cette lane ?* ». Aucun login n'est comparé à une liste de comptes « suspects ».
- La lane est lue dans le **tag `Grain:`** du body (`Grain: <TIER>/<GENRE> — lane <machine:workspace> — prev: …`). Une PR sans ce tag est **hors périmètre** (`SANS-TAG`) : elle n'appartient à aucune lane, la garde n'a rien à dire d'elle.
- Verdicts : `IDENTITE-LANE` (le compte est celui de la lane) · `EXEMPTE` (lane exemptée, avec la **décision écrite** qui la justifie) · `SHARED-LOGIN` (constat : login partagé alors que la PR porte une lane) · `AUTRE-LANE` (identité d'un autre siège) · `IDENTITE-INCONNUE` (auteur inconnu de la flotte).
- **Advisory par construction** : le job sort **toujours** 0 et porte son verdict par annotations `::warning::` et par le résumé de job. `--strict` (usage local) rend 1 sur un constat. Un garde qui rouge sur une PR ne doit pas bloquer une livraison ; le rôle de ce job est de rendre l'écart **visible**.

**La table d'exemptions** est courte et chaque entrée **cite sa décision** : `myia-ai-01:CoursIA-2` y figure parce que le siège `ai-01` porte deux lanes (coordinateur `myia-ai-01:CoursIA` et cette lane) et que l'ouverture de PR y est épinglée sur `jsboige` par la décision #19308 — la levée de réserve B.0 exige l'auteur `jsboige` (`comment author must be 'jsboige'`). **Une bascule d'identité sur ce siège est un arbitrage du coordinateur, pas un geste d'agent** : l'exemption porte la décision, elle ne la contourne pas.

**Le témoin.** L'organe n'existait pas sur `origin/main` (mesuré : `git show origin/main:scripts/ci/check_lane_pr_identity.py` → absent) ; les 18 tests de `scripts/tests/test_check_lane_pr_identity.py` échouent sur cette base et passent sur la branche (18 passed). La logique de classification est **pure** (`classify(author, body)`), sans réseau : les tests ne dépendent pas de GitHub.

**La mesure de sortie** : `scripts/ci/lane_identity_share.py --since <date ISO 8601> [--until <date>]` (ou `--last N --rev <révision>` ; `--json` pour une sortie machine).

- Elle répond au critère 2 de #31403 — sur 7 jours, moins de 10 % des commits de lane fusionnés portent l'identité personnelle du mainteneur — en lisant `git log` : aucun réseau, aucun fetch. La révision lue est `origin/main` telle que le clone la connaît, et la sortie nomme le sommet résolu : une mesure se cite avec son sommet.
- Un commit est **de lane** s'il porte un trailer `Lane:` ou le lane du tag `Grain:` ; son auteur est celui du commit fusionné, donc le compte qui a ouvert la PR. Les identités de la flotte sont lues dans `gh_identity.py` (comptes de siège, Apps de siège). Trois classes : `IDENTITE-LANE`, `SHARED-LOGIN`, `AUTRE` — un auteur `AUTRE` est nommé en sortie et ne compte pas dans la part.
- **Le compte partagé est reconnu à son adresse, pas à son nom affiché.** Ce nom a changé entre le 20 et le 24/12/2026 : le chercher rendait un zéro faux. L'organe prend l'adresse des commits signés du nom brut du login dans les 90 jours qui précèdent le commit le plus récent lu (`--lookback-days`) ; un nom affiché peut aussi être déclaré (`--shared-name`, répétable).
- **Les classes exemptées sortent de la base**, chacune citant sa décision : `myia-ai-01:CoursIA-2` (#19308), sessions cloud hors flotte `mcode-cloud-<n>` et `astra` (#17713). Un commit signé par plusieurs lanes y reste tant que l'une d'elles est mesurée.
- **Le verdict ne dit que ce que la mesure porte.** Les auteurs `AUTRE` bornent la part : au moins la part mesurée, au plus celle-ci plus la leur. Si le seuil tombe entre les deux bornes, ou si la fenêtre ne contient aucun commit de lane, la sortie est `INCONNU` (code 2) — jamais un zéro. `TENU` (0) sous le seuil, `NON-TENU` (1) à partir du seuil.
- La part se lit sur la base mesurée, hors lanes exemptées ; un tableau par lane suit, où un commit signé par plusieurs lanes compte dans chacune. La ligne « tous commits confondus » porte le décompte d'avant les exemptions : c'est elle qui se compare au contrôle `git log` du 28/12 sur #31403 (`--since 2026-12-20T00:00:00Z --until 2026-12-27T23:59:59Z`).
- **Le témoin de la mesure** : `scripts/tests/test_lane_identity_share.py` bâtit un dépôt git temporaire, un commit par cas d'auteur, et y compte la part à la main ; sans ancrage, un zéro mesuré rend `INCONNU`.

## Voir aussi

- [`.claude/rules/git-workflow.md`](../../.claude/rules/git-workflow.md) — la règle
- [`docs/reference/orphan-branch-scan-l576.md`](orphan-branch-scan-l576.md) — scan de branche orpheline, 4 ancres
- [`.claude/rules/lane-claim-protocol.md`](../../.claude/rules/lane-claim-protocol.md) — « plusieurs agents de front » = un `[CLAIMED]` d'une autre lane
- [`.claude/rules/secrets-hygiene.md`](../../.claude/rules/secrets-hygiene.md) règle 5 — secret commité : cherry-pick + rotation, jamais réécriture d'historique

## § Levier B — rationales déportés de `.claude/rules/git-workflow.md`

La règle `git-workflow.md` est **auto-chargée** à chaque session ; ce fichier
ne l'est pas. Les blocs ci-dessous sont repris **verbatim** : ce qui sort de
la règle entre ici sans réécriture.

| Ligne de la règle (base `7a558e4d7ce8`) | Bloc déplacé |
|---|---|
| L27 | le scope avale le mot-clé — la mesure sur 500 commits |
| L32 | incident fondateur de l'auto-close prématuré |
| L38 | pourquoi un périmètre plutôt qu'un interdit global |
| L53 | `update-branch` tue le dossier de prévalidation |
| L62 | pourquoi la forme opérationnelle n'est pas reformulée ici |
| L63 | `--force-with-lease` plutôt que `--force` |
| L67 | `allow_force_pushes` n'est pas lisible sans droit admin |
| L125 | mesure datée et contrôle positif du prune |

### L27 — le scope avale le mot-clé — la mesure sur 500 commits

The mandated `type(scope): subject` form has an inviting place for the issue number — `type(scope,#N): subject` — and that form closes nothing: `(` and the scope sit between the keyword and the number. Never rely on the subject alone to close (mesure sur `origin/main` : 500 commits, 299 numéros cités ainsi, **186 encore ouverts** ; parmi les 162 cités par un verbe de correction, **95 encore ouverts** — des fixes déjà sur `main`).

### L32 — incident fondateur de l'auto-close prématuré

Incident fondateur : trois issues fermées par `Refs #N` sur des PRs partielles.

### L38 — pourquoi un périmètre plutôt qu'un interdit global

Les deux cas n'ont pas la même conséquence (contenu partagé sur `main`, travail non mergé d'une seule lane sur sa branche) — le détail du verbatim, de la table de décision et de l'incident 2026-03-13 est dans §1.

### L53 — `update-branch` tue le dossier de prévalidation

C'est la moitié qu'on oublie : c'est cette péremption, et non le DWELL, qui referme la boucle — [prevalidation-dossier-order-detail.md](prevalidation-dossier-order-detail.md) §1-§3.

### L62 — pourquoi la forme opérationnelle n'est pas reformulée ici

Deux surfaces qui redécrivent la même règle finissent par diverger (#16962) — le verbatim de l'organe et la réconciliation de l'issue fondatrice sont dans [prevalidation-dossier-order-detail.md](prevalidation-dossier-order-detail.md).

### L63 — `--force-with-lease` plutôt que `--force`

Il échoue si le remote a bougé depuis ta dernière lecture — précisément le cas « une autre lane a poussé sans que je le sache ». C'est le garde-fou qui rend le périmètre ci-dessus sûr.

### L67 — `allow_force_pushes` n'est pas lisible sans droit admin

Un 404 sur `branches/main/protection` est **une question, pas une absence mesurée** (#9991). Ce qu'une lane peut vérifier sans admin, c'est le comportement : un `push --force` sur `main` est rejeté par le serveur. Cf §1.

### L125 — mesure datée et contrôle positif du prune

Mesure datée et contrôle positif (po-2027, cycle #14195 ; tableau avant/après et contrôle positif du squash-merge) : §5.

## Déporté de `.claude/rules/git-workflow.md` — amincissement #29600 (2026-11-30)

Passages sortis de la règle toujours chargée (campagne d'amincissement #29600) : récits, notes datées, tables d'état mesuré et mécanismes. La règle garde la prescription et pointe vers l'ancre correspondante ci-dessous. Aucun mot n'est réécrit.

### slim-29600-dossier-ordre

*update-branch et dossier de prévalidation : l'ordre qui sort de la boucle — ancienne ligne 53 de la règle, verbatim.*

- **`update-branch` tue AUSSI le dossier de prévalidation** : il change la tête, donc le contrat exact-head (`[ADJOINT PREFLIGHT]`, empreinte `surfaces-sha256`, comptes `diff-files`/`additions`) est **périmé à la seconde**, et `check_adjoint_prevalidation.py` rend `head is stale` / `discussion surfaces changed` : [prevalidation-dossier-order-detail.md §1-§3](../../docs/reference/prevalidation-dossier-order-detail.md).

  **L'ordre qui sort de la boucle — le dossier vient APRÈS la stabilisation de la branche, jamais avant :**

  1. la lane `update-branch` si elle doit récupérer `main` ;
  2. on laisse les checks se ré-agréger à la nouvelle tête, puis **on rejoue** le job si besoin — personne ne re-pousse. Le plancher DWELL n'a **pas** été ré-armé par un `update-branch` sans conflit ; il ne l'est que par une **résolution manuelle de conflit**, cas où l'attente de 120 min redevient réelle ;
  3. **alors** l'adjoint écrit le dossier, à la tête exacte ;
  4. le coordinateur merge **immédiatement**, et **la branche est gelée entre 3 et 4**.

  La forme **opérationnelle** du contrat exact-head vit dans [`coordinate/SKILL.md`](../../.claude/skills/coordinate/SKILL.md) (« un changement de head ou de surface le perime ») et n'est **pas** reformulée ici : [prevalidation-dossier-order-detail.md](../../docs/reference/prevalidation-dossier-order-detail.md).

### slim-29600-allow-force-pushes

*allow_force_pushes illisible sans droit admin — ancienne ligne 67 de la règle, verbatim.*

**`allow_force_pushes` n'est PAS lisible sans droit admin** : un 404 sur `branches/main/protection` est **une question, pas une absence mesurée** (#9991) ; ce qu'une lane peut vérifier sans admin, c'est le **comportement** — un `push --force` sur `main` est rejeté par le serveur ([détail §1](../../docs/reference/git-workflow-detail.md)).


## Corps de la règle, déporté le 2026-12-09 (amincissement #29600, tranche 1)

Texte intégral de `.claude/rules/git-workflow.md` tel qu'il était injecté à chaque session avant ce déport. La règle ne garde que ses prescriptions HARD et un pointeur vers cette section.

# Git Workflow Rules

## Branch Naming

```
type/name-short-descriptif
```
Examples: `feature/notebook-transformers`, `fix/ml-example-bug`, `docs/improve-readme`

## Commit Messages

```
Type: description courte de la modification
```
Examples: `Add: notebook sur les Transformers`, `Fix: correction d'erreurs dans l'exemple ML.NET`

### Safe reference syntax (prevent premature issue auto-close)

GitHub auto-closes an issue only when a closing keyword (`close`/`closes`/`closed`, `fix`/`fixes`/`fixed`, `resolve`/`resolves`/`resolved`) **immediately** precedes the reference. Anything between the two is text, and nothing closes. Use safe syntax:

| Intent | Correct | Wrong |
|--------|---------|-------|
| Link without closing | `See #N` or `Part of #N` | ~~`Refs #N`~~ |
| Close when ALL criteria met | `Closes #N` on its own line (verify acceptance first) | ~~`Fixes #N`~~ for partial |
| Partial delivery | `See #N` (partial: X/Y criteria) | ~~`Refs #N`~~ |

**The scope swallows the keyword (#23348).** Never rely on the subject alone to close ([détail §6](../../docs/reference/git-workflow-detail.md)). Two forms that work:

- `Fix(ci,#22937): …` **and** a `Closes #22937` line in the commit body (for a squash merge, the PR body becomes that message);
- `Fix(ci): …` and a `Closes #22937` line in the body.

The lister `python scripts/ci/list_scope_swallowed_issues.py` (`--json`, `--all-forms`) names the pairs (open issue, correction commit) so the residual can be triaged. It closes nothing, comments nothing: triage and closure belong to the coordinator (G.9) ([détail §3](../../docs/reference/git-workflow-detail.md)).

## Safety Rules

### Force push — interdit sur `main`, autorisé sur une branche de PR à lane unique

**Décision user 2026-08-08** : périmètre, pas interdit global. Verbatim, rationale et incident 2026-03-13 : [git-workflow-detail.md §1](../../docs/reference/git-workflow-detail.md).

| Cible | Règle | Ce qui la porte |
|---|---|---|
| **`main`** | **INTERDIT**, sans exception d'urgence | `allow_force_pushes: false` — GitHub **refuse** le push. C'est le serveur qui tranche, pas une consigne |
| **Branche de PR (`feature/*`, `fix/*`, `docs/*`) à lane unique** | **AUTORISÉ**, `--force-with-lease` préféré | aucune protection plateforme : c'est la discipline de lane qui répond |
| **Branche manipulée par plusieurs agents de front** | **INTERDIT** | un `[CLAIMED]` d'une autre lane sur l'issue vaut « plusieurs agents » → [lane-claim-protocol.md](../../.claude/rules/lane-claim-protocol.md) |

- **L'alternative merge d'abord, quand elle existe** : `git merge origin/main`, `gh pr update-branch`, cherry-pick, revert, nouveaux commits. Le force-push est le dernier recours, jamais le réflexe de rebase par défaut.
- **`gh pr update-branch` ne remet PAS le plancher DWELL à zéro quand la fusion est sans conflit** (#16149) : le plancher se mesure par `last_authoritative_committed_at` (le dernier commit qui **modifie le côté PR**) — les fusions de rafraîchissement **prouvées content-free** sont sautées, tout le reste (conflit résolu à la main, rebase, preuve indisponible) **ré-arme**. **Rafraîchir une branche propre pour récupérer un fix de `main` est donc gratuit** ; sur une PR dont le **seul** rouge est `DWELL`, le geste gratuit est de rejouer la jambe (`gh run rerun <run_id> --job <job_id>`). Prédicat conjonctif, cadence du balayage et récit de la correction : [git-workflow-detail.md §4](../../docs/reference/git-workflow-detail.md#4-dwell--pourquoi-update-branch-ne-re-arme-plus-le-plancher-16962).
- **Ce que chaque geste fait au plancher** :
  - `gh pr update-branch` **sans conflit** : **inchangé** — fusion content-free, sautée.
  - `gh pr update-branch` **avec résolution de conflit** : **ré-armé** — l'arbre diffère de l'auto-merge.
  - rebase : **ré-armé** — fail-closed.
  - commit de contenu ordinaire : **ré-armé** — la tête change de date.
- **`update-branch` périme tout dossier exact-head** (`[ADJOINT PREFLIGHT]`) : stabiliser la branche, **puis** écrire le dossier à la tête exacte, **puis** merger aussitôt, branche gelée entre les deux. Ordre détaillé : [détail](../../docs/reference/git-workflow-detail.md#slim-29600-dossier-ordre).
- **`--force-with-lease` plutôt que `--force`** ([détail §1](../../docs/reference/git-workflow-detail.md)).
- **Jamais de `reset --hard`** sur `main` ni sur une branche partagée.
- **Un secret déjà commité ne se répare PAS par réécriture d'historique** : branche propre + cherry-pick, et **rotation de la clé** (cf [secrets-hygiene.md](../../.claude/rules/secrets-hygiene.md) règle 5).

**`allow_force_pushes` n'est pas lisible sans droit admin** : un 404 sur `branches/main/protection` est une question, pas une absence mesurée (#9991) ; [détail](../../docs/reference/git-workflow-detail.md#slim-29600-allow-force-pushes).

---

### Other Safety Rules

- Always commit incrementally to avoid needing force pushes
- Prefer adding specific files by name over `git add -A` or `git add .`

## Notebook-Specific

- When committing notebook files, always verify outputs are intentionally included
- Commit enrichment changes separately from execution output changes
- Use descriptive commit messages mentioning which notebooks were modified and why

## Orphan-branch scan (L576 ★★)

**S'applique quand** un worker voit une branche distante `jsboige/*` et **envisage de la self-pick**. Les ancres `pulls` **peuvent mentir** (faux négatif REST sur une branche pourtant attachée à une PR OPEN ; une branche squash-mergée n'est jamais ancêtre de `main`) — **quatre ancres, toutes à passer** : matrice de décision complète, faux positifs mesurés et incident fondateur (c.576, #7086-#7091) : [orphan-branch-scan-l576.md](../../docs/reference/orphan-branch-scan-l576.md).

```bash
git merge-base --is-ancestor <sha> origin/main          # 1. intégrée upstream ? (muette si squash)
gh api repos/jsboige/CoursIA/commits/<sha>/pulls        # 2. REST (faux négatif possible)
gh api "repos/jsboige/CoursIA/pulls?state=all&head=jsboige:<branch>"  # 3. PR par branche (seau core)
git log origin/main --oneline --grep "<sujet>"          # 4. identité de CONTENU (squash → sujet préservé)
```

**Anti-pattern** : ne JAMAIS conclure « orpheline » sur `git fetch` + REST seul (coût ~10 s ; omission = cycle dupliqué ou écrasement d'un travail en cours).

## Worktree cleanup en fin de cycle (#14195)

**Problème** : chaque review de PR notebook / build Lean crée un worktree ; sans organe de retrait, ils s'accumulent ([mesures datées, détail §5](../../docs/reference/git-workflow-detail.md)).

**Solution** : `scripts/ci/prune_merged_worktrees.py`, dry-run par défaut, `--apply` explicite. À exécuter en fin de cycle worker (ou via cron) :

```bash
python scripts/ci/prune_merged_worktrees.py             # dry-run : liste ce qui serait retiré
python scripts/ci/prune_merged_worktrees.py --apply     # applique
python scripts/ci/install_prune_task.py --install       # une fois par machine : cablage quotidien (#14473)
```

**Refus ≠ échec** : un REFUS est une **décision** de l'organe : exit 0 ; rc≠0 = panne gh/git ou échec d'application, uniquement. Critères de retrait (REMOVE / REFUSE / SKIP_CURRENT), artefacts tolérés, ancre PR, câblage de la tâche planifiée et observabilité : [détail §5](../../docs/reference/git-workflow-detail.md).

## PR Body Generation

**L677-L4 ★★** — le **body de PR se génère HORS worktree** : scratchpad `<scratchpad-dir>/c<NNN>_pr_body.md` + `gh pr create --body-file <scratchpad-path>`. Jamais un `PR_BODY.md` / `BODY.md` **dans** le worktree, qu'un `git add .` stagerait et qu'un rebase ou amend ramènerait dans un commit de code. Vérifier `git status` avant tout `git add .` : pas de `*.md` orphelin de body dans les fichiers tracés.

Autres leçons ancrées (L721 stale-tracker, L740 cron 7 j, L898 collision cross-lane) : [proactive-coordination.md](../../.claude/rules/proactive-coordination.md) §Leçons ancrées.

**Provenance** : fragments déportés = lignes de la base `7a558e4d7ce8` — [détail §Levier B](../../docs/reference/git-workflow-detail.md).
