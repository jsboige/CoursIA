# Sous-modules — détail : état vérifié, incidents et mesures datées

> REFERENCE — vivante — dernière révision 2026-12-22

Détail déporté de [`.claude/rules/submodule-maintenance.md`](../../.claude/rules/submodule-maintenance.md), qui porte les règles HARD 1 à 7. Ce fichier porte ce qui **date** : la matrice des cinq états de gate, la table de statut, les mesures horodatées, les faux positifs mesurés et les incidents fondateurs. La règle référence ce fichier ; elle ne le duplique pas.

Motif du déport (`harness-hygiene`, 3 tiers) : le harnais est auto-chargé à **chaque requête** de **chaque session**, sur les cinq machines. Une table de SHA et de dates de vérification y coûte des tokens en permanence pour une information qui se relit ponctuellement, avant une PR de bump.

**Mandat fondateur (user, 2026-09-02, verbatim)** — la règle cite la source, le verbatim vit ici :

> « Ca sera une bonne chose de ne pas laisser nos sous-modules sans maintenance, si j'ai souhaité les définir comme sous-modules de CoursIA, c'est pour qu'ils puissent évoluer avec nous et **chacun d'eux a un rôle dans le dépôt principal qui n'est plus à démontrer**. »

***

## 1. Périmètre — pourquoi la liste se lit dans `.gitmodules`

**`Automata` est le cinquième, et il est facile à oublier** : il n'apparaît dans aucun dispatch historique. La liste faisant foi est `.gitmodules`, jamais un souvenir.

**Faux négatif à connaître** : `MetaGeneticSharp` vit sous `jsboige/`, **pas** sous `MyIntelligenceAgency/`. Un `gh pr list --repo MyIntelligenceAgency/MetaGeneticSharp` rend `Could not resolve to a Repository` — ce qui se lit à tort comme « rien à faire ». L'erreur porte sur l'organisation, pas sur le backlog.

### Retrait des trois `foundry-lib/lib/*` (#14518)

`.gitmodules` ne contient plus que les cinq forks. Les trois `foundry-lib/lib/*` (`forge-std`, `openzeppelin-contracts`, `account-abstraction`) en ont été retirés : c'étaient des upstreams tiers, pas des forks — on ne les faisait pas vivre et on ne le pouvait pas. Ils s'installent via `forge install --no-git`, pinnés sur `foundry-lib/foundry.lock`, et vivent sous `.gitignore` — régénérables comme `node_modules`.

Le critère qui a tranché : un sous-module est un dépôt **qu'on fait vivre**. Une dépendance de build qu'on subit se clone, elle ne se déclare pas — quantité de composants clonent leurs dépendances sans que le dépôt parent s'en encombre.

***

## 2. Faux positif permanent `HEAD` vs branche déclarée (#14872)

**Un `branch =` dans `.gitmodules` n'est pas la branche par défaut du dépôt distant.** `semantic-fleet` déclare `branch = stable-from-v0343`, et sa branche par défaut est `main` : **deux** références, pas trois.

Mesure du 2026-09-07 :

| Référence | SHA |
|---|---|
| gitlink sur `origin/main` | `9df360374e1c` |
| tip de la branche déclarée `stable-from-v0343` | `9df360374e1c` — **identique** |
| `HEAD` distant (branche par défaut `main`) | `168fd5d8bef5` |

Le gitlink est **exactement sur sa branche déclarée**. C'est l'état *nominal* d'un sous-module épinglé, pas une dérive à réconcilier.

**Note de rédaction** : une version antérieure de la règle disait l'inverse (« son gitlink pointe ailleurs », « trois références divergentes »). Elle envoyait le lecteur chercher une troisième divergence qui n'existe pas, et lui faisait lire comme un retard ce qui est le fonctionnement attendu. Le seul point à retenir est celui que porte désormais la règle : comparer le gitlink à `HEAD` **fabrique** une dérive ; comparer à `refs/heads/<branche déclarée>` mesure la vraie.

`refs/heads/` est explicite pour ne jamais résoudre un tag homonyme. Un `ls-remote` muet (ref injoignable, 403 d'org, réseau) s'affiche `INJOIGNABLE`, jamais comme une égalité — même leçon que le `403` de la mesure de gate ci-dessous.

***

## 3. Précondition de jeton pour la mesure de gate (mesurée le 2026-09-05)

L'org `MyIntelligenceAgency` refuse les fine-grained PATs de plus de 366 jours. Sous un tel jeton, la boucle de mesure rend `403` sur ses **trois** repos et 3/5 lignes deviennent infetchables.

Elle passe sous `jsboige` **et** sous `myia-ai-01` depuis ai-01, et rend `403` sous le PAT de po-2026 : la précondition n'est donc pas un compte particulier, c'est **un jeton que l'org accepte**. L'épingler par commande :

```bash
GH_TOKEN=$(gh auth token --user <compte>) gh api ...
```

Jamais par `gh auth switch`, qui mute un état **global au process `gh`** (cf. règle HARD 5).

**Un `403` est une question, pas une absence mesurée** : ne jamais en conclure « 0 workflow ». C'est exactement la ligne fausse que la table ci-dessous existe pour empêcher.

### Les permissions de merge diffèrent par dépôt (incident R5, mesuré 2026-09-05)

`myia-ai-01` a `MergePullRequest` sur `jsboige/CoursIA`, **mais pas** sur `jsboige/MetaGeneticSharp` ni sur `MyIntelligenceAgency/*` — un merge tenté sous ce compte y rend `GraphQL: myia-ai-01 does not have the correct permissions`. La conséquence opérationnelle (portée par la règle HARD 5) : sur ces dépôts, le jeton `jsboige` s'épingle **par commande** (`GH_TOKEN=$(gh auth token --user jsboige --hostname github.com) gh pr merge …`), jamais par `gh auth switch`.

***

## 4. Table de statut de gate par sous-module

**À relire avant chaque PR de bump** (mise à jour c.14463 / c.14566) — cet état date de sa mesure, pas de sa lecture. La colonne « Vérifié le » porte le cycle et la PR qui l'ont établi.

| Submodule | Workflow CI | Run vert récent | Substitution R3 | Vérifié le (PR) |
|---|---|---|---|---|
| `MyIA.AI.Notebooks/Search/MetaGeneticSharp` | **Câblé, déclenché, rouge récent** — 1 workflow `dotnet-ci`, 8 runs totaux ; run #7 ubuntu+windows SUCCESS sur PR avant merge ; run `34208179870` post-merge sur `main` SHA `dbcd40473e0fad04505b362276e8d3acf6982926` : ubuntu SUCCESS 2026-09-08T09:07:35Z, **windows FAILURE** 2026-09-08T09:08:40Z | non-vert (job Windows) | **OUI** | c.1003 (#15190, post-DM ai-01 2026-09-08T15:21Z — état corrigé post-`CHANGES_REQUESTED`) |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3.Linq` | **Câblé, déclenché, vert récent** — `build` (push) success 2026-09-23T11:27Z sur `main` SHA `237b05ebd7dc`, et checks `build / Test` verts sur les PRs #29 et #31 | vert | **NON** | 2026-09-23, PR de suivi R7 |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Automata` | **Absent** — 0 workflow, 0 run | — | OUI | #14566 (#14558, c.14463) |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentum` | **Câblé, déclenché, vert récent** — 5 workflows / 5 actifs, 4479 runs totaux, `Build` success 2026-09-07T04:08:13Z sur `master` SHA `bab289c05bb6` ; master HEAD courant `f5acc7bedd05`, build re-déclenché 2026-09-07T09:21:11Z | vert | **NON** | #15007 (c.956, 2026-09-07) |
| `MyIA.AI.Notebooks/GenAI/SemanticKernel/semantic-fleet` | **Câblé, déclenché, rouge récent** — 18 workflows, 17 actifs, 553 runs totaux, dernier `Python Integration Tests` failure 2026-09-07T01:29:00Z sur `main` | non-vert | OUI (jusqu'à un run vert) | #15007 (c.956, 2026-09-07) |

### Le cas `MetaGeneticSharp` — câblé depuis c.990, toujours rouge

`MetaGeneticSharp` porte un workflow `dotnet-ci` depuis c.990 (PR #53 mergée 2026-09-08T09:06:40Z sur `jsboige/MetaGeneticSharp`). Il n'est donc plus dans l'état « Absent ».

Le run post-merge sur `main` reste **FAILURE côté Windows**, sans message d'erreur explicite : NUnit Adapter 4.6.0.0 rapporte « Test Run Successful » 180/180, puis le step de test postérieur sort en exit code 1. Le flaky-Windows s'investigue **à part**, et se démontre par **un second run vert sur le même SHA** — pas par un run vert sur un autre SHA.

**Conséquence** : la substitution R3 reste **OUI** tant qu'aucun run main complet n'est vert. Un bump doit citer le SHA upstream **et** les deux vérifications firsthand.

### Le cas `semantic-fleet` — des workflows qui ne tirent pas sur la pile

`semantic-fleet` en porte plusieurs, mais **aucun ne s'est déclenché sur les PRs concernées** : les bases de *stack* vivent hors des branches sur lesquelles ils sont câblés. L'état 2 (« câblé, jamais déclenché sur la pile ») se superpose donc à l'état 5 mesuré sur `main` — et c'est pourquoi qualifier le **déclencheur** compte autant que constater le câblage.

### Application concrète de la bascule

- Une PR de bump sur `MetaGeneticSharp` qui se contente de citer un SHA upstream **manque R3** tant que A2 n'est pas acquis (#14408).
- Une PR de bump qui cite un **run vert sur la branche par défaut** du submod **satisfait** A2 : la substitution R3 **cesse** de s'appliquer à ce sous-module, et les bumps suivants peuvent omettre les deux vérifications.
- Le passage d'« aucun workflow » à « workflow acquis » est un **commit sur le submod** (câblage `.github/workflows/dotnet-ci.yml`), suivi d'une **mise à jour de la table ci-dessus** dans une PR sur CoursIA-2.

### L'organe `submodule_watch.py` — incident fondateur (R6, 19/10)

Les deux mesures de la Règle 6 vivaient en prose, et aucune ne listait les PRs : `MetaGeneticSharp`#62 et `Automata`#10, propres et fusionnables, ont attendu trois jours (19/10). Le premier passage de `scripts/coordination/submodule_watch.py` en a relevé onze — c'est cet écart qui a promu la mesure d'organe au rang de Phase 2 obligatoire de `/coordinate`.

***

## 5. Matrice des cinq états de gate (R3)

La substitution R3 s'applique **par défaut**, et ne cesse qu'à l'état 3 :

| # | État | Substitution R3 |
|---|---|---|
| 1 | **Absent** — aucun workflow, aucun run | active |
| 2 | **Câblé, jamais déclenché sur la pile en cours** — le trigger ne couvre pas les PRs visées | active ; c'est le **déclencheur** qui doit être qualifié, pas seulement le câblage |
| 3 | **Câblé, déclenché, vert récent** sur la branche par défaut | **cesse** — A2 est acquis |
| 4 | **Drift / perte de gate** — un état 3 qui perd son workflow | redevient active |
| 5 | **Câblé, déclenché, rouge récent** — le gate existe et tire, mais hors-main ou en régression | active jusqu'au retour au vert |

Le passage d'un état à l'autre est un **geste tracké** : PR dédiée sur le dépôt submod (câblage ou re-câblage), mise à jour de la table d'état au §4 ci-dessus, et revue coord pour valider la bascule.

***

## 6. Worktree éphémère et sous-module LFS-lourd — matérialiser sans réseau

Distillé de [`docs/archive/submodule-lfs-bypass.md`](../archive/submodule-lfs-bypass.md) (leçon L510-L6, bump Argumentum `053257c7 → 7e72f3e5`, PR #6641, 2026-07-15) le 2026-12-22 (#14623). L'original reste dans l'archive.

**Le problème** : un sous-module LFS-lourd (2 à 4 Go) dans un worktree neuf, `git submodule update --init` coûte ≥ 5 min sur Windows (smudge LFS + fetch) — plus que le créneau d'un cycle worker. Si le sous-module a déjà été fetché un jour sur la machine (`<repo>/.git/modules/<sub_path>/`), le même travail se fait en ~40 s, **sans réseau**.

**Pré-requis vérifiables (HARD)** : les deux SHA (source et cible) existent dans le gitdir partagé, et le dépôt principal est à jour sur `origin/main`.

```bash
git -C <repo>/.git/modules/<sub_path>/ cat-file -e <source_sha> && echo "source OK"
git -C <repo>/.git/modules/<sub_path>/ cat-file -e <target_sha> && echo "target OK"
git -C <repo> fetch origin main
```

Un des deux `cat-file -e` non-zéro : ne pas tenter la procédure, passer au Fallback.

**Procédure (6 étapes)**, `<repo>` = dépôt principal, `<nouveau>` = worktree neuf, `<sub_path>` = chemin relatif du sous-module dans le dépôt :

1. `git worktree add <nouveau> -b <branche> origin/main`
2. `mkdir -p <repo>/.git/worktrees/<nom_du_worktree>/modules/<sub_path>` (le gitdir du sous-module vit dans le worktree, `git -C <nouveau> rev-parse --git-dir` donne la base)
3. `cp -r <repo>/.git/modules/<sub_path>/. <gitdir>/` — le `./` final compte (copie le contenu, pas le dossier)
4. `git config --file=<gitdir>/config core.worktree "<chemin absolu>/<nouveau>/<sub_path>"` — sinon `fatal: cannot chdir to …` dès que la profondeur dépasse 4 niveaux
5. écrire `<nouveau>/<sub_path>/.git` = `gitdir: <gitdir absolu>`
6. `git -C <nouveau>/<sub_path> checkout -- .`

**Vérification** : `git status` montre seulement le pointeur du sous-module ; `git diff` montre `mode 160000`, +1/-1 ; `git submodule status` est OK.

**Performance observée** (L510) : procédure locale ~40 s (setup ~5 s, init ~30 s, checkout ~5 s) contre ≥ 5 min par `git submodule update --init`, souvent en échec sur créneau cron.

**Fallback (pré-requis KO)** : `git submodule update --init --reference <cache>` (~2-3 min sur LFS-lourd) ; `git fetch --recurse-submodules origin` (garanti, à éviter en cron) ; à défaut, demander à une machine au cache LFS chaud de matérialiser et de merger.

**Anti-patterns** : `git submodule update --init` sans `--reference` en cron ; chemin relatif dans `core.worktree` ou dans le fichier `.git` ; oublier le `./` du `cp -r` ; re-binder `core.worktree` après le checkout.

***

## Voir aussi

- [`.claude/rules/submodule-maintenance.md`](../../.claude/rules/submodule-maintenance.md) — les règles HARD 1 à 7
- [`.claude/rules/harness-hygiene.md`](../../.claude/rules/harness-hygiene.md) — les 3 tiers, motif de ce déport
- **Epic #1206** — piste Z3.Linq : fork endjin + port + PRs upstream (issue `endjin/Z3.Linq#29` = pivot de provenance)
- [`docs/archive/submodule-lfs-bypass.md`](../archive/submodule-lfs-bypass.md) — source du § 6 (archivé 2026-07-20, distillé le 2026-12-22)
