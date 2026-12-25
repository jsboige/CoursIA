# Politique de taille du dépôt — CoursIA

> REFERENCE — vivante — dernière révision 2026-12-24

> Le dépôt pèse ~1,2 GiB de pack pour un projet pédagogique. Ce document explique
> **pourquoi** ce poids est le prix d'une décision délibérée, **ce qui est acquis** (et ne
> sera pas réécrit), et **ce qui est surveillé** à l'avenir. Mesure, pas impression.

## 1. Pourquoi les sorties de notebooks restent committées (C.2 / H.1)

Les notebooks pédagogiques sont committés **avec leurs sorties**. C'est une règle dure du
projet ([notebook-conventions](../../.claude/rules/notebook-conventions.md) C.2) : les
outputs **sont** le livrable pédagogique — ils prouvent que le code s'exécute et montrent le
résultat attendu. Retirer les sorties détruirait cette preuve (H.1 : validation = exécution
complète + outputs vérifiés). Le poids du dépôt est donc, pour une large part, le coût
d'une exigence de qualité, pas une négligence.

## 2. Deux refus argumentés (acquis, non négociables)

### 2.1 `nbstripout` : NON

Stripping les sorties à l'indexation détruirait le livrable (C.2) et falsifierait la preuve
d'exécution (H.1). Un notebook pédagogique sans ses outputs n'est plus qu'un script : il
ne montre plus le résultat de l'algorithme, la figure générée, la métrique du backtest.
Cette règle est **posée noir sur blanc pour clore le sujet** — la taille n'est pas un motif
de retirer les sorties.

### 2.2 Réécriture d'historique (`git filter-repo`, BFG) : NON

Le dépôt compte ~95 forks étudiants. Réécrire l'historique casserait chacun d'eux (tout
`pull` ultérieur entrerait en conflit). Le poids passé est **acquis** : les grands blobs
déjà committés (cf. §3) restent dans l'historique. La politique est **entièrement tournée
vers l'avenir** — on surveille ce qui entre, on ne défait pas ce qui est fait.

## 3. Mesure réelle

Deux angles, deux méthodes : **ce qui est committé** (blobs dans le dépôt) et **ce qui est
dans `.git/` localement** (artefacts d'administration, dépendants de la machine). Ne pas
mélanger.

### 3.1 Blobs du dépôt (le poids partageable)

Mesurable firsthand via `git rev-list --objects --all | git cat-file --batch-check` (équivalent
fonctionnel à `git-sizer` pour le classement par blob, sans dépendance Go). Top 5 décroissant
(mesure ai-01 2026-08-07, reproduit par le PR #9912) :

| Taille | Blob | Statut | Décision |
|--------|------|--------|----------|
| 63 MB | `Sudoku/IKVM.Java.dll` | vendored (pont Java IKVM pour Sudoku/Tweety, #4667) | acquis — vendored légitime |
| 53 MB | `ArgumentAnalysis/libs/org.tweetyproject.tweety-full-1.28-…jar` | vendored (Tweety) | acquis — vendored légitime |
| 29 MB | `QuantConnect/ML-Training-Pipeline/checkpoints/lstm/…/model.pt` | **supprimé** (history-only, désormais gitignoré) | incident passé — §4 empêche la récurrence |
| 25 MB | `ML/ML.Net/taxi-fare.csv` | dataset pédagogique | candidat LFS futur (§5) |
| 21 MB | `GenAI/Audio/02-Advanced/Audio-02-04-Separation-Sources-Audio-Python.ipynb` (+ ×N révisions) | notebook + outputs (audio base64) | acquis — poids légitime C.2 |

Le pack agrégé (~1,2 GiB bare) reflète : (a) les blobs vendored légitimes, (b) l'historique
des notebooks-avec-outputs (chaque révision d'un notebook riche compte), (c) quelques
incidents passés (le `model.pt`) désormais nettoyés de l'arbre courant.

> **Comment lire `git count-objects -vH`.** `size-pack` est la taille cumulée des `.pack`
> dans `objects/pack/` — c'est la mesure **distante** (ce que tout clone télécharge). Le
> `packs: N` indique le nombre de `.pack` non coalescés : un chiffre élevé signifie que
> `git gc` n'a pas encore été lancé localement depuis longtemps, pas une dette du dépôt
> distant. Les `tmp_pack_*` signalés en `warning: garbage found` sont du **garbage local**
> à la machine (un `git gc` les élimine), pas un problème du dépôt distant — ne pas les
> confondre avec le sujet.

### 3.2 `.git/` local (artefacts d'administration, par machine)

`du -sh .git/` agrège **six composantes** qu'il faut distinguer — confondre `.git/` avec « le
poids du dépôt » est une erreur fréquente (la PR #9912 mesurait ai-01 et en oubliait deux).
Mesure ai-01 2026-08-07 (méthode : `du -sh .git/<composante>` par sous-dossier, hors
`du -sh .git/*` qui timeoute sur les 200+ worktrees) :

| Composante | Ordre de grandeur | Ce que c'est | Qui le produit |
|------------|-------------------|--------------|----------------|
| `.git/modules/` | ~4,0 GiB | submodules (§5.1) — clones des dépôts référencés par `.gitmodules` | un `git submodule update --init --recursive` |
| `.git/worktrees/` | ~1,7 GiB | worktrees éphémères créés par les agents workers | `git worktree add ../CoursIA-<sujet>` (cf. CLAUDE.md §A et `git-workflow.md`) |
| `.git/objects/` | ~1,6 GiB | le store d'objets (≈ `size-pack` + delta + dangling) | tout `git fetch` / `git commit` |
| `.git/wt-*` (résiduels) | ~950 MiB | worktrees laissés par un crash ou un worktree mal démonté | agents sans `git worktree remove` propre |
| `.git/lfs/` | ~73 MiB | cache LFS (objets téléchargés mais pas encore promus) | un `git lfs fetch` |
| `.git/logs/` | ~7 MiB | historique des refs (reflog) | tout mouvement de HEAD |
| **Total `.git/`** | **~8,2 GiB** | — | — |

> **Ces chiffres sont datés 2026-08-07 sur ai-01.** Ils servent à illustrer l'ordre de grandeur
> et la **proportion** de chaque composante — pas un absolu à reporter. Un `git gc` peut faire
> varier `objects/` ; un `git worktree prune` peut faire chuter `wt-*` ; un worker actif qui
> ouvre un worktree fait croître `worktrees/`. **La méthode compte, le chiffre périme.**
>
> **L'angle mort du commentaire #9912** : les deux composantes **produites par le harnais**
> (`worktrees/` 1,7 GiB et `wt-*` résiduels 950 MiB) étaient absentes de la décomposition
> initiale — qui parlait de « 1,45 GiB size-pack ». `du -sh .git/*` timeout sur les machines
> avec beaucoup de worktrees (200+ chez ai-01) : la mesure agrégée n'est récupérable que
> composante par composante, ou via `git worktree list` pour le décompte.

### 3.3 Maintenance (locale, à la demande)

Quelques gestes d'hygiène **sans valeur de fond**, à exécuter quand l'espace disque devient
gênant sur la machine :

- `git worktree prune` — nettoie `.git/wt-*` (worktrees non référencés par `git worktree list`).
- `git gc --aggressive --prune=now` — recompacte `.git/objects/` ; coûteux en CPU, à éviter
  pendant une session de travail.
- `git submodule deinit -f <submodule>` puis `git worktree remove` — pour libérer `modules/`
  si un submodule n'est plus utilisé localement (ne touche pas le dépôt distant).

Ces gestes **ne réduisent pas la taille du dépôt partageable** (§3.1) : pour cela, la voie est
LFS au prochain ajout (§5), pas la rétro-conversion de l'existant (§2.2).

## 4. Ce qui ne doit JAMAIS entrer

Ces catégories n'ont pas vocation dans le dépôt — un check advisory (§6) les signale, et le
`.gitignore` les exclut quand elles sont prévisibles :

- **Checkpoints de modèles** (`.pt`, `.pth`, `.ckpt`, `.safetensors` de training) — cf.
  l'incident `model.pt` 29 MB, supprimé puis gitignoré. Un checkpoint n'est pas un livrable
  pédagogique : le notebook documente *comment* l'entraîner, pas le poids binaire du résultat.
- **Artefacts `_output` volumineux** (sorties Papermill `_output.ipynb` régénérées) — ce sont
  des artefacts de processus, pas du matériel versionné.
- **Caches** (`__pycache__/`, `.pytest_cache/`, `bin/`, `obj/`) — déjà couverts par
  `.gitignore` et la convention `_archive/` (#9535).
- **Données brutes volumineuses** non pédagogiques (dump de production, logs complets).

## 5. Candidats Git LFS à l'avenir

Pour les **futurs** ajouts (pas de rétro-conversion de l'existant), Git LFS est la voie
désignée au-dessus du seuil advisory (§6) :

- **Datasets** (`.csv`/`.parquet` pédagogiques au-delà du seuil, ex: `taxi-fare.csv`) — le
  notebook les consomme mais le binaire n'a pas besoin d'être dans l'historique git.
- **Assets binaires GenAI** (modèles de base, poids, datasets d'images).
- **Renders et figures binaires** hors notebooks (galerie README) quand ils dépassent le seuil.

Le seuil advisory (§6) est là pour **déclencher la conversation** : un blob > seuil dans une
PR ouvre la question « LFS ou justification pédagogique ? », sans bloquer le merge.

### 5.1 Submodules : usage réel et angle mort du check §6

Le dépôt utilise **5 submodules** (inscrits dans `.gitmodules`), et ils ont tous la même
nature depuis #14518 — ce sont des **forks qu'on fait vivre** : `MetaGeneticSharp` (jsboige),
`Z3.Linq`, `Automata`, `semantic-fleet` (MyIntelligenceAgency), `Argumentum` (ArgumentumGames,
agent permanent dédié). Sous-projets factorisés hors du monorepo, dont le backlog est le nôtre
(cf [submodule-maintenance.md](../../.claude/rules/submodule-maintenance.md)).

Les **dépendances de build tierces ne sont plus des submodules** : `foundry-lib/lib/*`
(`forge-std`, `openzeppelin-contracts`, `account-abstraction`) s'installe via
`forge install --no-git`, pinné sur `foundry-lib/foundry.lock`, et vit sous `.gitignore`.
La distinction « libs vendored / dépôts propres » que cette section portait n'a plus d'objet :
un upstream qu'on ne fait pas vivre n'a aucune raison d'encombrer `.gitmodules`.

Les submodules sont l'**alternative structurelle** à LFS pour externaliser le poids hors de
l'arbre : un gitlink pèse quelques octets, quel que soit le poids du dépôt référencé. C'est
précisément ce qui crée leur angle mort.

- **Angle mort du check §6** : un submodule n'est **pas** un blob du dépôt parent — c'est une
  référence de commit (`gitlink`). Le scan `git diff --diff-filter=A` de `repo-size-advisory.yml`
  ne le voit donc **jamais**, quel que soit le poids du dépôt référencé. L'introduction d'un
  submodule pointant vers un dépôt de plusieurs GiB ne déclencherait aucun warning advisory.
- **Décision** : les 8 submodules actuels sont des dépendances stables (libs vendored + sous-
  projets propres), légitimes au même titre que les blobs vendored de §3. L'ajout d'un
  **nouveau** submodule doit être **documenté dans la PR** avec le poids du dépôt référencé et
  la raison (vendored légitime vs sous-projet propre vs déplacement LFS-like) — le check §6 ne
  peut pas le mesurer, donc c'est la revue humaine qui porte la garde. Critère de refus : un
  submodule dont l'unique motivation est « cacher du poids » plutôt qu'une réelle factorisation
  ou dépendance externe stable.

## 6. Check advisory (jamais bloquant)

Un workflow CI (`.github/workflows/repo-size-advisory.yml`) signale, sur chaque PR, les blobs
ajoutés au-dessus du seuil retenu. Il est **advisory** (`exit 0`, `::warning::`) — conforme au
pattern des gates de visibilité (`variation-tag-guard`) : il rend le fait visible sans
bloquer le travail.

**Seuil retenu : 10 MiB**, justifié par la mesure §3 : il capture les datasets/checkpoints/
vendored-binaries (25–63 MB) tout en respectant la queue légitime des notebooks-avec-outputs
de taille modeste. Le seuil est calibré sur les chiffres réels, pas sur une intuition.

## 7. Croissance de l'historique — point 3 de #33009

L'historique hébergé dépasse 5 Go (champ `size` de l'API GitHub : 5 507 657 Kio au 21/12)
alors que l'arbre courant de `main` fait 1 779 Mio : l'écart vient des **ré-exécutions**, chaque
nouvelle version d'un carnet à sorties étant un blob de plus dans l'historique. La taille
hébergée ne se rattrape pas (pas de réécriture d'historique, §2.2) : seule la **croissance
future** se pilote.

Le relevé hebdomadaire (`scripts/notebook_tools/notebook_size_census.py --growth-since`,
déclenché par `.github/workflows/repo-growth-cron.yml` le lundi à 05:23 UTC) mesure les octets
**ajoutés** sur sept jours, par chemin et par répertoire, et les publie en artefact
(`growth.json`, `growth.txt`, `growth-hosted-size.json`).

**Décision du 24/12 (coordinateur `myia-ai-01`) : aucune garde de croissance pour l'instant.**
Un relevé isolé, pris en pleine semaine de surproduction, ne permet pas de fixer un seuil ; la
question est relue **le 18/01/2027**, sur **quatre** relevés hebdomadaires. Ces quatre relevés
tombent les lundis **28/12/2026, 04/01, 11/01 et 18/01/2027** (cron du lundi à 05:23 UTC) : la
relecture du 18/01/2027 est donc le quatrième relevé lui-même. L'emplacement de la
section reste le tutoriel des TP (`docs/TUTORIEL-GITHUB-TP.md`, section « Clone léger ») ; le
README racine n'en porte qu'une phrase et le lien.

**Relevé mesuré le 24/12** (fenêtre **figée** `8cdf1a5bb1bd..6f262889e7a0`, sept jours : la seconde
borne est le SHA de tête du run `51573645016`, pas `origin/main` — une fenêtre qui glisse avec
`main` n'est pas rejouable) : **1 772,8 Mio**
de blobs ajoutés (9 259 blobs, 6 207 chemins), dont **61 %** sur des carnets — relevé **officiel**
du cron hebdomadaire (run `51573645016`, terminé en 1 min 36 s). La taille hébergée est relevée dans
le même état : **5 937 008 Kio** (5,66 Gio) au 24/12, contre 5 507 657 Kio au 21/12.

Le découpage ci-dessous a été calculé sur une **re-mesure locale de la même fenêtre** (9 237
blobs, 1 763,0 Mio) : les 22 blobs d'écart sont les commits poussés entre les deux mesures. Ce
que la mesure change, c'est la nature du coût :

| Population | Mio | Part | Lecture |
|---|---|---|---|
| Blobs au-dessus du seuil advisory de 10 MiB (§6) | 380,3 | 21,6 % | **déjà signalés** par `repo-size-advisory.yml` — dont les premiers contributeurs de la semaine (68,1 ; 33,6 ; 33,2 ; 32,7 Mio) |
| Blobs ≤ 10 MiB, carnets (2 824 chemins) | 781,5 | 44,3 % | ré-exécutions : ~283 KiB par chemin en moyenne (781,5 Mio / 2 824 chemins) |
| Blobs ≤ 10 MiB, traductions (44 chemins) | 453,4 | 25,7 % | **réécriture** du CSV à chaque synchronisation (11 commits sur `translations/ml-datascience/ml-datascience.csv`, fenêtre figée) |
| Blobs ≤ 10 MiB, autres (3 318 chemins) | 147,9 | 8,4 % | réécriture de petits fichiers (commits sur la fenêtre figée : **42** pour `MyIA.AI.Notebooks/GameTheory/README.md`, **30** pour `scripts/ci/script_size_ceilings.d/00-global.json` — le répertoire `scripts/ci/script_size_ceilings.d/` entier en compte 94 sur la même fenêtre —, **25** pour `_quarto.yml`) |

Autrement dit, le coût dominant est la **réécriture du même chemin**, pas un excès de sorties
par ré-exécution : un plafond advisory sur les octets de sorties ajoutés par une PR de
ré-exécution resterait muet sur près de 60 % des octets de la semaine et bruiterait sur des
ré-exécutions pédagogiques légitimes (C.2). C'est la mesure qui fonde la décision de ne pas poser
la garde, et non une intuition.

## Voir aussi

- [notebook-conventions.md](../../.claude/rules/notebook-conventions.md) — C.2 (outputs
  committés), H.1 (validation = exécution + outputs)
- [secrets-hygiene.md](../../.claude/rules/secrets-hygiene.md) — règle 6 (Stop & Repair,
  jamais scrubber une sortie)
- Convention `_archive/` — [#9535](https://github.com/jsboige/CoursIA/issues/9535)
