# Git Workflow Rules

## Branches et commits

Branche : `type/name-short` (`feature/`, `fix/`, `docs/`) — un sujet par PR. Commit : `Type: description courte` (conventional commits, trailer `Lane: <machine:workspace>`).

**Références d'issue — le scope avale le mot-clé (#23348)** : GitHub ne ferme que si `close`/`fix`/`resolve` précède **immédiatement** `#N`. Lier sans fermer : `See #N` / `Part of #N` (jamais ~~`Refs #N`~~). Fermer : ligne `Closes #N` seule dans le corps. Détail et lister `scripts/ci/list_scope_swallowed_issues.py` : [git-workflow-detail.md §6](../../docs/reference/git-workflow-detail.md).

## Force push — interdit sur `main`, autorisé sur une branche de PR à lane unique

**Décision user 2026-08-08** : périmètre, pas interdit global ([verbatim et incident §1](../../docs/reference/git-workflow-detail.md)).

| Cible | Règle | Ce qui la porte |
|---|---|---|
| **`main`** | **INTERDIT**, sans exception | `allow_force_pushes: false` — le serveur refuse |
| **Branche de PR (`feature/*`, `fix/*`, `docs/*`) à lane unique** | **AUTORISÉ**, `--force-with-lease` préféré | la discipline de lane répond, aucune protection plateforme |
| **Branche manipulée par plusieurs agents** | **INTERDIT** | un `[CLAIMED]` d'une autre lane vaut « plusieurs agents » → [lane-claim-protocol.md](lane-claim-protocol.md) |

- **Merge d'abord quand il existe** (`git merge origin/main`, `gh pr update-branch`, cherry-pick, revert, nouveau commit) : le force-push est le dernier recours.
- **Effet de chaque geste sur le plancher DWELL** : `update-branch` sans conflit = **inchangé** (fusion content-free sautée) ; avec résolution de conflit, rebase, commit de contenu = **ré-armé**. Sur une PR dont le seul rouge est `DWELL`, le geste gratuit est de rejouer la jambe (`gh run rerun <run_id> --job <job_id>`). Prédicat et récit : [§4](../../docs/reference/git-workflow-detail.md#4-dwell--pourquoi-update-branch-ne-re-arme-plus-le-plancher-16962).
- **`update-branch` périme tout dossier exact-head** : stabiliser, écrire le dossier à la tête exacte, merger aussitôt ([ordre](../../docs/reference/git-workflow-detail.md#slim-29600-dossier-ordre)).
- **Jamais de `reset --hard`** sur `main` ni sur une branche partagée.
- **Un secret déjà commité ne se répare pas par réécriture d'historique** : branche propre + cherry-pick, et rotation de la clé ([secrets-hygiene.md](secrets-hygiene.md) règle 5).
- **`allow_force_pushes` illisible sans droit admin** : un 404 est une question, pas une absence mesurée (#9991) ([détail](../../docs/reference/git-workflow-detail.md#slim-29600-allow-force-pushes)).

## Autres règles de sûreté

- Commiter par petits incréments ; préférer les chemins nommés à `git add -A` / `git add .`.
- Notebooks : vérifier que les sorties sont voulues ; enrichissement et ré-exécution en commits séparés ; message nommant les carnets touchés.

## Scan de branche orpheline (L576)

Avant une self-pick d'une branche `jsboige/*` : les ancres `pulls` peuvent mentir (faux négatif REST ; une branche squash-mergée n'est jamais ancêtre de `main`). **Quatre ancres, toutes à passer** — matrice et faux positifs mesurés : [orphan-branch-scan-l576.md](../../docs/reference/orphan-branch-scan-l576.md).

```bash
git merge-base --is-ancestor <sha> origin/main          # 1. intégrée upstream ? (muette si squash)
gh api repos/jsboige/CoursIA/commits/<sha>/pulls        # 2. REST (faux négatif possible)
gh api "repos/jsboige/CoursIA/pulls?state=all&head=jsboige:<branch>"  # 3. PR par branche
git log origin/main --oneline --grep "<sujet>"          # 4. identité de contenu (squash)
```

**Anti-pattern** : jamais « orpheline » sur `git fetch` + REST seul.

## Worktree cleanup en fin de cycle (#14195)

`python scripts/ci/prune_merged_worktrees.py` (dry-run par défaut, `--apply` explicite) ; `scripts/ci/install_prune_task.py --install` une fois par machine (#14473). Un REFUS est une **décision** (exit 0) ; rc≠0 = panne. Critères REMOVE/REFUSE/SKIP_CURRENT et observabilité : [§5](../../docs/reference/git-workflow-detail.md).

## Body de PR

**Généré HORS worktree** (`<scratchpad>/c<NNN>_pr_body.md` + `gh pr create --body-file`) : jamais `PR_BODY.md` dans l'arbre, qu'un `git add .` stagerait. Vérifier `git status` avant tout `git add .`.

Leçons ancrées (L721, L740, L898) : [proactive-coordination.md](proactive-coordination.md).
