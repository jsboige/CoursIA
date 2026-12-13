# Git workflow — précis

S'applique à **tous les agents** qui touchent à git dans ce dépôt. Corps complet (verbatim force-push, incidents, matrice d'ancres orphelines, DWELL, prune) : [docs/reference/git-workflow-detail.md](../../docs/reference/git-workflow-detail.md) — **à Read avant tout geste non trivial** (rebase, force-push, résolution de conflit, retrait de worktree).

## Précis toujours chargé (HARD)

1. **Pas de push direct sur `main`.** Branches `feature/<sujet>` / `fix/<sujet>`, un sujet par PR. Le coordinateur review et merge ; les agents ne mergent pas.
2. **Force push** : interdit sur `main` (le serveur refuse) ; autorisé sur une branche de PR à **lane unique**, `--force-with-lease` préféré, merge d'abord quand il existe. Interdit si le `[CLAIMED]` d'une autre lane est vivant.
3. **Jamais `git reset --hard`** sur `main` ni sur une branche partagée.
4. **Checkout safety** : `git checkout -- <fichier>` restaure depuis l'INDEX — il efface tout le non-commité. Pour annuler une mutation de vérification : `cp` sauvegarde/restauration, jamais `checkout --`.
5. **Référencer sans fermer** : `See #N` / `Part of #N` (jamais `Refs #N`) ; un `Closes #N` sur sa propre ligne, critères d'acceptance vérifiés d'abord.
6. **Submodules** : commiter DEDANS, pusher, PUIS bumper le pointeur parent.
7. **Body de PR généré hors worktree** (`--body-file <scratch>`), jamais un `*.md` de body dans l'arbre.
8. **Un secret déjà commité ne se répare pas par réécriture d'historique** : branche propre + cherry-pick et rotation de la clé ([secrets-hygiene.md](secrets-hygiene.md)).
9. **Plancher DWELL** : il se mesure par `last_authoritative_committed_at`, le dernier commit qui **modifie le côté PR** ; une fusion de rafraîchissement **prouvée content-free** est sautée, tout le reste **re-arme** (fail-closed). Ce que chaque geste fait au plancher et le récit de la correction : [git-workflow-detail.md §4](../../docs/reference/git-workflow-detail.md#4-dwell--pourquoi-update-branch-ne-re-arme-plus-le-plancher-16962).
10. **Identité d'ouverture d'une PR** : une PR portant un tag `Grain:` de lane s'ouvre sous l'identité de **cette** lane (compte de siège, sinon App de siège) ; `jsboige` est un constat. Détail : [§7](../../docs/reference/git-workflow-detail.md#7-identité-douverture-des-pr--qui-ouvre-qui-apparaît-sur-main-31403).

- **`update-branch` périme tout dossier exact-head** (`[ADJOINT PREFLIGHT]`) : stabiliser la branche, **puis** écrire le dossier à la tête exacte, **puis** merger aussitôt, branche gelée entre les deux. Ordre détaillé : [détail](../../docs/reference/git-workflow-detail.md#slim-29600-dossier-ordre).
