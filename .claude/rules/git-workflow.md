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
9. **Plancher DWELL** : il se mesure par `last_authoritative_committed_at`, le dernier commit qui **modifie le côté PR** — une fusion de rafraîchissement **prouvée content-free** est sautée, tout le reste **ré-arme**. Ce que chaque geste fait au plancher : `gh pr update-branch` **sans conflit** : **inchangé** (fusion content-free, sautée) ; `gh pr update-branch` **avec résolution de conflit** : **ré-armé** (l'arbre diffère de l'auto-merge) ; rebase : **ré-armé** (fail-closed). Rafraîchir une branche propre pour récupérer un fix de `main` est donc **gratuit**. Prédicat conjonctif, cadence du balayage et récit de la correction : [git-workflow-detail.md §4](../../docs/reference/git-workflow-detail.md#4-dwell--pourquoi-update-branch-ne-re-arme-plus-le-plancher-16962).
10. **Identité d'ouverture d'une PR** : une PR qui porte un tag `Grain:` de lane s'ouvre sous l'identité de **cette** lane — compte de siège d'abord (`GH_TOKEN=$(gh auth token --user <compte-siège>)`), App de siège en repli ; le compte partagé `jsboige` est un **constat** (`scripts/ci/check_lane_pr_identity.py`, job advisory). Les identités viennent de `scripts/ci/gh_identity.py` (source unique) ; la table d'exemptions cite la décision qui la justifie. Détail, verdicts et arbitrage du siège `ai-01` : [git-workflow-detail.md §7](../../docs/reference/git-workflow-detail.md#7-identité-douverture-des-pr--qui-ouvre-qui-apparaît-sur-main-31403).

- **`update-branch` périme tout dossier exact-head** (`[ADJOINT PREFLIGHT]`) : stabiliser la branche, **puis** écrire le dossier à la tête exacte, **puis** merger aussitôt, branche gelée entre les deux. Ordre détaillé : [détail](../../docs/reference/git-workflow-detail.md#slim-29600-dossier-ordre).
