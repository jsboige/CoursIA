# Continue - Cycle worker

Prompt du cron worker : lire les directives coordinateur, puis enchaîner réparations et grains substantiels tant que la session est active. La cadence est celle du cron de session de la lane, que cette commande ne fixe pas (`CronList`). **Un worker ne lance JAMAIS `/coordinate`** : pas de merge, pas de close d'issue d'autrui. **`gh auth switch` est autorisé et nécessaire.**

Raisons, mandats et mesures : [détail](../../docs/reference/continue-cycle-detail.md), même plan.

## Du verdict au prochain geste

Une réponse courte suffit si elle dit ce qui a changé sur le livrable. Une candidature écartée, un claim ou un message envoyé ne sont pas une livraison.
Grain qui dépend désormais d'un tiers : lui transmettre la pièce précise et la condition de reprise, puis avancer la prochaine correction ou feuille attribuée sans rouvrir tout le catalogue. Contrôles de claim et de validation inchangés.

## Workflow

### Phase 1 : Contexte (30s)

1. Session précédente interrompue par accident (crash, crédit) : finaliser d'abord ce qui reste.
2. `python scripts/coordination/session_hygiene.py --lane <machine:workspace>` (#26632). **AMBER** `session-double` informe, n'arrête pas (#33188) : sauvegarder le verrou, le prendre, continuer ; le doublon se traite par coordination (`CronList` **dans la session qui le porte**), un doute de rôle ne fait **jamais** supprimer un cron. Les ROUGES (main otage, organes divergents d'origin/main) passent avant le tirage.
3. Lire `MEMORY.md`.
4. `git checkout main && git pull --ff-only`.
5. `git status` ; arbre partagé sale → **worktree isolé** : `git worktree add ../CoursIA-<sujet> -b feature/<sujet> origin/main` ; ne jamais stasher ni toucher le WIP d'autrui. Disque sous sa porte → clairsemé : `git worktree add --no-checkout -b feature/<sujet> ../CoursIA-<sujet> origin/main`, `git -C ../CoursIA-<sujet> sparse-checkout set --cone <dossier de la serie> scripts`, `git -C ../CoursIA-<sujet> checkout`.

### Phase 1.5 : Tour RooSync (obligatoire, AVANT de travailler)

1. **Inbox DM en PREMIER** : `roosync_messages(action:"inbox", status:"unread", deep:true)` — sans `deep:true`, le compte de non-lus peut être un faux zéro (CLAUDE.md §A).
2. **Dashboard workspace** : `roosync_dashboard(action:"read", type:"workspace", section:"all")` : `[DISPATCH→inbox]` et steers de MA lane ; aussi celui de CoursIA-2 si la machine a cette lane.
3. Traiter UNIQUEMENT les messages adressés à cette lane ou cette machine.
4. Missions coordinateur (ai-01) HIGH/URGENT = priorité sur les tâches locales. Accuser réception (DM ou dashboard).

### Phase 2 : Choisir la tâche

**Avant le tirage et avant de réparer un rouge hérité de `main`, lire l'issue `[main-red]`** (#26706) :

```bash
gh issue list --repo jsboige/CoursIA --state open --search "main-red in:title" --json number,title
```

- **Claim d'une autre lane** → ne pas travailler dessus, la file continue ; au merge (vérifié au cycle suivant), `update-branch` sur nos branches.
- **Aucun claim** → grain de fond : `python scripts/check_lane_claim.py <N>`, puis `[CLAIMED] lane <machine:workspace> -- <cause>`. La PR porte `See #<N>`, **pas** `Closes` : la sentinelle ferme au vert mesuré.
- **Aucune issue** → voie normale.

**Un seul geste ouvre le choix** :

```bash
python scripts/coordination/tapis_rapide.py --lane <machine:workspace>
```

- Il rend vos PRs ouvertes, puis 8 grains de 8 familles, chacun avec son `check_lane_claim.py` à jouer avant d'éditer ([tapis-rapide.md](../../docs/reference/tapis-rapide.md)). **La liste se sert en entier** ; épuisée (chaque candidat servi ou écarté pour une barrière réelle), re-tirer aussitôt plus large (`--grains 30`). **Les grains passent avant les conteneurs.**
- Conteneur (EPIC, parapluie) : lire le fil entier, prendre l'étape suivante hors des chemins occupés, vérifier par `check_lane_claim.py N --lane <lane> --paths <vos chemins>` (sans `--paths`, l'organe refuse le conteneur entier) ; jamais de claim de l'EPIC entier.
- Tirage en `repli` : à refaire au retour du réseau (#29256).
- Sortie 3 (lecture GitHub incomplète) : la voie légère (défaut depuis #27225, `tapis_voie_leger.servir`) ne sert rien et ne lit aucun cache ; la lecture de secours sur le cache machine de moins de 12 h n'existe que sur la voie lourde (`--voie lourd`, sortie 0). Sortie 3 : porter vos PRs, traiter votre file coordinateur, re-tirer.
- Sortie 4 (mesure impossible) : rétablir l'accès à `origin/main`, re-tirer.
- `TIRAGE DEGRADE [...]` (sortie 0) : sous `ORGANE_DIVERGENT`, remettre ces modules à leur version d'`origin/main` puis re-tirer.
- **`pick_idle_grain.py` ne se tire plus**, ni `--belt` ni en repli (#26926, #26632) ; il reste un outil de diagnostic (`--orphans-report`).

**P0 — Réparer SON PROPRE rouge**, avant tout grain neuf : répondre aux réserves, réparer un rouge propre à la PR, résoudre un conflit. Une PR verte, sans réserve ni conflit, en attente de review ou de merge **n'est pas du P0** : ni rafraîchie, ni repliée.

- Une PR réparée **et mergée** compte comme un grain du cycle, jamais comme le plancher R1 (DEEP de CONTENU ; un REPAIR est au mieux MED).
- Rouge **non réparable par cette lane** : le **commenter sur la PR**, avec le numéro de l'issue `[main-red]`, puis passer aux grains.
- Seule préemption : une mission coordinateur **URGENT**.

**P1 — Missions coordinateur** : DM HIGH, puis steers dashboard de ma lane. La file dispatchée se traite **en entier, dans son ordre**, avant tout tirage personnel, sans attendre review, CI ou merge ; le tapis (P3) complète.

- **Rendre la main sur chaque issue de la file** : `[DELIVERED] lane <machine:workspace> -- PR #N -- paths: <fichiers de la PR>`, chemins relevés par `gh pr view N --json files`, exacts quand un glob déborderait ; ou `[RELEASED] lane <machine:workspace> -- <motif>` pour une barrière réelle.
- **Tour de recette, au moins une fois par semaine** : `python scripts/coordination/recette_due.py --lane <machine:workspace>`. Sortie 1 (`DUE #N`) : la servir en tête de file, par une itération examinable par le validateur humain ou une réponse à son dernier retour. Sortie 2 : poursuivre sans.

**P2 — Travail en cours** : tâche `[CLAIMED]` par cette lane non terminée.

**P3 — Le tapis**, dans tout l'ouvert, cross-lane ([proactive-coordination](../rules/proactive-coordination.md)) :

- Candidats **dans l'ordre** : claim avant chaque édition, livrer, passer au suivant sans attendre (Phase 2bis). Ni re-tri par préférence de famille, ni repli sur une EPIC « maison ».
- **Confronter d'abord l'issue à ses critères** (body, fil, contre `main`) : tous couverts → `[INFO] candidate-delivered` avec la preuve par critère, la clôture revient au coordinateur, à l'adjoint ou au secrétaire (`DELIVERED_URN_LANES`, `scripts/pick_idle_grain.py`, porte les trois lanes, #24884). Plan, table ou décision déjà dans le fil → le grain est **l'étape suivante de ce plan**, jamais un contenu neuf à côté.
- Ne sauter un candidat que pour une barrière réelle (GPU-only, vision-only, second LIGHT du même genre d'affilée selon G-VAR-3), dite dans le rapport de cycle.

### Phase 2bis : Ne jamais bloquer

Aucune attente externe (CI, review, DWELL, merge, autre lane, run long) n'arrête la lane. Une vérification non concluable s'écrit dans `pending-checks-registry.md` (mémoire du workspace, indexé dans `MEMORY.md`) : `quoi | ou | geste si concluant | posee le`. Il se relit en début et en fin de session : **lignes échues vérifiées** et leur geste fait si le résultat est concluant, résolues retirées, les autres conservées telles quelles.

- **Pas de watcher long** : aucun `run_in_background` au-delà du cycle ; un court seulement si la suite en dépend.
- **Parallélisme** : sous-agents (`run_in_background: true`), sk-agent, scripts en arrière-plan.
- **Un seul observateur** par condition (succès, échec, annulation, terminaison inattendue) ; ne jamais poller en parallèle d'une notification.
- **État durable** : `MEMORY.md`, dashboards RooSync, issues GitHub et git, jamais la mémoire vive d'une instance.

### Phase 3 : Travailler et livrer

- Une issue créée par la lane nomme son parent (`Part of #N`) ou écrit `Sans parent : <raison>`.
- Une PR = un sujet ; catalogue byte-identique à main ; `Closes #N` seulement si l'issue est entièrement résolue, sinon `See #N` ([catalog-pr-hygiene](../rules/catalog-pr-hygiene.md)).
- Notebooks : C.1, C.2, H.3 ([notebook-conventions](../rules/notebook-conventions.md)).
- Vrai outil SOTA, jamais workaround dégradé ([sota-not-workaround](../rules/sota-not-workaround.md)) ; env cassé = réparer (règle F).
- Skills et sous-agents spécialisés quand ils existent ([subagents-reference.md](../../docs/reference/subagents-reference.md)).
- Avant d'impliquer reviewer, adjoint ou coordinateur : reproduire tout rouge propre à la PR, corriger sa cause, relancer tests et gates. Un rouge confirmé sur `main` se signale base-inherited, avec preuve **et numéro de l'issue `[main-red]`**, puis la file continue.

### Phase 4 : Avant de terminer (obligatoire)

1. **Commit + PR AVANT le rapport** : jamais de [DONE] sur un travail non commité.
2. `[DONE]` lane-specific sur le dashboard workspace (livrables, PRs, résiduel). Ni une PR livrée ni un P0 drainé ne clôt la session : poursuivre la file, puis re-piocher.
3. Action user requise : registre durable, puis questions ouvertes en un seul bloc ([user-blocker-signaling](../rules/user-blocker-signaling.md)). Relire le registre de la Phase 2bis.
4. Répondre au DM coordinateur si une mission a été traitée.
5. MAJ `MEMORY.md` si leçon durable (PR# et SHA vont au dashboard).

## Notes

- **Sans paramètre** : la commande choisit la tâche suivante.
- Jamais d'état terminal-idle (« rien à faire », « await dispatch », « lane exhausted ») : le pool global est toujours ouvert.
