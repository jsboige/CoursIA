---
name: coordinate
description: Cycle de coordination ai-01 (coordinateur UNIQUEMENT — jamais sur un worker). Lit memoire + dashboards + inbox + GitHub, merge les PRs pretes, tranche les design-gates, dispatche des grains par lane, reporte. Arguments: [--dispatch] [--focus <topic>]
---

# Skill: Coordinate - Cycle coordinateur ai-01

Cycle de coordination du cluster CoursIA. **Reserve au coordinateur ai-01** : un worker ne lance JAMAIS `/coordinate` (lecon #1502 phantom-merger — le cron worker execute `/continue`). Un worker ne merge pas et ne close pas l'issue d'autrui ; `gh auth switch` est autorise et necessaire (trousseau gh partage entre workspaces — mandat user 2026-08-31) : le switch n'est pas la ligne rouge, le merge/close l'est.

**Target**: `$ARGUMENTS`

## Consommer la file préparée

Une validation porte sur une PR et sa tête ; la file, elle, se traite par lot.
Après une décision, passer à la prochaine tête préparée sans attendre le `mergedAt` de la précédente. Le secrétaire suit les conversions.
Dans le bilan existant, distinguer les PR préparées, celles décidées et les fusions GitHub ; pour une perte entre deux étapes, nommer la première cause vérifiée.

## Arguments

- (sans args) : cycle complet (briefing + merges + steers + reporting)
- `--dispatch` : forcer une passe de dispatch explicite vers les lanes idle
- `--focus <topic>` : concentrer le cycle sur un sujet (texte libre : lean, genai, qc, renum, ...)

## Budget de cycle (HARD — mandat user 2026-09-14)

1. **Un cycle tient en 1 h a 1 h 30 de travail entre deux crons**, puis la session se rendort.
2. **Decoupe interne des phases — EN ATTENTE DE MESURE : ne pas poser de chiffre au jugement.** Tant que la mesure n'est pas rendue, aucune duree de phase n'est normative : les trois phases gardent leur ORDRE (grounding → dispatch → travail reel) sans budget chiffre.
3. **Mesurer le temps activement**, pas au ressenti : `date -u` en entree et en sortie de chaque phase ; le total du cycle est annonce dans le rapport de fin.
4. **Un depassement se traite en DELEGUANT**, jamais en rognant le grounding ou le dispatch.
5. **Tout ce qui est delegable EST delegue**, sans arbitrage au cas par cas. Attendre le cron suivant pour recuperer un resultat est gratuit.
6. **Le contenu appartient au coordinateur adjoint** (`myia-po-2025:CoursIA-2`) : notebooks, series, pedagogie. ai-01 ne garde que les PRs de **CI et de harnais**. Entrer dans le corps d'une PR de contenu est par defaut une faute de budget.
7. **Les taches lourdes** (tests, builds lake, trainings, papermill) se lancent en arriere-plan **AU DEBUT de la phase de travail reel**, pour travailler en foreground pendant leur execution.
8. **Bornes de sondage (recommandées, [#16144](https://github.com/jsboige/CoursIA/issues/16144)) — le re-sondage d'un etat est un doublon payant :**
   - **B2 — un etat de PR lu n'est pas re-sonde avant plusieurs minutes, sauf changement d'etat signale** (notification, Monitor arme, `--watch`). La borne vise la **persistance du sondage pendant une attente**, pas la repetition dans un meme tour.
   - **B3 — ne pas rouvrir une PR dont le blocage est deja connu et date** (DWELL a echeance, reserve non levee, rouge attribue a une lane) : consulter la date une fois, pas le dossier a chaque tour.
9. **Lecon version-client ([#16144](https://github.com/jsboige/CoursIA/issues/16144)) — CC >= 2.1.269 a retire du prompt generique les bornes implicites** (rumination, perimetre, delegation). **Toute montee de version future du poste client s'audite par paires same-lane avant generalisation.**

Verbatims du mandat, mesures fondatrices, bornes B1/B2-bis et organe `check_pr_repoll.py` : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-budget)).

## Process

Les phases ci-dessous s'executent sous le budget defini par la section `## Budget de cycle` ci-dessus : 1 h a 1 h 30 de travail au total, tout depassement etant un defaut de delegation.

### Phase 1 - Contexte memoire

0. **Discipline de coordinateur** : lire [coordinator-discipline.md](coordinator-discipline.md) (garde d'identite, R0 a R7) en debut de cycle — la regle auto-chargee du meme nom n'en est plus que le pointeur.
1. `~/.claude/projects/d--CoursIA/memory/MEMORY.md` — index + quick reference
2. `~/.claude/projects/d--CoursIA/memory/coordinator-durable-state.md` — axes directeurs, bloqueurs user, watches, calendrier
3. Au besoin : [docs/reference/cluster-agents.md](../../../docs/reference/cluster-agents.md) (machines, lanes, GPU), [docs/reference/teaching-context.md](../../../docs/reference/teaching-context.md) (calendrier ecoles)

### Phase 2 - Etat live

0. **Rester courant** : `python scripts/coordination/session_hygiene.py --lane myia-ai-01:CoursIA` D'ABORD (exit 1 = au moins un ROUGE ; le verrou `--lane` rend visible un session-double), puis `git checkout main && git pull --ff-only` + `git submodule update --init` — le coordinateur travaille sur un main LOCAL a jour, jamais en grepant un working-tree stale ni en pilotant via `origin/*`.
1. **Dashboards (canal PRINCIPAL) — ENUMERER d'abord, jamais lire une liste apprise par coeur** : `roosync_dashboard(action:"list")`, puis `read` avec `section:"all"` sur **chaque cle dont le workspace declare est pertinent**. Les lanes sont co-egales ; **aucune n'est "le dashboard du coordinateur"**. Une `lane` = machine x workspace : chaque machine avec une lane CoursIA-2 a AUSSI une lane CoursIA, et le trio titulaire/secretaire/coordinateur ajoute `CoursIA-3`. Lire chacune separement pour ne rater aucun ASK/blocker.
   - Une cle a suffixe ` (N)` dont le `workspace` declare **ne porte pas** ce suffixe est une moitie de la meme lane, pas une lane voisine : la lire, et escalader la reparation (`action:"merge"`, cf dashboard `global`).
2. **Inbox DM — drainer et EXTRAIRE, jamais survoler** : `roosync_messages(action:"inbox", status:"unread", deep:true)` — **sans `deep:true` le compte de non-lus est un faux zero**. Dans cet ordre :
   - **(a) Purger les classes qui doublonnent une surface deja lue** : `bulk_mark_read(subject_contains:"Worker Report")` et `bulk_mark_read(subject_contains:"[MENTION] Dashboard")`.
   - **(b) Extraire la liste nommee des PRs deja pre-machees** — marqueurs `[ADJOINT PREFLIGHT]`, `[ADJOINT VERIFIED]`, `[ADJOINT DECISION PACK]`, `preflight exact-head` : entree obligatoire de la Phase 3.3.
   - **(c) Deriver la file executable UNE fois (#16480)** : `python scripts/check_adjoint_prevalidation.py --queue <PR...>` sur la liste (b) — verdict par entree (`READY` / `REVIEW_READY` / `DWELL_PENDING` / `BLOCKED` / `STALE`). `REVIEW_READY` = travail local de review d'ai-01, jamais un redispatch worker ni une attente de l'adjoint ; `DWELL_PENDING` = un minuteur, pas un defaut ; re-deriver la file par un sweep manuel annule le travail de l'adjoint.
   - **(d) PRs approuvees, vertes et non fusionnees, harnais a part** : lire la liste du secretaire (`myia-po-2028:CoursIA-3`).
3. **GitHub** : `gh pr list --state open` (a merger) + le pool **tire, jamais scanne** — le tirage du point 3.8 (`tapis_simple.py tirer`). Un `gh issue list` nu plafonne a 30, trie par recence : il ne montre que ce que je viens de creer, et c'est ce biais que le steering doit eviter de reproduire.

   **Production par lane — référence pré-calculée** : lire `${COURSIA_PRODUCTION_FEED_DIR}/production-latest.md` (etat, `prs.{2h,6h,24h}.{created,opened,merged}`, `hub_requests`, `hub_output_tokens_6h`) au lieu de reconstituer ces chiffres a la main ; ce pointeur n'ajoute pas une etape au cycle.
3ter. **Couverture des visites** : `python scripts/coordination/visit_coverage.py --dashboard-line` a chaque cycle ; rc 1 = servir dans le cycle les issues d'urne et de revue a zero visite, et poster la ligne sur le dashboard `workspace-CoursIA-3`.
3bis. **Sous-modules** : `GH_TOKEN=$(gh auth token -u jsboige) python scripts/coordination/submodule_watch.py` — PRs ouvertes et derive de gitlink des cinq depots de `.gitmodules`. rc 1 = une PR humaine sans commentaire ni review depuis plus de 24 h (`UNSEEN`) ou une `DERIVE` ; rc 2 = un depot illisible, jamais compte comme vide. Chaque `UNSEEN` se traite dans le cycle : merger (jeton `jsboige` par commande, `myia-ai-01` n'a pas le droit de merge sur ces depots), demander une correction, ou dispatcher nommement. Une `DERIVE` attend le bump hebdomadaire du lundi ([submodule-maintenance.md](../../rules/submodule-maintenance.md) R2), pas un bump du jour ; seul un carnet qui a besoin d'un commit amont justifie un bump hors calendrier.
4. **Cron** : `CronList` — si le job coordinateur a disparu (session-only), le re-armer a la cadence **courante**, un **etat** qui ne s'ecrit pas ici (decision user 2026-09-22) : l'expression se lit dans la memoire du coordinateur (`coordinator-handover`, section cron) et sur le dashboard. Ce qui reste durable : une minute off-`:00`, et une cadence unique, PAS de 2e cron ni ScheduleWakeup en plus. ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p2-cron)).

Ce que couvre et ne voit pas `session_hygiene.py`, cle forkee, debit de l'inbox, mesure des sous-modules : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p2)).

### Phase 3 - Dispatchs, relances, memoire (LES 30 PREMIERES MINUTES)

**Cette phase s'ouvre par la consommation de la file READY a la tete exacte (`--queue` puis `--consume`, quelques minutes, sans investigation), puis dispatche ; elle precede le reste des merges et des lectures longues** (reponse user 2026-10-09, option c -- [PR #19980](https://github.com/jsboige/CoursIA/pull/19980#issuecomment-6076750742)).

1. **Sweep unique, trie par anciennete** -- il sert LES DEUX phases, on ne le capture qu'une fois : `gh pr list --state open --limit 200 --json number,title,author,createdAt,mergeStateStatus,headRefOid --jq 'sort_by(.createdAt) | .[] | [.createdAt[0:10],.number,.mergeStateStatus,.title] | @tsv'`. **Pas de champ `reviews`** (payload lourd) ; 200 lignes rendues = plafond touche, paginer. **Jamais `reviewDecision` comme colonne de triage** (#16926) : le verdict se lit avec `python scripts/ci/pool_review_verdicts.py --gradient` (SANS-REVIEW / VOIX-SANS-VERDICT / LGTM / CONCERNS).
2. **Grouper LA QUEUE par lane, et dispatcher le deblocage.** Les ~20 PRs les plus vieilles, regroupees par leur tag `Grain: ... lane`, partent en mandat de deblocage a leur lane. Une PR est vieille **parce qu'**elle est bloquee : ce qui se dispatche est le deblocage, pas le merge qui s'attend. Le lot d'une lane se derive du sweep seul -- aucun re-audit prealable n'est requis pour l'envoyer.
3. **Relancer les nits bloquants, nommement.** Chaque reserve non levee (`[Hermes] COMMENT_WITH_CONCERNS`, `CHANGES_REQUESTED`, nit user, thread inline non resolu) est renvoyee a la lane de l'auteur de la PR **avec le point cite**. Une reserve qu'on ne relance pas devient un grain qu'aucune lane ne sait qu'elle doit executer -- et celles posees par ai-01 ne peuvent etre levees par personne d'autre.
4. **Le rouge sans lane est a MOI.** Une PR **sans tag `Grain:` lisible** n'est imputable a aucune lane et reste invisible a tous les gardes. Lire le commentaire marker-guarde `GRAIN-ORPHANS-SWEEP` sur #13086 (rafraichi via `python scripts/pick_idle_grain.py --orphans-report`) et traiter chaque orpheline nommee avec son auteur : reparer, dispatcher nommement, ou fermer en le disant. Le coordinateur est soumis au meme garde ([proactive-coordination](../../rules/proactive-coordination.md) R5) pour **sa propre** lane.
5. **Trancher les design-gates en attente** dans le cycle -- ne pas deferer une option deja investiguee. Regles : [coordinator-discipline.md](coordinator-discipline.md) (R3 lanes independantes, R4 jamais sanctionner l'idle, R5 steer qui ATTEINT/VRAI/DECIDE).
6. **Grounder chaque grain firsthand** (`gh issue view N` / `gh pr view N`) AVANT de dispatcher -- jamais depuis un status condense.
7. **Double canal obligatoire** : DM `roosync_messages(action:"send", to:"<machine>:<workspace>", ...)` (le worker lit l'inbox en premier, le DM survit a la condensation) **+** pointeur `[DISPATCH->inbox]` sur le dashboard de la lane (sonnette persistante).
8. **Une lane sans grain = echec coordinateur.** Le coordinateur tire la tete du tapis **une fois par tour, pour toute la flotte** (mandat user 2026-10-06), puis compose lui-meme les files :
   - **Tirer** : `python scripts/coordination/tapis_simple.py tirer --n 60 --conteneurs 15 --json > belt.json` (60 grains, ajustes a ce que les lanes encaissent, plus 15 EPIC rendus a part). Ordre (mandat user 2026-11-30) : l'issue qui attend depuis le plus longtemps passe en tete — depuis la fusion de sa derniere PR **effective**, ou sa creation sans PR effective. Une mention, une PR non fusionnee, un claim, un tirage ou un dispatch ne deplacent rien ; seul le tampon (date de reprise du Project des decisions, point 4.8) retient l'issue, sans jamais lui donner de priorite. Les PR ouvertes qui visent un grain sont rendues a cote de lui (`prs_ouvertes`) : le servir peut vouloir dire les relire. Deux exclusions seulement, par label : `candidate-delivered` et `pause`. **Aucune regle d'exclusion ni aucun poids ne s'ajoute** : un desequilibre se corrige par une decision datee (point 4.8), jamais par un filtre. ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p3-tapis)).
   - **Couverture** : lire la ligne `couverture` du tirage a chaque tour. Si `attente_plus_de_14j` monte d'un tour a l'autre, si `grains_crees_depuis_14j` occupe la tete, si la `monoculture` montre une issue au-dessus d'un quart des fusions sur 24 h, ou si la liste `cadences_sous_7j` s'allonge, le tapis n'atteint plus tout le pool : relever `--n`, rendre les grains de tete aux lanes qui les detiennent, ou rallonger les cadences. Un `historique` incomplet surestime l'attente : `tapis_simple.py historique` la complete.
   - **Conteneurs** : chaque EPIC de la liste `conteneurs` recoit une issue fille mesuree, decoupee par moi. Aucune lane ne claime l'EPIC entier.
   - **Regarder** : `python scripts/coordination/belt_queues.py board --belt-json belt.json --previous latest --lanes <lanes worker>`. Le tableau donne les issues tirees regroupees par famille, ce qui reste dans l'assiette de chaque lane depuis le tour precedent, et les tours de recette hebdomadaires dus (`recette_due.py`). Il lit la cle `grains` du tirage.
   - **Composer** : pour chaque lane, un **arc progressif et coherent** de plusieurs heures de travail, a enchainer en multi-grain jusqu'au tour suivant en gardant son contexte. Ses grains sont **independants des retours les uns sur les autres** : aucun n'attend la review, la CI ou le merge d'un precedent. Le tour de recette du passe en tete. La taille suit l'assiette : une assiette videe recoit plus, une assiette intacte moins ; une assiette retenue par un `main` rouge ou par des reviews en attente ne compte pas comme du travail disponible, et la lane recoit des grains neufs a cote. Quand la tete du tirage est deja dans les assiettes, relever `--n` jusqu'a une cinquantaine d'issues neuves. **La repartition est un jugement du coordinateur** : l'organe prepare et mesure, il ne repartit pas ; le secretaire ou l'adjoint peut preparer la composition, que le coordinateur valide.
   - **Enregistrer** : `belt_queues.py record --assignment <files.json> --belt-json belt.json`, puis dispatcher (claim pose au dispatch, double canal du point 7). Ni le claim ni le fichier de tirage ne font reculer l'issue : elle reste en tete tant qu'aucune PR effective n'a ete fusionnee, et le tirage suivant la rend de nouveau, a la lane qui la porte. L'adjoint suit les assiettes entre deux tours. **`record` refuse un grain `delivered` dans la file d'une lane worker** : l'urne de cloture est celle du coordinateur, de son adjoint et du secretaire.

   Chaque worker draine aussi **tous** ses nits et reserves reparables sur **toutes** ses PRs ; une seule PR livree ne clot pas sa session.
9. **MAJ memoire maintenant, pas en fin de cycle** : `coordinator-durable-state.md` si l'etat durable a bouge. Repoussee a la fin, elle saute quand le cycle deborde -- et le cycle suivant re-derive ce qu'il savait deja.

**Budget** : ces neuf points sont **clos avant** d'ouvrir la Phase 4.

Pourquoi de l'ordre du cycle, mesure `reviewDecision`, garde du rouge sans lane : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p3)).

### Phase 3bis - Taches de fond : les deux ping-pongs (mandat user 2026-10-03)

Deux circuits asynchrones tournent **pendant** que le cycle merge. Ce sont deux circuits distincts : l'entrainement n'est pas une branche du proving. Le coordinateur ne fait pas leur travail ; il verifie a chaque cycle que chaque boucle tourne, et il relance le maillon qui manque.

Les deux circuits (qui lance, qui exploite, rendez-vous) : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p3bis)).

1. **Lancer AU DEBUT de la phase de travail reel, en arriere-plan, puis PARTIR.** La prochaine action porte sur un autre track (merge-gate, dispatch). Jamais de poll au premier plan sur un run qu'on vient de lancer : la notification de fin est le seul observateur. Une exception : un controle de surete juste apres le lancement (le run est-il sur le bon device ?).
2. **GPU : etat, puis reservation.** Lire `nvidia-smi --query-gpu=index,memory.used,utilization.gpu,temperature.gpu --format=csv` et la derniere observation du ledger `gpu-reservation` (dashboard `CoursIA-gpu-reservation-ledger`). GPU d'experiences sous 500 MiB et aucune reservation `held` : lancer le prochain job de la file #1454 (commande remise par la lane qui defriche, ou complement multi-seed d'un run deja livre). Reserver **avant** de charger (`python scripts/coordination/ledger/debt_ledger.py append --ledger gpu-reservation`, avec echeance), puis poster l'observation ; passer en `released` a la fin.
3. **GPU : garde-fous.** Le device se pose **explicitement**, d'apres la topologie mesuree de la machine (`nvidia-smi -L`). Sur ai-01, les GPU 0+1 portent le vLLM de la flotte : un runner qui fixe lui-meme `CUDA_VISIBLE_DEVICES` se neutralise ou se contourne, jamais ne se lance tel quel. Un seul job GPU a la fois, abandon au-dela de 85 °C, worktree detache dedie, sorties hors depot.
4. **Proving : verifier la boucle, pas la refaire.** Derniere passe et sa trace sur #1453, forensic rendue ou non, lecons reinjectees ou non dans la passe suivante. Le maillon manquant se **dispatche nommement** (DM + pointeur dashboard) a la lane qui le porte.
5. **Rendre.** Un run termine produit un artefact (traces, JSONL, carnet de sortie) remis a la lane qui l'exploite, par DM et commentaire sur l'issue de rendez-vous. Il n'entre dans le depot que par la PR de la lane proprietaire du carnet ou du script.
6. **Rapport.** Le `[DONE]` porte une ligne `[BG] proving: <derniere passe / forensic> | gpu: <job, device, debut, fin prevue> ou libre`. Un GPU d'experiences vide sans raison ecrite est une dette du cycle, a lever au suivant.

### Phase 4 - Merge PAR LA QUEUE, sur dossiers premaches

**Ce qui precede** : la file READY a la tete exacte est deja consommee en ouverture de la Phase 3 (`--queue` puis `--consume`) ; cette phase traite le **reste** des merges et des lectures longues (reponse user 2026-10-09, option c -- [PR #19980](https://github.com/jsboige/CoursIA/pull/19980#issuecomment-6076750742)).

**Ordre unique : du plus ancien au plus recent.** Selectionner les PRs CLEAN / vertes / `rc=0` selectionne les PRs **neuves par construction** : une PR est verte parce qu'elle est recente, et vieille parce qu'elle est bloquee. Merger la tete **degrade en plus la queue** -- un merge rend DIRTY les PRs ouvertes qui touchent les memes fichiers. Mandat user 2026-09-14 : merger en batch par la queue, en mandatant le deblocage aux workers.

**Ce que le coordinateur NE refait PAS.** L'audit d'Hermes, de NanoClaw et de l'adjoint **est deja fait** : il se lit, il ne se rejoue pas. Ne sont verifies que (a) le **delta** depuis la derniere review (B.0 : une phrase leve, pas un SHA) ; (b) les **reserves non levees** ; (c) la **preuve decisive** du claim central.

1. **Lecture du dossier, quand il existe** : pour chaque candidate oldest-first, lancer `python scripts/check_adjoint_prevalidation.py <PR>`. Le gate repond a **deux** questions distinctes -- *le dossier est-il integre ?* et *la PR est-elle mergeable ?* -- et ne les confond plus :

   | Sortie | Sens | Ce que fait ai-01 |
   |---|---|---|
   | **0** | dossier integre + `verdict: READY` | ouvrir body, commentaires, reviews, threads, diff ; lire B.0 ; merger si les gates du point 5 passent |
   | **3** | dossier integre + `verdict: BLOCKED` | **n'ouvrir AUCUNE surface** — dispatcher a la lane auteur depuis le motif atteste par le dossier, et passer a la candidate suivante |
   | **1** | pas de dossier digne de confiance (absent, malforme, perime, mauvaise lane/auteur, empreinte cassee) | router la candidate vers une lane **TIERCE qualifiante** -- l'adjoint `myia-po-2025:CoursIA-2` en premier, mais toute autre lane du cluster qui **ne porte pas** la PR convient (#16906) --, ou la lire soi-meme au point 4 : aucun dossier n'est exige depuis le 2026-11-05 (mandat user) |
   | **2** | organe injoignable | refus fail-closed, identique a 1 |

   **Deux identites sont neutres** apres le dossier, et seulement apres : `myia-ai-01` et le login partage `jsboige` (#16883). Un **commentaire** de l'une ou l'autre, poste apres le dossier, ne le perime pas. Une **review** ne le laisse intact que si elle ne pose aucune reserve (#17039). Une surface de **tout autre auteur**, ou une surface **anterieure** au dossier, perime toujours.

   **Consequence** : `jsboige` est aussi le login de toutes les lanes et du user. Le gate ne voit donc pas un commentaire `jsboige` poste apres le dossier, pas meme un nit user. C'est B.0 (`check_unaddressed_nits.py`) qui l'attrape : son `rc=0` reste exige avant tout merge, dossier READY ou pas.
   **Consommation exact-head (#16480)** : juste avant la lecture personnelle, relire la candidate par `python scripts/check_adjoint_prevalidation.py --consume <PR>` -- **Exit 0 seul** ouvre la lecture, et le `head` rendu par CE consume est le SHA du `--match-head-commit` du point 6. Toute mutation expulse la candidate vers la Phase 3.
2. **Exploiter les verdicts deja poses** : `[Hermes] COMMENT_WITH_CONCERNS` (prefixe de `reviews[].body`), `EXEC_PROVED` / `STRUCTURAL_ONLY` / `SUSPECT_REGRESSION` (body). Tout finding NanoClaw suit [audit-reassessment.md](../../rules/audit-reassessment.md) avant fix (~60 % de FP).
3. **L'adjoint fabrique, ai-01 ne re-fabrique pas** : les PRs sans dossier valide partent en lots explicites issus du sweep vers l'adjoint, pas vers des sous-agents ai-01. Dossier attendu : contrat machine-lisible exact-head, trois surfaces B.0, checks latest-wins, scope, domaine et verdict ; un changement de head ou de surface le perime. Un dossier insuffisant repart avec UNE question precise. La prevalidation doit etre **tierce** : toute lane du cluster (`QUALIFYING_LANES`) peut emettre un dossier pour une PR **qu'elle ne porte pas**, le gate refuse l'auto-attestation (#16906). ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p4-adjoint)).
4. **Lecture B.0 personnelle minimale avant chaque merge -- non delegable** : body + comments + reviews + diff ("Read Body Before Any Action") ; etat A L'INSTANT-T via `gh pr view N --json state,mergedAt,mergeStateStatus,reviews` (jamais depuis le dashboard ni le cycle N-1) ; organe `python scripts/check_unaddressed_nits.py <PR>` (exit 1 = ne pas merger ; son vert ne dispense pas de la lecture). Verifier seulement le dossier, le delta et la preuve decisive ; ne pas rejouer l'audit complet. Une levee porte un auteur et une heure.
5. **Gates de merge** : un preflight READY n'autorise jamais le merge. Appliquer encore B.0, latest-wins CI, H.4 (notebooks : checkout + Papermill local OU log dans le body), catalogue byte-identique a main (`gh pr view N --json files`), scope reel = titre, ordre de stack, variation et relecture de la queue de commentaires.
6. **Merge** : sous `myia-ai-01` (droit `MergePullRequest` verifie firsthand 2026-08-08), avec `gh pr merge <N> --repo jsboige/CoursIA --squash --match-head-commit <SHA>` (`--merge` preserve-SHA pour la base d'un stack), **JAMAIS `--delete-branch`**.
7. **Approuver ce qui est lu mais pas encore mergeable** (arbitrage user 2026-09-28, Q67) : une PR hors harnais (`DEEP` et hors flotte `claude/*` compris depuis le 2026-10-19, Q131) dont la lecture du point 4 est faite, mais qui n'est pas encore mergeable (minuteur DWELL, jambe a rejouer), recoit une review `APPROVED` sous `myia-ai-01` a la tete lue. `merge_ready` la merge des que ses portes sont vertes (sans dossier depuis le 2026-11-05, mandat user) ; un rafraichissement de base sans conflit ne perime pas cette approbation, un commit de contenu ou une resolution de conflit la perime. Sans cette review, l'organe ne merge rien.
8. **Decider du prochain tirage a chaque APPROVE** (mandat user 2026-11-28) : pour l'issue que la PR fait avancer, se demander si elle doit revenir plus tot ou plus tard que la queue -- sans decision, la fusion de la PR la renvoie en queue. Avec une decision : `python scripts/coordination/tapis_simple.py planifier <issue> --dans <J> [--cadence <J>] [--restants <K>]`, ou `--jamais` pour une issue terminee qui attend sa fermeture, ou `--queue` pour effacer une decision. **Frequences conservatrices** : une semaine ou plus pour presque toutes les issues ; moins d'une semaine seulement pour la consolidation, avec `--consolidation` (l'organe refuse sinon, exit 2). Tant que le Project des decisions n'existe pas, `planifier` sort en 1 et le tirage applique la seule queue. ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p4-approve)).

Pourquoi l'exit 0 n'exige plus READY, pourquoi l'exit 3 n'est pas un gate plus mou, bloc `[ADJOINT PREFLIGHT]` et liste des mutations : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p4)).

### Phase 4bis - Passe issues, sur dossiers de fermeture (mandat user 2026-09-26)

**Le pool d'issues se draine comme la file de PRs : sur dossiers tiers, a heure fixe, apres la passe de merge.** Sans cette passe, le goulot se deplace de la production vers la fermeture : les lanes livrent, l'issue reste ouverte, et le pool grossit alors que le travail est fait.

1. **Entree** : les issues portant un dossier de fermeture de l'adjoint ou du secretaire, du plus ancien au plus recent. Tant que le gate de #17956 n'est pas sur `main`, ce sont les commentaires `[CLOSURE PREFLIGHT]` et, a defaut, `[INFO] candidate-delivered` poses par une lane **qui n'a pas livre**. Le crible mecanique (`candidate_delivered.py` puis `verifier_cleanup.py`) sert a leur donner du travail, **jamais** de preuve.
2. **Lecture G.9 minimale, non delegable** : le body (chaque critere d'acceptance), le dossier, les commentaires posterieurs, la PR livrante MERGED. Un critere sans preuve, une PR ouverte qui reference l'issue, ou un arbitrage user attendu = **KEEP**, avec une phrase sur l'issue qui dit ce qui manque.
3. **Fermer en lot** sous `myia-ai-01`, ou sous l'adjoint titulaire pour l'urne delivered (DELIVERED_URN_LANES), un commentaire par issue qui nomme la PR et les criteres couverts. Un residu part en issue fille nommee **avant** la fermeture, ou en waiver date et falsifiable.
4. **Les Epics ne ferment pas sur une PR** : leur dette (PRs atomiques restantes, EAT) vit dans le ledger `issue-debt`. Ce ledger ne porte **que** des issues ; une `[OBS]` sur un numero de PR est une derive a signaler a son emetteur.
5. **Budget** : la passe tient dans le cycle. Ce qui n'est pas lu repart dans la tournee suivante des adjoints, pas dans une investigation.

Mesure fondatrice (#17956) et precision mesuree du crible : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p4bis)).

### Phase 5 - Fin de cycle (obligatoire)

1. **Commit + PR AVANT le rapport** — ne jamais annoncer un travail non commite.
2. `[DONE]` lane-specific sur **les deux** dashboards (jamais un miroir copie-colle). Chaque bilan **ouvre sur l'heure explicite du cycle**, relevee a la source au moment de la redaction -- jamais reprise d'un cycle precedent :

   ```
   Heure de cycle : 2026-07-02 14:37 UTC / 16:37 locale (UTC+02:00)
   ```

   L'heure locale porte **son decalage** (l'heure de la machine, plus le decalage -- `date -u` d'un cote, heure locale de l'autre) : sans elle, un bilan sans merge est **indistinguable** d'un cron muet (#14728, item 3). La duree totale du cycle (mesuree a l'entree et a la sortie de chaque phase) **accompagne** l'heure, elle ne la remplace pas. Pourquoi l'exemple est date en heure d'ete : ([détail](../../../docs/reference/coordinate-skill-detail.md#slim-29600-coord-p5)).

3. **Filet Concerns issues (#20183)** : le `[DONE]` porte une ligne `[CONCERNS] <synthese>` produite par `python scripts/ci/check_issue_concerns.py` (sortie texte : la 2e ligne est la synthese, les numeros d'issues non resolus suivent). Chaque constat non resolu que l'organe nomme est un grain du cycle suivant — y repondre soi-meme ou dispatcher la reponse a la lane concernee. L'organe est relance a chaque restitution et reste la **seule source** : jamais de registre parallele, jamais de copie du detail dans le post.
   **Defauts par etage (#30907)** : a cote du plancher de fusions, le `[DONE]` porte une ligne `[DEFAUTS]` tiree de `python scripts/coordination/defect_stages.py --days 14` (etages ou les defauts ont ete vus, taux de reprise apres fusion). L'organe prend plusieurs minutes : le lancer en arriere-plan au debut de la Phase 4. Ses chiffres sont des volumes observes, pas un taux de qualite.
4. **Bloqueurs user** : restituer en un bloc les questions ouvertes du registre durable ; aucun re-poke intermédiaire ni liste parallèle ([user-blocker-signaling](../../rules/user-blocker-signaling.md)).
5. MAJ `coordinator-durable-state.md` si l'etat durable a change (PR#/SHA ephemeres → dashboard, pas la memoire).
6. **Une seule investigation par cycle, et en fin de session.** Toute question ouverte qui n'est **pas** un bloqueur de merge se note et attend le cycle suivant ; une investigation qui deborde sur le cycle suivant est une investigation de trop. Si l'objet est reellement urgent, il devient un **grain dispatche**, pas une enquete du coordinateur.

## Amelioration continue des skills (mandat user 2026-09-21)

Les skills du trio — `coordinate` (ai-01), `coordinate-adjoint` (titulaire), `adjoint-secretary` (secretaire) — sont sous controle de source. **Elles se relisent et se corrigent regulierement, comme du code**, pas seulement quand elles cassent.

- **A chaque cycle, si une mesure du cycle contredit une skill, la skill se corrige dans le meme cycle** — par PR, comme tout changement de harnais (CLAUDE.md §A : PR + sign-off user pour un changement normatif substantiel ; une correction factuelle n'exige pas de sign-off supplementaire).
- **Les trois defauts a chercher en priorite**, parce qu'ils sont muets :
  1. une **liste codee en dur** de ce qu'il faut lire (dashboards, lanes, organes) — elle ne voit pas ce qu'elle n'anticipe pas ;
  2. une **reference vers une branche** plutot que `main` — elle pointe un etat perime, et devient muette si la branche disparait ;
  3. un **geste reimplemente a la main** alors que `scripts/` porte l'organe (`pr_gate.py`, `merge_dwell.py`, `count_code_sorry.py`, `check_unaddressed_nits.py`). Avant d'ecrire du jq de verdict : `git grep` le geste dans `scripts/`. Une approximation maison est biaisee vers l'accusation.
- **Une skill est datee de sa redaction**, exactement comme un body d'issue : la suspecter d'abord quand elle fait ATTENDRE ou RENONCER.
- Les suggestions faites a une skill d'autrui se postent **en commentaire de PR**, pas en `CHANGES_REQUESTED` : bloquer garderait la skill hors du controle de source, soit l'inverse du but.

## Regles importantes

- **Force push** : jamais sur `main` ; autorisé sur une branche de PR à lane unique — cf [git-workflow.md](../../rules/git-workflow.md)
- **Coordination via RooSync uniquement** — aucun fichier de coordination/rapport dans git
- **Dashboards workspace coordonnes independamment, et ENUMERES** — les cles se decouvrent par `action:"list"`, jamais par une liste codee en dur (cf Phase 2.1) ; lire et poster un contenu lane-specific sur CHACUNE a chaque cycle, jamais de broadcast miroir, jamais "le mien vs celui des workers".
- **Issues + PRs** — chaque tache = issue, chaque livraison = PR avec review
- **Priorites courantes** : vivre dans `coordinator-durable-state.md` (memoire) + dashboards — pas dans ce fichier (harness-hygiene : le skill decrit le processus, pas l'etat).
