# Skill `coordinate` — détail : récits, verbatims et mesures

> REFERENCE — vivante — dernière révision 2026-12-15

Détail de [`.claude/skills/coordinate/SKILL.md`](../../.claude/skills/coordinate/SKILL.md), le skill de rôle du coordinateur `ai-01` (harness-hygiene, tier 2).

**Provenance** : campagne d'amincissement du harnais #29600, tranche 5a (mandat user du 03/12 10:07Z). Le skill est réinjecté en entier dans le contexte du coordinateur à chaque condensation ; il garde sa couche décision — les gestes obligatoires, les portes HARD, les organes et leurs drapeaux — et ce fichier reçoit ce qui en est sorti : récits, incidents, verbatims de mandats datés, mesures, justifications, exemples et tableaux explicatifs. Chaque bloc est recopié **verbatim**, avec le numéro de ses lignes d'origine dans le `SKILL.md` de la révision `220608ed958` ; aucun mot n'est réécrit, hors deux mesures de lignes remplacées par leur prédicat — la garde `prose-counts` refuse un compteur d'artefacts ajouté en prose (#9377) — et chaque bloc concerné le dit en tête. Ce fichier n'est pas chargé : il se lit à la demande, par les liens « détail » du skill, et chaque bloc cite en tête le geste qui reste dans le skill. Aucune prescription ne vit ici seule.

Sommaire, dans l'ordre du skill :

- [Budget de cycle — verbatims du mandat, mesure fondatrice des bornes, leçon version-client](#slim-29600-coord-budget)
- [Phase 2 — État live : ce que l'organe voit, la clé forkée, le débit de l'inbox, la mesure des sous-modules](#slim-29600-coord-p2)
- [Phase 2.4 — Cron : pourquoi une seule cadence](#slim-29600-coord-p2-cron)
- [Phase 3 — Pourquoi de l'ordre du cycle, mesure `reviewDecision`, garde du rouge sans lane](#slim-29600-coord-p3)
- [Phase 3.8 — Tapis : définition de la PR effective, lignes `couverture`, composition des files](#slim-29600-coord-p3-tapis)
- [Phase 3bis — Les deux ping-pongs : qui lance, qui exploite, rendez-vous](#slim-29600-coord-p3bis)
- [Phase 4 — Ordre de la queue, porte du dossier : exit 0, 1, 2 et 3](#slim-29600-coord-p4)
- [Phase 4.3 — L'adjoint fabrique : cible de READY par fenêtre, identité déclarée du dossier](#slim-29600-coord-p4-adjoint)
- [Phase 4.7 et 4.8 — Approuver lu-non-mergeable, décider du prochain tirage : arbitrages et verbatim](#slim-29600-coord-p4-approve)
- [Phase 4bis — Passe issues : mesure fondatrice et précision mesurée du crible](#slim-29600-coord-p4bis)
- [Phase 5 — Fin de cycle : l'heure explicite et son décalage](#slim-29600-coord-p5)

<a id="slim-29600-coord-budget"></a>

### Budget de cycle — verbatims du mandat, mesure fondatrice des bornes, leçon version-client

Gestes dans `SKILL.md` : section `## Budget de cycle`, points 1, 2, 5, 8 et 9.

Ligne(s) 26, 27, 30, 33, 34, 36, 37, 38 d'origine, verbatim :

```text
1. **Un cycle tient en 1 h a 1 h 30 de travail entre deux crons**, puis la session se rendort. Verbatim user : « Ca donne entre 1h et 1h30 max de travail entre 2 crons, c'est deja beaucoup je pense, et il ne faudrait pas depasser ca. Sinon c'est un defaut de delegation. »
2. **Decoupe interne des phases — EN ATTENTE DE MESURE.** Le user a recuse une decoupe chiffree posee au jugement : « sur les durees suggerees c'est au doigt mouille, hein, le mieux serait d'etudier ce qui a bien marche debut juillet quand on produisait beaucoup sans pour autant trop lesiner sur la qualite ». La mesure du regime de debut juillet (fenetre 2026-07-01 → 07-14) est deleguee a la lane `myia-ai-01:claudish` (DM `msg-20260914T195758-l93rsb`). **A REMPLACER par la decoupe mesuree — ne pas poser de chiffre au jugement.** Tant que cette mesure n'est pas rendue, aucune duree de phase n'est normative : les trois phases gardent leur ORDRE (grounding → dispatch → travail reel) sans budget chiffre.

5. **Tout ce qui est delegable EST delegue**, sans arbitrage au cas par cas. Attendre le cron suivant pour recuperer un resultat est gratuit — verbatim : « tu peux tout a fait attendre un cron pour economiser tes tokens, on n'est pas a 4h pres sauf crise a gerer ».

8. **Bornes de sondage (recommandées — [#16144](https://github.com/jsboige/CoursIA/issues/16144), [plan du 14/09](https://github.com/jsboige/CoursIA/issues/16144#issuecomment-5663038997), item 1) — le re-sondage d'un etat est un doublon payant.** Mesure fondatrice : 825 `gh pr view` sur 90 PRs en un cycle de 13 h, dont #15917 relue 29 fois en 6 salves pendant des attentes ; 61 % des PRs ouvertes n'ont jamais ete mergees. Deux bornes :
   - **B2 — un etat de PR lu n'est pas re-sonde avant plusieurs minutes, sauf changement d'etat signale** (notification, Monitor arme, `--watch`). La borne vise la **persistance du sondage pendant une attente**, pas la repetition dans un meme tour — la mesure du 14/09 n'a trouve aucun doublon intra-tour.

   Les bornes B1 et B2-bis du plan d'origine (ne pas re-sonder ce qu'une surveillance couvre deja) ne se re-encodent pas ici : la regle flotte « une condition asynchrone a **un seul observateur** ; ne jamais poller en parallele d'une notification existante » (CLAUDE.md global, chargee dans chaque session) les porte deja.
   **Avertissement porte par le plan lui-meme** : la prose seule a echoue quatre fois le matin du 14/09 (lecons deja ecrites, non recuperees au moment du geste) — l'organe `scripts/check_pr_repoll.py` (item 2 du plan, forme proposee dans [#16144](https://github.com/jsboige/CoursIA/issues/16144)) reste du, decision a ai-01. Ces bornes sont le filet court-terme, pas le correctif.
9. **Lecon version-client (2026-09-12, [#16144](https://github.com/jsboige/CoursIA/issues/16144)) — CC >= 2.1.269 a retire du prompt generique les bornes implicites** (rumination, perimetre, delegation) : trois harnais distincts ont bascule a la meme minute lors du passage 2.1.268 -> 2.1.269 (1 985 -> 4 430, 1 813 -> 3 468, 1 325 -> 2 548 OUT/req en controle same-lane). Le runtime ne les reintroduira pas. **Toute montee de version future du poste client s'audite par paires same-lane avant generalisation** — le 12/09 a bascule quatre lanes d'un coup, sans prevision ni controle.
```

<a id="slim-29600-coord-p2"></a>

### Phase 2 — État live : ce que l'organe voit, la clé forkée, le débit de l'inbox, la mesure des sous-modules

Gestes dans `SKILL.md` : Phase 2, points 0, 1, 2 et 3bis.

Ligne(s) 52, 56, 58, 61, 63 d'origine, verbatim hors une mesure : à la ligne 52, l'écart de longueur de l'organe est remplacé par son prédicat (un compteur de lignes ajouté en prose rougit `prose-counts`, #9377) ; le chiffre d'origine se lit dans le `SKILL.md` de la révision `220608ed958` :

```text
0. **Rester courant** : `python scripts/coordination/session_hygiene.py --lane myia-ai-01:CoursIA` D'ABORD (exit 1 = au moins un ROUGE ; le verrou `--lane` rend visible un session-double sur cette lane — #26632), puis `git checkout main && git pull --ff-only` + `git submodule update --init` — le coordinateur travaille sur un main LOCAL a jour, jamais en grepant un working-tree stale ni en pilotant via `origin/*`. **L'organe passe avant le geste parce que le geste peut ECHOUER EN SILENCE** : mesure du 18/09, `git checkout main` refusait depuis des jours (un worktree residuel detenait `main`), l'arbre est reste parke sur une branche de feature, et l'organe B.0 qu'on y lancait etait une version plus courte que celui de `main` — assez pour inverser des verdicts de merge deja publies. `session_hygiene.py` couvre branche parkee (test d'identite de contenu, robuste au squash), `main` pris en otage par un worktree, derive des organes vs `origin/main`, fichier sensible non suivi ET non ignore, inflation de worktrees et stashes. Il **ne peut pas** voir l'inbox, les dashboards, les memoires ni les ledgers : il les rappelle nommement en fin de sortie, a faire a la main.

   **Pourquoi enumerer, et pas nommer** : une skill qui sait d'avance quoi lire est **structurellement aveugle** a une cle qu'elle n'anticipe pas. Le 2026-09-21, `workspace-CoursIA (2)` — cle forkee par collision de noms Google Drive — portait **23 messages vivants** de po-2026 et po-2027, dont deux PRs debloquees en attente du merge-gate, pendant plusieurs jours sans qu'aucun cycle ne la voie. Une cle a suffixe ` (N)` dont le `workspace` declare **ne porte pas** ce suffixe est une moitie de la meme lane, pas une lane voisine : la lire, et escalader la reparation (`action:"merge"`, cf dashboard `global`).

2. **Inbox DM — drainer et EXTRAIRE, jamais survoler** : `roosync_messages(action:"inbox", status:"unread", deep:true)` — **sans `deep:true` le compte de non-lus est un faux zero**. Deux gestes, dans cet ordre. **(a) Purger les classes qui doublonnent une surface deja lue** — `bulk_mark_read(subject_contains:"Worker Report")` et `bulk_mark_read(subject_contains:"[MENTION] Dashboard")` : sans ca l'arriere se reconstruit a ~8 DM/h et noie le signal utile, qui pese moins de 10 % du volume. **(b) Extraire la liste nommee des PRs deja pre-machees** — marqueurs `[ADJOINT PREFLIGHT]`, `[ADJOINT VERIFIED]`, `[ADJOINT DECISION PACK]`, `preflight exact-head`. Cette liste est une **entree obligatoire de la Phase 3.3** : le pre-machage est produit qu'on le lise ou non ; non consomme, il est paye deux fois. **(c) Deriver la file executable UNE fois (#16480)** : `python scripts/check_adjoint_prevalidation.py --queue <PR...>` sur la liste extraite en (b) — JSON oldest-first, sans etat persistant, verdict par entree (`READY` / `REVIEW_READY` / `DWELL_PENDING` / `BLOCKED` / `STALE`) avec cause nommee, `dwell_until` et `tail_to_read`. `REVIEW_READY` = toutes les portes premachees vertes, seule la disposition exact-head d'ai-01 manque : c'est du travail local de review, jamais un redispatch worker ni une attente de l'adjoint. `DWELL_PENDING` porte son echeance — un minuteur, pas un defaut. Re-deriver la file par un sweep manuel annule le travail de l'adjoint. **(d) PRs approuvees, vertes et non fusionnees, harnais a part** : lire la liste du secretaire (`myia-po-2028:CoursIA-3`).

   **Production par lane — référence pré-calculée** : `${COURSIA_PRODUCTION_FEED_DIR}/production-latest.md` (et `.json`) expose l'état, `prs.{2h,6h,24h}.{created,opened,merged}`, `last_pr_observed_at`, `hub_requests`, `hub_output_tokens_6h` et `generated_at`. C'est l'agrégat à lire au lieu de reconstituer ces chiffres à la main ; ce pointeur n'ajoute pas une étape au cycle.

3bis. **Sous-modules** : `GH_TOKEN=$(gh auth token -u jsboige) python scripts/coordination/submodule_watch.py` — PRs ouvertes et derive de gitlink des cinq depots de `.gitmodules`. rc 1 = au moins une PR humaine sans commentaire ni review depuis plus de 24 h (`UNSEEN`), ou une `DERIVE` ; rc 2 = un depot illisible, qui n'est jamais compte comme vide. Chaque `UNSEEN` se traite dans le cycle : merger (jeton `jsboige` par commande, `myia-ai-01` n'a pas le droit de merge sur ces depots), demander une correction, ou dispatcher nommement. Une `DERIVE` attend le bump hebdomadaire du lundi (cadence : [submodule-maintenance.md](../../rules/submodule-maintenance.md) R2), pas un bump du jour ; seul un carnet qui a besoin d'un commit amont justifie un bump hors calendrier. Pourquoi : `gh pr list` ne voit que `jsboige/CoursIA`, et MetaGeneticSharp#62 et Automata#10, propres et fusionnables, ont attendu trois jours sans un regard (19/10). Regles : [submodule-maintenance.md](../../rules/submodule-maintenance.md).
```

<a id="slim-29600-coord-p2-cron"></a>

### Phase 2.4 — Cron : pourquoi une seule cadence

Geste dans `SKILL.md` : Phase 2, point 4.

Ligne(s) 64 d'origine, verbatim :

```text
4. **Cron** : `CronList` — si le job coordinateur a disparu (session-only), le re-armer a la cadence **courante**. Cette cadence est un **etat**, pas une regle : elle ne s'ecrit pas ici (decision user 2026-09-22 — l'etat courant se met a jour dans les memoires et les dashboards, jamais sous git). L'expression a re-armer se lit dans la memoire du coordinateur (`coordinator-handover`, section cron) et sur le dashboard. Ce qui reste durable : une minute off-`:00` (le jitter evite de frapper l'API a la meme seconde que le reste de la flotte), et une cadence unique, PAS de 2e cron ni ScheduleWakeup en plus — un cycle plus long que sa cadence annule deja ses propres declenchements, en empiler un second ne fait qu'ajouter de la conso.
```

<a id="slim-29600-coord-p3"></a>

### Phase 3 — Pourquoi de l'ordre du cycle, mesure `reviewDecision`, garde du rouge sans lane

Gestes dans `SKILL.md` : introduction de la Phase 3 et points 1, 4 et 5.

Ligne(s) 68, 70, 73, 74 d'origine, verbatim hors une mesure : à la ligne 70, le seuil de pagination est remplacé par son prédicat (même garde) ; le chiffre d'origine se lit dans le `SKILL.md` de la révision `220608ed958` :

```text
**Cette phase s'ouvre par la consommation de la file READY a la tete exacte (`--queue` puis `--consume`, quelques minutes, sans investigation), puis dispatche ; elle precede le reste des merges et des lectures longues** (reponse user 2026-10-09, option c -- [PR #19980](https://github.com/jsboige/CoursIA/pull/19980#issuecomment-6076750742)). L'ordre inverse -- merger tout d'abord, dispatcher avec ce qui reste -- ne termine jamais : le pool de PRs est non borne et chaque PR ouvre trois surfaces a lire, donc les lanes sont affamees **par construction du cycle**, pas par negligence. Le symptome mesure : un cycle de plus de 4 h pour une cadence de 4 h, passe a rejouer le travail deja fait par l'adjoint et les bots (correction user 2026-09-14).

1. **Sweep unique, trie par anciennete** -- il sert LES DEUX phases, on ne le capture qu'une fois : `gh pr list --state open --limit 200 --json number,title,author,createdAt,mergeStateStatus,headRefOid --jq 'sort_by(.createdAt) | .[] | [.createdAt[0:10],.number,.mergeStateStatus,.title] | @tsv'`. Sans `--limit`, gh plafonne a 30, et sans tri declare il rend par recence. **Pas de champ `reviews`** (payload lourd -- 504). Un nombre de lignes rendues egal au `--limit` = plafond touche, paginer plutot que croire la liste complete. **Jamais `reviewDecision` comme colonne de triage** (#16926) : sous token COMMENT-only il vaut `null` a perpetuite sur ~82 % du pool, y compris sur les PRs portant un `VERDICT: LGTM` argumente -- le faux compte « 169 sans review » vient de la. Le verdict se lit avec `python scripts/ci/pool_review_verdicts.py --gradient` (GraphQL pagine borné, ~3 appels, deux surfaces reviews[]+commentaires, latest-wins) qui distingue SANS-REVIEW / VOIX-SANS-VERDICT / LGTM / CONCERNS et rend le gradient d'age des reserves.

4. **Le rouge sans lane est a MOI.** Le garde "reparer son rouge d'abord" ([proactive-coordination](../../rules/proactive-coordination.md) R5) renvoie chaque lane sur ses propres PRs bloquees -- mais une PR **sans tag `Grain:` lisible** n'est imputable a aucune lane et reste invisible a tous les gardes. Lire le commentaire marker-guarde `GRAIN-ORPHANS-SWEEP` sur #13086 (rafraichi via `python scripts/pick_idle_grain.py --orphans-report`) et traiter chaque orpheline nommee avec son auteur : reparer, dispatcher nommement, ou fermer en le disant. Le coordinateur est soumis au meme garde pour **sa propre** lane.
5. **Trancher les design-gates en attente** dans le cycle -- ne pas deferer une option deja investiguee. Regles : [coordinator-discipline.md](coordinator-discipline.md) (corps complet, colocalise dans ce skill depuis la tranche 1 de #11554 ; R3 lanes independantes, R4 jamais sanctionner l'idle, R5 steer qui ATTEINT/VRAI/DECIDE).
```

<a id="slim-29600-coord-p3-tapis"></a>

### Phase 3.8 — Tapis : définition de la PR effective, lignes `couverture`, composition des files

Gestes dans `SKILL.md` : Phase 3, point 8 (Tirer, Couverture, Composer) et la phrase qui le suit.

Ligne(s) 78, 79, 82, 85 d'origine, verbatim :

```text
   - **Tirer** : `python scripts/coordination/tapis_simple.py tirer --n 60 --conteneurs 15 --json > belt.json` (60 grains, ajustes a ce que les lanes encaissent, plus 15 EPIC rendus a part). Ordre (mandat user 2026-11-30) : l'issue qui attend depuis le plus longtemps passe en tete. Elle attend depuis la fusion de sa derniere PR **effective** (PR fusionnee qui la vise par `#N` dans son titre, par `Closes/Fixes/Resolves #N` ou `Part of #N`, ou par un lien de fermeture), et, sans PR effective, depuis sa creation. A egalite le meme jour, la consolidation (label `consolidation`) passe d'abord, puis la plus ancienne. Verbatim : « Les issues servies en premier sont celles dont la dernière PR effective est la plus ancienne et qui n'ont pas [...] une date de reprise explicitement plus tardive ». Une mention, une PR non fusionnee, un claim, un tirage ou un dispatch ne deplacent rien. Seul le tampon (date de reprise du Project des decisions, point 4.8) retient l'issue, sans jamais lui donner de priorite. Les PR ouvertes qui visent un grain sont rendues a cote de lui (`prs_ouvertes`) : le servir peut vouloir dire les relire. Deux exclusions seulement, par label : `candidate-delivered` et `pause`. **Aucune regle d'exclusion ni aucun poids ne s'ajoute** : un desequilibre se corrige par une decision datee (point 4.8), jamais par un filtre. Detail : [#29014](https://github.com/jsboige/CoursIA/pull/29014).
   - **Couverture** : lire la ligne `couverture` du tirage a chaque tour. Si `attente_plus_de_14j` monte d'un tour a l'autre, si `grains_crees_depuis_14j` occupe la tete (le tapis sert des issues recentes), si la `monoculture` montre une issue au-dessus d'un quart des fusions sur 24 h, ou si la liste `cadences_sous_7j` s'allonge, le tapis n'atteint plus tout le pool : relever `--n`, rendre les grains de tete aux lanes qui les detiennent, ou rallonger les cadences. Un `historique` incomplet surestime l'attente des vieilles issues : `tapis_simple.py historique` la complete.

   - **Composer** : pour chaque lane, un **arc progressif et coherent** de plusieurs heures de travail, a enchainer en multi-grain jusqu'au tour suivant en gardant son contexte. Ses grains sont **independants des retours les uns sur les autres** : aucun n'attend la review, la CI ou le merge d'un precedent, si bien que la lane avance pendant que la balle est chez le coordinateur et ses adjoints. Le tour de recette du passe en tete. La taille suit l'assiette : une assiette videe recoit plus, une assiette intacte moins ; une assiette retenue par un `main` rouge ou par des reviews en attente ne compte pas comme du travail disponible, et la lane recoit des grains neufs a cote. Quand la tete du tirage est deja dans les assiettes, relever `--n` jusqu'a une cinquantaine d'issues neuves. **La repartition est un jugement du coordinateur** : l'organe prepare et mesure, il ne repartit pas ; le secretaire ou l'adjoint peut preparer la composition, que le coordinateur valide.

   Pourquoi : chaque lane tirait le tapis seule, apres une file remplie au fil de l'actualite, et la tete ne recevait que les restes (mesure du 2026-10-06). Le 2026-12-01, des files de trois ou quatre issues deja en attente de review, sous un `main` rouge, ont fait retomber les workers sur des grains non actionnables ; mandat user : « Les corrections sont prioritaires, mais quand la balle est dans votre ca[mp] avec tes adjoints, les workers devraient quand même avoir leur deep-queue à faire avancer ». Chaque worker draine aussi **tous** ses nits et reserves reparables sur **toutes** ses PRs ; une seule PR livree ne clot pas sa session.
```

<a id="slim-29600-coord-p3bis"></a>

### Phase 3bis — Les deux ping-pongs : qui lance, qui exploite, rendez-vous

Gestes dans `SKILL.md` : introduction de la Phase 3bis et points 1 à 4.

Ligne(s) 94, 95, 96, 97 d'origine, verbatim :

```text
| Ping-pong | Ce qui tourne | Qui lance | Qui exploite le resultat | Rendez-vous |
|---|---|---|---|---|
| **Proving** | passes du harnais prover (`agent_tests/prover`) | la lane qui tient le harnais | la forensic CoursIA, qui rend des lecons a la passe suivante | #1453 |
| **GPU** | entrainements et experiences | ai-01 sur son GPU d'experiences (grande echelle) ; les lanes a petit GPU defrichent a petite echelle | la lane qui a defriche, ou qui porte le carnet | #1454 |
```

<a id="slim-29600-coord-p4"></a>

### Phase 4 — Ordre de la queue, porte du dossier : exit 0, 1, 2 et 3

Gestes dans `SKILL.md` : introduction de la Phase 4, « Ce que le coordinateur ne refait pas » et point 1 avec sa table.

Ligne(s) 110, 112, 114, 123, 125, 127, 131, 133 d'origine, verbatim :

```text
**Ordre unique : du plus ancien au plus recent.** Selectionner les PRs CLEAN / vertes / `rc=0` selectionne les PRs **neuves par construction** : une PR est verte parce qu'elle est recente, et vieille parce qu'elle est bloquee. Merger la tete **degrade en plus la queue** -- un merge rend DIRTY les PRs ouvertes qui touchent les memes fichiers (mesure : le merge de #15627 a sali #15799 et #15915). Mandat user 2026-09-14 : merger en batch par la queue, en mandatant le deblocage aux workers.

**Ce que le coordinateur NE refait PAS.** L'audit d'Hermes, de NanoClaw et de l'adjoint **est deja fait** : il se lit, il ne se rejoue pas. Ne sont verifies que (a) le **delta** depuis la derniere review -- les commits pousses apres, qui ne levent rien par eux-memes (B.0 : une phrase leve, pas un SHA) ; (b) les **reserves non levees** ; (c) la **preuve decisive** du claim central. Dix allers-retours sur une PR ne coutent rien tant qu'on ne les reverifie pas dix fois.

1. **Lecture du dossier, quand il existe** : pour chaque candidate oldest-first, lancer `python scripts/check_adjoint_prevalidation.py <PR>`. Le gate repond a **deux** questions distinctes — *le dossier est-il integre ?* et *la PR est-elle mergeable ?* — et ne les confond plus (arbitrage #16800, sign-off user 2026-09-19) :

   **Exit 3 n'est PAS un gate plus mou** : un dossier BLOCKED doit satisfaire toutes les exigences structurelles, `surfaces-sha256` comprise. Ce qui tombe, ce sont les controles qui **refutent une claim READY** (checks verts, B.0 clear, zero thread non resolu, non-draft) — ce sont des raisons pour lesquelles une PR est bloquee, pas des raisons de se mefier du dossier qui le dit.

   **Pourquoi** : exiger READY pour `exit 0` faisait dependre le **droit de lire** de l'**etat de mergeabilite**, donc ai-01 ne pouvait ouvrir que les PRs qui allaient deja bien — jamais les plus vieilles, qui sont vieilles *parce que* bloquees. Ca poussait aussi l'adjoint a ecrire READY pour seulement rendre son travail visible, ce qui a produit un faux `b0: clear` **mesure** sur une PR portant 3 findings HIGH ouverts (#16160).

   **Deux identites sont neutres** apres le dossier, et seulement apres : `myia-ai-01` et le login partage `jsboige` (#16883, `_is_own_later_act` dans `scripts/check_adjoint_prevalidation.py`). Un **commentaire** de l'une ou l'autre, poste apres le dossier, ne le perime pas. Une **review** ne le laisse intact que si elle ne pose aucune reserve (#17039). Sans ca, le geste que le gate autorise — lire la PR, puis lever sa propre reserve — perimerait le dossier que le gate exige. Une surface de **tout autre auteur**, ou une surface **anterieure** au dossier, perime toujours.

   Le bloc `[ADJOINT PREFLIGHT]` est genere par `python scripts/check_adjoint_prevalidation.py <PR> --template [--lane <machine:workspace>]`, puis complete par la lane emettrice -- **qui rend son PROPRE nom** : un dossier sous un nom d'emprunt defait le refus d'auto-attestation. Le compte des commentaires exclut le commentaire-dossier lui-meme.

   **Consommation exact-head (#16480)** : juste avant la lecture personnelle, relire la candidate par `python scripts/check_adjoint_prevalidation.py --consume <PR>` — relecture sans cache a l'instant-T, refus de toute mutation (commentaire poste apres le dossier, jambe en vol, plancher DWELL non ecoule, review qualifiante manquante ou reserve non levee). **Exit 0 seul** ouvre la lecture, et le `head` rendu par CE consume est le SHA du `--match-head-commit` du point 6. La file elle-meme se derive en debut de cycle par `--queue` (Phase 2, point 2c) : toute mutation expulse la candidate vers la Phase 3 au lieu d'ouvrir une investigation dans la rafale.
```

<a id="slim-29600-coord-p4-adjoint"></a>

### Phase 4.3 — L'adjoint fabrique : cible de READY par fenêtre, identité déclarée du dossier

Geste dans `SKILL.md` : Phase 4, point 3.

Ligne(s) 135 d'origine, verbatim :

```text
3. **L'adjoint fabrique, ai-01 ne re-fabrique pas** : les PRs sans dossier valide partent en lots explicites issus du sweep vers l'adjoint, pas vers des sous-agents ai-01. Dossier attendu : contrat machine-lisible exact-head, trois surfaces B.0, checks latest-wins, scope, domaine et verdict ; un changement de head ou de surface le perime. L'adjoint vise **>=20 READY oldest-first par fenetre de 4 h quand >=20 candidates sont eligibles**, et remonte chaque READY immediatement : le lot n'est pas une barriere. Un dossier insuffisant repart avec UNE question precise. Le login GitHub `jsboige` etant partage, le champ `lane` est une declaration fail-closed, pas une preuve cryptographique d'identite. Ce que le gate exige est que la prevalidation soit **tierce**, pas qu'elle vienne d'une lane nommee : toute lane du cluster (`QUALIFYING_LANES`) peut emettre un dossier pour une PR **qu'elle ne porte pas**, et le gate refuse l'auto-attestation en comparant la lane du dossier au tag `Grain:` du body (#16906). Une lane hors de l'ensemble, ou malformee, echoue toujours ferme.
```

<a id="slim-29600-coord-p4-approve"></a>

### Phase 4.7 et 4.8 — Approuver lu-non-mergeable, décider du prochain tirage : arbitrages et verbatim

Gestes dans `SKILL.md` : Phase 4, points 7 et 8.

Ligne(s) 139, 140 d'origine, verbatim :

```text
7. **Approuver ce qui est lu mais pas encore mergeable** (arbitrage user 2026-09-28, Q67) : une PR hors harnais (`DEEP` et hors flotte `claude/*` compris depuis le 2026-10-19, Q131) dont la lecture du point 4 est faite, mais qui n'est pas encore mergeable (minuteur DWELL, jambe a rejouer), recoit une review `APPROVED` sous `myia-ai-01` a la tete lue. `merge_ready` la merge des que ses portes sont vertes, sans dossier depuis le 2026-11-05 (mandat user) ; un rafraichissement de base sans conflit ne perime pas cette approbation, un commit de contenu ou une resolution de conflit la perime. Sans cette review, l'organe ne merge rien : il n'est plus une voie de merge sans lecteur.
8. **Decider du prochain tirage a chaque APPROVE** (mandat user 2026-11-28) : pour l'issue que la PR fait avancer, se demander si elle doit revenir plus tot ou plus tard que la queue. Sans decision, la fusion de la PR la renvoie en queue, et c'est le cas par defaut. Avec une decision : `python scripts/coordination/tapis_simple.py planifier <issue> --dans <J> [--cadence <J>] [--restants <K>]`, ou `--jamais` pour une issue terminee qui attend sa fermeture, ou `--queue` pour effacer une decision. **Frequences conservatrices** : une semaine ou plus pour presque toutes les issues ; moins d'une semaine seulement pour la consolidation, avec `--consolidation` (l'organe refuse sinon, exit 2). Verbatim : « Si pour la plupart des issues, la frequence definie est au dela d'une semaine [...] alors on sera sur que les issues actuellement en souffrance seront bien visitees. » Tant que le Project des decisions n'existe pas, `planifier` sort en 1 et le tirage applique la seule queue.
```

<a id="slim-29600-coord-p4bis"></a>

### Phase 4bis — Passe issues : mesure fondatrice et précision mesurée du crible

Gestes dans `SKILL.md` : introduction de la Phase 4bis et point 1.

Ligne(s) 144, 146 d'origine, verbatim :

```text
**Le pool d'issues se draine comme la file de PRs : sur dossiers tiers, a heure fixe, apres la passe de merge.** Sans cette passe, le goulot se deplace de la production vers la fermeture. Les lanes livrent, l'issue reste ouverte, et le pool grossit alors que le travail est fait. Mesure fondatrice (#17956) : des dossiers de fermeture informels (`[INFO] candidate-delivered`, avec verification firsthand) s'accumulaient sans que personne les consomme.

1. **Entree** : les issues portant un dossier de fermeture de l'adjoint ou du secretaire, du plus ancien au plus recent. Tant que le gate de #17956 n'est pas sur `main`, ce sont les commentaires `[CLOSURE PREFLIGHT]` et, a defaut, `[INFO] candidate-delivered` poses par une lane **qui n'a pas livre**. Le crible mecanique (`candidate_delivered.py` puis `verifier_cleanup.py`) sert a leur donner du travail, **jamais** de preuve : son READY rate les issues-conteneurs de serie et les acceptances partielles (precision mesuree d'environ 42 %).
```

<a id="slim-29600-coord-p5"></a>

### Phase 5 — Fin de cycle : l'heure explicite et son décalage

Gestes dans `SKILL.md` : Phase 5, points 2 et 6.

Ligne(s) 161, 163, 167 d'origine, verbatim :

```text
   L'exemple est date d'un jour en **heure d'ete** (Europe/Paris, UTC+02:00) : le couple y est vrai. En heure d'hiver (UTC+01:00), le meme 14:37 UTC vaut 15:37 locale -- un couple (date, decalage) recopie a l'aveugle est faux une fois sur deux.

   L'heure locale porte **son decalage** (l'heure de la machine, plus le decalage -- `date -u` d'un cote, heure locale de l'autre), parce que c'est cette double lecture qui distingue « le cron a tire et n'a rien trouve a merger » de « le cron n'a pas tire » : sans elle, un bilan sans merge est **indistinguable** d'un cron muet (#14728, item 3). La duree totale du cycle (mesuree a l'entree et a la sortie de chaque phase) **accompagne** l'heure, elle ne la remplace pas.

6. **Une seule investigation par cycle, et en fin de session.** Toute question ouverte qui n'est **pas** un bloqueur de merge se note et attend le cycle suivant : mesurer un organe, verifier une provenance, instruire un doute de securite sont des gestes utiles et couteux, qui n'ont leur place qu'apres les dispatchs, les relances et la passe de merge. Une investigation qui deborde sur le cycle suivant est une investigation de trop -- elle a mange le temps des lanes. Si l'objet est reellement urgent, il devient un **grain dispatche**, pas une enquete du coordinateur.
```
