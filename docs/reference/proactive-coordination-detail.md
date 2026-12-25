# Coordination proactive — detail

> REFERENCE — vivante — dernière révision 2026-12-19

Detail de [.claude/rules/proactive-coordination.md](../../.claude/rules/proactive-coordination.md). Voir aussi [subagents-reference.md](subagents-reference.md), [scripts-reference.md](scripts-reference.md).

## Plancher durci — « plusieurs grains dont un DEEP de CONTENU » (mandat user 2026-09-12, #15793)

R1 de [proactive-coordination.md](../../.claude/rules/proactive-coordination.md) et G-VAR-1 de [variation-protocol.md](../../.claude/rules/variation-protocol.md) portent un plancher **pluriel et durci** : **≥ 2 grains livrés entre 2 wakeups, dont ≥ 1 DEEP dans un genre de CONTENU**. Le MED et le META restent **bienvenus au-delà** du plancher — ils ne le tiennent plus.

**Ce qui le motive — mesure du 2026-09-12T16:39Z**, attribution par le tag `Grain:` (jamais `--author` : l'identité de poussée `jsboige` est partagée, L721) :

| Fenêtre | merges | DEEP | MED | LIGHT | CONTENU | META |
|---|---:|---:|---:|---:|---:|---:|
| 7 jours (depuis 09-05) | **583** (83,3/j) | 88 (**15 %**) | 400 | 88 | 314 | 260 |
| 48 heures | **196** (98,0/j) | 35 (**18 %**) | 113 | 45 | **82** | **109** |

Le volume n'est pas le défaut. Deux choses le sont : (1) la **dureté** — 15 % de DEEP sur 7 j, le plancher R1 d'alors (« ≥ 1 PR ») étant tenu par n'importe quoi, massivement par du MED ; (2) la **bascule CONTENU/META** — sur 7 j le CONTENU tient encore (314 contre 260), sur 48 h le META passe devant (109 contre 82) : la flotte construit l'atelier plus vite qu'elle n'y fabrique.

Le contraste par lane rend le mécanisme lisible : la lane au plus gros volume sur 7 j (`myia-po-2023:CoursIA`, 108 merges) est la plus faible en substance (39 CONTENU, **8 DEEP**), tandis que `myia-po-2027:CoursIA-2` rend 32 CONTENU et 10 DEEP sur 41 merges. La lane la plus META de la flotte est celle du coordinateur (`myia-ai-01:CoursIA` : 38 merges sur 7 j pour **1 DEEP** et 7 CONTENU — 0 DEEP et 1 CONTENU sur 48 h).

**Contre-poids anti-inflation, nommé et non inventé.** Exiger un DEEP crée une incitation à **sur-coter le tier**. Ce qui la couvre est déjà en place : le signal bot `TIER-INFLATION`, et le merge-gate qui **re-qualifie lui-même un tag mal dérivé** (§3 de [variation-protocol.md](../../.claude/rules/variation-protocol.md), ligne « Tag mal dérivé »). Le litmus DEEP reste objectif — *`main` contient-il désormais un résultat ou une capacité qui n'existait pas, dont la production a demandé du raisonnement de domaine ?* Le durcissement se paie en **lecture de tags par ai-01**, jamais en confiance.

**Ce durcissement normatif substantiel exigeait un sign-off user** conformément à CLAUDE.md §A : la PR #15793 qui l'a porté ne se self-merge pas. Les corrections non normatives suivent la même PR/review, sans sign-off supplémentaire.

## Ordre de session — pourquoi un ORDRE et pas seulement un plancher (R0, mandat user 2026-09-19)

Déporté depuis la règle (tranche #15204, 2026-10-06 ; source : lignes 11-13 de `.claude/rules/proactive-coordination.md` avant déport, commit 70b0932df5). La règle garde la prescription ; ce qui suit est la justification mesurée.

La règle 1 compte les grains *livrés* — un compte qu'on satisfait en empilant du neuf par-dessus du non-fini. Mesure du 2026-09-19 sur **213 PRs ouvertes** : **104 CLEAN** (zéro conflit, mergeables sur-le-champ) et **174 sans aucune review**. Le dépôt ne souffre pas d'un manque de grains ouverts ; il souffre de grains ouverts qui n'atterrissent pas. Verbatim user : « *nombreuses sont celles qui n'auront pas besoin de plus de 4-5 commits de plus, donc si vous travaillez bien, les PRs en souffrance devraient pouvoir partir en moins de 24 h. Or ce n'est pas ce qu'on observe.* »

Sur le tri par coût de dossier : une PR **CLEAN et sans review** ne demande qu'une attestation tierce — c'est le grain le moins cher du dépôt. Une BLOCKED demande un diagnostic. L'ancienneté ordonne **à l'intérieur** du sous-ensemble le moins cher ; elle ne le choisit pas.

## Backlog pickup — sources autorisees (ordre de priorite decroissant)

Wakeup sans dispatch neuf : prendre la **premiere source non-vide** et la consommer comme une **file sequentielle de grains atomiques**. Chaque grain garde sa PR propre ; une PR livree ne termine pas la session et la lane poursuit tant que sa fenetre est active.

| # | Source | Action | Pourquoi cet ordre |
|---|--------|--------|---------------------|
| 1 | Side-track Epic dispatchée propre au worker (cf mapping) | Avancer ses sous-taches atomiques dans l'ordre | Engagement deja pris |
| 2 | Ses propres PRs OPEN en attente review/iter | Drainer feedback, conflits et CI propres avant production neuve | Pas laisser pourrir |
| 3 | Issues `priority-high` non assignees dans son domaine | Self-assign + livraisons atomiques sequentielles | Urgences declarees |
| 4 | PRs languishing > 3 jours sans reponse (siennes ou domaine) | Re-iter ou cloturer, puis poursuivre | Hygiene cluster |
| 5 | Issues `priority-medium` du domaine | Self-assign + livraisons atomiques sequentielles | Travail cataloguable |
| 6 | Low-priority Epics stockees (#1646 Grothendieck, #1647 Conway Phase 2, #1650 Translation, #1651 Conway Phase 3 FWT) | Une PR atomique par phase/pilier, plusieurs a la suite | Stock activable "fenetres calmes" |
| 7 | Audit findings non traites (NanoClaw #488 etc.) | Reassessment puis PR si CONFIRMED, et continuer | Backlog d'enquete |
| 8 | Consolidation/documentation de son domaine | PRs atomiques, sans plafond d'une par session | Wiki Karpathy / SDDD documentaire |

## Anti-patterns wakeup vide (interdits)

- "Rien de nouveau, je me rendors" → **REFUSE** ; pioche backlog avant tout ScheduleWakeup
- "J'attends le prochain dispatch coord" → **REFUSE** ; le coord n'est pas un distributeur flux tendu
- Fusionner plusieurs sujets dans une PR « pour faire du chiffre » → **REFUSE** ; plusieurs grains se livrent sequentiellement, chacun dans sa PR atomique
- Annoncer "BLOCKED" alors que sources 5-8 non explorees → **REFUSE** (G.7 stagnation cross-cycle = escalade)

## Reporting wakeup vide

```text
[INFO] Wakeup R<N> vide (pas de feedback/dispatch nouveau).
Backlog pickup : source <#X> "<nom source>" → item #<NNN> "<titre>".
PR cible : #<MMM> en cours.
```

Pas de `[BLOCKED]` ni `[DONE pas de travail]`. Wakeup vide = opportunite backlog, pas blocage.

## Pourquoi il n'y a pas de mapping machine → track

Ce fichier a porté jusqu'au 2026-09-12 un tableau « Mapping machine → track principale + side-track (**cycle courant**) ». Le « (cycle courant) » de son titre était le défaut : un fichier versionné ne peut pas porter l'état d'un cycle, et celui-là ne l'a pas porté. Sur ses **7 assignations numérotées, 5 pointaient une issue CLOSED** — #1409 (fermée le 2026-07-26), #1273 (2026-06-02), #1385 (2026-05-26), #1455 (2026-06-11), #999 (2026-05-23) ; trois des quatre lignes worker avaient une track principale fermée, et po-2023 comme po-2025 avaient **les deux colonnes** fermées.

Un steer qui pointe une issue CLOSED est un **phantom** au sens de R5 de [coordinator-discipline.md](../../.claude/rules/coordinator-discipline.md) : le worker brûle son cycle à le réfuter au lieu de produire. Le tableau en fabriquait cinq, en permanence, depuis un fichier auto-référencé par le harnais.

**Ce qui le remplace est le tirage**, déjà la voie par défaut depuis le mandat du 2026-08-20 (R5 de [proactive-coordination.md](../../.claude/rules/proactive-coordination.md)) : `python scripts/pick_idle_grain.py --lane <machine:workspace> --prev-genre <genre>`. Le steering nommé du coordinateur reste l'exception qui passe devant — mais il se **grounde firsthand au moment où il est posé** (`gh issue view N`), ce qu'un tableau écrit une fois ne peut structurellement pas faire. Le roster des spécialistes async, lui, n'a jamais eu besoin d'être partitionné par machine : il vit dans [subagents-reference.md](subagents-reference.md), et R3 dit de déléguer la side-track au specialist qui couvre le sujet, quelle que soit la lane.

Cette section existe pour que le tableau ne soit pas **re-inventé** : son absence est un choix mesuré, pas un oubli de maintenance.

## Cadence

- ScheduleWakeup horaire (~3540-3555s jitter) re-arme a chaque tour coord/worker interactif (ping-pong) — cf CLAUDE.md global "Multi-Machine Ping-Pong".
- Le sous-agent async tourne **pendant** le sommeil entre wakeups : au reveil, recuperation notification + integre/PR.
- **Cadence des lanes worker** : portée par le cron de session de chaque lane (la commande `continue` n'en fixe aucune) ; à relever par `CronList` dans la session, pas à supposer.

## Anti-patterns cycle normal (interdits)

- Worker avec une seule track (BG seul, ou main seule sans side-track) → demander/prendre 2e track immediatement
- Refaire a la main une tache couverte par un specialist async (modernisation serie, batch notebooks, QC robustness…)
- Side-track sans Epic de rattachement (intracable, meurt a l'absence du coordinateur)
- Lancer 2 sous-agents editeurs sur le **meme** notebook/serie (collision) — read-only OK en parallele, editeurs = un par fichier

## Vérification pré-cycle (L282 / L283 / L786 / L915) — leçons post-c.264

Consolidees depuis les incidents cross-machine c.264 / c.288-289 / c.797 / c.796 et le PR feedback upstream. **Dures** : à executer AVANT tout claim, pas après.

**L282 — Mirror-lanes collision**. Une machine avec 2 lanes (CoursIA **et** CoursIA-2) = 2 workers distincts. Avant `gh issue claim` ou poster `[CLAIMED]`, verifie **le dashboard de la lane ciblee** : un doublon mirroir (incident fondateur #5640/#5641 sur #5635, 6 min apart, ai-01 arbitrage 13:51Z) est une **perte de cycle pour les deux workers** + overhead coordinateur. `roosync_dashboard(action:"read", type:"workspace", section:"all")` sur **les 2 dashboards** (workspace-CoursIA + workspace-CoursIA-2) avant de claim.

**L283 — Confiance hierarchique = `gh API > git log > dashboard intercom > status condense`**. Avant de propager un claim d'etat (merge / OPEN / contenu main) : `gh pr view N --json state,mergedAt,mergeCommit` + `git ls-tree origin/main <file>` + `git log origin/main --oneline -- <file>`. Le **status condense auto-92%** du dashboard peut **halluciner** un merge (po-2026 c.288 : "#5657 MERGED by jsboige" alors que PR OPEN CLEAN awaiting sweep). Source : condensation LLM hallucine des PRs sur 4 cycles consecutifs.

**L786 — Honest-drain diagnostic AVANT claim "lane exhausted"**. Avant de poster un statut terminal-idle (forensic-floor, drained, saturé, no-change, loophole) : `gh issue list --state open | wc -l` > 0 ne suffit pas. **Identifier le grain executable pour ta capability** (CPU-only-po et lecture OK, GPU-only exclu) — test : pour chaque issue ouverte, peux-tu (a) la lire, (b) la decomposer en sous-grain non-GPU, (c) executer le sous-grain ? Si ≥1 sous-grain executable → claim, sinon re-arme. Incident : 4 lanes "drained" simultanement c.796, pool offrait ≥6 grains CPU frais non-claimés (cf c.797 dispatch).

**L915 — PR OPEN MERGEABLE ≠ PR mergee**. Avant de claim un cycle N dependant d'une PR OPEN MERGEABLE upstream, verifie `gh pr view N --json mergedAt` (non-null = mergee). 2 options : (a) reporter c.N a `mergedAt` confirme ; (b) redécouper le grain en **substrate standalone** + c.N+1 (le livrable de N est comprehensible sans merger l'upstream). Source : worker-side claim triple phantom-dispatach (c.715 #7225, c.797 #8031, c.792 #7733) corrige par L715-L2.

**C715-L2 — Cross-repo work detection AVANT claim**. Avant de prendre un grain sur issue #X, triple-verification :
```
git log --all --oneline --grep "#<issue>"                    # 0 commit upstream
git ls-tree origin/main <path>                              # 0 fichier upstream
gh pr list --search "#<issue>" --state all                   # 0 PR antérieure
```
3 zeros = grain libre. ≥1 hit = verifier l'etat de l'upstream (`gh pr view N --json mergedAt`) et choisir (a) reporter, (b) redécouper, (c) rafraichir la substance.

**C715-L2 — Incident fondateur #8835/#8836 (po-2024, 2026-07-29)**. Deux écarts au triple-check ci-dessus ont laissé passer un doublon **déjà mergé** : (a) recherche `--state open` au lieu de `--state all` — la PR #8836 (mergée 14:03Z par jsboige) était invisible à toute recherche de PRs ouverts ; (b) recherche par **mots-clés** du titre (`"GradeBook is_absolute"`) au lieu du **numéro d'issue** (`"#8835"`) — le titre de #8836 (« top-tree rule form-invariant ») ne matchait pas les mots-clés choisis. Le correctif identique (même règle `_classify`, mêmes 2 fichiers, mêmes 5 critères d'acceptation) fut livré ~30 min après → PR #8838 fermée comme doublon CONFLICTING. **Le triple-check canonique l'aurait attrappé** : `gh pr list --search "#8835" --state all` retourne #8836 (son tag scope `notebook-tools,#8835` matche), et `git log --all --grep "#8835"` montre `6446bd7bd`. Leçon : avant de pousser un fix sur une issue, le triple-check C715-L2 est **non-négociable**, la recherche se fait par **numéro d'issue** (pas par mots-clés), et `--state all` (pas `open`) — un doublon mergé est le cas de collision le plus facile à manquer parce qu'il n'a aucune PR ouverte à voir.

**Routine verification first-and** (à coller dans `~/.claude/CLAUDE.md` personalisation ou alias bash) :

```bash
# Avant tout claim de PR dependante d'une upstream
gh pr view N --json state,mergedAt,baseRefOid 2>/dev/null | head -5
git merge-base --is-ancestor <sha> origin/main && echo "MERGED" || echo "NOT-MERGED"
```

***

## Vocabulaire d'idle-honnête — les labels bannis (R7, mandat user 2026-07-19)

Les règles R1-R6 interdisent l'idle ; les workers l'ont contournée en inventant un vocabulaire qui *sonne* comme du travail. Liste constatée, **bannie comme état terminal de cycle** :

`CLEAN_DONE 0-PR` · `0 grain frais` · `pool/lane exhausted/saturée` · `forensic-floor` · `drained-confirm` · `due-diligence contribution` · `NO-CHANGE-NEEDED honnête` · `Nᵉ cycle honnête` · `loophole applicable` · `rien à faire` · `en attente de dispatch`.

Cette liste est **indicative, jamais l'autorité** : un worker peut toujours inventer un nouveau synonyme. L'autorité est le **test de résultat** de R7 (`.claude/rules/proactive-coordination.md`) — *ai-je sorti un grain de substance du pool et l'ai-je transformé en PR ?* — qui couvre tous les synonymes présents et futurs.

**Trois évasions mortes** (développées ici ; R7 les nomme en une phrase) :

- **« Pas ma famille »** — FAUX : famille = préférence de **reporting**, pas frontière. **Seules deux vraies barrières** : (a) **GPU-only** ; (b) **vision-only** (→ lanes MiniMax/ai-01). Le reste est piochable partout.
- **« Tout ce qui reste est gated »** — un *gate* qualifie une **prochaine action**, pas une issue entière : énumérer chaque issue ouverte + son gate précis ; si UNE a un sous-grain exécutable (doc, notebook CPU, audit, test), **le prendre**.
- **« Les micro-fixes suffisent »** — non : nettoyage/tooling/doc plafonnés, jamais le plat principal ; le plancher exige un **DEEP de CONTENU** chaque cycle, le MED et le META venant au-delà (tiers et genres : [variation-protocol.md](../../.claude/rules/variation-protocol.md)).

**Mécanisme never-empty** (ordre strict, inversé le 2026-08-20 ; déporté de R7). (1) **Tirer** — `pick_idle_grain.py`, au démarrage du cycle, systématiquement. (2) Un **steering nommé** du coordinateur (deep-queue, DM `[DISPATCH→inbox]`) **s'ajoute** au tirage quand il est déjà là : le brûler dans l'ordre, ne pas attendre entre items, `[CLAIMED]` avant chaque. Son absence ne se constate pas. (3) Ni tirage exploitable ni steering → le pool global reste la source : « rien à faire » demeure **structurellement impossible** tant que `gh issue list` renvoie >0. La deep-queue est un **bootstrap éphémère**, jamais la condition du travail.

**Trois formulations bannies comme statut de cycle** (déporté de la règle, tranche #15204 du 2026-11-30) : « j'attends la re-review », « j'attends le merge », « j'attends la decision ». Elles disent la même faute : la lane s'est déclarée en attente d'un geste qui n'est pas le sien. Ce qui attend, c'est la **candidate** ; la lane est déjà sur le grain suivant.

**Ce qui n'est PAS un livrable** (même tranche) : un scan forensic qui trouve 0 défaut, une `candidate-delivered`, une édition de body seule, un HOLD ou une attente mécanique. Ce sont des **préludes au pick suivant**, jamais sa substitution.

## Incident fondateur R5/R7 — le silo qui se termine en ASK (2026-07-01, po-2025)

Séquence constatée : le worker audite la tranche README de **sa seule famille**, la trouve cohérente, puis poste un `[ASK coordinator]` pour un grain frais — alors que `gh issue list --state open` offrait des dizaines de grains exécutables cross-lane (#3360 bug RL Python, #4039 gittins bi-track, #3968/#2876 cross-famille, entrées ML.Net manquantes).

Un audit de tranche étroite qui se termine en ASK **est le silo, pas de la proactivité**. C'est l'origine de la formulation R5 « le pool n'est PAS ta famille » et de la clause « le coordinateur n'est PAS un distributeur de grains ».

Exemple chiffré du même registre (2026-07-19) : la famille ICT offrait à elle seule **≥6 grains CPU frais non-claimés** pendant que **4 lanes** se déclaraient « drained ».

## Picker — pondération, graine, mesures (organe #10853)

Détail de la R5 « le pool se tire ». La règle porte l'usage et les trois urnes ; ce qui suit sert quand on veut comprendre ou ajuster le tirage.

**Mesure fondatrice (2026-08-14).** Pool de 140 issues ouvertes, dont **89 créées dans les 7 derniers jours**. `gh issue list` plafonnant à 30 résultats triés par récence, la fenêtre visible s'arrêtait à **~6 jours** — le worker repiochait mécaniquement dans ce que le coordinateur venait de créer. Partition du même pool : **44 grains unitaires · 29 EPIC/umbrella · 67 `candidate-delivered`**.

**Pourquoi trois urnes et pas une.** Au moment de la mesure, **aucun** grain unitaire n'avait plus de 30 jours : tout l'ancien (#1453 prover, #1454 training, #2159 Grothendieck, #2874 Knot, #1621 QC, #1206 Z3.Linq) était umbrella. Une urne unique ne l'aurait jamais montré, quel que soit le poids donné à l'ancienneté. L'urne `delivered` est ce qui fait *refluer* le compte sans batch-close aveugle — le batch-close endort une série (précédent ICT : 24 fermetures justifiées item par item, série ensuite dormante).

**Pondération** — trois facteurs doux, tous imprimés à côté du candidat :

| Facteur | Formule | Ce qu'il sert |
|---|---|---|
| ancienneté | `1 + log2(1 + jours/7)` | « faire refluer doucement » — la traîne est là où le compte s'accumule ; 6 mois pèsent ~4× une issue de la semaine |
| anti-répétition de session | `×0.25` si le genre appartient aux `--prev-genre` répétés/CSV | **G-VAR-3 au tirage** ; `guard → docs → guard` reste pénalisé |
| contenu | `×2` si le genre est CONTENU | **G-VAR-1 au tirage** |

**Persistance des genres de session (#14591/#14704)** : `--prev-genre` est répétable et accepte les listes séparées par virgules. Le CSV par lane (`--csv-state <path>` + `--write-state candidate`) conserve l'ensemble sous `lane,last_genres,last_ts`, avec des genres séparés par `|`. L'ancien header `last_genre` et sa valeur scalaire restent lisibles comme un ensemble à un élément ; la prochaine écriture les migre sans perte. Chaque écriture ajoute le genre de la candidate aux genres déjà connus, au lieu d'écraser la mémoire par le dernier : la séquence `guard → docs → guard` reste donc pénalisée au troisième tirage. Le choix `--write-state=merged`, accepté mais sans effet, a été retiré. Toute `OSError` laisse le picker utilisable sans persistance pour le cycle.

Tirage pondéré **sans remise** (Efraimidis-Spirakis : clé `u^(1/w)`, top-k). Plus de pondération reproduirait une monoculture avec des étapes en plus : on se limite à ce que les gates du variation-protocol demandent déjà.

**Graine** = `sha256(lane | heure UTC | reroll)`. Deux lanes tirent des candidats différents à la même minute ; une même lane qui relance dans l'heure retrouve son tirage (idempotent, pas de thrash) ; `--reroll N` redistribue. Le genre affiché est **inféré** par regex sur titre+labels : c'est une aide au tri, pas un verdict — l'agent pose le vrai tag `Grain:` lui-même.

### Cache de payloads et filtres factuels (#13920)

Les trois lectures GitHub partageables sont mises en cache **avant dérivation** dans le cache utilisateur, jamais dans le dépôt : pool ouvert (10 min), PRs mergees de la fenêtre d'affluence (15 min), PRs avec fichiers de la saturation de séries (60 min). La clé encode dépôt, schéma, mesure et forme de requête ; les cutoffs temporels exacts restent dans le fetch, tandis que `age`, `idle`, citations et `saturation(prs)` sont recalculés à chaque lecture. Une écriture passe par un fichier temporaire puis `os.replace`; la rétention est bornée. `--cache auto|off|refresh`, `--cache-dir` et `--cache-status` rendent le mécanisme contrôlable. Un fallback stale n'est utilisé qu'après échec du refresh et reste signalé comme **NON MESURÉ** dans les verdicts qui en dépendent.

Le cache ne touche jamais les organes minute-sensitive : garde des PRs rouges, checks/reviews/nits, claims, `recent_delivery`, sécheresse de contenu et écritures de commentaire restent live.

Les rerolls successifs peuvent être remplacés par une requête plus expressive :

```bash
python scripts/pick_idle_grain.py \
  --lane myia-po-2025:CoursIA-2 \
  --prev-genre tooling \
  --grains 8 --umbrellas 4 \
  --exclude-issue 13920,13924 \
  --exclude-label blocked \
  --min-idle-days 7 \
  --urns grain,umbrella \
  --cache-status
```

Filtres disponibles, tous locaux et combinables : `--exclude-issue` répétable ; `--require-label` (AND) ; `--exclude-label` (ANY) ; bornes inclusives `--min/max-age-days` et `--min/max-idle-days` ; sélection `--urns`. Les comparaisons de labels sont insensibles à la casse. Le funnel attribue chaque exclusion au premier filtre qui la retire et expose en JSON `filters.active`, `filters.excluded`, `filters.funnel`. Si ces filtres locaux vident la première passe, le picker les relâche automatiquement et l'annonce ; exclusions explicites et urnes restent fermes. Il ne prétend jamais que le pool global est vide. Les filtres de tier/genre sont volontairement absents, car le genre du picker est inféré et n'est pas un verdict.

### Picker — les deux axes de pondération (complément)

La pondération du tirage porte **deux axes indépendants** (mesurés non redondants, pearson r = 0,334) : l'**âge de création** (la traîne, là où le compte s'accumule) et le **délaissement** — jours depuis la dernière activité, colonne `inact`. Le second est ce qui atteint « les EPICs qui méritent d'être conduites à leur terme et sont souvent délaissées devant les sujets du moment » : un sujet intouché depuis 53 j pèse ~2,4× un sujet du jour — assez pour remonter, trop peu pour devenir la seule veine.

Mesure du 2026-08-20 sur les 140 ouvertes : **91 avaient bougé dans les 24 h**, et sur les 12 les plus inactives, **9 étaient des EPICs**. C'est cette asymétrie qui a fait du tirage systématique le premier geste de chaque cycle (mandat user 2026-08-20) : tant que la sélection par défaut restait « ce que je vois », elle restait « ce qui est récent » — les sujets menés à leur terme étaient toujours ceux du moment, et les EPICs de fond ne l'étaient jamais.

## Tapis et urnes — cadence des visites de l'urne umbrella

Déporté depuis la règle (tranche 3 du compactage #11554, 2026-11-19 ; source : ligne 34 de `.claude/rules/proactive-coordination.md` à la base `243c178019`). La règle garde le filtre à trois urnes et l'obligation « piocher un sous-grain ouvert ou en créer un seul par visite, jamais claimer l'EPIC entier » ; la cadence complète des visites vit ici.

Commande du tirage (ligne d'origine, **verbatim**, indentation comprise) :

```bash
python scripts/coordination/tapis_rapide.py --lane <machine:workspace>
```

Deux barèmes encadrent l'urne **umbrella** (un EPIC), verbatim de la règle d'origine :

- « une lane n'enchaîne pas un second sous-grain du même EPIC **avant la visite suivante** » ;
- « un EPIC **hors consolidation** se visite **au plus une fois par semaine** ».

Sur l'urne **delivered** (`candidate-delivered`) : **réservée au coordinateur et à l'adjoint** (mandat user 2026-09-07, #15069) — une lane worker qui en rencontre une poste `[INFO] candidate-delivered` avec sa preuve et rend la main (mécanique complète du label : section suivante).

## Filtre `candidate-delivered` (#10466) — mécanique du label

Déporté depuis la règle (tranche l.3 de #11554, 2026-11-13) ; la règle garde l'interdiction worker (« ne pas re-piocher sans vérification firsthand ») et le pointeur.

Le label est posé par le **workflow advisory** : une PR mergée qui référence l'issue, suivie d'un **silence post-merge** (aucun commentaire après le merge), EPICs exclus. Il **signale sans fermer** — GitHub ne ferme pas une issue référencée en `See #N` même quand la résolution est complète. Le triage final (fermer ou rouvrir le grain) appartient à ai-01 en lecture body (G.9) ; une lane worker qui en rencontre une poste `[INFO] candidate-delivered` avec sa preuve et rend la main (mandat user 2026-09-07, #15069).

## Umbrella #11900 — récits mesurés et sémantique complète de l'organe

Déporté depuis la règle (tranche #15204, 2026-10-06 ; source : lignes 36, 40, 54-58 de `.claude/rules/proactive-coordination.md` avant déport ; complété le 2026-10-30 par la ligne 3 de la phase 3 de #11554 : les trois surfaces, « ce que l'organe ne dit pas » et la réparation d'un body périmé ont suivi). La règle garde la prescription HARD et la commande de l'organe ; les trois surfaces y restent nommées.

**Deux récits fondateurs.** (a) Deux tirages consécutifs ont remonté deux EPICs entièrement actionnables dont le paragraphe bloquant avait survécu à sa propre résolution (PR déjà mergée ; décision déjà prise par le user le jour même). (b) #2874 et #7357 : les deux conditions bloquantes étaient levées depuis **68 j et 31 j** (tableau complet : [picker-delaisse-detail.md](picker-delaisse-detail.md)).

**Trois surfaces mentent vite, et deux sont décidables mécaniquement** (déportées de la règle, où elles restent nommées sans leur développement) :

1. **un numéro de contenu** (`#N`) → l'organe résout son type et son état. Une EPIC dont **tous** les enfants cités sont CLOSED n'a plus rien à piocher : le picker a offert un **conteneur**, pas un grain ;
2. **un chemin de fichier** → vérifié contre l'arbre de travail (`find`, **jamais** `ls` : un `ls` sur un chemin périmé rend vide, et « rien trouvé » y est indiscernable de « pas regardé ») ;
3. **une demande de décision** → **non automatisable** : `gh issue view N --json comments`, la réponse est souvent le premier commentaire.

Commande de l'organe (ligne d'origine, **verbatim**, indentation comprise) :

```bash
python scripts/ci/check_umbrella_freshness.py <N> [<N>...]   # exit 1 = SATURATED, ne pas piocher ici
```

**Sémantique complète de `check_umbrella_freshness.py`.** `SATURATED` (tous les enfants cités sont fermés) est le **seul** verdict qui prend la sortie **1** — c'est la seule lecture non ambiguë. Un chemin cité introuvable sort en **avertissement**, jamais en rouge : il a pu légitimement déménager. `UNRESOLVED` (aucun enfant cité) reste **advisory** et renvoie à la surface 3 (la demande de décision, non automatisable).

**Résiduel `INTRINSIC` sous `FRESH` (mesure du 2026-09-15).** Les 8 `sorry` distincts de `knot_lean`, que #1453 désigne comme « le grain DEEP de cet EPIC », portent chacun, dans le fichier, l'annotation qui les déclare hors d'atteinte (`decades` away / *not in Mathlib*). Une EPIC `FRESH` peut n'avoir que du résiduel de ce type : la lecture du contenu reste due au-delà du verdict de l'organe.

**Réparation d'un body périmé** (protocole déporté de la règle, qui le garde en une phrase) : préfixer d'un bloc `> Etat mesure au <date>` (« ce que le body dit » / « ce qui est mesuré », préconditions et leur état, ce qu'une lane peut faire), **conserver l'historique intact en dessous**, écrire la **portée** de ce qui n'a pas été vérifié. Jamais de réécriture en place : le lecteur suivant doit voir ce qui a changé.

## L721 — stale-tracker guard (leçon complète)

Avant **tout** claim de « 0 PR / saturated / idle » : la requête DOIT interroger le **tag de lane** (la même clé que `pick_idle_grain.py` lit), **PAS** `--author <self>`. Forme canonique (variable shell, robuste Git Bash / PowerShell / CMD) :

```bash
LANE="<machine:workspace>"  # ex. myia-po-2026:CoursIA
gh pr list --state open --limit 100 --json number,title,body \
  --jq ".[]|select(.body|test(\"lane $LANE\"))|\"#\(.number) \(.title)\""
```

**Pourquoi pas `--author <self>`** (#13870) : les workers poussent sous le compte `jsboige` partagé, pas sous leur nom de lane — `--author myia-po-2026` rend **0** alors que la lane porte 25 PRs ouvertes (mesure 2026-09-01, 59 PRs pool). Quatre lanes sur cinq voient `0` de leur propre travail avec la requête naïve, et une lane a escaladé `[URGENT] HIGH` (`msg-20260831T181622-9fucbh`) en croyant n'avoir rien livré alors qu'elle portait 12 PRs — exactement l'état terminal faux-négatif que ce garde devait prévenir.

**Contrôle positif obligatoire** : la requête corrigée se valide par ses **faux négatifs symétriques** — une lane connue pour avoir N PRs doit en rendre N, pas par le fait qu'elle rende un nombre. Mesure de référence du 2026-09-01 : `myia-po-2026:CoursIA` → 25, `myia-po-2024:CoursIA` → 11, `myia-ai-01:CoursIA` → 9, `myia-po-2027:CoursIA` → 5, `myia-po-2023:CoursIA` → 3 — toutes non-nulles (la mesure 2026-08-31 de l'issue #13870 incluait `myia-po-2025` à 1 PR qui a depuis été mergée).

**Repli** : si une PR ne porte **pas** le tag `Grain:` lisible, elle reste invisible aux deux requêtes (tag + author) ; c'est l'angle mort partagé avec `GRAIN-ORPHANS-SWEEP` (#13086). Traiter par le sweep dédié, **pas** en relâchant la requête ici.

## L1356 — preflight de claim, recette complète

L898 vérifie ce qui est **ouvert** ; une PR **MERGÉE** qui a livré l'issue en rider (référence à un autre numéro, pas de `Closes #N`) est invisible à ce filtre, et l'issue reste OPEN sans PR liée — **« OPEN + zéro PR liée » n'est PAS une preuve de fraîcheur** (incidents #13562/#13608, corroboré po-2025 sur #12794).

Avant tout `[CLAIMED]` :

1. `gh search prs "<N>"` (ou `gh pr list --state all --search "<N>"`) — une PR merged sur le sujet = grain livré.
2. `ls -d <repo-worktrees>/*<motif>*` — un **worktree orphelin** nommé pour l'issue signale une session antérieure : la compaction efface le souvenir du travail, pas le disque ; inspecter sa branche (`git log -1`) avant de créer quoi que ce soit.

Si livré : poster un commentaire `[INFO] candidate-delivered` avec preuve (commit + tests) pour fermeture par le coordinateur — **ne pas réimplémenter, ne pas closer soi-même**.

Cas fondateur du point 1 : le doublon mergé #8835/#8836 (po-2024, 2026-07-29) — deux écarts au triple-check (recherche `--state open` au lieu de `all` ; recherche par mots-clés du titre au lieu du **numéro d'issue**) ont laissé passer un correctif déjà mergé 30 min plus tôt. La recherche se fait par **numéro d'issue**, en `--state all`.

## L740 — CronList 7-day verify (leçon complète)

Déporté depuis la règle (tranche #15204 du 2026-11-30 ; source : ligne 77 de `.claude/rules/proactive-coordination.md` avant déport). La règle garde le marqueur et la commande ; l'échéance et la conséquence en sont ici.

Les crons `CronCreate` sont **session-only** : ils expirent **au bout de 7 jours**. Un cron expiré ne lève aucune erreur — la lane ne poste plus de rapport, son dashboard se tait, et rien ne signale que la cadence s'est arrêtée. C'est un **idle silencieux**, la pire des fins de cycle, parce qu'elle passe pour une absence de travail.

**Le geste** : avant de poster `[DONE]`, appeler `CronList` et **ré-armer** le cron de la lane (même expression, même seat). Un cron n'est jamais recréé par une tâche planifiée Windows qui relancerait `claude` sur la même lane : les deux tireurs font le même cycle et la lane tourne en double (escalade CoursIA-2, 07/10).

**Ce qui rend la vérification possible** : la session publie l'ID de son cron sur son dashboard ; un doublon se supprime dans la session qui le porte. Une session qui n'a pas d'ID de cron à montrer n'a pas de cadence — elle est muette par construction.

Mécanisme d'armement, de ré-armement et de split-brain : `~/.claude/CLAUDE.md` § « Multi-machine Ping-Pong — Re-arm » et § « Split-brain — un cron double dans la même instance ».

## L898 — collision guard : avant d'écrire, pas avant de pousser (leçon complète)

Déporté depuis la règle (tranche #15204 du 2026-11-30 ; source : ligne 78 de `.claude/rules/proactive-coordination.md` avant déport). La règle garde la recette en une ligne ; le pourquoi et les variantes sont ici.

**Le geste**, avant tout `[CLAIMED]`, steer, édition ou push :

```bash
git worktree list
gh pr list --search head:<branche>
gh pr list --search "<mots-clés>" --state open --json files
```

**Pourquoi avant d'écrire, et pas avant de pousser.** Le push est le moment où le dommage est fait : la branche existe déjà, la divergence est déjà écrite. Relire `main` ne remplace pas ce check — `main` montre le **fusionné**, pas l'**ouvert** ; une branche distante `jsboige/*` peut porter le travail en cours d'une autre lane, et son titre ne dit pas qui la porte.

**Les quatre ancres** du scan d'orphelines (règle `git-workflow.md` § « Orphan-branch scan (L576 ★★) ») : intégration upstream (`git merge-base --is-ancestor`), PRs de la racine (`gh api …/commits/<sha>/pulls`), PR par branche (`gh api "…/pulls?state=all&head=jsboige:<branche>"`), identité de contenu (`git log origin/main --grep "<sujet>"`). Une PR squash-mergée n'est jamais ancêtre de `main` : le scan par ancêtre seul produit un faux négatif.

**Coût et conséquence de l'omission** : ~10 s de commandes, contre un travail dupliqué **et** une rétractation publique — deux fois le même correctif, deux PRs concurrentes sur le même chemin.

## Réparer son propre rouge — historique et mesures (R5, mandat 2026-08-22)

Le picker a longtemps rendu « REFUS DE TIRAGE » + **sortie 2, aucun candidat** quand la lane portait une PR bloquée >24 h : le fond était le même (la reprise passe d'abord), la forme disait *l'outil n'a rien pour toi*. La forme actuelle — **sortie 0, le grain rendu *est* la reprise** — date de ce mandat.

Pourquoi la reprise est assignée et pas négociable : **une PR rouge ne peut être réparée que par sa lane** — le coordinateur ne peut ni rebaser, ni corriger, ni lever un `CHANGES_REQUESTED` à sa place. Une lane à forte cadence accumule les PRs plus vite, déclenche `count`/`nits` plus tôt, et recevait donc l'ancien refus à **chaque** cycle — le boost causait le drain (incident lanes 2 sous crédit MiniMax, 2026-08-30).

La mesure qui a fondé le mandat (2026-08-22) : débit de merge sain — 65 mergées dans la journée — et pourtant **16 PRs bloquées de plus de 24 h réparties sur 7 lanes**, une au moins par lane. Les PRs du jour mergent vite pendant que les vieilles s'accumulent : c'est le résidu que seule la reprise par la lane absorbe.

### Les quatre causes de « à reprendre en première action » (déportées de la règle, tranche 3 de #11554, 2026-11-19 ; source : lignes 51-52 à la base `243c178019`)

Ce qui compte comme à reprendre est ce qui **empêche vraiment le merge** — exactement quatre causes :

1. un check **requis** en échec — le champ GraphQL `isRequired` fait foi, **pas un motif de nom** ;
2. un conflit avec `main` ;
3. un `CHANGES_REQUESTED` non levé ;
4. un **point de review non levé** — **en tête des trois autres**.

Pourquoi la quatrième domine : aveugles aux trois surfaces de `CLAUDE.md` §B.0 (nits du user en issue comments, préfixes de verdict dans les bodies de review, threads inline `isResolved`), une PR peut être verte, sans conflit, sans `CHANGES_REQUESTED` — et rester non mergeable. Le picker délègue cette détection à `check_unaddressed_nits.analyse`, **le même organe que le merge-gate**.

Nuances qui bornent la file, verbatim de la règle d'origine : « une telle PR **sort du champ de la lane jusqu'à ce qu'un geste de lane redevienne possible** » ; la proposition de reprise revient à chaque cycle et **n'interdit jamais le grain suivant**.

**Ce qui sort du champ de vision de la lane** (déporté de la règle, tranche #15204 du 2026-11-30) : les attentes externes — `CI`, `DWELL`, re-review, merge ou dépendance — appartiennent à la **candidate**, qui attend seule. Une lane n'a pas à les surveiller ; elle a à produire son grain.

**Un advisory rouge n'est pas un rouge** (même tranche) : `mergeStateStatus: BLOCKED` vaut **attente de review**, non levable par la lane. Seules les quatre causes ci-dessus relèvent de la reprise.

**Un REPAIR compte comme grain, jamais comme plancher** (même tranche) : le plancher exige ≥1 DEEP de CONTENU ; une PR réparée est au mieux MED et garde son tag `Grain:` d'origine ([variation-protocol.md](../../.claude/rules/variation-protocol.md) § « Grain REPAIR »).

## Veine plafonnée — historique et anti-pattern (R8, #11343 tranche 2)

Avant que le tirage ne devienne systématique (R5), le plafond de veine portait une « condition d'appel » du picker. Depuis, il ne reste de lui que l'**interdit ciblé** : la PR suivante de la lane ne peut pas re-claimer l'umbrella qui vient de saturer (`vein_cap=2` PRs citant la même umbrella par jour de lane), quel que soit ce que le tirage propose — la commande `picker_command` exposée par `variation_light_cap.py` sert à écarter l'umbrella saturée.

L'amendement ai-01 du 2026-08-16T22:53Z (verbatim : « on ne jette pas du travail écrit ») borne l'interdit : **le plafond ne bloque jamais la tranche en cours**, seulement la PR suivante.

Anti-pattern fondateur : continuer à claimer `#11224`/`#11271` après la 3ᵉ tranche sans passer par le picker = monoculture auto-référence, le défaut structurel que la veine-mesure a justement rendu visible.

## § Levier B — rationales, mesures et incidents déportés de `.claude/rules/proactive-coordination.md`

Tranche 1 du slimming du harnais (#15204, parent #12051) : le détail déplacé ici est **mot pour mot** celui qui figurait dans la règle auto-chargée. La règle conserve ses obligations, interdictions, seuils, marqueurs et commandes d'organe ; ce qui part ici est la **justification**, la **mesure** et le **récit d'incident**. Les numéros de ligne cités renvoient à la version de base de la règle (`36c27857ad109`), avant déplacement.

### Traçabilité — chaque bloc déplacé, sa ligne d'origine et sa cible

| Ligne d'origine (base `36c27857ad109`) | Bloc déplacé | Porté par |
|---|---|---|
| L26 | troncature à 30 résultats : le scan manuel est aveugle | § « L26 » ci-dessous (et § « Picker — pondération, graine, mesures ») |
| L32 | pourquoi la consolidation revient en tête du tapis | § « L32 » ci-dessous |
| L36 | pourquoi le body d'une umbrella se confronte au réel | § « L36 » ci-dessous (et § « Umbrella #11900 ») |
| L44 | ce que mesure l'organe `check_umbrella_freshness.py` | § « L44 » ci-dessous (et § « Umbrella #11900 ») |
| L60 | pourquoi l'autorité est un test de résultat | § « L60 » ci-dessous (et § « Vocabulaire d'idle-honnête ») |
| L76 | pourquoi le collision guard passe avant d'écrire | § « L76 » ci-dessous |

### Traçabilité — tranche 3 du compactage (#11554, 2026-11-19, lane `myia-po-2028:CoursIA`)

Déporté depuis la règle à la base `243c178019` — chaque bloc déplacé, sa ligne d'origine et sa cible :

| Ligne d'origine (base `243c178019`) | Bloc déplacé | Porté par |
|---|---|---|
| L34 | cadence des visites de l'urne umbrella (second sous-grain, hebdo hors consolidation) + mandat daté de l'urne delivered | § « Tapis et urnes » ci-dessus |
| L38 | énumération des trois organes du geste umbrella + la forme du bloc de réparation de body | [verify-before-claiming.md](../../.claude/rules/verify-before-claiming.md) règle 5 et § « Umbrella #11900 » ci-dessus (déjà porteurs) |
| L51 | développement des quatre causes (`isRequired`, sortie du champ de lane) | § « Les quatre causes » sous « Réparer son propre rouge » ci-dessus |
| L52 | aveuglement aux trois surfaces §B.0 + délégation à l'organe merge-gate | § « Les quatre causes » sous « Réparer son propre rouge » ci-dessus |
| L66 | parenthèse du mécanisme never-empty (redondante avec la ligne 28 de la même règle) | ligne 28 de la règle (non déplacée — retrait d'une redondance interne) |

### L26 — pourquoi le pool se tire au lieu de se scanner

La troncature à **30 résultats** de `gh issue list` rend le scan manuel structurellement aveugle — elle demande un organe, pas plus de vigilance.

### L32 — pourquoi la consolidation revient en tête du tapis

Les issues de consolidation reviennent en tête plusieurs fois par semaine (mandat user 2026-10-25, issue #22500 ; organes mergés #22504).

### L36 — pourquoi le body d'une umbrella se confronte au réel

Un body est daté de sa **rédaction**, jamais de sa lecture — **plus le picker fait son travail, plus il remonte d'impasses apparentes**, dont le paragraphe bloquant a survécu à sa propre résolution. Conclure « bloquée sur autrui » sans mesurer, c'est reposer un grain disponible et croire le pool saturé — l'inverse exact de l'intention de la règle 5.

### L44 — ce que mesure l'organe `check_umbrella_freshness.py`

L'organe mesure la vacuité du **conteneur**, pas la viabilité du **grain** — une EPIC `FRESH` peut n'avoir que du résiduel `INTRINSIC`.

### L60 — pourquoi l'autorité est un test de résultat

Les workers ont contourné 1-6 en inventant un **vocabulaire d'idle-honnête** qui *sonne* comme du travail. Parce qu'un nouveau synonyme est toujours inventable, l'autorité n'est **pas une liste de mots** mais un **test de résultat**. Les labels bannis sont dans la section « Vocabulaire d'idle-honnête — les labels bannis (R7, mandat user 2026-07-19) » ci-dessus.

### L76 — pourquoi le collision guard passe avant d'écrire

Relire `main` ne remplace pas ce check (`main` ne montre pas l'*ouvert*). Coût ~10 s ; omission = travail dupliqué + rétractation publique.

### Traçabilité — tranche 4 du compactage (#15204, 2026-11-30, lane `myia-po-2026:CoursIA-3`)

Déporté depuis la règle à la base `221ca289235b` — chaque bloc déplacé, sa ligne d'origine et sa cible. La règle conserve ses obligations, interdictions, seuils, marqueurs et commandes d'organe ; ce qui part ici est la justification, la mesure et le récit.

| Ligne d'origine (base `221ca289235b`) | Bloc déplacé | Porté par | Phrase-témoin (`git grep`) |
|---|---|---|---|
| L5 | mention « leçons L721/L1356 complètes » → complétée en « L721/L740/L898/L1356 complètes » (les quatre leçons sont portées par le détail) | en-tête de la règle | — |
| L13 | « (attestation tierce seule = grain le moins cher) » et « elle ne le choisit pas » | § « Ordre de session » (déjà porteur) | `grain le moins cher` |
| L17 | « plutôt que poster un commentaire qui coûte une session entière à son porteur » et « (un commit muet sur la branche d'autrui est indiscernable d'un détournement) » | § « L17 » ci-dessous | `coûte une session entière à son porteur` |
| L19 | « et enchaîne autant de PRs que la fenêtre le permet (débit nominal ~2 PR/h) » | § « L19 » ci-dessous | `débit nominal ~2 PR/h` |
| L26 | « (`See #N` même en résolution complète → GitHub ne ferme pas) » et la mécanique de pose / le triage G.9 | § « Filtre `candidate-delivered` » (déjà porteur) | `GitHub ne ferme pas une issue référencée` |
| L28 | « Un steering nommé du coordinateur est un grain de plus dans la main de la lane… on ne constate pas son absence » | § « Vocabulaire d'idle-honnête » (déjà porteur) | `absence ne se constate pas` |
| L34 | « ; cadence des visites : » — le pointeur est renommé « cadences et mandats » | § « Tapis et urnes » (déjà porteur) | `cadence des visites de l'urne umbrella` |
| L48 | « (sortie 0 — le grain rendu *est* la reprise) » et « les attentes externes (CI, DWELL, re-review, merge ou dépendance) sortent du champ de vision de la lane » | § « Réparer son propre rouge » (déjà porteur) et § « Les quatre causes » | `sortent du champ de vision de la lane` |
| L50 | « il compte comme grain, jamais comme plancher » | § « Réparer son propre rouge » (ajouté ci-dessus) | `compte comme grain, jamais comme plancher` |
| L51 | « (développement, `isRequired` et nuances `BLOCKED`/advisory) » et « Un advisory rouge n'est pas un rouge ; `mergeStateStatus: BLOCKED` vaut attente de review » | § « Les quatre causes » (déjà porteur) et § « Réparer son propre rouge » (ajouté ci-dessus) | `Un advisory rouge n'est pas un rouge` |
| L57 | « et pose l'auto-alimentation comme principe, pas comme rattrapage du coordinateur » | § « L57 » ci-dessous | `auto-alimentation comme principe` |
| L64 | énumération « un scan forensic qui trouve 0 défaut, une `candidate-delivered`, une édition de body seule, un HOLD ou une attente mécanique » | § « Vocabulaire d'idle-honnête » (ajouté ci-dessus) | `un scan forensic qui trouve 0 défaut` |
| L66 | « (seules deux vraies barrières : GPU-only, vision-only) » et le mécanisme never-empty | § « Vocabulaire d'idle-honnête » (déjà porteur) | `vision-only` |
| L68 | « c'est la PR suivante qui est contrainte » | § « Veine plafonnée » (déjà porteur) | `seulement la PR suivante` |
| L70 | les trois formulations bannies comme statut de cycle | § « Vocabulaire d'idle-honnête » (ajouté ci-dessus) | `j'attends la re-review` |
| L77 | leçon **L740** complète | § « L740 — CronList 7-day verify » ci-dessus | `CronList` |
| L78 | leçon **L898** complète (recette étendue, quatre ancres) | § « L898 — collision guard » ci-dessus | `collision guard` |
| L91 | « Le pointeur vers le détail (backlog 8 sources, leçons complètes, picker, veine) vit en tête de fichier. » | en-tête de la règle (L5 porte le même pointeur) — doublon interne, rien n'est perdu | — |

### L17 — pourquoi un script sur la branche remplace un aller-retour de commentaire

Un commentaire coûte une session entière à son porteur : il faut le lire, décider, répondre, re-lancer. Un script exécuté sur la branche produit le **diff**, que le porteur n'a plus qu'à lire. D'où l'interdiction de lire le diff sur l'autrui — **un commit muet sur la branche d'autrui est indiscernable d'un détournement** : le commentaire ou le dossier qui accompagne le geste nomme le script **et** le commit, faute de quoi le vérificateur ne peut pas distinguer le travail rendu d'une prise de contrôle.

### L19 — le débit nominal du plancher

Le plancher R1 suppose une cadence réelle : **débit nominal ~2 PR/h** quand la fenêtre le permet. C'est une mesure de calibrage, pas un quota : elle dit ce qu'« enchaîne autant de PRs que la fenêtre le permet » vaut en pratique, et sert de repère pour distinguer une session productive d'une session qui s'étire.

### L57 — l'auto-alimentation comme principe

La règle 6 interdit la monotonie et **pose l'auto-alimentation comme principe, pas comme rattrapage du coordinateur** : une lane ne se tarit pas en attendant un dispatch, elle tire. Le coordinateur reste le **mergeur** et l'arbitre, jamais le distributeur de grains (§ « Incident fondateur R5/R7 »).

<!-- ============================================================ -->
<!-- slim-29600-sk-5e : corps depose verbatim du skill `proactive-coordination` -->
<!-- ============================================================ -->

### slim-29600-sk-5e — `proactive-coordination` : corps d'origine (verbatim)

Tranche 5e de #29600 (15/12/2026, lane `myia-ai-01:CoursIA-2`). Le skill est charge a
chaque cycle de son role ; la tranche 5e en depose le detail ici et ne garde en tete
que la **couche decision**. Les blocs ci-dessous sont la copie **verbatim** des
passages du `.claude/skills/proactive-coordination/SKILL.md` de base (`HEAD`) qui ne sont plus dans le skill allege :
aucune ligne n'y est reecrite, aucune prescription n'y est modifiee.

Preuve de non-perte : `python .claude/skills/proactive-coordination/check_slim_preservation.py`
(exit 1 si une ligne du skill de base n'existe plus, ni dans le skill allege ni ici).

````markdown

# Coordination proactive — plusieurs grains/wakeup plancher + pool global + never-idle

**Détail (backlog 8 sources, cadence, anti-patterns, incidents, leçons L721/L740/L898/L1356 complètes, picker, veine)** : [docs/reference/proactive-coordination-detail.md](../../../docs/reference/proactive-coordination-detail.md).
**Provenance** : fragments déportés = lignes de la base `36c27857ad109` — [détail §Levier B](../../../docs/reference/proactive-coordination-detail.md).

## Règles HARD

0. **Avant de TIRER un grain neuf : faire avancer tout ce qui peut avancer (HARD, mandat user 2026-09-19).** L'ordre de session est ferme — **(a)** toutes tes PRs ouvertes qui peuvent bouger : réserve à lever, nit à traiter, rebase, dossier `[ADJOINT PREFLIGHT]` à refabriquer, check rouge à réparer ; **(b)** ensuite seulement le tirage du picker. Cette règle **conditionne** le tirage, elle ne le remplace pas ([détail, §Ordre de session](../../../docs/reference/proactive-coordination-detail.md)).
   **Trier par COÛT DE DOSSIER, pas par ancienneté seule** : CLEAN-sans-review avant BLOCKED (diagnostic) ; l'ancienneté ordonne **à l'intérieur** de chaque sous-ensemble ([détail, §Ordre de session](../../../docs/reference/proactive-coordination-detail.md)).
   **N PRs portant la MÊME classe de défaut = une cause, pas N grains.** Traiter la cause une fois plutôt que d'ouvrir N allers-retours.
   **Un script exécuté sur la branche remplace plusieurs allers-retours de commentaires.** Défaut **mécanique** (fixer canonique existant, geste déterministe, diff vérifiable) → l'exécuter sur la branche de la PR. Quatre bornes, toutes requises : PR à **lane unique** (un `[CLAIMED]` vivant d'une autre lane renvoie au commentaire, cf [lane-claim-protocol.md](../../rules/lane-claim-protocol.md)) · le commentaire ou le dossier **nomme le script et le commit** · ça **ne lève aucune réserve de tiers** (B.0 : une phrase lève, pas un SHA) · cellule source de notebook touchée → **la re-exécution redevient due** (C.2).
1. **≥2 grains livrés entre 2 wakeups, dont ≥1 DEEP portant un genre de CONTENU = PLANCHER, jamais plafond.** Une PR livrée ne **clôt pas** la session : re-pioche **immédiatement**. S'arrêter après 1 PR alors qu'il reste du temps **et** 60+ issues ouvertes = **sous-régime**, pas « cycle terminé ». Le plancher est **pluriel et durci** (mandat user 2026-09-12) : un cycle dont le plat principal est MED ou META **n'a pas de plancher tenu**, même avec plusieurs PR livrées ([détail, §Plancher durci](../../../docs/reference/proactive-coordination-detail.md) ; G-VAR-1 : [variation-protocol.md](../../rules/variation-protocol.md)).
2. **2 tracks en flight minimum** : une **track principale** (mission dispatchée, sinon la tête du tapis) + une **side-track autonome** que le worker avance **même si le coordinateur s'absente 1-2 jours**.
3. **Side-tracks → sous-agents spécialistes async (HARD).** Quand un specialist `.claude/agents/` couvre la side-track, la déléguer en **`run_in_background: true`** pendant que le worker interactif tient la main track. Roster : [docs/reference/subagents-reference.md](../../../docs/reference/subagents-reference.md).
4. **Backlog pickup au wakeup vide (HARD).** Sans nouveau feedback / directive / tâche : **ne pas s'arrêter** — piocher dans le backlog et produire la PR du cycle.
5. **Pool = TOUT l'ouvert, cross-lane, jamais siloté (HARD).** Cette règle **domine 1-4** : le backlog n'est PAS ta « famille » ni ta « lane », c'est **`gh issue list --state open` en entier**. Ta lane (`machine × workspace`) est une étiquette de **reporting**, PAS une frontière de travail. Tu **NE demandes PAS un grain au coordinateur** : tu **tires** (ci-dessous), prends **n'importe quelle issue techniquement exécutable** (autre famille, autre langage, autre lane — **rien n'est « le turf d'un autre »**), poses `[CLAIMED] <#N> — <machine:workspace> <ts>` (anti-double-claim), livres. **Conclure « rien à faire » alors que `gh issue list` renvoie >0 = échec de méthode.** Sur-te-spécialiser = te starver toi-même.
**Filtre `candidate-delivered` (#10466)** : une part du pool est du travail **déjà livré mais non fermé** ; le label advisory **signale sans fermer**. Ne pas re-piocher une issue ainsi labellisée sans vérification firsthand ([détail, §Filtre candidate-delivered](../../../docs/reference/proactive-coordination-detail.md)).
**Le pool ne se scanne plus à la main — il se TIRE, et le tirage est le PREMIER GESTE DE CHAQUE CYCLE (HARD, mandats user 2026-08-14 et 2026-08-20).** Le pool se tire avec un organe, pas à la main ([détail, §Picker](../../../docs/reference/proactive-coordination-detail.md)). Un steering nommé du coordinateur **s'ajoute** au tirage, jamais une condition de départ ([détail, §Vocabulaire](../../../docs/reference/proactive-coordination-detail.md)). Son équilibrage entre familles et genres reste dû au coordinateur (§4 de [variation-protocol.md](../../rules/variation-protocol.md)).
**Le tapis rapide** (#22983, mandat user 2026-11-13) se tire en une liste de grains de familles distinctes, servie en entier, puis re-tirée aussitôt, plus large (`--grains 30`), quand chaque candidat est servi ou écarté pour une barrière réelle ; règles et poids : [tapis-rapide.md](../../../docs/reference/tapis-rapide.md). Le tapis lourd `pick_idle_grain.py --belt` n'est plus qu'un diagnostic (#26926). Les urnes restent un **filtre** : **grain** (issue unitaire → la livrer) · **umbrella** (un EPIC → **piocher un sous-grain ouvert ou en créer un seul par visite, jamais claimer l'EPIC entier**) · **delivered** (une `candidate-delivered` → **réservée au coordinateur et à l'adjoint** #15069 : la lane worker poste `[INFO] candidate-delivered` avec sa preuve et rend la main) — cadences et mandats : [détail, §Tapis et urnes](../../../docs/reference/proactive-coordination-detail.md). Le tirage pondéré historique ne sert qu'au diagnostic ([détail, §Picker](../../../docs/reference/proactive-coordination-detail.md)).
**Le tapis ordonne, l'agent ne re-trie pas.** Il prend les candidats dans l'ordre et pose son `[CLAIMED]` (`check_lane_claim.py` avant d'**éditer**, cf [lane-claim-protocol.md](../../rules/lane-claim-protocol.md)) ; un candidat sauté l'est pour une barrière réelle (GPU-only, vision-only, second LIGHT du même genre d'affilée selon G-VAR-3 de [variation-protocol.md](../../rules/variation-protocol.md)), dite dans le rapport de cycle. Les exclusions factuelles (`--exclude-issue`, labels, `--urns`) restent au diagnostic. **Aucun résultat vide filtré ne justifie un `[ASK coordinator]` ni un statut idle.**
**Sur un tirage d'urne `umbrella`, confronter le body au réel AVANT de juger l'actionnabilité (HARD, #11900).** Le **geste** obligatoire et ses trois organes sont portés par [verify-before-claiming.md](../../rules/verify-before-claiming.md) règle 5, auto-chargée ; les **trois surfaces** qui mentent vite (numéro de contenu, chemin de fichier, demande de décision), la **réparation d'un body périmé** et les récits mesurés : [détail, §Umbrella #11900](../../../docs/reference/proactive-coordination-detail.md) et [picker-delaisse-detail.md](../../../docs/reference/picker-delaisse-detail.md).
**Organe** (la règle ne tient pas par la vigilance) :
Seul `SATURATED` (tous les enfants cités fermés) prend la sortie **1** ; chemin introuvable = avertissement, `UNRESOLVED` = advisory. La lecture du contenu reste due même quand l'urne est `FRESH` (résiduel `INTRINSIC` possible ; sémantique complète : [détail, §Umbrella #11900](../../../docs/reference/proactive-coordination-detail.md)).
**Reparer son propre rouge, dans le meme cycle que la production (HARD, mandat user 2026-08-22 ; l'ordre retire le 2026-09-12).** Le picker rend la reprise (sortie **0**) tant que la lane porte une PR **bloquee et ouverte depuis plus de 24 h** ; il nomme la liste, la cause et le geste. Ce n'est **pas** un prealable a produire : au debut de chaque session, la lane inventorie **toutes** ses PRs portant nits, reserves, `CHANGES_REQUESTED` ou threads inline non resolus, puis traite sequentiellement **tous** les points reparables qui la concernent — jamais un seul nit ou une seule PR. Chaque remarque recoit une correction reelle si necessaire et une reponse ecrite qui la nomme. La file reparable ne precede pas le tirage : la lane tire son grain DEEP de contenu dans le **meme** cycle, sequentiellement, tant que la fenetre reste ouverte ([détail, §Réparer](../../../docs/reference/proactive-coordination-detail.md)).
- **Une PR reparee et mergee compte dans le plancher R1** sans le tenir seule : un REPAIR est au mieux MED et garde son tag `Grain:` d'origine ([variation-protocol.md](../../rules/variation-protocol.md), §Grain REPAIR). Une PR corrigee mais encore en attente externe ne compte pas encore : la lane continue a produire.
- **Ce qui compte comme a reprendre en premiere action** est ce qui **empeche vraiment le merge**, en **quatre** causes : un check **requis** en echec, un conflit avec `main`, un `CHANGES_REQUESTED` non leve, et — **en tete** — un **point de review non leve** ([détail, §Réparer](../../../docs/reference/proactive-coordination-detail.md)). Il est propose a chaque cycle et n'interdit jamais le grain suivant.
- **Les points de review passent en premier** : une PR peut être verte, sans conflit, sans `CHANGES_REQUESTED` — et rester non mergeable (trois surfaces de [§B.0](../../../CLAUDE.md)). Ce qui lève une remarque est **une phrase, pas un SHA** — l'organe (`check_unaddressed_nits.analyse`) est **le même que le merge-gate**.
- **Organe injoignable ≠ ardoise propre** : quand la lecture des points échoue, le picker tire quand même mais le **dit** — vérifier à la main (`python scripts/check_unaddressed_nits.py <N>`) avant de produire.
- **Rouge non réparable par cette lane** (garde cassée sur `main`, dépendance d'une autre PR) : l'**écrire en commentaire sur la PR**, puis `--ignore-red`. L'échappatoire se justifie par écrit, elle ne se prend pas en silence.
- **Portée écrite** : une PR sans tag `Grain:` lisible n'est imputable à aucune lane et reste invisible à ce garde. Son tag manquant est lui-même le défaut à corriger — c'est au coordinateur de les reprendre.
6. **Variété obligatoire — le tarissement est structurellement interdit (HARD).** Les règles 1-5 interdisent l'idle ; celle-ci interdit la **monotonie** : le worker pioche **de lui-même**, **varié**, même si le coordinateur est absent plusieurs cycles.
   - **Substance en plat principal** : chaque cycle, viser un grain de fond (preuve Lean, backtest/training, série notebook, moteur SOTA, sécu/infra).
   - **Nettoyage/doc = à-côté plafonné** (budget G-VAR-2, cf [variation-protocol.md](../../rules/variation-protocol.md)) : nécessaire, jamais le plat unique. Une journée entière sur un seul registre monotone = sous-régime à corriger **de soi-même**.
   - **Rotation genres ET familles** : alterner Lean / .NET / Python / QC / GenAI / docs ; le pool global rend la variété toujours accessible ; ne jamais tunneliser un mono-thème.
7. **Never-idle ancré — le « forensic-floor » n'est PAS un livrable (HARD).** L'autorité n'est **pas une liste de mots** mais un **test de résultat** :
   > **Test de fin de cycle.** Ai-je, ce cycle, sorti un grain de **substance** du pool global et l'ai-je transformé en PR (ou fait avancer un livrable multi-cycle) ? **Si non, et que `gh issue list` renvoie >0** — *quel que soit le label* que je m'apprête à poster — **c'est un échec de méthode, pas un cycle honnête.** ([détail, §Vocabulaire](../../../docs/reference/proactive-coordination-detail.md) : ce qui n'est **pas** un livrable.)
   **Trois évasions mortes** — « pas ma famille », « tout ce qui reste est gated », « les micro-fixes suffisent » — et le **mécanisme never-empty** : [détail, §Vocabulaire](../../../docs/reference/proactive-coordination-detail.md).
8. **Veine plafonnée = interdit ciblé (HARD, #11343 tranche 2 ; amendé 2026-08-20).** Au-delà de `vein_cap=2` PRs citant la même umbrella dans la journée de la lane, la **PR suivante** DOIT appeler le picker avec la commande exposée par `variation_light_cap.py --check-pr N --genre-signals` (`picker_command` du JSON) pour **écarter l'umbrella saturée**. **Le plafond ne bloque PAS la tranche en cours** : c'est la PR suivante qui est contrainte. Historique et amendement ai-01 : [détail, §Veine plafonnée](../../../docs/reference/proactive-coordination-detail.md).
9. **L'absence d'instruction n'est pas un etat (HARD, mandat user 2026-09-12).** Aucun geste du coordinateur — steer, review, capture, arbitrage, merge, reponse a un DM — n'est un **prealable** a produire. Une lane qui n'a rien recu **tire**, et c'est son regime normal, pas un mode degrade. Trois formulations bannies comme statut de cycle : « j'attends la re-review », « j'attends le merge », « j'attends la decision » ([détail, §Vocabulaire](../../../docs/reference/proactive-coordination-detail.md)). Ce qui attend, c'est la **candidate** ; la lane, elle, est deja sur le grain suivant.
   **Ce que le coordinateur ne peut pas te demander** : un message de sa part qui te suspend sans te dire quoi faire à la place est un **defaut de sa part, pas une consigne** — tu le signales en une ligne et tu tires. Lui non plus n'a pas le droit de l'ecrire ([coordinator-discipline.md](../../rules/coordinator-discipline.md) R0).

## Leçons ancrées (checks pré-`[DONE]` — texte complet dans le détail)

- **L721 ★ — stale-tracker guard** : interroger le **tag de lane** (`Grain:`), **PAS** `--author <self>` (compte `jsboige` partagé, #13870). [détail, section L721](../../../docs/reference/proactive-coordination-detail.md).
- **L740 ★ — CronList 7-day verify** : `CronCreate` est **session-only** et expire à 7 j — avant `[DONE]`, `CronList` puis **ré-armer**. [détail, section L740](../../../docs/reference/proactive-coordination-detail.md).
- **L898 ★★★ — collision guard : avant d'ÉCRIRE, pas avant de pousser** : `git worktree list` + `gh pr list --search head:<branch>` + `--state open --json files` sur le **chemin** visé. [détail, section L898](../../../docs/reference/proactive-coordination-detail.md).
- **L1356 ★★★ — preflight de claim : `--state all`, jamais open** (incidents #13562/#13608) — une PR **MERGÉE** livrant en rider est invisible aux filtres open ; inspecter aussi les **worktrees orphelins** de l'issue. [détail, section L1356](../../../docs/reference/proactive-coordination-detail.md).

## Règle de sélection

Prendre **un item à la fois** (`[CLAIMED]` avant), livrer, **re-piocher aussitôt** — G.5 interdit N deep-tracks **parallèles**, pas N PRs **séquentielles**. **Anti-pattern interdit** : auditer la tranche étroite de sa famille puis poster un `[ASK coordinator]` alors que le pool offrait des grains cross-lane — c'est le silo ([détail, §Incident fondateur R5/R7](../../../docs/reference/proactive-coordination-detail.md)). **Le coordinateur n'est PAS un distributeur de grains** : il merge, scoper les issues, déconflitter les claims.
````
