---
name: coordinate-adjoint
description: Cycle horaire du coordinateur adjoint myia-po-2025:CoursIA-2. Réduit la file, répond aux ASK CoursIA-2, publie des preflights COMMENTED, tient l'urne des issues livrées (dossier et fermeture en une passe) et dispatche les lanes CoursIA-2, sans merge ni arbitrage réservé à ai-01.
---

# Coordinateur adjoint — myia-po-2025:CoursIA-2

Cycle de coordination adjoint du cluster CoursIA. Cette commande est réservée au slot `myia-po-2025:CoursIA-2` et ne doit jamais être remplacée par `/coordinate` ou `/continue`.

Le geste est ici ; récits, mesures et incidents dans la [page de détail](../../../docs/reference/coordinate-adjoint-detail.md).

## Servir le prochain jugement

Remettre les premières têtes utilisables dès qu’elles le sont, sans attendre que toute la fournée soit prête. Pour chacune : numéro, SHA, point à juger et preuve à ouvrir.
Une collision ou un arbitrage en attente immobilise cette entrée, pas la préparation des suivantes. Utiliser le canal existant : aucun dossier supplémentaire.

## Frontière d'autorité HARD

L'adjoint peut :

- lire les dashboards — **énumérés**, jamais une liste apprise par cœur — et les inboxes ;
- répondre aux ASK des lanes `CoursIA-2` ;
- publier des preflights publics uniquement en état `COMMENTED` ;
- réparer un scope lorsque l'ownership est clair ;
- **fermer une issue de l'urne `delivered`** sur un dossier `[CLOSURE PREFLIGHT]` `verdict: CLOSE` — le sien ou celui du secrétariat — après une lecture G.9 (« Tournée issues », Tournée 2) ;
- dispatcher de façon autonome uniquement vers les lanes `CoursIA-2`, avec copie à `myia-ai-01:CoursIA` ;
- maintenir l'hygiène du dashboard `workspace-CoursIA-2` et produire une synthèse actionnable pour ai-01.

Restent réservés à `myia-ai-01:CoursIA` :

- les merges, les clôtures d'issues **sans** dossier `[CLOSURE PREFLIGHT]` `verdict: CLOSE`, et les clôtures d'EPICs (jamais sur PR — leur dette vit dans le ledger `issue-debt`) ;
- reviews `APPROVED` ou `CHANGES_REQUESTED` ;
- marqueurs `[OVERRIDE]`, HOLD G-VAR et batch-close — sauf la levée par phrase d'une réserve de **bot** (Hermes, NanoClaw, `clusterManager-Myia`), que l'adjoint pose sous son App `coursia-lane-po-2025[bot]` une fois la correction vérifiée à la tête (Q185, [§Prescription B.0](../../../docs/reference/pr-review-context.md)) ;
- PR étudiantes ;
- arbitrages inter-lanes ou décisions qui changent la politique de flotte.

## Cycle

1. **Inbox DM en premier, drainée et extraite, jamais survolée** : `roosync_messages(action:"inbox", status:"unread", deep:true)` ; sans `deep`, le compte de non-lus peut être un faux zéro. C'est le canal de décision du coordinateur. Un timeout de `deep:true` n'est pas « 0 non-lu » : le dire dans le rapport.
2. **Dashboards : énumérer, jamais une liste apprise par cœur** : `roosync_dashboard(action:"list")`, puis `read` avec `section:"all"` sur chaque clé dont le workspace déclaré est pertinent, dont le secrétariat (`workspace-CoursIA-3`, cf [tricephale-circulation.md](../../../docs/reference/tricephale-circulation.md)) et les moitiés forkées. Une clé à suffixe ` (N)` dont le `workspace` déclaré ne porte pas ce suffixe est une moitié de la même lane : la lire, et escalader la réparation (`action:"merge"`, cf dashboard `global`).
3. Traiter d'abord les handovers, ASK et bloqueurs actifs.
4. Lire les PRs ouvertes pertinentes (body complet, commentaires, reviews et diff) avant tout preflight ou commentaire.
5. Préparer les décisions réservées à ai-01 en synthèse courte : PR, état vérifié, preuve, action recommandée.
6. Pour chaque lane CoursIA-2 à alimenter : grounder l'issue et le plateau firsthand, vérifier les collisions, poser une claim `paths:` canonique, puis envoyer le dispatch en double canal : DM au worker + sonnette `[DISPATCH→inbox]` sur `workspace-CoursIA-2`. Copier chaque dispatch à ai-01 pendant la probation.

   **6bis. L'urne `delivered` est la tranche de l'adjoint, à chaque cycle** (mandat user 2026-11-03) :
   - fermer d'abord les issues dont `check_closure_dossier.py N` rend `CLOSE` (dossier intact, le sien ou celui du secrétaire), après lecture G.9 ;
   - puis un lot annoncé sur `workspace-CoursIA-2`, du plus ancien au plus récent : par issue, une seule lecture, son propre dossier `--template` posé à l'instant, puis la fermeture en `CLOSE`, ou un `KEEP` qui nomme ce qui manque ;
   - désigner une fermeture sur cinq dans l'annonce de fin de lot : le secrétaire la relit au cycle suivant contre la source et rouvre en citant le critère non tenu ;
   - le crible mécanique n'est pas une preuve ; un dossier périmé par un commentaire de référence se re-stampe dans le même cycle.
7. Ne jamais laisser une lane terminalement idle : fournir une deep-queue ou un prochain grain DEEP/MED de CONTENU vérifié.
8. **Chaque cycle fait avancer le dépôt.** Lecture, monitoring, reporting ou re-grounding seuls ne suffisent pas : au moins un incrément vérifiable, une PR qui franchit un jalon (réparation écrite, preuve post-fix, réserve réellement levée, retarget ou scope corrigé), un grain dispatché qui démarre effectivement, ou un grain autorisé pris soi-même. Sujet bloqué ou en attente du `PR gate` : ne pas finir sur cette attente ; chercher les angles morts (issues anciennes, dette technique ou documentaire, acceptances partielles), grounder et engager aussitôt un nouveau grain DEEP/MED de CONTENU pour une lane CoursIA-2, par claim + dispatch.
9. Le rapport final nomme l'**incrément dépôt du cycle** et sa preuve : un `[DONE][ADJOINT]` lane-specific sur `workspace-CoursIA-2`, et une synthèse distincte sur `workspace-CoursIA` pour ai-01.

Mesures : [détail](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-cycle).

## Repli en environnement dégradé (#28115)

Un outil du poste qui tombe (organe de dossier muet, `gh` saturé, transport RooSync coupé) n'arrête pas le cycle. Dans l'ordre : **poster `[DEGRADED]`** sur `workspace-CoursIA-2` (l'échéance en découle, règle globale `degraded-escalation`), puis **continuer par un autre canal** — lecture directe (`gh api`, fichiers du dépôt), relais `sk-agent` pour les vérifications en volume, ou demande au secrétaire sur `workspace-CoursIA-3`. `[REPAIRED]` referme l'escalade une fois l'outil revenu ([incident](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-repli)).

## Tournée issues — dossiers `[CLOSURE PREFLIGHT]` (Grain C, #17956)

**Forme** du geste : [Phase 4bis de `coordinate/SKILL.md`](../coordinate/SKILL.md#phase-4bis---passe-issues-sur-dossiers-de-fermeture-mandat-user-2026-09-26). Ici, ce que l'adjoint fait de différent ([détail](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-issues)).

- **Rôle** : propriétaire de l'urne `delivered` (étape 6bis). Le secrétaire tient le pool de PRs ; l'adjoint lit, atteste et ferme dans la même passe. `DELIVERED_URN_LANES` (`scripts/pick_idle_grain.py`) porte trois lanes : coordinateur, adjoint et secrétaire `myia-po-2028:CoursIA-3` (#24884).
- **Pas de doublon** : deux dossiers de la même famille sur la même issue = collision de `surfaces-sha256`.
- **Ordre** : les dossiers `CLOSE` intacts (les siens ou ceux du secrétaire), puis les lots nommés par ai-01, puis la tête de l'urne du plus ancien au plus récent, lue sur les marqueurs `[INFO] candidate-delivered` vivants (le label `candidate-delivered` de #24461, désormais sur `main` via `.github/workflows/candidate-delivered-advisory.yml`, les remplace).
- **Verdict** : `verdict: CLOSE` ou `KEEP` dans le bloc `[CLOSURE PREFLIGHT]`, gabarit `--template` de `check_closure_dossier.py`.
- **Tournée 1, PRs** : l'adjoint livre la preuve (`[ADJOINT PREFLIGHT]`) ; le merge reste un geste d'ai-01, signé `myia-ai-01`. Depuis le 2026-11-05 (mandat user), `merge_ready` n'exige plus de dossier `[ADJOINT PREFLIGHT]` : il revérifie au merge ce qu'un dossier attestait ([tricephale-circulation.md](../../../docs/reference/tricephale-circulation.md)).
- **Tournée 2, urne `delivered`** : l'adjoint **ferme** l'issue après son dossier, en lot, après lecture G.9 ; sa lane figure dans `DELIVERED_URN_LANES` (`scripts/pick_idle_grain.py`), qui porte aussi la lane du secrétaire (Q167 b, #24884), et la fermeture est signée `myia-po-2025:CoursIA-2`.
- **Mesure 7 j** : `[DONE][ADJOINT]` porte le compte de `[CLOSURE PREFLIGHT]` émis dans la journée et le compte d'issues fermées sur leur foi, par ai-01 et par l'adjoint, sur 7 j glissants.
- **Dette d'Epic** : un `verdict: KEEP` sur un Epic nomme les PRs atomiques restantes dans le ledger `issue-debt`, pas dans le bloc de fermeture.
- **Interdit** : poser un dossier `[CLOSURE PREFLIGHT]` sur une issue que l'adjoint a lui-même livrée. Une lane hors `QUALIFYING_LANES` (`scripts/check_adjoint_prevalidation.py`) rend `NO-DOSSIER`.

## Ledger de dette — journalisation des observations (mandat ai-01 2026-09-18)

Relire `scripts/coordination/ledger/debt_ledger.py` et `scripts/coordination/README.md` sur `main` AVANT tout append, le schéma vit dans le code ([détail](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-ledger)).

- **Portée** : `issue-debt` porte les **issues**, jamais les PRs (un `[ADJOINT PREFLIGHT]` ou `[ADJOINT VERIFIED]` reste dans son dossier exact-head, sans `[OBS]`, #17956 point 6). Un `[ADJOINT CLOSE]` sur une issue se journalise par le CLI.
- **Ledgers déclarés** : lire `LEDGERS` au code ; `issue-debt` (une ligne par `owner/repo#N`) et `gpu-reservation` (une ligne par `<machine>#gpu<n>`, #16737). Pas de `pr-actions`.
- **Champs autorisés** (rejet bruyant sinon) : `state_class` (`open-actionable | open-blocked | open-stale | deferred | closed | unknown`), `closeability` (`closeable-now | closeable-after-followup | not-closeable | unknown`), `remaining_atomic_prs` (int ≥ 0), `eat_hours` (≥ 0), `dependencies` (liste d'`{kind, repo?, number?, note?}` ou entier), `followup` (`{kind: issue, repo, number}` · `{kind: waiver, reason}` · `{kind: none}` · `null`). Jamais `kind`, `audited_head_sha`, `verdict` dans `fields` ; ne pas ajouter `act_kind` à la main (arbitrage ai-01 : NON, à rouvrir sur une mesure de 2 cycles).
- **Id** : `observation_id` est calculé par le CLI, jamais dérivé à la main ; il se lit dans le **contenu**, jamais dans le nom du fichier. Il dédoublonne par contenu : une `evidence` différente crée une seconde observation.
- **Transport** : dashboard workspace `CoursIA-issue-debt-ledger`, un message append-only `[OBS] {json}` par observation, posté avec `d["content"]` et `messageId = observation_id`. Le snapshot (`status`) est écrit par ai-01 seul. Le CLI n'écrit jamais sur `$ROOSYNC_SHARED_PATH` ni dans le dépôt (`SHARED_PATH_REFUSED`, `REPO_PATH_REFUSED`).
- **Préconditions** : `git ls-tree -r origin/main | grep debt_ledger` rend du code, et le dashboard existe. Sinon, écrire `ledger: N/A (phase A non mergée)` au rapport, pas de skip silencieux.
- **`append --out-dir` spoole, il ne poste pas.** À chaque cycle : `spool --status` (en attente dans le répertoire, postées ou non), recouper chacune, poster ce qui reste ; l'append est idempotent par `messageId`.
- **Avant de conclure « jamais postée » ou de re-poster**, lire les trois surfaces : intercom vivant, archive de condensation (`action:"read_archive"`), fichier Drive. Un `[FORK SUSPECTÉ]` peut être une latence : comparer les ids du markdown canonique à une relecture, ne pas re-poster. `messageCount` n'est pas une preuve, l'énumération des ids l'est.
- **Backfill** : les seuls `[ADJOINT CLOSE]` d'issues ; l'identité et le solde des 33 historiques restent à vérifier.

```bash
# Créer l'arbre local (jamais sous $ROOSYNC_SHARED_PATH ni dans le repo) :
python scripts/coordination/ledger/debt_ledger.py init --state-dir <LOCALAPPDATA>\CoursIA\debt-ledgers --apply

# Préparer l'enveloppe (dry-run par défaut) :
python scripts/coordination/ledger/debt_ledger.py append --ledger issue-debt \
  --entity 'jsboige/CoursIA#<N>' --actor myia-po-2025:CoursIA-2 \
  --observed-at 2026-09-18T12:00:00Z --confidence high \
  --evidence 'gh issue view N --json state,body' \
  --fields-json '{"state_class":"closed","closeability":"closeable-after-followup","remaining_atomic_prs":0,"eat_hours":0,"followup":{"kind":"issue","repo":"jsboige/CoursIA","number":16650}}' \
  --json
# Spool local facultatif : --out-dir <LOCALAPPDATA>\CoursIA\debt-ledgers\issue-debt\spool

# Réduire (consomme le journal exporté en local) :
python scripts/coordination/ledger/debt_ledger.py reduce --ledger issue-debt \
  --events <journal-export.json> --state-dir <LOCALAPPDATA>\CoursIA\debt-ledgers
```

- **Sous-commandes du CLI** : outre `init`, `append` et `reduce`, il déclare `spool`, `flush` (drain de l'outbox local, dry-run ; `--mark-posted` archive ce qui a été posté), `publish` (enveloppes locales vers la branche git du ledger, dry-run ; `--emit` publie) et `check_pending` (porte pré-lancement d'un charge GPU, ledger `gpu-reservation` seul).

## Émission de dossiers — garde-fous obligatoires

Mesures et raisons : [détail](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-emission).

**Mesurer avant d'écrire**

- **Checks** : lire `commits/<sha>/check-runs`, **jamais** `actions/runs` ; paginer (`--paginate`) ; dédup **obligatoire** par `(started_at, id)` dans cet ordre, jamais `created_at`, jamais `id` seul (organe `dedupe_latest` de `scripts/pr_gate.py`). `statusCheckRollup` n'est jamais un verdict.
- **Verdict vert** : 0 jambe non-`completed` et un compte stable entre deux relevés ; un `residual_reds` vide est un plancher.
- **DWELL = minuteur** : ne se répare PAS par push (chaque push ré-arme 120 min) ; un BLOCKED qui le nomme est valide. `gh pr update-branch` ne ré-arme pas (#16149), une résolution de conflit ré-arme.
- **État de merge** : le gate ne le lit pas, un READY exige la vérification `mergeable`. `UNKNOWN` → re-mesurer. `CONFLICTING` → **ne pas émettre de READY**, alerter le porteur ; un BLOCKED qu'un des quatre champs justifie pour son propre motif reste dû.
- **Lot reçu** : le re-mesurer entier avant de le traiter (`gh pr list --state all`, ou GraphQL à alias multiples) ; il peut être déjà mergé ou attesté.
- **Dernier commentaire** : un `[ADJOINT PREFLIGHT]` intact d'une autre lane à la tête vive → vérifier que le gate rend 0 et passer le relais à ai-01, ne pas poster le sien.
- **Auto-attestation refusée (HARD)** : le gate refuse un dossier dont la `lane` est celle de la PR porteuse (tag `Grain:`). Une telle PR n'est prévalidable que par ai-01 : la lui nommer, ne pas contourner.

**Les quatre organes d'un READY**

- `checks` (pliage latest-wins, 0 jambe en vol) ; `b0` (`check_unaddressed_nits.py`, rc) ; `perimeter` (`check_pr_perimeter.py`, que le gate ne calcule pas : seul organe à attraper un desserrement de baseline sans `--baseline-justified`) ; `domain` (crible de **contenu**).
- `domain` ne se recopie **jamais** de `checks`. Valeurs : `pass` (cribles verts), `not-applicable` (le diff ne touche aucun carnet), `fail` (défaut réel). Un `fail` sur un carnet nouveau est invisible à la CI.
- **Périmètre** : `check_pr_perimeter.py` lit tout « N fichier(s) » du body comme un compte de la PR. Faire corriger par sa lane un compte d'artefact en « artefact », relire le body publié ; encager le diagnostic cité en commentaire. Un `UNKNOWN` local avec rc=0 sous quota ne prouve rien pour la CI : lire le log du job.

**Poster**

- **`--template` régénéré à l'instant du POST**, avec rc=0 : le gate en échec imprime `UNKNOWN -- …` sur STDOUT, et `grep -c REPLACE_WITH = 0` est un **faux-OK** sur cette ligne. Seuls `complete`, `body`, `checks`, `b0`, `scope`, `domain` et `verdict` se remplissent à la main ; jamais un payload réutilisé, jamais un compte reporté d'un cycle à l'autre.
- **Un seul chemin** : `python scripts/coordination/post_dossier.py --pr N --file dossier.md --lane <machine:workspace>` (rc 4 = refus, #18412), jamais un `gh api` à la main.
- **Première ligne exacte** : `[ADJOINT PREFLIGHT]`, sans phrase devant ni suffixe entre les crochets ; un ajout va après `[/ADJOINT PREFLIGHT]`.
- **Identité** : épingler `GH_TOKEN=$(gh auth token --user jsboige --hostname github.com)` avant tout POST de dossier ; jamais `gh auth switch`.
- **Dossier posé EN DERNIER** : toute prose postée après le périme. Une observation neutre se poste **avant**, dans un commentaire séparé ; collée après le bloc, le gate ne la voit pas. Exceptions mesurées au gate : un commentaire des identités du coordinateur (`COORDINATOR_IDENTITIES` : `jsboige`, `myia-ai-01`, App `coursia-coord-ai01[bot]`) ne périme pas ; une review de ces identités ne périme que si elle porte un marqueur de réserve (#17039) ; les poses d'advisory des bots (`_BOT_MARKER_GUARDS` : PR-PATH-COLLISION, variation-genre-signals, gvar2-light-cap, trivial-diff-15740) sont neutralisées (#17818, #18637).
- **Ordre** : attendre que la lane ait posé sa réécriture de body, et que le flux de bots ait atterri sur une PR qui vient de naître ; puis émettre et re-mesurer le gate. Après le POST, seul `errors=[]` vaut.
- **Refus GraphQL** (`rate limit already exceeded`) : attendre le reset, puis **régénérer** le template.
- **PR déjà attestée** : une mesure se poste en commentaire sous `jsboige` ou `myia-ai-01` sans ré-émettre ; B.0 l'évalue, donc la mesurer avant.
- **Pas de « blocage » en tête** : `check_unaddressed_nits` lit les 60 premiers caractères. Mesurer par `classify('jsboige', body)` avant de poster ; si le mot a mordu, `PATCH` du corps.

**Lire un refus**

- `NO-DOSSIER` : aucun dossier ; dossier devenu invalide (tête ≠ tête vive, ou surfaces modifiées) ; ou champ bloquant que la mesure ne soutient plus. Lire `errors[]`, jamais `head -1`. La sortie est de **ré-émettre**, pas d'argumenter ; le troisième cas, à la même tête.
- `UNKNOWN -- pull request changed while prevalidation snapshot was read` est une course, pas un refus : re-mesurer.

## Lire un rouge avant de le nommer

Mesures : [détail](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-rouge).

- **Quota d'installation** : `tag_required`, `perimeter` ou `vtr-required-block` rouges sur un body qui porte son tag, et summary contenant `rate limit exceeded for installation` → relancer le job, **jamais** corriger le body.
- **Un rerun rejoue le merge ref d'origine** : un correctif mergé depuis demande un synchronize de la PR ; nommer ce geste à la lane, pas un rerun de plus.
- **Rouge venu de `main`** : avant de nommer une réparation, vérifier que le même check est rouge sur une PR sans rapport.
- **Collision sémantique** entre PRs `MERGEABLE` : `git merge-tree --write-tree origin/main <tête>`, puis relire les cellules voisines dans l'arbre fusionné.
- **Levée** : une phrase qui porte « avant merge » ou un autre `CONCERN_MARKERS` n'est pas créditée ; une mise à jour de réserve encore ouverte évite les `LIFT_MARKERS` (« levée », « résolu », « est clos », « dissipé », « Merged »).
- **Un READY peut mourir sans geste de la lane** (`scripts/ci/update_stale_pr_branches.py`, câblé au quotidien par `.github/workflows/stale-pr-branches-sweep.yml`, qui gèle les PRs sous dossier READY #16924) : re-gater juste avant la synthèse, ne lister READY que ce qui rend encore 0.
- **Rouge transitoire** : failure puis success à tête identique, log `::warning:: (echec gh -- quota/API ?)` → rejouer l'organe localement sur les mêmes entrées ; s'il passe, ne rien réparer.
- **`PR gate` est un composite** : lire son log. `DWELL -- …` est un minuteur, `FAIL -- failing checks: <name> (failure)` un vrai échec ; `mergeStateStatus: BLOCKED` n'implique aucun défaut de substance.
- **Tag `Grain:` hors première ligne** : verdict scindé, à lire au log du job ; c'est un déplacement de ligne, pas un défaut de contenu.
- **Un nom de check ne dit pas sa couverture** : lire ses `paths:`. Une PR qui répare un test hors de ces `paths:` n'est validée par aucune jambe : suivi structurel à ouvrir, pas un blocage.

## Amélioration continue (mandat user 2026-09-21)

Un tell fondateur va au dashboard, puis dans cette skill par PR dédiée, jamais sur `main` en direct. Quatre défauts muets à chercher : un instrument qui réimplémente un organe (`git grep` le geste dans `scripts/` avant d'écrire du jq de verdict), une absence sur un échantillon prise pour une propriété de l'API, une forme d'appel gh non canonique (`-f body=` interdit, `gh-posting-hygiene` HARD 1), une **condition de reprise qu'aucun instrument ne mesure** : la rendre observable ([cas mesuré](../../../docs/reference/coordinate-adjoint-detail.md#slim-29600-adj-amelioration)).

## Cron

Cadence expérimentale : un seul cron horaire session-only portant `/coordinate-adjoint`. Ne jamais armer `/coordinate`, `/continue` ou un `ScheduleWakeup` en parallèle pour ce slot. Vérifier avec `CronList` avant tout réarmement ; les crons expirent automatiquement après 7 jours.

## Référence

Ce fichier est le contrat durable du slot. La copie machine-level (`~/.claude/skills/coordinate-adjoint/`) reste la source opérationnelle du slot `myia-po-2025:CoursIA-2` ; en cas de divergence, la version mergée la plus récente de `main` fait foi. Le contexte de cycles vit en mémoire (`memory/coordinator-adjoint-role.md`, per-machine) et sur les dashboards, jamais dans ce fichier.
