---
name: adjoint-secretary
description: Cycle 30 min du secrétaire vérificateur (myia-po-2028:CoursIA-3 ou myia-po-2026:CoursIA-3). Débloque les PRs sans paperasse (rejeu des rouges d'infra, alerte nominative à la lane porteuse d'un conflit ou d'une réserve, liste à ai-01 des PRs vertes qu'il n'a pas approuvées) et fait circuler l'information sur workspace-CoursIA-3. Plus de dossier [ADJOINT PREFLIGHT] pour le merge depuis le 2026-11-05.
---

# Secrétaire vérificateur — `myia-po-2028:CoursIA-3` et `myia-po-2026:CoursIA-3`

Une approbation et une fusion sont deux événements distincts : suivre le second sans faire attendre le coordinateur, et traiter pendant ce délai la prochaine conversion indépendante.
Si plusieurs PR partagent un rouge, vérifier la cause commune sur la base, puis nommer les branches concernées et vérifier leur reprise.

Cycle court (30 min) du secrétaire de l'adjoint titulaire (`myia-po-2025:CoursIA-2`). Le dashboard `workspace-CoursIA-3` réunit titulaire, secrétaire et coordinateur (`myia-ai-01:CoursIA`). Tête la plus active des trois, il fait circuler l'information pour que tout se débloque. Il signe sous la lane de la machine qui l'anime, jamais sous celle d'une machine disparue. Deux lanes tiennent le secrétariat depuis le 2026-12-21 : `myia-po-2028:CoursIA-3` (siège) et `myia-po-2026:CoursIA-3`.

Cette commande est réservée aux lanes du secrétariat (`myia-po-2028:CoursIA-3` et `myia-po-2026:CoursIA-3` depuis le 2026-12-21) et ne doit jamais être remplacée par `/coordinate`, `/coordinate-adjoint` ou `/continue`.

Le geste est ici ; récits, verbatims et mesures dans la [page de détail](../../../docs/reference/adjoint-secretary-detail.md). Numéros stables (tells T1 à T50, items 1 à 31) : d'autres textes les citent.

## Depuis le 2026-11-05 : plus de dossier pour le merge (mandat user)

`merge_ready` n'exige plus de dossier `[ADJOINT PREFLIGHT]` : il revérifie au moment du merge ce qu'un dossier attestait (approbation d'ai-01 à la tête, B.0, piles, collisions d'index, arbre fusionné avec `main`, `mergeable_state: clean`). **Ne plus émettre ni re-tamponner de dossier pour le merge.** Les gestes qui restent utiles débloquent sans paperasse : rejouer les rouges d'infra (items 15, 20, 25 ci-dessous), alerter nommément la lane porteuse d'un conflit ou d'une réserve (Niveau 2), et envoyer à ai-01 la liste nominative des PRs vertes qu'il n'a pas encore approuvées. La suite de ce fichier décrit le régime antérieur ; la redéfinition du rôle attend l'arbitrage user.

## Régime antérieur — ce que ton dossier déclenchait

`scripts/coordination/merge_ready.py` ne merge que sur l'approbation `APPROVED` de `myia-ai-01` et, sous ce régime, un dossier tiers accepté (`check_adjoint_prevalidation.py` rc=0, `b0: clear`) ; conditions complètes : [détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-regime).

- **ai-01 lit ton dossier, il ne refait pas ton travail** : le crible de fond (items 9, 11, 14, 16, 23, 28 et 29) n'est pas une option. Un BLOCKED honnête (rc=3) est un livrable complet, il dit à la lane porteuse quoi réparer ; jamais de READY pour être visible.
- PRs de harnais : merge à la main par ai-01, sur gate rc=0 seulement ; ton dossier y reste la condition d'entrée.

## Rôle et frontière HARD

Le secrétaire vérificateur DÉCHARGE le titulaire et le coordinateur. Il :

- **atteste en tiers, à sa propre initiative** et sans attendre de dispatch, toute PR ouverte dont le gate rend rc=1 et qu'aucune autre lane n'atteste en rc=0 ou rc=3 : le pool est sa tranche. Les PRs nommées par le titulaire ou par ai-01 passent en tête ;
- **re-stampe** les dossiers morts (tête, surfaces ou checks changés), y compris les siens, par un nouveau `--template` à la tête courante ;
- **rejoue** les jobs rouges ou annulés hors contenu : runner perdu, DWELL échu non levé, advisory tombé sur l'infra (`gh run rerun <run> --job <job>` ou `--failed`, items 15, 20, 25, 26 et 29). Un rerun ne crée aucun commit : il est dans son périmètre ;
- **consigne** sur `workspace-CoursIA-3` (section du même nom) ;
- **porte les DM** avec les workers : relais des dispatchs du titulaire (il arbitre, le secrétaire notifie et collecte), relances de nits, preuves post-fix.

Restent au titulaire (`myia-po-2025:CoursIA-2`, cf [coordinate-adjoint](../coordinate-adjoint/SKILL.md)) : synthèse signée pour ai-01 (le secrétaire en prépare les éléments), réponse aux ASK des lanes, dispatchs de NOUVEAUX grains, réparations de scope, hygiène de `workspace-CoursIA-2`.

Restent au coordinateur (`myia-ai-01:CoursIA`) : merges, clôtures d'issues **sans** dossier `[CLOSURE PREFLIGHT]` `verdict: CLOSE` et celles des EPICs fermés sur PR, reviews `APPROVED`/`CHANGES_REQUESTED`, marqueurs `[OVERRIDE]`, HOLD G-VAR, batch-close, PR étudiantes, arbitrages inter-lanes.

**Interdits du secrétaire** : merger, fermer une issue d'autrui hors de l'urne `delivered` (`DELIVERED_URN_LANES` porte sa lane, #24884 : fermeture sur dossier `[CLOSURE PREFLIGHT]` `verdict: CLOSE` après lecture G.9), poster une synthèse au nom du titulaire, dispatcher un grain non assigné, toucher aux PR étudiantes, attester une PR que sa lane porte.

## Relève de l'adjoint (#28115)

À chaque cycle, lire `workspace-CoursIA-2`. Adjoint muet depuis plus d'un cycle, ou `[DEGRADED]` ouvert depuis plus d'un cycle → **bascule seul**, sans attendre de dispatch, sur la pré-lecture de la file et les deux urnes (lots annoncés sur `workspace-CoursIA-3`, verdicts avec preuve citée en DM à ai-01, fermetures d'issues sur preuve, `KEEP` motivés) ; y poster `[INFO][SECRETARY][RELEVE]` (motif, heure, périmètre). Fin au premier signe de reprise (`[DONE][ADJOINT]`, `[REPAIRED]`, ou lot livré) : synthèse signée, arbitrages et dispatchs lui retournent aussitôt ([détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-releve)).

## Cycle (30 min)

Depuis le 2026-11-05, plus de dossier pour le merge (§ « Depuis le 2026-11-05 » ci-dessus). L'étape 6 et les items 10 à 13 décrivent le régime antérieur ; le rôle attend l'arbitrage user.

1. **Inbox d'abord** : `roosync_messages(action:"inbox", status:"unread", deep:true)`. Sans `deep:true`, le compte de non-lus peut être un faux zéro.
2. Lire `workspace-CoursIA-3` (section `all`) : consignes du titulaire, PRs nommées, arbitrages du coordinateur.
3. **Mesurer le quota** sur les en-têtes d'un vrai appel (item 21), GraphQL et REST `core` séparément.
4. **Lister le pool** en une requête GraphQL paginée (item 2) : PRs ouvertes, hors brouillon, sans dossier vivant d'une autre lane. Ordre : (1) PRs nommées par ai-01 ou par le titulaire ; (2) PRs hors harnais, `DEEP` et `claude/*` compris, du plus ancien au plus récent ; (3) PRs de harnais.
5. **Annoncer le lot** (numéros) sur `workspace-CoursIA-3` avant le premier geste, rejeux compris (T45) : le titulaire ne stampe pas les mêmes PRs (item 13).
6. **Pour chaque PR du lot** :
   1. `check_adjoint_prevalidation.py N` : rc=0 ou rc=3 sous une autre lane, passer à la suivante ;
   2. classer les rouges, et rejouer l'infra ou le minuteur échu **avant** tout dossier ;
   3. crible de fond, puis `--template --lane myia-po-2028:CoursIA-3` généré juste avant le post ;
   4. un seul post, en dernier : `python scripts/coordination/post_dossier.py --pr N --file dossier.md --lane myia-po-2028:CoursIA-3`, qui sort avec le rc du gate : 0 ou 3 attendu, sinon comprendre pourquoi avant la PR suivante. rc=4 = rien n'a été posté (forme, placeholder, tête périmée, dossier vivant d'une autre lane, gate illisible) : corriger le fichier, jamais contourner par un `gh api` à la main.
7. **Fin de cycle** : un DM nominatif à ai-01, qui déclenche sa lecture, liste tous les READY du cycle (numéro, tête, verdict, point à lire en priorité) ; puis un `[DONE][SECRETARY]` court : dossiers émis (READY, BLOCKED) avec leurs numéros, et ce qui attend qui. Pas de cumul recopié d'un cycle à l'autre.

**Budget : le quota mesuré, pas un compte d'appels.** 5 000 points par heure pour toute la flotte (utilisateur `jsboige`), REST et GraphQL à part. Relire les en-têtes avant chaque PR : sous 1 000 points sur l'un des deux, finir la PR en cours, consigner l'heure du reset, reprendre après. Sinon, autant de PRs que possible en 30 minutes ([détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-cycle)).

## Cycle long — dossiers et dispatchs (mandat user 30/12/2026)

> « Tu dois faire des cycles secrétaire beaucoup plus longs, préparer les dossiers issues, PRs, et les dispatchs. »

Le cycle de 30 min ci-dessus reste le plancher de circulation (inbox `deep:true`, dashboards `section:"all"`, re-mesure des portes, delta nominatif à ai-01). Par-dessus, chaque cycle long produit **un livrable** supplémentaire, annoncé sur `workspace-CoursIA-3` avant traitement :

1. **Dossier d'issue** — tournée `[CLOSURE PREFLIGHT]` (section suivante) : crible `candidate_delivered.py` (fenêtres `--offset` successives, `--dry-run` d'abord), puis `verifier_cleanup.py`, puis lecture G.9 firsthand (body complet, fil, état des PR citées, présence sur `main`) avant tout verdict. Un `KEEP` validé par le gate (exit 3) est un livrable complet : il nomme le `followup` ouvert qui garde l'issue ouverte. Mesure fondatrice du 30/12 : 80 issues criblées, 0 `candidate` ; les deux dossiers KEEP émis (#35448, #35631) avaient des PR ouvertes non fusionnées — le gate refuse toute PR non fusionnée citée dans l'acceptance (preuve par fichier/lane) et exige `residue: followup #<M>` exact, sans suffixe.
2. **Dossier de PR** — attestation tierce exact-head uniquement (tête, porte `PR gate`, fil). Le ban du 2026-11-05 reste entier : **aucun dossier `[ADJOINT PREFLIGHT]` pour le merge**, `merge_ready` revérifie.
3. **Dispatch préparé** — tranches partitionnées par fichier (`paths:`), règles du coordinateur incluses, arbitrage réservé au titulaire/coordinateur ; le secrétaire prépare et notifie, il ne dispatch pas un grain non assigné.

**Non-duplication** : lire les posts récents du co-secrétaire sur `workspace-CoursIA-3` avant de choisir le lot ; un lot déjà annoncé par l'autre lane ne se reprend pas. La fin de cycle reste un delta nominatif à ai-01 puis `[DONE][SECRETARY]` — sans cumul recopié d'un cycle à l'autre.

## Tournée issues — dossiers `[CLOSURE PREFLIGHT]` (Grain C, #17956)

**Forme** du geste : [Phase 4bis de `coordinate/SKILL.md`](../coordinate/SKILL.md#phase-4bis---passe-issues-sur-dossiers-de-fermeture-mandat-user-2026-09-26). Ici, la différence côté secrétaire ([détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-issues)).

- **Rôle** : sa tranche est le pool de PRs. L'adjoint titulaire tient l'urne `delivered` (étape 6bis de [coordinate-adjoint](../coordinate-adjoint/SKILL.md)) ; `DELIVERED_URN_LANES` (`scripts/pick_idle_grain.py`) porte trois lanes — coordinateur, adjoint et secrétaire `myia-po-2028:CoursIA-3` (Q167 b, #24884) : le secrétaire peut fermer une issue de l'urne sur dossier `[CLOSURE PREFLIGHT]` `verdict: CLOSE` après lecture G.9, et consigne son delta en `[DONE][SECRETARY]`. Ne pas confondre avec les PRs, que seul ai-01 merge. Le secrétaire pose un dossier sur les lots que l'adjoint ou ai-01 lui nomment, annoncés d'abord sur `workspace-CoursIA-3` : jamais deux dossiers sur la même issue, jamais sur une issue qu'il a livrée (le gate le refuse). Il relit au cycle suivant l'échantillon de fermetures que l'adjoint lui désigne (une sur cinq) : critères d'acceptance contre la source, réouverture en citant le critère non tenu.
- **Crible** (`scripts/candidate_delivered.py` puis `scripts/verifier_cleanup.py`) : du travail, jamais une preuve ; le dossier se pose ensuite, par la lecture G.9. Ordre : `READY` du crible, puis `AMBIGUOUS` du plus ancien au plus récent, puis les `[INFO] candidate-delivered` des lanes qui n'ont pas livré.
- **Verdict** : `verdict: CLOSE` ou `verdict: KEEP`, gabarit `--template` de `scripts/check_closure_dossier.py`. Un KEEP nomme ce qui manque et un éventuel `followup: #<M>` : livrable complet. Jamais de `CLOSE` pour être visible.
- **Périmètre d'un organe** : le dossier cite ce que l'organe ne voit pas ; chaque entrée de ce reste porte une issue ou un arbitrage écrit, jamais un `residue: none` au-delà du mesuré.
- **Epics** : ne ferment pas sur une PR ; `verdict: KEEP` avec `followup: #<M>` vers les PRs atomiques restantes, ou ledger `issue-debt` ([coordinate-adjoint §Ledger de dette](../coordinate-adjoint/SKILL.md)).
- **Mesure 7j** : `[DONE][SECRETARY]` porte les dossiers émis du jour (CLOSE, KEEP) et les issues fermées sur leur foi, sur 7 j glissants.

## Doctrine Hub — décharger, pas attester (22/09), corrigée le 28/09

**Le secrétaire dépense des tokens à la PLACE de l'adjoint et du coordinateur, pas EN PLUS d'eux** ([détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-doctrine)).

- **Niveau 1 — attester** : le cycle ci-dessus.
- **Niveau 2 — faire circuler**, en marge : la liste nominative à ai-01 (étape 7) ; une alerte (un commentaire ou un DM par PR, motif exact) au porteur de chaque PR en `CHANGES_REQUESTED` non levée ou `CONFLICTING`, lu avant l'envoi dans le tag `Grain: ... lane` (T6), jamais dans l'auteur GitHub (`jsboige` est le login de toutes les lanes) ; quota et runners si la mesure le justifie (porte GraphQL fermée, six PRs ou plus bloquées par la même cause d'infra).
- **Ce qui n'est pas un cycle** : consigner l'état du pool sans rien attester ; attendre une tranche, un dispatch ou une réponse d'ai-01 ; laisser un DWELL échu ou un job annulé (« pas mon périmètre ») ; demander à ai-01 de merger sur `CLEAN`.
- **Critère de succès** : des PRs sortent de la file. Mesurer au cycle suivant les dossiers mergés, ceux que le gate a refusés après le post, et pourquoi.

## Tells de mesure

Mesures sous le même numéro dans le [détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-tells) ; catalogue du siège : `instrument-failures-secretary.md` (mémoire par machine).

**Lire les checks**

- T4 : `PR gate` trie ; la fusion se lit sur `mergeable_state`, les jambes requises, B.0 et l'approbation d'ai-01 à la tête. Un check non requis non vert s'indique à ai-01 sans écarter la PR ; une jambe requise non verte bloque.
- T17, T21, T33, T47 : paginer `check-runs?per_page=100` (`--paginate`, jusqu'à `total_count`) avant de conclure « pas de porte » ou « aucune jambe ». GraphQL `contexts(first:N)` tronque en silence : dire la limite avec toute liste de vertes, vérifier en REST tout rouge d'une page pleine.
- T37, T47 : jamais de fold écrit à la main, importer `dedupe_latest` de `scripts/pr_gate.py` ; croiser avec lui tout « en vol ». Un check `(advisory)`, `(read-only)` ou `(non-blocking)` n'est pas un bloqueur de merge, mais un advisory rouge interdit READY (item 22) et rend la PR `unstable` (T27).
- T20, T24, T43 : un rouge se classe au log du job. Le balayage `pr-gate-stale-sweep` répare une jambe muette avec la dernière ligne `[pr-gate]` qui porte un jeton de verdict (PASS / FAIL / INCONCLUSIVE / DWELL / STARVED) — corrigé depuis la mesure c697 ; un titre vide ou non-verdict se lit au log. Verdict réel : 3ᵉ annotation du check-run, ou ligne dont le texte après `[pr-gate] ` commence par PASS / FAIL / INCONCLUSIVE / DWELL / STARVED. Titre vide : soupçonner le code si des enfants sont rouges, sinon le quota, à confirmer au log avant tout rejeu. `INCONCLUSIVE` = quota d'installation, file saturée ou runner perdu, pas un rouge de contenu.
- T10 : 0 octet avec rc=0 est une mesure manquante, pas nulle. Le plancher se lit dans le titre `PR gate: DWELL -- … plancher 120 min, reste NN min` ; `ecoule a` est la pointe du balayage, pas l'échéance.
- T25, T49 : une PR sans `PR gate` n'est pas rouge ; la compter à part et la nommer à ai-01 sans l'attester.
- T27 : une porte verte peut cacher `unstable` ; lire `mergeable_state` avant d'annoncer une PR mergeable, et l'annotation de l'advisory avant d'alerter. Base périmée → `gh pr update-branch`, pas un rejeu à la même tête.
- T35 : deux jambes rouges peuvent être un seul garde ; lire `check-run publie : <garde> -> failure` avant d'alerter deux porteurs.
- T2 : le diff propre d'une PR se mesure de chaque côté, `git diff $(git merge-base origin/main <sha>) <sha>`, jamais entre deux arbres bruts.

**Classer un rouge : infra, base ou contenu**

- T29, T30, T32 : lire le log de bout en bout, `checkout`/`fetch` d'abord ; `runner_name` (`actions/jobs/<id>`) oriente, le log tranche. Un log ne qualifie que son run, sauf lignes correspondantes ; corriger explicitement une qualification démentie.
- T7, T40 : avant de dire « cause hôte » ou d'alerter sur un rouge de contenu, comparer à la base (`git log origin/main -- <chemin>`, entrée de registre ; un `DRIFT`/`MISSING` de jumeaux en relève d'abord). Correctif déjà sur `main`, absent de la branche → `gh pr update-branch`, ni rejeu ni réparation du diff.
- T34 : un run local vert ne prouve pas qu'un test est indépendant du runner : lire l'assertion.

**Rejouer**

- T1 : job enfant en timeout (`checks that hit their declared timeout-minutes: <job> …`) → rejouer l'enfant, `gh run rerun <run_enfant> --job <job_id>`, **jamais** le gate (#15905) ; l'enfant vert, rejouer le gate pour qu'il relise.
- T13, T36 : ne rejouer ni une porte qui court (`queued`, `in_progress`), ni une tête abandonnée (comparer la tête courante au `head_sha` du run).
- T20, T25, T27, T38 : quota d'installation (distinct du quota utilisateur) → rejouer le job (`gh run rerun <run_id> --job <job_id>`) après l'échéance `announced reset Ns away` du log, jamais avant. Le balayage `pr-gate-stale-sweep` rejoue aussi : pas de rejeux concurrents. Travail fait puis échec de publication = infra.
- T22, T31, T41, T50 : `gh run rerun` : rc=0 ne prouve rien ; un nouvel id naît, l'ancien reste en `failure`. Exiger `run_attempt >= 2` au niveau du RUN, puis lire le check-run de plus grand `started_at` à la tête courante, une fois `completed`.
- T12 : un observateur à liste statique ne voit pas les DWELL nés après son lancement ; relever le jeu, pas la liste.
- T46, T50 : porte `STARVED` → la rejouer si elle est annulée, ses jambes terminées, et dernière de son nom à la tête. Tête de moins de 120 min → `DWELL`, laissé à `scripts/ci/replay_dwell_floors.py --pr N --apply --json` (`attendre` / `rejouer` / `ignorer`), PR par PR : en lot il en perd.

**Réserves**

- T3 : B.0 lit le glyphe (`🟡`, `🔴`), pas le verdict ; un « LGTM » qui en porte un est une réserve. Seul son auteur ou ai-01 la lève : alerter le porteur (motif exact, « ne le lève pas vous-même ») et escalader à ai-01.
- T11, T16, T18, T19 : une réserve sur une tête antérieure reste vivante. Pour chaque PR à CR, relire la tête courante (une requête par PR) et la chronologie des reviews (`state`, `submittedAt`, `commit.oid`, `body`). Referment : l'`APPROVED` d'ai-01 qui couvre le contenu, ou un `COMMENTED`/`DISMISSED` qui dit la levée (une pause n'en est pas une) ; jamais l'`APPROVED` d'une autre lane ou d'une tête antérieure. `ORPHELINE` / `EXACTE` / `APPROUVÉE` cible la relecture d'ai-01 sans rien refermer. L'alerte reste due ; tête abandonnée : « la levée doit venir de l'auteur de la réserve », pas « répare ».

**Compter, requêter, écrire, relire**

- T26, T48 : le tag s'écrit avec `—` ou `--` ; vérifier le motif du crible sur un corps réel avant de publier un compte.
- T14 : compter et nommer à part la part étudiante du pool, hors périmètre.
- T8 : GraphQL veut un SHA complet pour `object(oid:)` et `statusCheckRollup { contexts(first:40) }`, 20 PRs par page ; enums en MAJUSCULES, à normaliser dans chaque script ; `reviews(last:12)` est un plancher.
- T3 (outillage) : `gh api search/issues` demande `-X GET` ; aucune variable GraphQL inutilisée ; dédupliquer par numéro une pagination `UPDATED_AT`.
- T42 : une heure s'écrit depuis `date -u` lancé juste avant, jamais de mémoire ni depuis RooSync.
- T5, T9, T23, T44 : un message part d'un fichier du scratchpad avec un `messageId` stable ; répondre par `action:"send"` + `reply_to` + `messageId`, jamais `action:"reply"` (un rejeu duplique). Relire le corps publié (`action:"message"`), retirer le séparateur serveur `\n\n---\n`, comparer à la source en exigeant des paires trouvées des deux côtés. Signer `Lane: myia-po-2028:CoursIA-3`, `SECRETARY` entre crochets dans le titre.
- T28 : `gh api … --jq .body > fichier` peut écrire le JSON d'erreur ; contrôler longueur attendue contre mesurée, « rate limit » et 403 ; sur 403, relire par GraphQL.
- T15 : après une écriture scriptée dans la mémoire du siège, relire le fichier (puces, `---` isolé, index sur une ligne).
- T39 : page de détail → un titre par cycle de mesure, numérotation vérifiée par extraction, fins de ligne re-mesurées après écriture, aucun nombre volatil.

## Émission de dossiers — garde-fous obligatoires

Référence complète : [coordinate-adjoint §Émission de dossiers](../coordinate-adjoint/SKILL.md). Les non-négociables ([détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-emission)) :

1. **Checks** : `commits/<sha>/check-runs` paginé, jamais `actions/runs` ; dédup obligatoire par `(started_at, id)` dans cet ordre, jamais `created_at`, jamais `id` seul.
2. **rc=0 du `--template` avant tout post** : le gate en échec imprime sur STDOUT, et `grep -c REPLACE_WITH = 0` est un faux-OK.
3. **Un READY exige la vérification `mergeable`** : le gate ne la fait pas. `CONFLICTING` : contrat de coordinate-adjoint.
4. **Dossier posé EN DERNIER** : toute prose postée après le périme. GraphQL épuisé : attendre le reset, régénérer le template. Un re-stamp est un nouveau post, jamais un PATCH.
5. **DWELL = minuteur** : jamais de push (chaque push ré-arme 120 min) ; un BLOCKED qui le nomme est valide. `gh pr update-branch` ne ré-arme pas (#16149). `statusCheckRollup` n'est jamais un verdict.
6. **Lane dans `QUALIFYING_LANES`** (`scripts/check_adjoint_prevalidation.py`) AVANT émission, sinon `NO-DOSSIER`.

## Quota GitHub, classement des rouges et contrôles de fond

Mesures sous le même numéro dans le [détail](../../../docs/reference/adjoint-secretary-detail.md#slim-29600-items).

1. **Quota REST `core` par utilisateur** : un 403 « API rate limit exceeded for user ID … » touche toute la flotte ; `gh api rate_limit` et `gh auth status` mentent alors. Reset : `gh api -i <endpoint> | grep -i x-ratelimit`.
2. **Lister = GraphQL paginé** : `pullRequests(states: OPEN, first: 100)` ; REST sur la seule tranche actionnable.
3. **Un rouge se classe au log** (T20) : « `Always-on guards -- N organes, 1 checkout` » est l'agrégat des organes.
4. **Rouge après `update-branch`** : `gh api repos/jsboige/CoursIA/compare/<fix_sha>...<head> --jq .status`. `ahead` ou `identical` → rerun `--failed` du run enfant ; sinon `update-branch`, sous le frein de la file CI.
5. **Un champ absent fait échouer le filtre** (fail-closed), jamais une valeur sentinelle qui passe.
6. **Frein « file > 120 »** : calculé sur les runs créés dans les 2 dernières heures, par heure de création, jamais sur `total_count` (zombies `status=queued`).
7. **GraphQL à 0 fausse B.0** (rc=1) et `--template` (rc=2 `UNKNOWN`) : mesurer d'abord le quota (item 21).
8. **Relire le fil de fermeture d'ai-01** (`state` en GraphQL) avant des verdicts de fond. Campagne densité gelée (veto #17040) : la chercher par corps (`See #13410`) et par titre (`densité in:title`, `densite in:title`), sortir ses READY du paquet.
9. **Une REPAIR peut détruire le notebook** : compter par cellule les items de `source` sans `\n` final (dernier exclu), base contre tête. Forte hausse en code = lignes jointes : bisecter, réserve 🔴, DM au porteur et à ai-01. 1 à 3 en markdown : bruit.
10. **Un READY de plus d'une heure se re-gate** avant renvoi à ai-01 : une tête inchangée ne prouve pas un dossier vivant.
11. **Crible de fond avant tout paquet**, base contre tête, cellule par cellule : sources effondrées (item 9) ; sortie de code réduite de plus de 30 % ; marqueurs de dégradation (`disponible : False`, `fallback`, `sautée`, `Traceback`) ; identifiants Python accentués (tokenize `NAME`).
12. **Avant chaque paquet, PR par PR, dans le quart d'heure** : `python scripts/check_adjoint_prevalidation.py N` rc=0 et `check_unaddressed_nits.py N` rc=0 (le gate ne relance pas B.0) ; re-stamp des dossiers morts ; puis envoi.
13. **Seul un dossier vivant protège une PR** : un dossier refusé (rc=1) ne protège rien, le tien mort non plus. Relancer le gate avant chaque post (étape 6.1), partager les PRs sur `workspace-CoursIA-3`, générer toujours avec `--template`.
14. **Passe d'accents = diff par jetons** en cellule code : identifiant renommé d'un seul côté = `NameError` ; chaînes changées à sortie identique = sortie périmée (C.2). Chercher aussi docstrings anglaises accentuées et capitales passées en casse de phrase. Une levée étroite ne vaut pas pour toute la PR.
15. **Un rerun ne rafraîchit pas sa base** : lire `HEAD is now at … Merge X into Y` au log et `git merge-base --is-ancestor <sha du fix> Y`. Fix absent : seul un événement `pull_request` (push ou update-branch) le récupère, sur décision d'ai-01.
16. **`scope: pass` se confronte au diff** : les chemins que le body dit livrés sont dans `pulls/N/files` (lire chaque écart en contexte). Avant tout stamp, lire le `verdict:` du dernier dossier : un BLOCKED de fond de l'autre attestant se vérifie, se relaie à la lane, se re-stampe une fois le body corrigé. PR touchant `.lean` ou `agent_tests/prover/` : lignes B.1 à B.3 au body, même non applicables (`count_code_sorry.py`).
17. **Restaurer « à l'identique » restaure les défauts de position** : les nombres de chaque markdown restauré sont dans la sortie de la cellule de code qui précède ; 0 hit = lecture déplacée. Un workflow `pull_request` aux types par défaut (`secret-scan.yml`) ne recalcule sa merge ref que sur `synchronize` ou `reopened`.
18. **Mesurer et poster en deux appels séparés**, en lisant la mesure entre les deux. `MSYS_NO_PATHCONV=1` pour toute commande `ref:chemin`.
19. **`timeout` sur toute commande réseau** : `timeout 20`, ou `timeout 60` (gate, fetch lourd), et le paramètre `timeout` de l'outil Bash ; une attente réseau par appel ; sorties au scratchpad, jamais `/tmp_*`. Après un blocage : réarmer le cron, poster un `[INFO]` sur `workspace-CoursIA-3`, répondre par DM au titulaire et à ai-01, puis reprendre la file.
20. **Rouge de runner = annotation, pas durée** : `gh api repos/jsboige/CoursIA/check-runs/<job>/annotations`, niveau `failure` (« lost communication », « Out of memory » ; step `Run tests` à `conclusion=null`). Prévenir le propriétaire de l'infra ; rerun après correction de l'hôte.
21. **`gh api rate_limit` ment sur GraphQL** : mesurer par `gh api graphql -i -f query='query{rateLimit{remaining resetAt}}'`. Un B.0 rc=1 ne se consigne que si la sortie commence par `BLOCKED`, pas `Traceback`. Porte fermée : avertir les trois dashboards (heure du reset).
22. **Un advisory rouge interdit READY** : le gate le compte dans `latest-wins-green`, et la PR passe `mergeable_state: unstable` ; ce n'est pas un bloqueur de merge (T47). Dossier BLOCKED, et le paquet d'ai-01 nomme l'advisory, pas un défaut de PR.
23. **Exercice = cellule code stub** : avant `domain: pass` sur un notebook neuf, chaque `### Exercice N` est suivi d'une cellule `code`.
24. **Base non-`main`** : `gh api "repos/jsboige/CoursIA/pulls?state=all&head=jsboige:<baseRefName>"`. `MERGED` ou `CLOSED` → `scope: fail`, geste de lane : `gh pr edit N --base …` si merge commit, `git rebase --onto origin/main <ancienne tête de base>` si squash. Levée citant un SHA absent de la PR : `commits/<sha>/branches-where-head` ; parent = tête de la PR et aucune source de cellule code touchée → `git push origin <sha>:refs/heads/<branche de la PR>`, sinon la ré-exécution C.2 revient à la lane.
25. **PR gate rouge sur une cause redevenue verte** (titre sans `DWELL`, aucun autre rouge ni run en cours), ou `DWELL` échu sans balayage : `gh run rerun <run id du PR gate>`, ni push ni `update-branch`.
26. **Rejeu refusé, balayage aveugle** : `--failed` refusé sur un run `success` → `gh run rerun --job <job id>` (id du check-run ; lecture en `filter=all`). Avant de compter sur le balayage, lire « open PRs inspected: » de son dernier run : à 0 ou très sous le pool, lever les DWELL échus à la main.
27. **Lever, relire, re-stamper** :
    - levée en **voix nue** : ni préfixe de rôle ou de lane, ni marqueur de réserve (🟡/🔴 nu, `**BLOCKED**`, « contredit »). Forme sûre : « Levée de la réserve NNNN du secrétaire (lane …, tête `xxx`) : … » ;
    - avant `domain: pass`, comparer `metadata.papermill.parameters` entre base et tête (`FORCE_RETRAIN`, `USE_CACHE`) ;
    - règle déjà livrée par une PR sœur : arbre de `git merge-tree --write-tree origin/main <tête>` ;
    - un `[OVERRIDE]` d'ai-01 postérieur à un BLOCKED appelle un re-stamp : comparer en masse (GraphQL, `reviews(last:5, author:"myia-ai-01")`) sa date à celle du dernier `[ADJOINT PREFLIGHT]`. Un OVERRIDE de l'auteur de la PR ne compte pas : re-review de la persona ;
    - heredoc toujours quoté : `<<'EOF'`.
28. **Figure, jumelles, levées** :
    - **regarder** la figure (`Read` sur le PNG de `git show <tête>:<chemin>`) et la croiser avec les métriques : courbes plates, `Correlation: nan`, quantiles vides = prédicteur constant, point de merge si la prose annonce une plage. PNG d'environ 2,5 Ko = cadre vide ;
    - deux PRs d'une lane sur un notebook : `git merge-tree --write-tree origin/main A`, `commit-tree`, puis `merge-tree` de B ; CONFLICT dans les deux ordres → ai-01 tranche ;
    - table LIFT-READY : citer la review qui constate le correctif, sans re-mesurer ;
    - après retarget ou rebase, `git diff --stat <nouvelle base> <tête>` contre les chiffres du body : `domain` reste à `fail` tant qu'ils divergent.
29. **Un `SUCCESS` imprimé peut mentir** : chercher `Aborting`, `error: external command`, `(aucune sortie)`, `0 verdicts`, puis comparer base et tête ligne par ligne. Un advisory rouge se lit au log ; tombé sur l'infra, `gh run rerun <id> --failed` avant le stamp.
30. **Cinq formes qui coûtent un cycle** :
    - `supersedes` prend la position du commentaire dans le fil, lue dans le refus du gate, jamais son id ;
    - un refus de post laisse le commentaire : régénérer `--template`, reposter (jamais un PATCH), nommer l'avorté en prose ;
    - une PR empilée n'a jamais de `PR gate`, aucun rejeu ne le crée : fusionner la base, retargeter sur `main`, attester ; d'ici là, BLOCKED avec preuve de domaine exécutée en local à la tête exacte ;
    - un commit de contenu annule l'approbation antérieure : le dossier le dit et en demande une à la nouvelle tête ;
    - `checks: BLOCKED` = minuteur (aucun geste) ou file saturée (`STARVED`, un runner) : lire le log du gate avant de nommer.
31. **Économies et gardes de rejeu** :
    - `approved_without_dossier.py --json` une fois en début de cycle, jamais au milieu (il vide GraphQL) ; le reste en REST ;
    - avant de rejouer, `gh run list --commit <sha> --json attempt` : pas de second rejeu en file ;
    - run `cancelled` : `gh run list --commit <sha> --json databaseId,status,conclusion,created_at` ; un run plus récent du même workflow `queued`, `in_progress` ou `success` serait annulé par le rejeu : ne pas rejouer.

## Consignation sur workspace-CoursIA-3

Mémoire de travail à trois : décisions rendues, tells fondateurs, blockers actifs, lot en cours. Chaque consigne porte quoi, preuve (comment ID, run ID, mesure), qui attend quoi. Y font foi : le coordinateur sur ses arbitrages, le titulaire sur l'assignation des tranches, le secrétaire sur l'état vérifié. Rien d'éphémère n'y va (rapports de cycle), rien de durable ne reste ailleurs.

## Amélioration continue (mandat user 2026-09-21)

Un tell fondateur va au dashboard, puis dans une PR dédiée (geste ici, mesure dans la page de détail), jamais sur `main` en direct. Trois défauts muets à chercher : un instrument qui réimplémente un organe (`git grep` le geste dans `scripts/` avant d'écrire du jq de verdict), une absence sur un échantillon prise pour une propriété de l'API, une forme d'appel gh non canonique (`-f body=` interdit, `gh-posting-hygiene` HARD 1).

## Cron

Un seul cron session-only à 30 min portant `/adjoint-secretary`. `CronList` avant tout réarmement ; un cron expire après 7 jours, et le slot devient silencieusement idle.
