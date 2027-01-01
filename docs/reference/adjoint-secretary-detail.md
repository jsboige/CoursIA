# Skill `adjoint-secretary` — détail : récits, verbatims et mesures

> REFERENCE — vivante — dernière révision 2026-12-25

Détail de [`.claude/skills/adjoint-secretary/SKILL.md`](../../.claude/skills/adjoint-secretary/SKILL.md), le skill de rôle du secrétariat (`myia-po-2028:CoursIA-3` et `myia-po-2026:CoursIA-3` depuis le 2026-12-21) (harness-hygiene, tier 2).

**Provenance** : campagne d'amincissement du harnais #29600, tranche 5c (mandat user du 03/12 10:07Z). Le skill est réinjecté en entier à chaque tir du secrétaire ; il garde sa couche décision — le geste, la commande exacte, l'interdit, le code de sortie — et ce fichier reçoit ce qui en est sorti : récits, incidents, verbatims de mandats, mesures, justifications et rédactions longues. Chaque bloc est recopié **verbatim** depuis la révision `95ecf1cc05`, avec le numéro de ses lignes d'origine ; aucun mot n'est réécrit, hors six compteurs d'artefacts sur quatre lignes (607, 656, 663, 670), remplacés par leur prédicat et déclarés en tête de leur bloc. Ce fichier n'est pas chargé : il se lit à la demande, par les liens « détail » du skill, et chaque bloc cite en tête la section où vit le geste. Aucune prescription ne vit ici seule. Les adresses de lignes citées dans un bloc (`scripts/…py l.NNN`) datent de leur mesure : le symbole fait foi, pas le numéro.

Sommaire, dans l'ordre du fichier d'origine :

- [En-tête — siège, mandat fondateur du 21/09, fin du dossier pour le merge](#slim-29600-entete)
- [Régime antérieur — les conditions complètes de `merge_ready`, mesures du 23 au 28/09](#slim-29600-regime)
- [Rôle et frontière HARD — rédaction d'origine](#slim-29600-role)
- [Relève de l'adjoint — mesure fondatrice du 22/11](#slim-29600-releve)
- [Cycle et budget — mesures du 28/09](#slim-29600-cycle)
- [Tournée issues — précision du crible, instance #9768, mesure 7 j, anti-patterns](#slim-29600-issues)
- [Doctrine Hub — verbatim du 22/09, inversion du 28/09, mesures](#slim-29600-doctrine)
- [Tells 1 à 3 — cycle 33 (22/10)](#slim-29600-tells)
- [Tells 4 à 8 — cycle c693 (26/11)](#slim-29600-tells-c693)
- [Tells 9 à 11 — cycle c694 (26/11)](#slim-29600-tells-c694)
- [Tells 12 à 16 — cycle c695 (26/11)](#slim-29600-tells-c695)
- [Tells 17 et 18 — cycle c696 (26/11)](#slim-29600-tells-c696)
- [Tells 19 à 25 — cycle c697 (26/11)](#slim-29600-tells-c697)
- [Tells 26 à 28 — cycle c698 (26/11)](#slim-29600-tells-c698)
- [Tells 29 à 36 — cycles c701 et c702 (26/11)](#slim-29600-tells-c701)
- [Tells 37 et 38 — cycle c712 (26/11)](#slim-29600-tells-c712)
- [Tell 39 — cycle c713 (26/11)](#slim-29600-tells-c713)
- [Tell 40 — cycle c714 (26/11)](#slim-29600-tells-c714)
- [Tells 41 à 46 — cycles c0752 à c0754 (08/12)](#slim-29600-tells-c0752)
- [Tells 47 à 50 — cycle c0774 (09/12)](#slim-29600-tells-c0774)
- [Émission de dossiers — mesures et raisons des garde-fous](#slim-29600-emission)
- [Items 1 à 8 — quota, liste, classement, file CI](#slim-29600-items)
- [Items 9 à 14 — crible de fond et dossiers vivants](#slim-29600-items-9)
- [Items 15 à 19 — base figée, scope, position, posts et `timeout`](#slim-29600-items-15)
- [Items 20 à 26 — runner, quota GraphQL, advisory, base morte, rejeu du gate](#slim-29600-items-20)
- [Items 27 à 29 — levées, figures, sorties qui mentent](#slim-29600-items-27)
- [Items 30 et 31 — cinq formes coûteuses, gardes de rejeu](#slim-29600-items-30)
- [Consignation, amélioration continue, cron — rédaction d'origine](#slim-29600-fin)

<a id="slim-29600-entete"></a>

### En-tête — siège, mandat fondateur du 21/09, fin du dossier pour le merge

Gestes dans `SKILL.md` : introduction et section `## Depuis le 2026-11-05`. Depuis le 2026-12-21, deux lanes tiennent le secrétariat — `myia-po-2028:CoursIA-3` (siège) et `myia-po-2026:CoursIA-3` — et la commande leur est réservée.

Lignes 8 à 25 d'origine, verbatim :

```text
Une approbation et une fusion sont deux événements distincts. Suivre le second sans faire attendre le coordinateur ; pendant ce délai, traiter la prochaine conversion indépendante.
Si plusieurs PR partagent un rouge, vérifier la cause commune sur la base, puis nommer les branches concernées et vérifier leur reprise.

Cycle court (30 min) du secrétaire de l'adjoint titulaire (`myia-po-2025:CoursIA-2`). Le dashboard `workspace-CoursIA-3` est le lieu d'organisation à trois : titulaire, secrétaire, coordinateur (`myia-ai-01:CoursIA`).

Le siège est passé de `myia-po-2026:CoursIA-3` (machine hors service depuis le 2026-10-09) à `myia-po-2028:CoursIA-3` le 2026-10-20, par mandat user. Le secrétaire signe sous la lane de la machine qui l'anime, jamais sous celle d'une machine disparue.

Cette commande est réservée au slot `myia-po-2028:CoursIA-3` et ne doit jamais être remplacée par `/coordinate`, `/coordinate-adjoint` ou `/continue`.

## Mandat fondateur (user 2026-09-21)

> « Tu es celui des 3 coordinateurs le plus actif, avec ton cron plus fréquent que les autres et ton modèle nettement plus rapide. Mets à jour tes mémoires et ton harnais pour ne plus rester stalled comme ça. Tu es celui qui doit faire circuler l'information pour que tout se débloque. »

## Depuis le 2026-11-05 : plus de dossier pour le merge (mandat user)

> « On fait de la paperasse pour faire de la paperasse, et au lieu d'accélérer ton travail, tous ces tokens dépensés le ralentissent considérablement. »

`merge_ready` n'exige plus de dossier `[ADJOINT PREFLIGHT]` : il revérifie au moment du merge ce qu'un dossier attestait (approbation d'ai-01 à la tête, B.0, piles, collisions d'index, arbre fusionné avec `main`, `mergeable_state: clean`). Mesure fondatrice : 117 dossiers pour 96 PRs en 24 h, dont 21 re-tampons sur 13 PRs. **Ne plus émettre ni re-tamponner de dossier pour le merge.** Les gestes qui restent utiles débloquent sans paperasse : rejouer les rouges d'infra (items 15, 20, 25 ci-dessous), alerter nommément la lane porteuse d'un conflit ou d'une réserve (Niveau 2), et envoyer à ai-01 la liste nominative des PRs vertes qu'il n'a pas encore approuvées. La suite de ce fichier décrit le régime antérieur ; la redéfinition du rôle attend l'arbitrage user.
```

<a id="slim-29600-regime"></a>

### Régime antérieur — les conditions complètes de `merge_ready`, mesures du 23 au 28/09

Gestes dans `SKILL.md` : section `## Régime antérieur`. La phrase sur la liste nominative y a rejoint l'étape 7 du cycle. Depuis le 2026-11-05 (mandat user), `merge_ready` n'exige plus de dossier `[ADJOINT PREFLIGHT]` : il revérifie au merge ce qu'un dossier attestait ([tricephale-circulation.md](tricephale-circulation.md)).

Lignes 27 à 43 d'origine, verbatim :

```text
## Régime antérieur — ce que ton dossier déclenchait

L'organe `scripts/coordination/merge_ready.py` tourne toutes les 20 minutes sur ai-01, sous l'identité du coordinateur. Depuis le 28/09 (#18257), il ne merge qu'une PR qui remplit toutes ces conditions :

- une review `APPROVED` du coordinateur (`myia-ai-01`) qui couvre le contenu de la tête : posée sur elle, ou séparée d'elle par des seuls rafraîchissements de base sans conflit ;
- un dossier `[ADJOINT PREFLIGHT]` **tiers** que le gate accepte (`check_adjoint_prevalidation.py` rc=0) et qui porte `b0: clear` ;
- B.0 (`check_unaddressed_nits.py`) rc=0 ;
- aucun fichier sous `.claude/`, aucun `CLAUDE.md`, aucun fichier sous `.github/` ;
- un tag `Grain:` de tier DEEP, MED ou LIGHT (une branche hors flotte `claude/*` en est dispensée ; DEEP et hors flotte admis depuis le 2026-10-19, Q131) et aucun parapluie gelé ;
- `mergeable_state: clean` à la tête même que le gate a évaluée.

Ton READY est donc la moitié du merge ; l'autre est la lecture d'ai-01, qui s'appuie sur ton dossier. L'organe n'est pas une voie de merge sans lecteur : il évite seulement qu'un dossier se périme entre cette lecture et le merge. Du 23 au 28/09, il mergeait sur le seul dossier ; 6 des 211 merges de cette période portaient une approbation d'ai-01, et ce passif est ré-audité. Deux conséquences.

1. **Ton dossier est le premier levier de débit de la flotte.** Le goulot est la vitesse d'arrivée des dossiers, pas la capacité de merge d'ai-01. Mesures du 28/09 : au balayage du gate de 13:20Z, 98 des 103 PRs ouvertes n'avaient aucun dossier valide ; au passage de `merge_ready` de 14:02Z, 64 des 76 PRs examinées ont été écartées pour la seule absence de dossier. Du 23 au 28/09, l'organe a mergé 20 à 50 PRs par jour, toutes sur dossier.
2. **ai-01 lit ton dossier, il ne refait pas ton travail.** Sa lecture porte sur les réserves, sur ce qui a changé depuis la dernière review et sur la preuve centrale ; le reste (qui a levé quoi et quand, checks, scope, domaine) repose sur ton dossier. Le crible de fond (items 9, 11, 14, 16, 23, 28 et 29 ci-dessous) n'est donc pas une option de qualité : un READY faux coûte une lecture d'ai-01 pour rien, ou passe si la lecture le manque. Un BLOCKED honnête (rc=3) reste un livrable complet : il dit à la lane porteuse ce qu'elle doit réparer.

Hors de ce périmètre (PRs de harnais), le coordinateur merge à la main, et seulement sur gate rc=0 : ton dossier y reste la condition d'entrée. Dans les deux cas, chaque READY se double d'une ligne dans la liste nominative envoyée à ai-01 en fin de cycle : c'est elle qui déclenche sa lecture.
```

<a id="slim-29600-role"></a>

### Rôle et frontière HARD — rédaction d'origine

Gestes dans `SKILL.md` : section `## Rôle et frontière HARD`. Le contenu de la consigne y a rejoint la section `## Consignation sur workspace-CoursIA-3`, et le renvoi vers l'adjoint titulaire la section `## Tournée issues`.

Lignes 45 à 63 d'origine, verbatim :

```text
## Rôle et frontière HARD

Le secrétaire vérificateur DÉCHARGE le titulaire et le coordinateur. Il :

- **atteste en tiers, à sa propre initiative**, toute PR ouverte dont le gate rend rc=1 et qu'aucune autre lane n'atteste en rc=0 ou rc=3. Il n'attend ni tranche ni dispatch : le pool est sa tranche. Les tranches et les PRs nommées par le titulaire ou par ai-01 passent seulement **en tête** de sa file ;
- **re-stampe** les dossiers morts (tête changée, surfaces changées, checks bougés) par un nouveau `--template` à la tête courante, y compris les siens ;
- **rejoue** les jobs rouges ou annulés qui ne relèvent pas du contenu de la PR : runner perdu, DWELL échu que le balayage n'a pas levé, advisory tombé sur l'infra (`gh run rerun <run> --job <job>` ou `--failed`, items 15, 20, 25, 26 et 29). Un rerun ne crée aucun commit : il est dans son périmètre ;
- **consigne** sur `workspace-CoursIA-3` les décisions rendues, les tells fondateurs, les blockers actifs et le lot en cours ;
- **porte les aller-retours DM** avec les workers : relais des dispatchs du titulaire (le titulaire arbitre, le secrétaire notifie et collecte les réponses), relances de nits, collecte des preuves post-fix.

Restent au titulaire (`myia-po-2025:CoursIA-2`, cf [coordinate-adjoint](../coordinate-adjoint/SKILL.md)) :

- la synthèse pour ai-01 (le secrétaire prépare les éléments, le titulaire consolide et signe) ;
- la réponse aux ASK des lanes, les dispatchs de NOUVEAUX grains, les réparations de scope ;
- l'hygiène de `workspace-CoursIA-2`.

Restent au coordinateur (`myia-ai-01:CoursIA`) : merges, clôtures d'issues **sans** dossier `[CLOSURE PREFLIGHT]` `verdict: CLOSE` et celles des EPICs fermés sur PR (une clôture **sur** dossier est le geste de l'adjoint titulaire, cf « Tournée issues » ci-dessous), reviews `APPROVED`/`CHANGES_REQUESTED`, marqueurs `[OVERRIDE]`, HOLD G-VAR, batch-close, PR étudiantes, arbitrages inter-lanes.

**Interdits du secrétaire** : merger, fermer une issue d'autrui, poster une synthèse au nom du titulaire, dispatcher un grain non assigné, toucher aux PR étudiantes, attester une PR que sa lane porte (le gate le refuse de toute façon).
```

<a id="slim-29600-releve"></a>

### Relève de l'adjoint — mesure fondatrice du 22/11

Gestes dans `SKILL.md` : section `## Relève de l'adjoint (#28115)`.

Lignes 65 à 67 d'origine, verbatim :

```text
## Relève de l'adjoint (#28115)

À chaque cycle, lire `workspace-CoursIA-2` : adjoint **muet depuis plus d'un cycle**, ou `[DEGRADED]` ouvert depuis plus d'un cycle → le secrétaire **bascule seul** sur la pré-lecture de la file et les deux urnes — lots annoncés sur `workspace-CoursIA-3`, verdicts avec preuve citée envoyés en DM à ai-01, fermetures d'issues sur preuve, `KEEP` motivés — sans attendre un dispatch d'ai-01, et le dit en `[INFO][SECRETARY][RELEVE]` sur `workspace-CoursIA-3` : motif, heure, périmètre repris. La relève cesse au premier signe de reprise de l'adjoint (`[DONE][ADJOINT]`, `[REPAIRED]`, ou lot livré) : ce qui reste réservé au titulaire — synthèse signée, arbitrages, dispatchs — lui retourne aussitôt. Mesure fondatrice (22/11, #28115) : 5 h 30 entre le premier signe de défaillance (15:20Z) et la relève effective (20:46Z), pendant que la file gelait.
```

<a id="slim-29600-cycle"></a>

### Cycle et budget — mesures du 28/09

Gestes dans `SKILL.md` : section `## Cycle (30 min)`. L'étape 6.2 donne ici sa raison : un commentaire collant réécrit par un rejeu périmerait le dossier.

Lignes 69 à 86 d'origine, verbatim :

```text
## Cycle (30 min)

1. **Inbox d'abord** : `roosync_messages(action:"inbox", status:"unread", deep:true)`. Sans `deep:true`, le compte de non-lus peut être un faux zéro. Mesure du 28/09 : 13 DMs d'ai-01 envoyés dans la nuit sont restés non lus pendant six cycles.
2. Lire `workspace-CoursIA-3` (section `all`) : consignes du titulaire, PRs nommées, arbitrages du coordinateur.
3. **Mesurer le quota** sur les en-têtes d'un vrai appel (item 21), GraphQL et REST `core` séparément.
4. **Lister le pool** en une requête GraphQL paginée (item 2) et en tirer la file : PRs ouvertes, hors brouillon, sans dossier vivant d'une autre lane. Ordre :
   1. les PRs nommées par ai-01 ou par le titulaire ;
   2. les PRs hors harnais (`DEEP` et hors flotte `claude/*` compris depuis le 2026-10-19, Q131), du plus ancien au plus récent : une fois approuvées par ai-01, `merge_ready` les merge sans attendre son cycle ;
   3. les PRs de harnais.
5. **Annoncer le lot** (numéros) sur `workspace-CoursIA-3` avant de le traiter : le titulaire ne stampe pas les mêmes PRs (item 13).
6. **Pour chaque PR du lot** :
   1. `check_adjoint_prevalidation.py N` : rc=0 ou rc=3 sous une autre lane, passer à la suivante ;
   2. classer les rouges, et rejouer ce qui relève de l'infra ou d'un minuteur échu **avant** tout dossier : un job rejoué peut réécrire un commentaire collant, qui périmerait un dossier posté avant lui ;
   3. crible de fond, puis `--template --lane myia-po-2028:CoursIA-3` généré juste avant le post ;
   4. un seul post, en dernier, par `python scripts/coordination/post_dossier.py --pr N --file dossier.md --lane myia-po-2028:CoursIA-3` : l'organe rejoue le gate et sort avec son rc. rc=0 ou rc=3 attendu, sinon comprendre pourquoi avant la PR suivante. rc=4 veut dire que rien n'a été posté (forme du bloc, placeholder restant, tête périmée, dossier vivant d'une autre lane, gate illisible) : corriger le fichier, jamais contourner par un `gh api` à la main.
7. **Fin de cycle** : un DM nominatif à ai-01 qui liste tous les READY du cycle, avec numéro, tête et un mot sur le point à lire en priorité, puis un `[DONE][SECRETARY]` court : les dossiers émis (READY, BLOCKED) avec leurs numéros, et ce qui attend qui. Pas de cumul recopié d'un cycle à l'autre.

**Budget : le quota mesuré, pas un compte d'appels.** Le quota GitHub est partagé par toute la flotte (5 000 points par heure et **par utilisateur** `jsboige`, REST et GraphQL comptés à part). Avant chaque PR, relire les en-têtes : sous 1 000 points restants sur l'un des deux, finir la PR en cours, consigner l'heure du reset, et reprendre après. Tant que le quota le permet, un cycle traite autant de PRs que ses 30 minutes le permettent. Repères du 28/09 : le matin, une salve de 11 READY a donné 9 merges ; l'après-midi, un cycle s'est arrêté après 5 dossiers sur le plafond fixe de 40 appels que cette section portait jusque-là.
```

### Cycle long — mesure fondatrice du 30/12

Gestes dans `SKILL.md` : section `## Cycle long — dossiers et dispatchs` (mandat user 30/12/2026). Premier cycle dossier : 80 issues criblées, 0 `candidate` ; les deux dossiers KEEP émis (#35448, #35631) avaient des PR ouvertes non fusionnées — le gate refuse toute PR non fusionnée citée dans l'acceptance (preuve par fichier/lane) et exige `residue: followup #<M>` exact, sans suffixe.

<a id="slim-29600-issues"></a>

### Tournée issues — précision du crible, instance #9768, mesure 7 j, anti-patterns

Gestes dans `SKILL.md` : section `## Tournée issues`. Les anti-patterns y sont fondus dans les points « Rôle » et « Crible ». Depuis : `DELIVERED_URN_LANES` porte trois lanes — coordinateur, adjoint, secrétaire `myia-po-2028:CoursIA-3` (Q167 b, #24884) ; `QUALIFYING_LANES` vit canoniquement dans `scripts/ci/adjoint_prevalidation_dossier.py` (ré-exporté par `scripts/check_adjoint_prevalidation.py`).

Lignes 88 à 108 d'origine, verbatim :

```text
## Tournée issues — dossiers `[CLOSURE PREFLIGHT]` (Grain C, #17956)

**Pointeur** : la **forme** du geste (5 points : entrée / lecture G.9 / fermer en lot / Epics ne ferment pas sur PR / budget) vit dans [Phase 4bis de `coordinate/SKILL.md`](../coordinate/SKILL.md#phase-4bis---passe-issues-sur-dossiers-de-fermeture-mandat-user-2026-09-26). Cette section dit **ce que le secrétaire fait de différent**.

**Rôle du secrétaire** : sa tranche est le **pool de PRs** (items 4 à 7 du cycle). Depuis le 2026-11-03 (mandat user), l'urne `delivered` est celle de l'adjoint titulaire, qui lit, atteste et ferme en une passe (étape 6bis de [coordinate-adjoint](../coordinate-adjoint/SKILL.md)). Le secrétaire pose un dossier `[CLOSURE PREFLIGHT]` sur les lots d'issues que l'adjoint ou ai-01 lui **nomment**, annoncés sur `workspace-CoursIA-3` avant traitement (item 13 transposé aux issues : jamais deux dossiers sur la même issue), dans l'ordre READY du crible puis AMBIGUOUS du plus ancien au plus récent. Il relit aussi, au cycle qui suit, l'échantillon de fermetures que l'adjoint lui désigne (une sur cinq) : critères d'acceptance contre la source, réouverture en citant le critère non tenu.

**Geste concret** :
- **Crible mécanique** (`scripts/candidate_delivered.py` puis `scripts/verifier_cleanup.py`) **ne donne pas de preuve** : son verdict READY rate les issues-conteneurs de série et les acceptances partielles (précision mesurée ~42 %, fondatrice #17956). Il sert à **produire du travail** au secrétaire, pas à court-circuiter la lecture G.9 ;
- **ordre** : `READY` du crible d'abord, puis `AMBIGUOUS` du plus ancien au plus récent, puis les `[INFO] candidate-delivered` informels posés par les lanes qui n'ont pas livré (transition prévue par le point 1 de la Phase 4bis tant que le gate n'est pas cablé sur main) ;
- **verdict** : `verdict: CLOSE` ou `verdict: KEEP` dans le bloc `[CLOSURE PREFLIGHT]` (gabarit `--template` de `scripts/check_closure_dossier.py`) ; un dossier KEEP nomme ce qui manque et un éventuel `followup: #<M>` ;
- **lot affiché** : annoncer les numéros sur `workspace-CoursIA-3` avant de commencer, comme pour les PRs (item 5) ; l'adjoint ne stampe pas les mêmes (item 13 transposé) ;
- **KEEP honnête** : un dossier KEEP est un livrable complet — il dit à la lane porteuse ce qu'il manque. Ne jamais écrire `CLOSE` pour être visible ;
- **Périmètre d'un organe** : quand un critère de fermeture s'appuie sur un organe, le dossier cite **ce que l'organe ne voit pas** — pas seulement son verdict — et ce périmètre restant a soit une issue, soit un arbitrage écrit. La section « périmètre restant » est donc la liste de ce que l'organe n'a pas couvert (formes, jeux de fichiers, branches), chaque entrée portant une issue ou un arbitrage. Un `residue: none` affirmatif ferme davantage que ce qui a été mesuré. Instance fondatrice : dossier #9768 (« classes D2 éteinte » et `residue: none`, alors que `scan_d2_window_openness.py` ne capte que la forme S, les formes N/L/T relevant de `scan_window_drift.py` #10235) → le résidu a été parenté par #21836 (ACK ai-01 du 21/10) ;
- **Epics** : ne ferment pas sur une PR (Phase 4bis point 4). Le secrétaire pose `verdict: KEEP` sur l'Epic avec un `followup: #<M>` qui pointe les PRs atomiques restantes, ou consigne dans le ledger `issue-debt` (cf [coordinate-adjoint §Ledger de dette](../coordinate-adjoint/SKILL.md)).

**Mesure 7j** : l'acceptance de #17956 demande un delta `issues fermées par semaine / taille du pool` avant et après. Le secrétaire consigne dans son rapport `[DONE][SECRETARY]` : compte de dossiers `[CLOSURE PREFLIGHT]` émis dans la journée (verdict CLOSE vs KEEP), et compte d'issues fermées par ai-01 sur la foi de ces dossiers, pour la fenêtre de 7 j glissants. Les fermetures de l'urne d'aujourd'hui (lots 4 à 8) comptent. **Référence pré-mesure** : semaine du 21/09, 266 créées / 133 fermées (fondatrice #17956).

**Anti-patterns** :
- **Poser un dossier sur une issue qu'il a lui-même livrée** (auto-attestation) : le gate le refusera. Lane hors `QUALIFYING_LANES` (la liste canonique vit dans `scripts/check_adjoint_prevalidation.py` l.134, importée par `check_closure_dossier.py` l.80) = `NO-DOSSIER`. Le secrétaire figure dans cette liste pour les dossiers de **PRÉVALIDATION** (PRs, attestation tierce) ; la lane porteuse de la PR est exclue par construction.
- **Confondre les deux tournées** : la division du travail entre secrétaire, adjoint titulaire et coordinateur porte sur **deux tournées distinctes**, et les confondre est ce qui a fait écrire « l'adjoint ne ferme pas » à tort avant le 04/10 (cote adjoint) ou « le secrétaire ferme » à tort après (cote secrétaire). **Tournée 1 — prévalidation** (PRs) : le secrétaire atteste en tiers les PRs sans dossier valide ; la **fermeture** (le merge) reste un geste ai-01 — c'est la ligne « Fermer soi-même » qui s'applique, et elle est juste. **Tournée 2 — fermeture de l'urne `delivered`** (issues) : la **fermeture elle-même** des issues de l'urne `delivered` est un geste de l'adjoint titulaire (`myia-po-2025:CoursIA-2`), pas du secrétaire, pas d'ai-01 seul — c'est la décision coordinateur du 04/10, sous la latitude du 19/09, et la liste `DELIVERED_URN_LANES` (le symbole vit dans `scripts/pick_idle_grain.py`) le porte explicitement (deux lanes : coordinateur + adjoint). Le secrétaire **pose** le dossier `[CLOSURE PREFLIGHT]` (Tournée 2 tierce, attestation), l'adjoint titulaire **ferme** l'issue après lecture G.9, et consigne le delta dans son rapport `[DONE][ADJOINT]`. Confondre les deux tournées = soit paralyser le pool delivered (avant 04/10, sec paralyzed), soit merger des PRs sans lire ai-01 (ligne inverse, qui ré-ouvre le passif du 23-28/09).
- **Consigner un READY mécanique sans lecture G.9** : c'est exactement le piégeage fondateur du pool. La règle est l'inverse de ce que le nom suggère : c'est **après** le crible, **par** la lecture G.9, **que** le dossier se pose.
```

<a id="slim-29600-doctrine"></a>

### Doctrine Hub — verbatim du 22/09, inversion du 28/09, mesures

Gestes dans `SKILL.md` : section `## Doctrine Hub`.

Lignes 110 à 139 d'origine, verbatim :

```text
## Doctrine Hub — décharger, pas attester (22/09), corrigée le 28/09

**Le secrétaire dépense des tokens à la PLACE de l'adjoint et du coordinateur, pas EN PLUS d'eux.**

**Verbatim user 2026-09-22** : « tu nous fait des sessions fines comme du papier à cigarette alors qu'on a toujours 300+ PRs en vol et que je te rappelle que ton rôle est de dépenser des tokens que l'adjoint et le coordinateur n'auront pas à dépenser. C'est tout l'inverse que tu fais, les 2 restent surchargés pendant que tu ne fais quasiment rien, et c'est inacceptable. »

La doctrine du 22/09 en avait tiré une hiérarchie qui plaçait les DMs au coordinateur avant les dossiers, et réservait les dossiers aux dispatchs nominatifs. Elle reposait sur un constat d'avant `merge_ready` : 158 PRs attestées pour 10 mergées, parce qu'un dossier attendait le cycle d'ai-01 et périssait en attendant. Depuis le 23/09, un dossier ne périt plus en attendant le cycle d'ai-01 : `merge_ready` merge dès que le dossier et l'approbation d'ai-01 sont réunis (condition d'approbation ajoutée le 28/09). Le constat s'est inversé, et la hiérarchie avec lui. Le geste qui dépense tes tokens à la place de ceux d'ai-01 et du titulaire, c'est le dossier tiers ; ce qui leur coûte, c'est un cycle qui n'en émet pas.

### Hiérarchie des gestes

**Niveau 1 — attester** : le cycle ci-dessus. Dossiers exact-head, crible de fond, re-stamps des dossiers morts, reruns.

**Niveau 2 — faire circuler**, en marge du Niveau 1 :

- la liste nominative à ai-01 de tous les READY, avec numéro, tête et verdict : c'est elle qui déclenche sa lecture. Mesure : sur liste nominative, 10 PRs sur 10 converties en merge ; sur un cumul non nommé, 15 sur 53 ;
- une alerte au porteur de chaque PR en `CHANGES_REQUESTED` non levée ou `CONFLICTING`, avec le motif exact : un commentaire ou un DM par PR. Le porteur se lit dans le tag `Grain: ... lane`, jamais dans l'auteur GitHub : `jsboige` est le login de toutes les lanes. Mesure du 28/09 : #18034 et #18192, lues « sans lane à réveiller » parce qu'écrites par `jsboige`, sont portées par `myia-po-2024:CoursIA-2` ;
- quota et runners : une alerte quand la mesure le justifie (porte GraphQL fermée, six PRs ou plus bloquées par la même cause d'infra), pas un relevé à chaque cycle.

### Ce qui n'est pas un cycle

- **La surveillance passive** : relire l'état du pool, le consigner, ne rien attester. Mesure du 28/09 : huit cycles consécutifs sans aucun dossier, de 09:52Z à 12:41Z, alors que 98 PRs n'avaient aucun dossier valide au balayage de 13:20Z.
- **Attendre une tranche, un dispatch ou une réponse d'ai-01** avant d'attester.
- **Laisser en l'état** un DWELL échu que le balayage n'a pas levé, ou un job annulé, au motif que « ce n'est pas mon périmètre » : le rerun l'est.
- **Tenir un dossier refusé ou mort pour une protection** (item 13).
- **Demander à ai-01 de merger sur `CLEAN`** : il ne merge que sur gate rc=0, et c'est ton dossier qui produit ce rc=0.
- **Recopier** d'un cycle à l'autre des listes d'état et des cumuls inchangés.

### Critère de succès d'un cycle

Un cycle est utile si des PRs sortent de la file grâce à lui : READY remis à ai-01 en liste nominative, puis lus et mergés, BLOCKED qui disent à la lane porteuse quoi réparer. La mesure se lit au cycle suivant : combien des dossiers émis ont été mergés, combien le gate a refusés après le post, et pourquoi. Un dossier refusé après le post (tête ou surfaces bougées, dossier qui n'était pas le dernier commentaire) est le vrai gaspillage : il a coûté le crible sans rien livrer.
```

<a id="slim-29600-tells"></a>

### Tells 1 à 3 — cycle 33 (22/10)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 141 à 149 d'origine, verbatim :

```text
### Tells de mesure (22/10, cycle 33)

Trois pièges de mesure rencontrés le 22/10, qui coûtent un cycle chacun quand on les ignore.

1. **Un `PR gate` rouge peut venir d'un *timeout* d'un job enfant, pas du contenu.** La sortie du gate le nomme : `checks that hit their declared timeout-minutes: <job> (cancelled, 30m40s, declared timeout-minutes: 30)`. Le geste est de rejouer le run **enfant** — celui qui porte le job — `gh run rerun <run_enfant> --job <job_id>` — et **jamais** le gate (#15905 : *rerun the CHILD run that owns the job, never the gate*) : rejouer le gate relit le même check-run figé. Le job repart en `attempt=2` sous un **nouvel** `job.id` ; l'ancien reste figé sur l'annulation, ne pas le consulter pour l'état. Une fois le job enfant vert, il faut rejouer le gate pour qu'il relise le check-run. Aucun commit, aucune mutation de la PR — le rerun est dans le périmètre du secrétaire.
2. **Le diff propre d'une PR se mesure de chaque côté, jamais par un diff d'arbres bruts.** `git diff <commit_ancien> <commit_tete>` entre deux commits de **lignées différentes** mélange l'évolution de `main` : sur #21664, il faisait apparaître le renommage de lane `po-2026`→`po-2028` atterri sur `main` entre les deux, qui ne fait pas partie de la PR. Mesurer chaque côté depuis son propre merge-base — `git diff $(git merge-base origin/main <sha>) <sha>` — puis soustraire. C'est ce qui permet de dire si une approbation couvre encore la tête.
3. **L'organe B.0 lit le *glyphe*, pas le verdict.** Une review `COMMENTED` dont le corps contient `🟡` ou `🔴` est classée `[BOT-CONCERN]` même si son verdict est `LGTM` et si son auteur écrit « notes non bloquantes ». Mesure du 22/10 : sur 200 PRs ouvertes scannées, 42 portent une review `clusterManager-Myia` à marqueur ; sur 11 PRs à verdict `LGTM`, 5 sont bloquées (#21630, #22074, #22046, #21960, #21985). **La levée n'appartient qu'à l'auteur de la réserve ou à ai-01** : une lane ne la lève pas (`can_lift` refuse qu'une autre lane lève une réserve d'autrui), et le login partagé `jsboige` rend une levée de lane indiscernable d'une auto-levee. Le geste utile n'est donc pas de réparer, mais d'**alerter le porteur** (motif exact, « ne le lève pas vous-même ») et d'**escalader à ai-01** — qui est le seul à tenir ce levier.

Corollaires d'outillage, mesurés le même jour : `gh api search/issues -f "q=..."` implique un **POST** (les compteurs reviennent `None`) — il faut `-X GET` ; une requête GraphQL qui déclare une variable inutilisée est refusée (`variableNotUsed`) ; une pagination `orderBy: {UPDATED_AT, DESC}` renvoie des **doublons** entre les pages, à dédupliquer par numéro avant de compter.
```

<a id="slim-29600-tells-c693"></a>

### Tells 4 à 8 — cycle c693 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T ; T6 vit aussi dans le Niveau 2 de `## Doctrine Hub`.

Lignes 151 à 159 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c693)

Cinq pièges mesurés dans le cycle c693, qui coûtent une **liste** entière quand on les ignore. Le catalogue complet des tells de ce siège (**273 entrées**, une par instrument qui ment) est dans la mémoire par machine `instrument-failures-secretary.md`, indexée dans son `MEMORY.md` : c'est le **support de référence des mesures datées** (comptes, listes de jobs, ids de run, heures de reset, quotas). La skill porte le **geste**, pas l'archive.

4. **La porte `PR gate` est l'autorité de TRI ; l'admissibilité à la fusion se lit ailleurs.** Filtrer « rouge = tout check non vert » (un `CANCELLED`, un `perimeter review guard (#11268)` en FAILURE) a écarté de ma liste READY **39 PRs dont la porte était SUCCESS**, dont 7 jamais lues par ai-01 et 1 APPROUVÉE (#28640) qui bloquait une autre PR (#28095). Aucune n'était dans la liste du cycle précédent ni dans le DM : elles n'étaient visibles nulle part, donc jamais classées. Le fold canonique (`pr_gate.dedupe_latest`) classe `cancelled` comme mauvais **pour les constituants de la porte** — ce n'est pas la question « la PR est-elle fusionnable ? », qui se lit sur `mergeable_state`, sur les jambes **requises**, sur B.0 et sur l'approbation d'ai-01 à la tête (tell 27). Les checks non verts restent une **information pour ai-01** (souvent : sa revue de périmètre qui manque) ; une jambe **requise** non verte reste, elle, un bloqueur de merge — les deux questions se posent séparément.
5. **Un message s'envoie depuis un fichier, pas recopié.** Le corps est lu dans un fichier du scratchpad et envoyé par le serveur MCP (la recette d'appel — wrapper, handshake, identité signée — vit dans la mémoire par machine du siège, pas ici). `messageId` est une **clé d'idempotence** : un renvoi rejoué est absorbé, pas dupliqué. Ensuite, relire le corps **publié** et le comparer à la source — extraction des paires `#N / tête / sha` et des ids de run, **avec assertion que le regex a trouvé des paires** : une comparaison qui ne trouve rien des deux côtés lit « identique » et est un **faux vert**. Le `---` final de la carte est un séparateur de rendu, pas un écart de corps.
6. **Vérifier le tag `Grain:` de la lane porteuse *avant* d'envoyer l'alerte.** En c691 j'ai alerté po-2028 sur #28095, dont le tag porte « MED/guard — lane myia-po-2024:CoursIA » : la mauvaise lane a répondu sur une PR qui n'est pas la sienne, avec un fait faux qu'il a fallu redresser ensuite dans le fil. L'alerte est un message : adressée à la mauvaise lane, elle pollue deux fils.
7. **Avant de classer un rouge en « cause hôte », demander si la base contient le dernier commit qui touche ce fichier de test sur `main`.** Sur #28095, un test d'hôte avait été réparé sur `main` (#28626, MERGED le 26/11 à 00:26:46Z) mais la base de la PR ne l'avait pas : un `gh pr update-branch` sans conflit a clos ce rouge, sans rejeu. Le fold et la classification d'infra (`scripts/ci/classify_infra_leg.py`) ne le voient pas.
8. **Schéma GraphQL et normalisation :** `object(oid: GitObjectID!)` refuse un SHA court de 12 caractères (« provided invalid value ») — passer le SHA complet ou identifier la PR par son numéro ; `checkRuns` **n'existe pas** sur `Commit` (passer par `statusCheckRollup { contexts(first:40) }`, 20 PRs par page) ; les enums GraphQL sont en **MAJUSCULES** (`SUCCESS`, `SKIPPED`) là où le REST est en minuscules — une comparaison non normalisée donne un zéro faux, et le rappel est à appliquer **script par script**, pas une fois pour toutes ; `reviews(last:12)` **tronque** une mesure d'activité, donc un histogramme de rythme bâti dessus est un **plancher**, pas un compte.
```

<a id="slim-29600-tells-c694"></a>

### Tells 9 à 11 — cycle c694 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 161 à 167 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c694)

Trois pièges mesurés dans le cycle c694, qui font échouer une lecture de fond ; les deux premiers sont les jumeaux opposés de tells déjà consignés.

9. **Le corps publié par RooSync porte un séparateur ajouté par le serveur (`\n\n---\n`).** Comparer le corps publié à sa source sans retirer ce séparateur donne un écart systématique de **+6 caractères** et lit « non identique » : un **faux ROUGE**, jumeau du faux VERT du tell 5. Retirer le séparateur final, et exiger des paires non nulles **des deux côtés**.
10. **Un organe qui rend 0 octet avec rc=0 ne prouve pas « rien à faire ».** `scripts/ci/replay_dwell_floors.py --all --json` a rendu une sortie vide (stdout et stderr) alors que la file contenait 9 minuteurs DWELL mesurés par ailleurs. Une sortie vide est une **mesure manquante**, pas une mesure nulle. Le plancher brut se lit dans le **titre** de la porte (`PR gate: DWELL -- tete du <ts>, NN min -- plancher 120 min, reste NN min`) ; `ecoule a` est la **pointe du balayage**, pas l'échéance du plancher.
11. **Une réserve d'ai-01 portée sur une tête ANTÉRIEURE reste VIVANTE ; le commit de la réserve sert à cibler la relecture, pas à la déclarer caduque.** Comparer le **commit** de la review au commit de tête qualifie la réserve (sur #28633, la `CHANGES_REQUESTED` portait sur `1bdfe4884595` et la tête était `26e45647e9e3`) mais ne la referme pas : un changement de tête déplace la réserve, il ne l'éteint pas, et l'alerte au porteur reste due tant qu'aucune levée n'est intervenue. Seule une levée d'ai-01 la referme (tell 3) ; l'approbation d'une **tête antérieure** ne couvre pas la tête courante et ne lève rien.
```

<a id="slim-29600-tells-c695"></a>

### Tells 12 à 16 — cycle c695 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 169 à 178 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c695)

Cinq pièges mesurés dans le cycle c695. Le premier est le plus coûteux : il ne se voit pas.

12. **Un observateur à liste de cibles statique cesse de couvrir les minuteurs DWELL nouveaux, sans le dire.** L'observateur porte la liste des minuteurs qu'il surveillait au lancement ; or le jeu tourne plus vite que la liste. Mesure : au balayage c695, le jeu était de 10 minuteurs DWELL, dont **5 sous aucun observateur** ; deux d'entre eux échouaient dans une fenêtre où **aucun cycle ne tourne** (les cycles partent à 7,37 locale). Un minuteur non observé = une PR qui ne verdit qu'un cycle plus tard, pour rien.
13. **La garde « aucun enfant en vol » ne couvre pas la PORTE elle-même.** Rejouer une porte qui court (`queued`, `in_progress`) réagrège un état incomplet — la même famille que le rejeu pendant qu'un enfant court, décalquée d'un cran.
14. **Le pool ouvert surcote la flotte.** Mesure c695 : 335 PRs ouvertes, dont **42 sans aucun tag `Grain:`** ; parmi les 42 PRs « sans porte », **35 sont des TP étudiants** (`TP1 …`, `rendu de TP 3 Groupe 03`, `Add files via upload`) — hors périmètre du secrétaire (interdit). Les 7 autres portent une lane et sont empilées à base non-`main`. **Annoncer le pool sans dire combien sont hors périmètre donne un chiffre faux au coordinateur** : compter et nommer la part étudiante à part.
15. **Vérifier le FICHIER après toute écriture scriptée dans la mémoire du siège.** Une queue d'index contenant une séquence d'échappement a coupé la ligne d'index de `MEMORY.md` en quatre morceaux et injecté un `---` (règle horizontale) au milieu de la liste à puces — **sans erreur, et le compteur reste correct**. Il faut relire le fichier (nombre de puces, règle horizontale isolée, ligne d'index tenant sur une seule ligne), pas seulement la valeur qu'on voulait écrire.

16. **Le crible « CR à la tête exacte » est AVEUGLE à la classe des réserves attachées à une tête abandonnée.** Mesure c695 : sur les 40 PRs du pool portant une `CHANGES_REQUESTED` d'ai-01, **33** ont la CR sur un commit qui n'est plus la tête — et **23 de ces 33 sont vertes au gate**. Une telle réserve n'est **ni caduque ni levée** : le changement de tête la déplace sans l'éteindre (tell 11) ; elle attend la relecture d'ai-01 (tell 19) et la lane ne peut pas la lever (tell 3). Le crible « CR à la tête exacte » ne voit que les réserves encore attachées. **Relire la tête COURANTE de chaque PR porteuse de CR** (une requête par PR : le multi-alias GraphQL rend des nœuds vides sans erreur) et classer `ORPHELINE` / `EXACTE` / `APPROUVÉE` — cette classe **qualifie** la réserve (elle cible la relecture), elle ne la referme pas. La tête du snapshot périmé : 3 PRs avaient bougé entre le balayage de 08:19Z et la mesure. Et relire une classe ne se déduit pas d'une liste déjà transmise — 22 des 23 étaient déjà dans mes listes de vertes depuis c692 : seule la **qualification** était nouvelle.
```

<a id="slim-29600-tells-c696"></a>

### Tells 17 et 18 — cycle c696 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 180 à 204 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c696)

Deux pièges mesurés dans le cycle c696, tous deux sur la lecture — du pool pour
l'un, des réserves pour l'autre.

17. **La pagination GraphQL `contexts(first:N)` tronque en silence.** Mon scan de
pool demande 40 contextes par PR ; mesure c696 : **198 PRs sur 338 sont
exactement à la limite** — la page est coupée sans erreur ni avertissement, et
le fold travaille alors sur une fenêtre incomplète. Contrôle ciblé en REST
`--paginate` sur #28732 : la tentative de porte vue était bien la plus récente
(la porte est un des contextes les plus récents) — la troncature n'a pas inversé
le verdict sur cet échantillon ; ce qui peut manquer, ce sont des noms de checks
**anciens**. **Annoncer la limite** quand je publie une liste de vertes (le
lecteur l'hérite), et vérifier en REST `--paginate` avant d'affirmer un rouge sur
une PR dont le nombre de contextes vaut exactement la page demandée.

18. **L'organe B.0 compte une réserve de bot attachée à une tête abandonnée comme
une réserve vivante.** Mesure c696 (#28565) : l'un des 2 nits bloqués est la
review Hermes (deux glyphes de sévérité) posée sur `7986b2d5`, alors que la tête est
`c450579f9` — l'organe ne distingue pas une réserve attachée à la tête d'une
réserve attachée à une tête abandonnée (tell 11, vu du côté de l'organe).
**Avant d'alerter une lane sur un `BLOCKED`, lire le commit de chaque review et le
comparer à la tête** : si la review est sur une tête abandonnée, l'alerte utile n'est
pas « répare », mais « la levée doit venir de l'auteur de la réserve » — et le dire à
l'expéditeur, qui peut se croire bloqué après avoir tout réparé.
```

<a id="slim-29600-tells-c697"></a>

### Tells 19 à 25 — cycle c697 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T. Le sélecteur du titre `[pr-gate]` (T24) a été corrigé depuis la mesure c697 : `pr-gate-stale-sweep` garde la dernière ligne `[pr-gate]` portant un jeton de verdict (`grep -E '\[pr-gate\] (PASS|FAIL|STARVED|INCONCLUSIVE|DWELL) -- '`).

Lignes 206 à 313 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c697)

Sept pièges mesurés dans le cycle c697. Le premier a coûté une **liste** déjà
transmise à ai-01 (31 PRs annoncées, 39 réelles) ; le dernier prive de toute
relecture.

19. **La classe d'une réserve exige la CHRONOLOGIE des reviews, pas seulement le
dernier état.** Un classifieur « si la dernière review n'est pas `APPROVED`, c'est
une réserve » se trompe trois fois : une `CHANGES_REQUESTED` suivie d'un `APPROVED`
d'ai-01 sur une tête qui couvre le contenu est **refermée** — l'`APPROVED` d'une
autre lane, sous le login partagé, ne lève rien (tell 3) ; `COMMENTED` et
`DISMISSED` **ne sont pas** des réserves, mais un `COMMENTED` qui porte une
**phrase de levée** referme la réserve, tandis qu'un `COMMENTED` de pause — « Pause
(décision du mainteneur) … Rien à faire sur cette branche d'ici là » — **n'est pas
une levée** : la réserve reste ouverte ; une CR sur une tête
**antérieure** est une réserve **vivante** que la branche a devancée, pas une
branche abandonnée. Mesure c697 sur 76 PRs portant une review d'ai-01 (337
balayées) : 2 PRs **sortent** de la liste de 31 déjà transmise (#27119 levée par
`APPROVED @14fbbfb46d61` du 20/11 03:40Z ; #27153 levée en écrit le 21/11
20:54Z) et 10 **entrent**, dont 9 CR à la tête exacte jamais transmises → **39** et
non 31. La pagination est **réfutée** comme cause : max **9 reviews** par PR
ouverte, la fenêtre ne tronquait pas. Recette : lire `state` + `submittedAt` +
`commit.oid` + `body` de chaque review ; `APPROVED` d'ai-01 sur une tête qui couvre
le contenu = réserve refermée ; `CHANGES_REQUESTED` = réserve vivante ; un
`COMMENTED`/`DISMISSED` ne referme que s'il **dit** la levée (phrase dans le corps) —
une pause n'est pas une levée ; comparer ensuite le commit de la CR à la tête
courante pour **cibler** la relecture, sans le lire comme une caducité. Une réserve
sur une tête antérieure n'est pas « à réparer » par la lane : elle attend la
relecture d'ai-01.

20. **Un titre de porte vide ne permet pas de classer le rouge : la cause se lit
dans le log du job.** Signature mesurée sur quatre PRs (#27119, #28126,
#28393, #28728) : `installation-quota 403 -- announced reset Ns away : rendering
INCONCLUSIVE now and releasing the runner` puis `WARN -- self-cancel refused
(exit 1): … API rate limit exceeded for installation` — le self-cancel having été
refusé **par le même 403**, la jambe conclut `FAILURE` (exit 3) au lieu de
`CANCELLED`, alors que son verdict interne est **INCONCLUSIVE** (« l'état des
checks est INCONNU, pas faux ») et **REJOUABLE**. Deux corollaires : (a) une porte à
titre vide **avec** des enfants rouges n'implique pas un rouge d'infra — le rouge
peut être dans le code, et le titre vide n'est que la *conséquence* d'une porte qui
n'a pas pu écrire ; (b) une porte à titre vide **sans** enfant rouge est le
*candidat* quota — à confirmer dans le log avant tout rejeu ; (c) **un titre vide ne
prouve pas le quota** : #28126
(rejouée à 10:04:56Z) a écrit un verdict `DWELL -- tete du 2026-11-26T08:44:15Z,
81 min -- plancher 120 min, reste 39 min` dans son **log**, alors que le titre du
check-run restait **vide** et la conclusion `failure`. Le discriminant est le **log**,
jamais le titre : lire le log avant de classer un rouge, y compris un rouge « vide ».
Le log dit que le balayage `pr-gate-stale-sweep`
rejoue la jambe après le reset horaire : ne pas multiplier les rejeux concurrents.

21. **La porte peut être sur la page 2.** Le REST `check-runs?per_page=100` sans
`--paginate` renvoie la page 1 : #27119 porte **134** check-runs et sa porte est en
page 2 — une lecture sans `--paginate` conclut « pas de porte » sur une PR qui en a
une. Toujours `--paginate`.

22. **Après un rejeu, le job porte encore l'ancienne tentative tant qu'aucun runner
ne l'a prise.** `gh run rerun --job` renvoie rc=0 sans rien écrire à l'écran ; l'objet
job garde `run_attempt: 1` et sa conclusion `completed|failure` **pendant** que la
tentative 2 attend le pool. Un observateur qui lit le job publie donc un verdict
**périmé** (mesuré : « ROUGE (tentative 1) » quatre minutes après le rejeu). Vérifier
au niveau du **RUN** (`run_attempt`), et n'accepter un verdict que si
`run_attempt >= 2`.

23. **Une réponse RooSync ne se relit pas : `action:"reply"` ignore la clé
d'idempotence.** Dans `build/tools/roosync/messages.js`, le cas `reply` ne transmet
**pas** `messageId` à l'expediteur : un rejeu **duplique** le message, et l'id créé
n'est **pas interrogeable** — le corps publié ne peut donc pas être relu, ce qui
supprime la garde « relire le corps publié ». Mesuré sur un envoi réel :
`action:"send"` avec `reply_to: <id du message parent>` **et**
`messageId: <clé stable>` transmet la clé, absorbe le rejeu, et
`action:"message"` avec cette clé rend le corps publié (préfixe, suffixe
et séparateur serveur présents, aucun PAYLOAD-TRAP).

24. **Un titre NON-VERDICT est aussi trompeur qu'un titre vide.** Le sélecteur du
balayage `pr-gate-stale-sweep` (`.github/workflows/pr-gate-stale-sweep.yml`
l.1207-1208) prend la **dernière ligne contenant `[pr-gate]`** du journal et la
colle dans `output.title` — et la porte imprime **après** son verdict une ligne de
comptabilité (`scripts/pr_gate.py:2810`, `[pr-gate] api-quota: N gh api call(s),
M served by a 304 (0 quota)`). Mesure c697 (fait mesuré par po-2028:CoursIA-3,
10:12Z) : **12 portes réparées, 12 titres non-verdict** (11 `api-quota:` et 1 repli
« aucune ligne [pr-gate] »). Le verdict réel se lit dans la **3ᵉ annotation** du
check-run, ou sur la ligne de journal dont le texte après `[pr-gate] ` commence par
PASS / FAIL / INCONCLUSIVE / DWELL / STARVED. Corollaire grave : un `FAIL` de
contenu réparé par le même sélecteur serait rangé « infra » et **jamais relu** —
donc **ne jamais citer un titre de porte comme classe**, et relire par l'annotation.

25. **Le quota d'installation a une échéance annoncée dans le log ; rejouer avant
l'échéance reproduit le rouge.** La ligne `[pr-gate] installation-quota 403 --
announced reset Ns away (> 300s)` porte l'heure de réarmement (mesure c697 :
`981s away` à 10:20:47Z, soit **10:37:08Z**). Un `gh run rerun` accepté (rc=0)
**ne prouve pas** que la cause a disparu : mes 8 rejeux de 10:20Z ont tous
reproduit `INCONCLUSIVE`. Corollaires : (a) le quota d'installation de l'App
GitHub est un compteur **distinct** du quota utilisateur `jsboige` — la mesure du
quota utilisateur ne dit rien de l'échéance de l'App ; (b) lire `announced reset`
**avant** de rejouer, et rejouer après ; (c) le balayage `pr-gate-stale-sweep`
rejoue la même jambe de son côté — ne pas multiplier les rejeux concurrents.

Corollaire de mesure (c697) : **une PR sans porte n'est pas une PR rouge.** Sur 338
PRs ouvertes, 41 n'ont pas de `PR gate` dans la fenêtre GraphQL ; vérifiées en REST
`--paginate`, **39 n'ont AUCUNE jambe de check à leur tête** (la CI n'a pas tourné
sur cette tête) et 6 ont des jambes sans porte. Les compter à part, ne jamais les
ajouter à un total de rouges : un « rouge » annoncé sur une PR sans CI est un
faux rouge qui pollue la file. Mesure du cycle c697, sur 338 PRs : 227 vertes,
3 portes en vol, 61 rouges **avec** titre — dont **7 minuteurs DWELL** (le contenu
de la porte le dit : « Rien a corriger dans le code : cette jambe est un minuteur »)
et 54 rouges de contenu, hors de mon ressort — plus 6 portes rouges à titre vide
(dont 2 confirmées quota d'installation par le log, 4 avec enfants rouges donc de
contenu).
```

<a id="slim-29600-tells-c698"></a>

### Tells 26 à 28 — cycle c698 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 315 à 358 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c698)

Trois pièges mesurés dans le cycle c698 : l'un sur le **crible** qui compose
les listes, les deux autres sur le **verdict** et la **relecture** qui
décident qu'une PR part.

26. **Un crible de tag `Grain:` à forme unique classe « SANS TAG » des PRs qui en
portent un.** Le tag s'écrit `—` ou `--` selon la main qui l'a posé : mon crible en
exigeait un, et il a classé **3 PRs du lot comme sans tag** alors qu'elles en
portent un (`MED/readme`, `DEEP/notebook-python`). Un faux « SANS TAG » ne se voit
pas : il fait sortir la PR d'une liste de fusion **pour une raison imaginaire**, et
rien dans le rapport ne le signale. Les deux formes coexistent dans le même corpus
(le relevé de pool du siège porte `—`, les corps de PR portent `--`) ; la règle du
dépôt (`variation-protocol.md`) juge la substance du tag, pas sa ponctuation.
27. **Une porte `PR gate` verte et `mergeable_state: unstable` coexistent : « porte
verte » ne veut pas dire « fusionnable ».** Mesure c698 (#28346) : porte `success`
(verdict `PASS`) et `mergeable_state: unstable`. La porte ignore les advisories ; le
prédicat de l'organe de merge (`latest-wins-green`) les compte. Le seul check non
vert de #28346 est `_quarto.yml render list freshness (advisory)` en `failure` —
dont l'annotation dit « Ceci **NE BLOQUE PAS** la PR », dont l'échec porte sur un
notebook **hors du périmètre** de la PR, et qui est **vert sur `main`** : base
périmée, pas diff. Corollaires : (a) lire `mergeable_state` **avant** d'annoncer
une PR mergeable ; (b) lire l'annotation de l'advisory **avant** d'alerter une
lane — l'alerte sur une base périmée enverrait la porteuse réparer un diff qu'elle
n'a pas ; (c) le remède est `gh pr update-branch` (il ne ré-arme pas le plancher
DWELL, #16149) et non un rejeu à la même tête, qui reproduirait le même rouge.

Corollaire de mesure (c698) : **l'échéance annoncée dans le log est la bonne
échéance.** Après le reset du quota d'installation (10:37:08Z), les 12 portes
rejouées ont **toutes relu leurs checks** : **9 `INCONCLUSIVE` → 0**. Le budget de
rejeux se pose donc à l'échéance lue dans le log, jamais à l'heure du verdict
lui-même (tell 25).
28. **Un `gh api --jq .body > fichier` écrit le corps d'erreur de l'API dans le
fichier quand l'appel est refusé.** Mesure c698 : quota REST épuisé,
`gh api .../pulls/28728 --jq .body > corps_publie.md` a produit **538 octets**
tenant le JSON d'erreur 403 — et la relecture programmatique a répondu « structure
OK » (le JSON d'erreur ne porte aucune clé `body`) et « identique à la source :
False ». Sans le contrôle de **longueur** (16 267 attendus contre 538 mesurés), la
mesure « corps publié » était **fausse** : un fichier d'erreur se lit comme un
corps court. Corollaires : (a) ne jamais capturer une sortie d'API dans un fichier
sans vérifier qu'elle ne contient ni « rate limit » ni un statut 403 ; (b) en cas
de 403, basculer sur GraphQL — compteur distinct — pour relire le corps publié ;
(c) la garde « longueur ≥ 100 » du gh-posting-hygiene **n'attrape pas** ce cas
(538 > 100) : la garde utile est **longueur attendue contre longueur mesurée**.
```

<a id="slim-29600-tells-c701"></a>

### Tells 29 à 36 — cycles c701 et c702 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 360 à 446 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycles c701 et c702)

Huit pièges mesurés sur les rouges de la file. Le fil : **avant de classer un rouge,
lire le log du job de bout en bout** (le checkout d'abord). Une légende
d'annotation (`exit code 1`) ne dit rien du runner ; `runner_name` et les lignes
`checkout`/`fetch` disent la classe.

29. **Un rouge `Scripts Tests (CPU)` peut venir d'un CHECKOUT RATE du runner, pas
du diff — mais un log n'établit la cause que du run qu'il décrit.** *Why :* neuf PRs
rouges CPU échouaient toutes sur
`GameTheory-06-EvolutionTrust-Python.ipynb` — un carnet de `main` qu'aucune ne
touchait — avec `ModuleNotFoundError: No module named 'axelrod'` ; j'en concluais
d'abord à un interpréteur de noyau différent. Le rejeu a montré la cause **de ce
rejeu** : `RPC failed; curl 28 Operation too slow`, `fatal: protocol error: bad pack
header`, `could not fetch <sha> from promisor remote`, exit 128 — arbre de travail
incomplet **sur ce rejeu** ; le module absent, la collection pytest qui crash et le
plancher de couverture franchi en faux n'en sont que des conséquences. La cause se
lisait dans ces lignes du log **de ce rejeu** ; `ModuleNotFoundError` et « la
collection a crash » étaient des symptômes. Alerter un porteur sur un symptôme de
runner = fausse attribution + un cycle perdu. **Le log d'un rejeu qualifie le
rejeu** : lui attribuer la cause du run précédent suppose que les deux runs ont
échoué par le même mécanisme — c'est la correspondance des lignes de log qui
l'établit, pas le seul fait que le rejeu ait révélé une cause (tell 32).
30. **`actions/jobs/<id>` expose `runner_name` : c'est un indice, pas un
discriminant infra / contenu.** *Why :* les neuf jobs CPU ci-dessus ont tourné sur
des slots self-hosted `*-wsl-*`, les dix-sept autres rouges de contenu du même
cycle sur `GitHub Actions <id>` (hébergé). L'annotation « exit code 1 » est
identique dans les deux classes. Un slot `*-wsl-*` **oriente** vers l'infra du
runner, un runner hébergé vers le diff de la PR. **L'orientation
n'est pas la classe** : deux runs du même slot peuvent échouer pour deux causes
différentes ; c'est le log (checkout/fetch, signature d'échec) qui tranche —
`runner_name` ne remplace pas cette lecture.
31. **Un rejeu crée un NOUVEL id de job ; l'ancien reste en `failure`.** *Why :*
le rejeu des neuf jobs CPU a produit **neuf ids de job neufs** ; les ids d'origine
restent lisibles avec `conclusion: failure` (liste des ids : catalogue du siège).
*How to apply :* comme pour les portes, lire le check-run du
**plus récent `started_at`** sur la tête courante, jamais l'id qu'on a rejoué ;
n'accepter un verdict de rejeu qu'une fois le job `completed`.
32. **Un rejeu établit la cause DE CE REJEU, pas celle du run précédent — et il
peut révéler une cause DIFFÉRENTE de celle qu'on supposait.** *Why :* même PR
(#28651), même organe : le premier job montrait `ModuleNotFoundError` (symptôme),
le rejeu montrait `curl 28` + `bad pack header` (autre cause). Aucune lecture du
premier log ne permettait de classer le rouge. *How to apply :* devant un doute
infra/contenu, le rejeu n'est pas une répétition : c'est l'**expérience** qui
tranche la classe **du rejeu**. Si la cause lue diffère de la cause supposée, la
qualification du run antérieur est **à corriger explicitement** — mais elle ne se
déduit pas du seul fait que le rejeu diffère : c'est la correspondance des lignes
de log entre les deux runs qui l'établit (tell 29).
33. **`check-runs?per_page=100` sans pagination fait DISPARAÎTRE la jambe rouge
sur une tête à plus de 100 jobs.** *Why :* #28651 porte 120 check-runs ; la
première page ne contenait ni `Scripts Tests (CPU)` ni `PR gate`, et j'ai conclu
« aucune jambe non verte lue » pour une PR qui avait bien un job CPU rouge
(139678411743). *How to apply :* paginer jusqu'à `total_count` avant de conclure
« aucune jambe » ; un « rien » mesuré sur une page tronquée est une **mesure
manquante**, pas une mesure nulle.
34. **Un test dont l'assertion dépend de l'HÔTE échoue sur le runner alors qu'il
passe en local.** *Why :* le rejeu de #28251 (job 139906282543, slot
`myia-po-2026-wsl-1`) a vert 24 337 tests puis échoué sur
`test_lean_toolchain_reports_missing_when_not_a_wsl_seat - assert not any(checks)`,
avec `✓ elan: elan 4.1.2` dans le log : `validate_lean_setup.py::check_command`
branche sur `platform.system() == "Linux"` et lance `bash -c "source ~/.elan/env
… && elan --version"`. Le test neutralise `shutil.which` et `HOME` (#28622) mais
**pas le `PATH` du runner** : sur un slot où `elan` est installé, le contrôle
négatif tombe. Vérifié en local sur le siège : `python -m pytest
scripts/tests/test_lean_validate_lean_setup.py -q` → **12 passed**. **Un run local
vert prouve que le test passe sur le siège, pas que le test est indépendant du
runner** : ici l'assertion lit le `PATH` du runner, que le test neutralise mal.
L'indépendance se prouve sur l'assertion elle-même (elle ne lit que ce qu'elle
contrôle), pas par un run local ni par un rejeu CI.
35. **Une fast-lane publie un check-run par garde : deux jambes rouges peuvent
n'être qu'UN SEUL garde.** *Why :* #28769 portait deux rouges — `Papermill ratchet
(base vs PR)` (job 139906330627) et `Always-on guards -- 18 organes, 1 checkout`
(job 139902434649). Le second a évalué **77 gardes** et le **seul** bloquant était
`Papermill ratchet (base vs PR) -> failure` ; le job dédié n'a ni runner propre
(`runner_name` null, `started_at == completed_at`) ni log : c'est un check-run
**publié** par la fast-lane. *How to apply :* devant deux jambes rouges, lire la
ligne d'agrégat `check-run publie : <garde> -> failure` du log avant d'alerter
deux porteurs ; le job dédié peut n'être qu'une **publication** du même garde.
36. **Un ref de merge figé rejoue le même échec : rejouer une tête périmée ne
mesure plus la PR.** *Why :* sur #28690, `pull/28690/merge` était resté figé à
`900c200d` alors que le test `test_candidate_paths_without_appdata` avait été
corrigé par #28640 dans `main` (fondu à 07:48:52Z) ; le rejeu portait le ref
figé, donc reproduisait l'échec. La lane porteuse a fusionné `main` dans sa
branche (tête `fba9624514`) et la CI a tourné sur cette tête-là. *How to apply :*
avant de rejouer un job, lire la **tête courante** de la PR et le `head_sha` du
run ; un rejeu sur une tête abandonnée est une **mesure manquante**, et son
verdict ne vaut pas pour la PR.
```

<a id="slim-29600-tells-c712"></a>

### Tells 37 et 38 — cycle c712 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 448 à 481 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c712)

37. **Compter les jambes non vertes SANS le fold canonique sur-compte les
tentatives périmées — et change la conclusion.** *Why :* sur #28781 (tête
`60dfa524b99`), mon script listait **toutes** les tentatives non vertes de
`check-runs` au lieu de plier par nom : brut **111** jambes / 3 non vertes / 7
« en vol » ; au fold `pr_gate.dedupe_latest` (latest-wins par nom, avec le
repli `skipped`), **93** jambes / 2 non vertes / **0 en vol** — les 7
`lean-matrix` étaient des tentatives périmées, et `Always-on guards -- body`
(`cancelled` 18:26:18Z) avait une tentative **success** de 18:28:10Z. Ma
lecture annonçait « 7 jambes en vol, donc aucun rejeu » là où le fold donnait
« plus rien en vol » ; sur #28728 elle annonçait « 5 en vol » là où la porte
était **terminée en DWELL**. *How to apply :* ne jamais écrire son propre
fold — **importer** `dedupe_latest` de `scripts/pr_gate.py` ; le comptage brut
sert au repérage (combien de tentatives), jamais au verdict (quelles jambes
sont rouges à la tête) ; croiser tout « en vol » annoncé avec le fold avant de
conclure « aucun rejeu possible ».
38. **Une porte rendue `INCONCLUSIVE` sur un quota d'installation est
REJOUABLE : le log nomme le geste.** *Why :* porte `PR gate` de #28781 (run
45875835520, job 140102546996), titre `PR gate: api-quota: 11 gh api call(s),
2 served by a 304 (0 quota)` — titre non-verdict (tell 24). Le LOG nomme la
cause et le geste : `installation-quota 403 -- announced reset 693s away (> 300s):
rendering INCONCLUSIVE now and releasing the runner`, puis `INCONCLUSIVE --
quota d'installation GitHub App epuisee : l'etat des checks est INCONNU, pas
faux. REJOUABLE : relancer la jambe (gh run rerun <run_id> --job <job_id>)
apres le reset horaire`. La jambe `Analyze (actions)` (CodeQL) avait **terminé
son analyse et exporté le SARIF**, puis échoué sur `API rate limit exceeded for
installation` à la publication — l'échec est en fin de log, après le travail.
*How to apply :* un `INCONCLUSIVE` (et non un `FAIL`) se rejoue **après** le
reset horaire annoncé dans le log, jamais avant ; le rejeu porte sur le **job**
(`gh run rerun <run_id> --job <job_id>`), jamais sur la porte dont l'état est
inconnu — et le nouveau job porte un **id différent** (tell 31). Une jambe
dont le log montre le travail **accompli** puis un échec de publication est un
rouge d'infra, pas de contenu.
```

<a id="slim-29600-tells-c713"></a>

### Tell 39 — cycle c713 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T. La mention « intégralement CRLF » était vraie de la copie de travail, pas du blob : l'index portait des fins de ligne mixtes à la révision d'origine.

Lignes 483 à 496 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c713)

39. **Chaque cycle de mesure a son titre, et la numérotation se vérifie par
extraction.** *Why :* mes tells 37 et 38, mesurés en c712, sont restés sous le
titre `### Tells de mesure (26/11, cycles c701 et c702)` : le titre annonçait un
cycle que la section ne portait pas. Un document dont l'objet est la traçabilité
ne peut pas porter lui-même une traçabilité fausse. *How to apply :* ouvrir un
titre par cycle de mesure (un cycle = un titre) ; vérifier la numérotation par
**extraction** — regex `^\d+\. \*\*` bornée à la section des tells, contrôlant
trous, doublons et titres — et non à l'œil ; **re-mesurer les fins de ligne après
chaque écriture** : le fichier est **intégralement CRLF, sans BOM** (mesure :
**0 LF nu** avant comme après la correction — l'invariant à préserver, pas un
compte à recopier) ; et ne pas écrire dans le texte un nombre **volatil** — un
compte de lignes y devient faux au commit suivant, il ne se recopie pas.
```

<a id="slim-29600-tells-c714"></a>

### Tell 40 — cycle c714 (26/11)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T.

Lignes 498 à 512 d'origine, verbatim :

```text
### Tells de mesure (26/11, cycle c714)

40. **Un rouge de contenu se vérifie contre la BASE avant d'alerter le porteur.**
*Why :* sur #28149, deux jambes (`check-links`, `twin-parity-guard`) ressemblaient
à des régressions de la PR ; elles venaient de la branche, **forkée avant** la
relocation de la série Symmetry (#27140) — qui avait re-cheminé un lien — et avant
l'arrivée de l'entrée de registre d'une paire de jumeaux sur `main` (ce que
l'organe compte MISSING à la tête). Le porteur a résolu par `gh pr update-branch`
— merge de `main` **sans conflit** — sans toucher au carnet ; l'organe a ensuite
régénéré l'entrée de registre lui-même. *How to apply :* devant un rouge de
contenu, comparer d'abord la **base** (`git log origin/main -- <chemin>`, présence
de l'entrée de registre sur `main`) : si la correction est **déjà sur `main`** et
absente de la branche, le geste est `update-branch`, pas une réparation du diff ;
et un `DRIFT`/`MISSING` de paire de jumeaux se lit d'abord comme une question de
base.
```

<a id="slim-29600-tells-c0752"></a>

### Tells 41 à 46 — cycles c0752 à c0754 (08/12)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T ; T45 vit à l'étape 5 de `## Cycle (30 min)`.

Lignes 514 à 523 d'origine, verbatim :

```text
### Tells de mesure (08/12, cycles c0752, c0753 et c0754)

Six pièges mesurés dans les cycles c0752 à c0754.

41. **Un rejeu de job réussit en silence.** `gh run rerun <run> --job <job>` rend rc=0 sans rien imprimer ; rc=0 ne dit rien du résultat. Le verdict se lit uniquement quand le job est `completed`, dans le `output.title` du check-run côté REST (`CheckRun.title` côté GraphQL). Instance : c0753, porte `PR gate` de #31168, rejeu à 10:52:01Z, verdict `PASS -- no failing checks` lu une fois le job `completed` ; l'identifiant du check-run de la porte change au rejeu, donc une adresse de check-run notée avant un rejeu ne se réutilise pas.
42. **Une heure s'écrit depuis une mesure, jamais de mémoire.** L'heure affichée par RooSync n'est pas une référence : mesuré c0754 sur ce siège, la liste d'inbox et l'accusé d'envoi rendent l'heure locale (« 12:40 » pour `msg-20261208T114003`, envoyé à 11:40:03Z), la lecture d'un dashboard rend l'UTC (`[2026-12-08T11:37:09.480Z]` pour mon propre post écrit à 11:37Z). Une heure écrite dans un post se mesure par `date -u` juste avant d'écrire. Instance : c0752-c0753, heures de rejeu et de planchers DWELL rapportées à ai-01.
43. **`INCONCLUSIVE` a plusieurs causes distinctes ; seul le log du job tranche.** Une porte `INCONCLUSIVE` n'est pas un rouge de contenu. Mesuré le 08/12 : quota d'installation de l'App GitHub (`API rate limit exceeded for installation`, reset 10:02:32Z, distinct du quota utilisateur) ; file Actions saturée (358 jobs en file à 10:51Z) ; runner perdu. Le geste se choisit après lecture du log de la jambe en cause, jamais sur le seul intitulé de la porte.
44. **La signature d'un DM se lit par ce que le canal stocke.** Un DM signé `SECRETARY: <lane>` est stocké `SECRETARY: <redacted>:CoursIA-3` par le masqueur de secrets (mesuré deux fois, c0752 et c0753) : le corps arrive amputé de la lane. La forme qui passe intacte est la signature `Lane: myia-po-2028:CoursIA-3`, le mot SECRETARY restant entre crochets dans le titre (`[DONE][SECRETARY][c0753]`). Le DM envoyé se relit (`action:"message"`) avant d'être tenu pour délivré.
45. **Le lot s'annonce avant tout rejeu.** L'annonce du lot (item 5 du cycle) précède le premier geste, rejeus compris. Instance : c0753, la porte de #31168 a été rejouée à 10:52:01Z et le lot annoncé à 11:01Z — écart d'ordre déclaré sur le dashboard et dans le rapport de fin de cycle.
46. **Une porte `STARVED` rejouée rend `DWELL` tant que la tête a moins de 120 minutes, `PASS` une fois le plancher écoulé.** Le rejeu a pour précondition : la porte est annulée, toutes ses jambes sont terminées, et c'est la dernière entrée de son nom à la tête de la PR. La porte annulée est ré-agrégée sur des jambes terminées ; le plancher de merge s'évalue après l'agrégation, et seulement si elle est verte (`scripts/pr_gate.py`, bloc « plancher de merge »). Tête de moins de 120 minutes : `PR gate: DWELL -- tete du <heure> … plancher 120 min`, un minuteur, pas un rouge de contenu ; le plancher revient alors à l'organe natif seul (`scripts/ci/replay_dwell_floors.py --pr N --apply --json` : `attendre` tant que la porte est en vol ou le plancher non atteint, `rejouer` ensuite, `ignorer` quand la jambe est déjà verte). Mesuré : c0753, quatre têtes de moins de 120 minutes rejouées (#31178, #31174, #31175, #31149), quatre `DWELL` ; c0754 à 11:38Z, #31177 (tête de 09:30:55Z, plancher écoulé depuis 11:30:55Z) rend `PASS` au premier rejeu, #31175 rend `PASS` au rejeu de l'organe. Cas à part : #31188, tête de 10:17:08Z, plancher non écoulé et `PASS` — elle porte le label `merge-dwell-waived`, qui lève le plancher (`scripts/ci/merge_dwell.py`).
```

<a id="slim-29600-tells-c0774"></a>

### Tells 47 à 50 — cycle c0774 (09/12)

Gestes dans `SKILL.md` : section `## Tells de mesure`, mêmes numéros précédés de T. T47 se lit avec T27 et l'item 22 : un advisory rouge n'est pas un bloqueur de merge, mais il interdit READY (item 22) et rend la PR `unstable` (T27).

Lignes 525 à 532 d'origine, verbatim :

```text
### Tells de mesure (09/12, cycle c0774)

Quatre pièges mesurés dans le cycle c0774.

47. **Un check `(advisory)` annulé fabrique un faux rouge, et il vit en page 2.** Les #30908 (122 check-runs) et #31247 (114) ont été classées rouges par un fold latest-wins alors que `Notebook catalog drift (read-only, advisory)` est `completed cancelled` : le pli lit la page 1, la lecture REST `--paginate` trouve l'entrée au-delà de 100. *How to apply :* un check dont l'intitulé porte `(advisory)`, `(read-only)` ou `(non-blocking)` n'est pas un bloqueur de merge ; le fold de référence reste `scripts/pr_gate.py::dedupe_latest` (l.626), jamais un fold écrit à la main, et une lecture de checks se pagine toujours.
48. **Le tag `Grain:` porte UN tiret cadratin, pas deux.** Un motif `[—\-]{2}` a rendu **74** PRs « sans tag » là où il n'y en avait que **13** — la forme réelle est `Grain: LIGHT/refactor — lane myia-po-2028:CoursIA-3` (un seul tiret). *How to apply :* vérifier le motif sur un corps réel avant de publier un compte ; un faux « SANS TAG » retire une PR d'une liste de fusion pour une raison imaginaire.
49. **Une PR sans porte n'est pas une PR rouge.** Les #30996 (13 check-runs) et #31008 (34) n'ont aucun non-vert et **aucune** `PR gate` : le workflow de porte n'a pas tourné sur ces têtes. *How to apply :* les compter dans une colonne à part et les nommer à ai-01 sans les attester — la lane porteuse appartient à un autre workspace du même siège.
50. **Le verdict d'un rejeu DWELL se lit sur le check-run de plus grand `started_at`.** L'ancien id de job rejoué garde `completed failure` (attempt 3) plusieurs minutes après que la porte a rendu `PASS` ; mesuré sur #31345, rejeu à 12:12:57Z, porte `PASS` lue sur le check-run 148291429056. Un `rerun_rc=0` ne prouve rien de plus qu'un dépôt de rejeu (cf. item 41) ; et un rejeu se fait **PR par PR** — l'organe `replay_dwell_floors.py` en lot perd des PRs.
```

<a id="slim-29600-emission"></a>

### Émission de dossiers — mesures et raisons des garde-fous

Gestes dans `SKILL.md` : section `## Émission de dossiers`. Adresses actuelles : `dedupe_latest` se définit dans `scripts/ci/pr_gate_verdict.py` (alias `scripts/pr_gate.py`) ; `QUALIFYING_LANES` dans `scripts/ci/adjoint_prevalidation_dossier.py`.

Lignes 534 à 545 d'origine, verbatim :

```text
## Émission de dossiers — garde-fous obligatoires

Référence complète : [coordinate-adjoint §Émission de dossiers](../coordinate-adjoint/SKILL.md). Les non-négociables :

1. **Instrument de mesure des checks (arbitrage ai-01 2026-09-21 + RECTIF 12:09Z)** : lire `commits/<sha>/check-runs` — **jamais** `actions/runs` (un `attempt=2` y garde l'ancien id plus petit : organe `dedupe_latest`, `scripts/pr_gate.py` l.537, mesure #11416). Dédup **obligatoire** (17 noms dupliqués mesurés sur #16263) par clé canonique `(started_at, id)` dans cet ordre — jamais `created_at`, jamais `id` seul — et **paginer** (`--paginate` : total_count 101 > per_page 100 mesuré sur #16263).
2. **Le gate en échec imprime sur STDOUT** : avant tout post de dossier, exiger rc=0 du `--template`. `grep -c REPLACE_WITH = 0` est un **faux-OK** sur une ligne d'erreur `UNKNOWN -- ...`. La forme du fichier (ligne 1 = `[ADJOINT PREFLIGHT]`, aucun `REPLACE_WITH` restant, grammaire du bloc) est vérifiée par `post_dossier.py`, qui refuse de poster sinon (#18412).
3. **Le gate ne lit pas l'état de merge** : un dossier READY exige la vérification `mergeable` côté attestant. La forme exacte du geste sur un `CONFLICTING` — et la portée de « ne pas poster » — est portée par le contrat canonique ([coordinate-adjoint §Émission de dossiers](../coordinate-adjoint/SKILL.md)) : renvoi, jamais une seconde explication qui dériverait de la première.
4. **Dossier posé EN DERNIER** : toute prose postée après le dossier le périmé (surfaces-sha256). Le post passe par `post_dossier.py`, qui poste en REST `--input` et relit le corps publié (`gh-posting-hygiene` HARD 1 et 2). En fenêtre GraphQL épuisée, le gate est illisible et l'organe refuse de poster : attendre le reset, puis régénérer le template. **Un re-stamp est un nouveau post, jamais un PATCH du dossier précédent** : `--template` compte les commentaires existants, ancien dossier compris, et le gate exclut du compte le seul dossier qu'il évalue. Posté comme nouveau commentaire, le compte tombe juste ; collé par PATCH dans l'ancien dossier, il est faux d'une unité.
5. **DWELL = minuteur, pas un défaut de contenu** : un rouge `PR gate: DWELL -- ... ecoule a <HH:MM>Z. Rien a corriger dans le code` ne se répare PAS par push (chaque push ré-arme le plancher 120 min depuis la nouvelle tête) ; un dossier BLOCKED qui le nomme est un livrable valide, le merge suit l'échéance. `gh pr update-branch` ne ré-arme PAS le plancher depuis #16149. Corollaire : `statusCheckRollup` ment sur ~20 % des candidates (mesuré ai-01 2026-09-21) — ne jamais en faire un verdict.
6. **Lane qualifiée AVANT émission** : vérifier que la lane du dossier figure dans `QUALIFYING_LANES` (`scripts/check_adjoint_prevalidation.py` l.134) — une lane hors liste rend `NO-DOSSIER` quelle que soit la qualité des mesures (6 commentaires invalides mesurés cycles 1-2).

Un BLOCKED honnête est un livrable valide (le gate rend rc=3) ; ne jamais écrire READY pour être visible.
```

<a id="slim-29600-items"></a>

### Items 1 à 8 — quota, liste, classement, file CI

Gestes dans `SKILL.md` : section `## Quota GitHub, classement des rouges et contrôles de fond`, mêmes numéros. La requête de l'item 7 y est celle de l'item 21, la seule qui donne aussi les en-têtes.

Lignes 547 à 564 d'origine, verbatim :

```text
## Quota GitHub, classement des rouges et contrôles de fond (mesures des 2026-09-22 et 23)

1. **Le quota REST `core` est par utilisateur, pas par jeton.** Un 403 « API rate limit exceeded for **user ID** … » signifie que le compte `jsboige` est vide pour **toute la flotte**. Deux instruments mentent alors :
   - `gh api rate_limit` rend 5000 restants, car il lit le compteur du jeton ;
   - `gh auth status` affiche « token invalid ».

   Le reset se lit dans les en-têtes : `gh api -i <endpoint> | grep -i x-ratelimit`. Mesure fondatrice : un cycle secrétaire de plusieurs centaines d'appels a vidé le quota de la flotte pendant 22 min.
2. **Lister en masse = GraphQL paginé**, jamais du REST PR par PR. `pullRequests(states: OPEN, first: 100)` rend `headRefOid`, `mergeable` et la date du dernier commit : 3 appels pour ~290 PRs. Le REST (check-runs, organes) ne se dépense que sur la **tranche actionnable**.
3. **Un rouge se classe au log du job, pas au titre.**
   - La classe « `Always-on guards -- N organes, 1 checkout` » est l'**agrégat** des organes : « 1 checkout » décrit le job, pas la cause.
   - Mesure sur 7 jobs : 5 défauts de contenu (perimeter, `tag_required`, `prev:` qui pointe une issue) et 2 défauts d'infra.
4. **Rouge après `update-branch` : vérifier d'abord que la tête contient le correctif** avec `gh api repos/jsboige/CoursIA/compare/<fix_sha>...<head> --jq .status`.
   - `ahead` ou `identical` : le correctif est dans la tête, donc le rouge vient d'ailleurs (runner sans `gh` dans son PATH, « lost communication », XDIST-WATCHDOG). Le geste est un **rerun `--failed` du run enfant**.
   - Sinon : `update-branch`, sous le frein de la file CI.
5. **Un champ absent fait échouer le filtre** (fail-closed). Il ne doit jamais tomber dans une valeur sentinelle qui passe le filtre. Contre-exemple mesuré : `x.get("head_date") or "9"` a classé 53 PRs comme « poussées il y a moins de 30 min ».
6. **Le compteur `status=queued` porte des zombies** : environ 55 runs créés le 08-19 et le 09-13 n'ont jamais été servis. Le frein « file > 120 » se calcule sur les runs **créés dans les 2 dernières heures**, groupés par heure de création, jamais sur `total_count` brut.
7. **GraphQL à 0 fausse B.0** : `check_unaddressed_nits.py` rend rc=1 et `--template` rend rc=2 `UNKNOWN`, sans que les nits aient changé. Avant d'interpréter un rouge B.0, lire `gh api graphql -f query='{rateLimit{remaining resetAt}}'`.
8. **Relire le fil de fermeture d'ai-01 avant de pousser des verdicts de fond**. Un relevé GraphQL de `state` coûte un point et évite de poser des dossiers sur des PRs fermées. Les PRs de la campagne densité gelée (veto #17040) se cherchent **par titre** (`densité in:title`, `densite in:title`) : l'organe #17456 ne voit que le numéro #13410.
```

<a id="slim-29600-items-9"></a>

### Items 9 à 14 — crible de fond et dossiers vivants

Gestes dans `SKILL.md` : section `## Quota GitHub, classement des rouges et contrôles de fond`, mêmes numéros.

Lignes 565 à 603 d'origine, verbatim :

```text
9. **Une PR REPAIR peut corriger le point du CR et détruire le notebook**. Compter, par cellule, les items de `source` sans `\n` final (dernier item exclu), base contre tête.
   - Si le compte monte fortement dans une cellule de **code**, les lignes ont été jointes : en Lean ou Python, le code devient commentaire et les outputs deviennent orphelins.
   - Mesure fondatrice : #16951 (0 -> 1467) et #16970 (0 -> 606), deux ré-accentuations dont le CR sur `prouvé` était bien traité.
   - Bisecter par commit pour nommer le fautif et le dernier sain, puis poser une réserve 🔴 et un DM au porteur et à ai-01.
   - 1 à 3 items en markdown sont des soft-wraps, donc du bruit.
10. **Un READY de plus d'une heure se re-gate avant d'être renvoyé à ai-01**. Une tête inchangée ne prouve pas un dossier vivant :
    - un stamp legacy meurt dès que ses checks bougent (« legacy stamps whose checks moved need one --template re-stamp ») ;
    - un commentaire posté après le dossier (`[RIPE-SIGNAL]`, review NanoClaw) change `surfaces-sha256` ou fait passer B.0 à rc=1.

    Un script qui compare seulement la tête du dossier à la tête de la PR rend un faux LIVE. Seul `python scripts/check_adjoint_prevalidation.py N` fait foi. Mesure du 2026-09-22 à 23:15Z : 0 READY vivant sur 8 posés entre 08:54 et 21:30, 7 sur 8 après re-stamp.
11. **Un READY `domain: pass` peut être faux : crible de fond mécanique avant tout paquet**. Le gate ne relit pas le fond. Comparer base et tête, cellule par cellule, sur quatre points :
    - sources effondrées (item 9) ;
    - sortie de code réduite de plus de 30 % ;
    - marqueurs de dégradation (`disponible : False`, `fallback`, `sautée`, `Traceback`) ;
    - identifiants Python accentués (tokenize `NAME`) : une passe d'accents qui renomme `self.verifier` en `self.vérifier` casse le code sans toucher au markdown.

    Mesure fondatrice : #16953, READY du titulaire à 23:17 avec `domain: pass`, alors qu'il cumulait des identifiants renommés et une ré-exécution sans clé (`True` devenu `False / fallback`). Le trou d'organe correspondant est suivi en #17468.
12. **Le crible de fond ne remplace ni le gate ni B.0 : les deux se relancent PR par PR avant chaque paquet**. Ordre :
    1. `check_adjoint_prevalidation.py N` rc=0 **et** `check_unaddressed_nits.py N` rc=0, dans le quart d'heure qui précède l'envoi. **Le gate ne relance pas B.0.**
    2. Re-stamp `--template` des dossiers morts. Le format neuf re-vérifie les checks latest-wins au lieu de les hacher, donc un seul re-stamp rend le dossier durable face aux reruns.
    3. Envoi du paquet.

    Mesure fondatrice du 2026-09-22 à 23:50Z : sur 32 READY envoyés après le seul crible de fond, 14 étaient NO-DOSSIER (stamps legacy dont les checks avaient bougé après le redémarrage d'un pool, et un `[RIPE-SIGNAL]` posté après le dossier) et 1 avait B.0 rc=1 (réserve NanoClaw sur une base non mergée). Après re-stamp : 30 sur 32 mergeables.

13. **Deux attestants ne stampent pas la même PR, mais seul un dossier vivant protège**. Un dossier posté par-dessus un dossier `--template` vivant change les surfaces et le périme. Un dossier composé à la main, sans `--template`, ne survit pas au premier check qui bouge. Les deux attestants peuvent ainsi s'annuler, et la PR sort de la file d'ai-01 avec **zéro** dossier valide. Avant chaque post, un appel `check_adjoint_prevalidation.py N` : s'il rend 0 ou 3 sous une autre lane attestante, ne pas poster. **Un dossier que le gate refuse (rc=1) ne protège rien** : auto-attestation par la lane porteuse, tête ou surfaces périmées, champ inconnu, ce n'est pas un dossier, et la PR est à toi. Ton propre dossier mort ne la protège pas davantage : il se re-stampe à la tête courante. Partager les PRs sur `workspace-CoursIA-3`, et générer toujours avec `--template`.

    Mesure fondatrice du 2026-09-23 (00:10Z, puis 00:21-00:30Z) : sur #17312, #17384, #17414 et #17423, le titulaire a posté par-dessus des dossiers secrétaire rc=0. Ses dossiers rendaient eux-mêmes rc=1 (« surfaces not fully attested »). Il a fallu re-stamper les quatre.

    Mesure inverse du 2026-09-28 : #18047, prérequis du socle Lean, portait un dossier auto-attesté par sa lane porteuse, que le gate refusait. Lue comme protégée par cet item, la PR est restée huit cycles sans dossier valide. Le même jour, #18105, #18071, #18059 et #18051 étaient dans le même cas.
14. **Le crible par diff mot à mot ne voit pas les défauts en cellule code : diff par jetons obligatoire sur toute passe d'accents**. En cellule code, séparer ce qui a changé :
    - jetons de code, hors commentaires et chaînes : un identifiant renommé d'un seul côté donne une `NameError` au Run All ;
    - chaînes seulement : si la sortie est identique octet pour octet au merge-base, elle est périmée (C.2).

    Sur les chaînes et commentaires, chercher aussi les docstrings **anglaises** accentuées et les mots en **capitales** passés en casse de phrase (`PROUVE` devenu `Prouvé`). Une levée de réserve étroite (un seul motif, par exemple `donné`/`donne`) ne vaut pas pour toute la PR.

    Mesure fondatrice : #16986, #16987 et #16988, « preuve » par diff `donn*` seul, puis `[OVERRIDE]` d'ai-01 à 00:07Z. Le diff par jetons a trouvé ensuite :
    - sur #16988, `résultat = ...` suivi de `print(f"... {resultat} ...")`, soit une `NameError`, avec une sortie `True` héritée de main ;
    - sur #16987, `"""Exécute a bash command ..."""` ;
    - sur #16986, trois `#eval` modifiés sans ré-exécution.
```

<a id="slim-29600-items-15"></a>

### Items 15 à 19 — base figée, scope, position, posts et `timeout`

Gestes dans `SKILL.md` : section `## Quota GitHub, classement des rouges et contrôles de fond`, mêmes numéros.

Verbatim hors deux nombres de fichiers à la ligne 607 : un compteur d'artefacts ajouté en prose rougit `prose-counts` (#9377), il est remplacé par son prédicat ; le chiffre d'origine se lit dans le `SKILL.md` de la révision `95ecf1cc05`.

Lignes 605 à 623 d'origine, verbatim :

```text
15. **Rejouer un job ne rafraîchit pas sa base**. Un rerun garde le `GITHUB_SHA` de l'événement d'origine, donc la merge ref `Merge <head> into <base>` de ce moment-là. Un correctif mergé sur `main` après la création du run est invisible au rerun, quel que soit le nombre de tentatives. Mesure fondatrice : #17087, run créé à 20:30Z, attempt 3 rejouée à 23:41Z, base `2e564885f` sans #17415 (21:10Z) ; résultat : exit 127 et 8 échecs `test_guard_gauntlet` sur les slots po-2026, alors que le même test passe sur les slots ai-01. Le remède « rejouer » devient une loterie de slot. Avant de rejouer, lire la ligne `HEAD is now at … Merge X into Y` du log et vérifier `git merge-base --is-ancestor <sha du fix> Y`. Si le fix manque, seul un nouvel événement `pull_request` (push ou update-branch) le récupère : c'est une décision d'ai-01 sous le frein CI, pas un rerun de plus.

16. **Un re-stamp confronte le body au diff**. Le gate ne lit pas le scope. Avant de poser `scope: pass`, relever les chemins que le body cite comme livrés (verbes corrigé, modifié, remplacé, ajouté) et vérifier qu'ils sont dans `pulls/N/files`. Mesure fondatrice : #16701, stampé `scope: pass` à 00:35Z. Le body annonçait des fichiers `.claude/*` et une cellule de Video 03-3 ; le diff ne touchait que des fichiers `docs/`, `scripts/` et `translations/`. Le BLOCKED du titulaire, posé à 00:59Z, était juste. Un crible par chemins cités sort beaucoup de faux positifs (références, fichiers « non touché ») : chaque hit se lit dans son contexte. Un BLOCKED de substance posé par l'autre attestant n'est pas un double-stamp (item 13). On le vérifie, on relaie la réparation à la lane porteuse, et on re-stampe à tête inchangée une fois le body corrigé. **Avant tout stamp, lire le `verdict:` du dernier dossier posé** : le 23/09, un READY a écrasé sans lecture un BLOCKED fondé (#17409). Sur une PR qui touche du `.lean` ou `agent_tests/prover/`, vérifier que le body porte les lignes B.1 à B.3, même en non applicable, avec `count_code_sorry.py`. Deux READY ont été retirés pour ce motif (#16905, #17409).

17. **Une restauration « à l'identique » restaure aussi les défauts de position**. Restaurer une cellule depuis la merge-base reconduit sa place d'alors. Si elle était mal placée, elle l'est encore (§D.4bis : une lecture suit la cellule de code dont la sortie porte ses chiffres). Instrument : pour chaque cellule markdown ajoutée par le commit de restauration, chercher ses nombres (au moins deux chiffres) dans la sortie de la cellule de code qui précède. 0 hit signale une lecture déplacée ; on cherche alors quelle sortie porte ces nombres. Mesure fondatrice : #17461 `ef1e9110a`, `03-Embeddings [10]` (« 4282 paires uniques »). Ses chiffres sont dans [8], elle est placée après [9], dont la sortie est vide, et elle était déjà mal placée à la merge-base `39c65577e4`. Contrôle : #17463, 7 lectures sur 7 bien placées. Corollaire de l'item 15 : un workflow `pull_request` aux types par défaut (`secret-scan.yml`) n'est relancé ni par un rerun ni par une édition de body. Seuls `synchronize` et `reopened` recalculent la merge ref, et c'est ce qui fait tomber un rouge hérité de `main`.

18. **Vérifier une affirmation avant de composer le post, jamais dans la même chaîne**. Trois comportements se cumulent :
    - sous Git Bash, `git show origin/main:<chemin>` est réécrit en chemin Windows (`origin\main;.github\…`) et échoue ;
    - une boucle `for` dont chaque itération échoue rend 0 ;
    - une chaîne `… && gh api …/comments --input` poste donc une affirmation qu'aucune mesure n'a portée.

    Mesure fondatrice : la levée #16905 (5787472539) a été postée avec une ligne B.3 « vérifiée » alors que le scan avait échoué. La re-mesure (`MSYS_NO_PATHCONV=1`, `git grep -l … origin/main -- <dir>`) l'a confirmée après coup : 14 workflows, 0 hit. Parade : exporter `MSYS_NO_PATHCONV=1` pour toute commande `ref:chemin`, et faire la mesure et le post en deux appels séparés, en lisant la sortie de la mesure entre les deux.

19. **Toute commande réseau porte un `timeout`, et une seule chose à la fois**. Un `git fetch`, un `gh api` ou un gate qui attend le réseau sans borne suspend la session entière, et le cron meurt avec elle : le secrétaire disparaît sans prévenir, alors que son rôle est justement de faire circuler l'information. Mesure fondatrice : deux blocages dans la nuit du 22 au 23/09. Le second, sur une chaîne `git fetch` de deux refs de PR + `git show > fichier` + `cmp`, a duré de 01:50Z à 11:20Z. Pendant ce temps le titulaire a envoyé un WAKE, ai-01 a réassigné deux PRs (#17479, #17485), et les deux coordinateurs ont cessé d'écrire sur `workspace-CoursIA-3`. Parade :
    - préfixer `timeout 20` (réseau) ou `timeout 60` (gate, fetch lourd) à chaque commande, **et** passer le paramètre `timeout` de l'outil Bash ;
    - ne pas chaîner plusieurs fetch réseau dans un même appel : un appel, une attente réseau ;
    - écrire les sorties intermédiaires dans le scratchpad de session, jamais dans un chemin de racine (`/tmp_*`) ;
    - à la reprise après un blocage : réarmer le cron d'abord, poster un `[INFO]` sur `workspace-CoursIA-3` et répondre par DM au titulaire et à ai-01 **avant** de reprendre la file. Leur silence sur le dashboard est la conséquence de l'absence, pas un désintérêt.
```

<a id="slim-29600-items-20"></a>

### Items 20 à 26 — runner, quota GraphQL, advisory, base morte, rejeu du gate

Gestes dans `SKILL.md` : section `## Quota GitHub, classement des rouges et contrôles de fond`, mêmes numéros.

Lignes 624 à 637 d'origine, verbatim :

```text
20. **Classer un rouge de runner à l'annotation du check-run, pas à la durée**. Un `Scripts Tests (CPU)` rouge dont le step `Run tests` a `conclusion=null` n'a pas échoué sur un test : le runner est mort sous lui. La cause se lit dans `gh api repos/jsboige/CoursIA/check-runs/<job>/annotations` au niveau `failure` : « The self-hosted runner lost communication with the server » (vers 13 à 19 min) ou « Out of memory » (vers 4 à 8 min). Mesure fondatrice du 23/09 à 11:35Z : **19 des 33** rouges `Scripts Tests (CPU)` des PRs ouvertes, tous sur `myia-ai-01-wsl-*`, avec 12 pertes de communication et 7 OOM. Classés « timeout » ou « échec sans test nommé », ils envoyaient les lanes réparer des PRs saines (#17519 : skipif posé pour rien). Un tel rouge se remonte au propriétaire de l'infra et se lève **par un rerun après correction de l'hôte**. C'est l'inverse d'un rouge hérité de main (item 15).
21. **`gh api rate_limit` ment sur GraphQL : lire les en-têtes d'un vrai appel**. Le 23/09 à 11:40Z, `gh api rate_limit` rendait `graphql 5000/5000 used 0`, alors qu'au même instant `gh api graphql -i` renvoyait `X-Ratelimit-Remaining: 0`, `Used: 5000`, avec un reset à 11:55:59Z. Pendant cette fenêtre, `check_unaddressed_nits.py` plante sur `gh pr view --json comments,reviews,commits` et sort en **rc=1 avec un traceback**, ce qui est indiscernable d'un BLOCKED si l'on ne lit que le code de retour. Parade :
    - mesurer le quota par `gh api graphql -i -f query='query{rateLimit{remaining resetAt}}'` ;
    - avant de consigner un B.0 rc=1, vérifier que la sortie commence par `BLOCKED` et non par `Traceback` ;
    - avertir les trois dashboards (cross-post) avec l'heure du reset, puis reprendre les mesures après.
22. **Un advisory rouge interdit READY : le gate le compte dans `latest-wins-green`**. `check_adjoint_prevalidation.py` range tout check-run de la tête dans le prédicat, requis ou non (`GREEN_CONCLUSIONS = {success, skipped, neutral}`). Une PR `mergeable_state: unstable`, dont le seul rouge est un advisory comme `Markdown table syntax advisory (label, non-blocking)`, reste donc mergeable pour GitHub, mais son dossier ne peut pas porter `checks: latest-wins-green` sans être contredit. Mesure fondatrice : #16897 et #16785, le 23/09 à 11:58Z. Le dossier y est BLOCKED, et le paquet d'ai-01 doit nommer l'advisory en cause, pas un défaut de PR.
23. **Un exercice est une cellule code stub, pas un énoncé markdown**. `three-exercises-per-notebook` définit l'exercice comme une *cellule code avec stub* (`pass` / `return None` / `print("Exercice a completer")` / `result = None  # TODO`). Pour un notebook **neuf** (point 1), avant d'écrire `domain: pass`, vérifier que chaque `### Exercice N` est suivi d'une cellule `code`. Mesure fondatrice : #16785 (SL-14 AI Feynman) le 23/09. Les cellules 22 à 24 portaient trois énoncés, chacun suivi directement de markdown : 0 exercice au sens de la règle, alors que le dossier du 21/09 disait `domain: pass`. Réserve 🟡 `5794432303`. Instrument : lire la liste `cells` et, pour chaque en-tête d'exercice, le `cell_type` de la cellule suivante.
24. **Une PR CLEAN dont la base est une branche morte ne livre rien : mesurer la base avant `scope: pass`**. Le gate ne lit pas `baseRefName`. Une PR empilée dont la PR de base a été mergée (ou fermée) reste `CLEAN` et verte, mais son merge atterrit sur une branche que plus rien ne porte vers `main`. Instrument, pour toute base non-`main` : `gh api "repos/jsboige/CoursIA/pulls?state=all&head=jsboige:<baseRefName>"`. Base `MERGED` ou `CLOSED` → `scope: fail`, geste de lane : retarget vers la branche vivante (`gh pr edit N --base …`) si la PR de base a été mergée par commit de merge, `git rebase --onto origin/main <ancienne tête de base>` si elle a été squash-mergée (le squash réécrit les SHA : `compare main...<tête>` remonte alors les fichiers de la base). Mesure fondatrice du 23/09 à 12:14Z : 4 PR CLEAN sur 38 (#16987, #16988, #16989, #17429), dont une stampée `scope: pass`. Corollaire, même cycle : une levée qui cite un SHA absent des commits de la PR se vérifie par `commits/<sha>/branches-where-head` — deux fois (#16989, #17123), le correctif était resté sur une branche latérale. Si son parent est la tête de la PR et qu'il ne touche aucune source de cellule code, l'avance rapide `git push origin <sha>:refs/heads/<branche de la PR>` exécute l'intention déclarée de la lane (règle 0 de `proactive-coordination`) ; s'il touche une cellule code, la ré-exécution C.2 revient à la lane.
25. **Un PR gate rouge sur une cause redevenue verte ne se relève pas seul : rejouer le run du gate**. Le PR gate agrège les checks au moment de son run. Si le rouge qu'il nomme passe au vert ensuite, il garde son FAIL tant que le balayage horaire `pr-gate-stale-sweep.yml` (cron `7 * * * *`) ne l'a pas ré-agrégé, et GitHub sert ce cron en retard, parfois pas du tout. Détection : dernier PR gate en `FAILURE`, titre qui ne commence pas par `DWELL`, aucun autre check rouge ni en cours. Remède : `gh run rerun <run id du PR gate>`, qui ré-agrège à l'état courant. Pas de push, pas d'`update-branch` : les deux déclenchent une rafale CI pour rien. Le même geste lève une vague `DWELL` échue quand le balayage n'est pas passé. Mesure fondatrice du 23/09 : #17537 (Always-on guards rouge à 10:39Z, vert à 11:18Z, gate toujours FAIL à 12:30Z, dernier balayage servi à 11:30Z), rejoué à 12:34Z et READY dans la foulée ; #17530, même classe.
26. **Deux pièges du rejeu, et le balayage qui ne voit plus rien**.
    - **`--failed` refusé sur un run qui conclut `success`.** Un job PR gate peut échouer sans runner (`runner_name: null`, 0 étape, durée nulle) à l'intérieur d'un run dont la conclusion reste `success`. Le check-run garde alors le titre de sa tentative précédente (un DWELL périmé, par exemple). Dans ce cas, `gh run rerun <run> --failed` rend « cannot be retried ». Le geste qui marche est `gh run rerun --job <job id>`, où le job id est celui du check-run (`actions/jobs/<id>`). Lecture des check-runs d'une suite relancée : `filter=all`, car le défaut `latest` masque la jambe.
    - **Balayage à 0 PR.** Avant de compter sur le balayage pour lever un DWELL, lire son dernier run : si la ligne « open PRs inspected: » est à 0 ou très en dessous du pool ouvert, le balayage n'a rien vu. Ses appels check-runs échouent en silence (`2>/dev/null || continue`), probablement sur le quota GITHUB_TOKEN épuisé par la rafale de balayages déclenchés à chaque push, et il conclut `success` quand même (défaut porté par #17230/#17243). Les DWELL échus se lèvent alors à la main.
    - **Un READY rendu par le gate ne vaut pas candidature au merge pour une PR de la campagne densité #13410**, gelée par le veto #17040. On la cherche par corps (`See #13410`) autant que par titre (item 8), et on la sort du paquet.
    - Mesure fondatrice du 23/09 : #17497 (job 107199661705, attempt 2 échouée à 13:22Z en 0 s ; `--job` accepté à 13:31Z) ; balayages 35866395602 et 35867123056 à 0 PR, contre 101 à 13:05Z ; #16413 et #16694 listées READY à tort.
```

<a id="slim-29600-items-27"></a>

### Items 27 à 29 — levées, figures, sorties qui mentent

Gestes dans `SKILL.md` : section `## Quota GitHub, classement des rouges et contrôles de fond`, mêmes numéros.

Verbatim hors un nombre de modules à la ligne 656 : un compteur d'artefacts ajouté en prose rougit `prose-counts` (#9377), il est remplacé par son prédicat ; le chiffre d'origine se lit dans le `SKILL.md` de la révision `95ecf1cc05`.

Lignes 638 à 657 d'origine, verbatim :

```text
27. **Lever, relire, re-stamper : cinq pièges.**
    - **B.0 ne crédite une levée qu'en voix nue.** Quand la réserve et la levée sont postées sous le même login (`jsboige`), `_lift_eligible` ignore une levée dans trois cas :
      - elle commence par un préfixe de rôle, `**[SECRETARY]` compris : `_ROLE_PREFIX_RE` traite `**` comme de la décoration ;
      - elle commence par un préfixe de lane `[machine:workspace]` ;
      - son texte contient un marqueur de réserve : glyphe 🟡/🔴 nu, `**BLOCKED**` ou « contredit ».

      Forme sûre : « Levée de la réserve NNNN du secrétaire (lane …, tête `xxx`) : … ». Mesure fondatrice : les levées de #17503 et #17469 sont restées à B.0 rc=1 jusqu'au PATCH (5796372227, 5796372614).
    - **Une ré-exécution lancée sans le paramètre de référence écrase le run qu'elle prétend reproduire.** Si un notebook piloté par un flag papermill (`FORCE_RETRAIN`, `USE_CACHE`) est rejoué avec la valeur par défaut, ses sorties sont valides mais relèvent d'un autre régime : poids chargés du cache au lieu d'un entraînement. Tous les organes restent verts. Avant `domain: pass`, comparer `metadata.papermill.parameters` entre la base et la tête. Mesure fondatrice : #17521, réserve 🔴 5796278027.
    - **Une règle déjà livrée par une PR sœur se voit dans l'arbre de merge.** Deux PRs de harnais sur la même issue peuvent écrire la même prescription à deux endroits. `git merge-tree --write-tree origin/main <tête>` donne l'arbre qui résulterait du merge : y chercher la section ajoutée et son équivalent déjà présent sur main. Mesure fondatrice : #17289 contre #16879 (issue #16878), `git-workflow.md` l.43-52 contre l.61-80, réserve 🟡 5796479941.
    - **Un `[OVERRIDE]` d'ai-01 posté après un dossier BLOCKED appelle un re-stamp, et personne ne le signale.** Pour repérer ces cas en masse, une requête GraphQL paginée suffit. Elle relève, sur les PRs ouvertes, `reviews(last:5, author:"myia-ai-01")` et les derniers commentaires ; on compare ensuite la date du dernier OVERRIDE à celle du dernier `[ADJOINT PREFLIGHT]`. Un OVERRIDE posé par l'auteur de la PR ne compte pas : il faut alors une re-review de la persona. Mesure fondatrice du 23/09 : #17257 et #17213 sont redevenues READY sur re-stamp à tête inchangée. #16735 est une PR d'ai-01 : son OVERRIDE ne lève pas la réserve NanoClaw.
    - **Un heredoc non quoté exécute les backticks qu'il contient.** Un corps de commentaire contenant `` `papermill …` `` et écrit dans `<<EOF` lance la commande. Toujours écrire `<<'EOF'`. Mesure fondatrice : un corps de commentaire rédigé dans un heredoc non quoté a exécuté ses backticks au lieu de les poster.

28. **Figure, jumelles, levées : quatre relevés.**
    - **Une courbe tracée ne prouve pas un modèle qui apprend.** Une lane sans vision peut établir qu'une figure n'est pas un cadre vide (en comptant les pixels colorés), mais pas ce que la figure montre. Le secrétaire la **regarde** (`Read` sur le PNG extrait par `git show <tête>:<chemin>`), puis la croise avec les métriques imprimées. Trois signes concordants désignent un prédicteur constant : des courbes plates, une `Correlation: nan` (variance nulle des prédictions pour `np.corrcoef`) et une analyse par quantile vide. Dans ce cas, l'exactitude affichée est la fréquence de la classe majoritaire. Si la prose annonce une plage (« 0.02-0.08 »), c'est un point de merge : soit la prose déclare la limite, soit la cause est corrigée. Mesure fondatrice : #17521 `f3f2d90ba2`, ré-entraînement de 13 epochs, validation figée à 0,5736, main à `Correlation 0.0160`.
    - **Deux PRs d'une même lane sur le même notebook se mesurent en séquence.** Commande : `git merge-tree --write-tree origin/main A`, `commit-tree` de l'arbre obtenu, puis `merge-tree` de B sur ce commit. Un CONFLICT dans les deux ordres signifie que l'une des deux doit être remplacée ou fermée, et c'est ai-01 qui tranche. Au passage, un PNG de figure d'environ 2,5 Ko est un cadre vide. Mesure fondatrice : #16808 puis #17521 donnent un CONFLICT sur QC-Py-31 et sur `training_curves.png` (2 487 octets dans #16808).
    - **Une review persona ultérieure peut attester elle-même un point d'un CR antérieur.** Dans la table LIFT-READY, citer la phrase de la seconde review qui constate le correctif, plutôt que re-mesurer ce qu'elle a déjà mesuré. Mesure fondatrice : sur #17487, le CR2 Hermes constate que la jambe KaTeX du CR1 est annoncée et que math-render est vert.
    - **Un retarget ou un rebase rend le body périmé.** Après un changement de base, relancer `git diff --stat <nouvelle base> <tête>` et le comparer aux chiffres du body. Tant qu'ils divergent, laisser `domain` à `fail` dans le script de dossier : `domain: pass` ne dit rien du scope. Mesure fondatrice : #16987 annonce +4/-4, le diff contre la nouvelle base fait +676/−370.
29. **Deux relevés : un `SUCCESS` qui ment, un advisory qui tombe sur l'infra.**
    - **Un `SUCCESS` imprimé par la cellule ne prouve pas que la commande a abouti.** Un wrapper peut rendre `Exit code : 0` alors que la commande a écrit `error:`. Le crible des sorties (item 11) ne cherche donc pas seulement `Traceback` et `fallback`. Il cherche aussi `Aborting`, `error: external command`, `(aucune sortie)` et `0 verdicts`, puis compare base et tête **ligne par ligne** : un `7/7` devenu `0/7` ne se voit pas à la taille de la sortie, qui peut même grossir. Mesure fondatrice : #16987 `aa28e7e44e`, ré-exécution complète dans un paquet `.lake/packages/mathlib` sale. Cellules 38 et 42 : 0 verdict parsé sur 7. Cellule 46 : `Aborting` / `git exited with code 1`, puis `SUCCESS : les … modules Life compilent`. Le body venait d'être aligné sur le diff : la seule levée du body aurait fait passer la PR en READY.
    - **Un advisory rouge se lit au log avant d'être imputé à la PR.** Sur #17551, `Organ-duplication advisory (non-blocking)` était rouge, et l'item 22 interdit READY dans ce cas. Le log montrait une erreur GraphQL de `sticky-pull-request-comment` (« Something went wrong while executing your query »), pas un finding. Il fallait un `gh run rerun <id> --failed` **avant** le stamp : le job ré-écrit un commentaire collant, et ce commentaire périmerait un dossier posté avant lui.
```

<a id="slim-29600-items-30"></a>

### Items 30 et 31 — cinq formes coûteuses, gardes de rejeu

Gestes dans `SKILL.md` : section `## Quota GitHub, classement des rouges et contrôles de fond`, mêmes numéros.

Verbatim hors deux nombres de fichiers à la ligne 663 et un nombre de cellules à la ligne 670 : un compteur d'artefacts ajouté en prose rougit `prose-counts` (#9377), il est remplacé par son prédicat ; le chiffre d'origine se lit dans le `SKILL.md` de la révision `95ecf1cc05`.

Lignes 659 à 670 d'origine, verbatim :

```text
30. **Cinq formes qui coûtent chacune un cycle (mesures du 30/10, c188–c189).**
    - **`supersedes` prend la POSITION du commentaire dans le fil, pas son identifiant technique.** Le gate nomme la valeur attendue dans son refus (« covers the BLOCKED dossier by jsboige … (comment 24 of 25) -- set 'supersedes: 24' ») : la **lire dans son message** plutôt que la recalculer, et ne jamais y mettre l'id GitHub du commentaire. Le rang du dossier BLOCKED **ne bouge pas** si l'on intercale des commentaires entre-temps. Mesure fondatrice : #22341, `supersedes: 6532290520` (id) refusé, `supersedes: 24` (rang) accepté.
    - **Un refus de post laisse quand même le commentaire.** L'empreinte `surfaces-sha256` du dossier précédent devient alors périmée et `comments-reviewed` doit valoir le nouveau rang. La reprise se fait en **regénérant `--template`** puis en **repostant un NOUVEAU commentaire** — jamais en PATCHant l'avorté (un dossier PATCHé ne peut jamais correspondre à son propre gabarit). Le gabarit avertit lui-même : « a dossier already exists (comment 26 of 26) : this template counts it ». Un dossier avorté reste **visible** sur la PR : le nommer en prose dans le suivant, pour qu'il ne se lise pas comme un second verdict.
    - **Une PR empilée n'a pas de `PR gate`.** `pr-gate.yml` et `scripts-tests.yml` n'écoutent que `main` : une PR dont la base est une branche n'a **jamais** le check requis — `checks: BLOCKED` sans aucun rouge visible, et **aucun rejeu ne le fera apparaître**. Mesure fondatrice : #23155 (base `feature/22937-controller-local-trigger`) — 13/13 jambes vertes, check requis absent, suite de scripts jamais déclenchée ; séquence de déblocage = fusionner la PR de base, retargeter sur `main`, puis attester. Le dossier BLOCKED se rédige alors avec la preuve de domaine en **exécution locale** (worktree détachée sur la tête exacte), puisque la CI n'a jamais rien mesuré à cette tête.
    - **Un commit de CONTENU postérieur à l'approbation la voids.** L'organe de merge n'admet une `APPROVED` que si elle couvre la tête par de seuls rafraîchissements de base. Mesure fondatrice : #22576 — `APPROVED` sur `adc8afd4` (29/10 09:28Z), puis commit de contenu `75ee8edc9ee` (renumérotation `0024`→`0026` + attestation `0027` neuve) : le périmètre passe de +26 à +32, avec un fichier de plus, **après** l'approbation. Il faut une approbation posée à `9132e1ae` ; le dossier le dit, l'organe seul ne le dit pas.
    - **`checks: BLOCKED` recouvre deux causes sans rapport.** Le *minuteur* (log du gate : `DWELL -- … plancher 120 min … Rien a corriger dans le code`, item 5) n'appelle **aucun** geste : le merge suit l'échéance, la branche ne bouge pas. La *file saturée* (gate annulé après cinq polls sur des constituants en attente de runner, `STARVED`, jambes **sans conclusion**) demande un runner, pas une correction de code. Lire le log du gate avant de nommer une cause : confondre les deux envoie la lane réparer une PR saine, et fait passer une PR mergeable pour bloquée.

31. **Économies et gardes de rejeu de cycle.**
    - **`approved_without_dossier.py --json` vide la porte GraphQL** : il scanne ~307 PRs en une requête paginée. Mesure du 30/10 : porte GraphQL épuisée dans la foulée (reset mesuré à +33 min), REST intact à ~3 584. Sur un cycle de plusieurs dizaines de PRs, l'employer **une fois en début de cycle**, jamais au milieu — et le reste du travail se fait alors en REST seul (`gh api repos/…/pulls/N`, `commits/<sha>/check-runs`).
    - **Détecter un rejeu déjà en file avant de rejouer** (`gh run list --commit <sha> --json attempt`) : un second rejeu consomme un runner pour rien.
    - **Un run `cancelled` relancé tue le run vivant de la même tête (garde de supersession, #25510 E5).** Avant de relancer un run `cancelled`, lister les runs du **même workflow sur la même tête** (`gh run list --commit <sha> --json databaseId,status,conclusion,created_at`) : s'il en existe un **plus récent** `queued`, `in_progress` ou `success`, **ne pas rejouer** — le rejeu du run ancien reprend le groupe de concurrence (`scripts-tests-<ref>`) et **annule le run vivant**. Mesure fondatrice du 12/11 : #25969 (tête `47691c6bc29e`) — le run ancien 43223647252 (annulé à 13:07Z par supersession) a été relancé à 14:43Z sous `jsboige` et a tué le run vivant 43224296728, dont `Scripts Tests (CPU)` tournait depuis 20 min. L'annulation d'un run ancien n'est pas une mort définitive : elle se **révoque** en le rejouant, au détriment du run qui l'a remplacé.
    - **Un rejeu ne rafraîchit pas la base.** Le run rejoué garde le `merge ref` de l'événement d'origine ; seul un nouvel événement `pull_request` re-fetch la base. Un rouge hérité de `main` rejouera donc **le même défaut**. Mesure fondatrice : #22807 — le run rouge 41098891814 a été **créé** à 17:26:50Z, avant que #23565 n'atterrisse (19:23Z) ; le défaut de parité `Complexity-03` est absent de `origin/main` actuel (FR et EN : même nombre de cellules, ids identiques ; correctif `4c2488f88`). Il faut un événement neuf, pas un rejeu.
```

<a id="slim-29600-fin"></a>

### Consignation, amélioration continue, cron — rédaction d'origine

Gestes dans `SKILL.md` : sections du même nom.

Lignes 672 à 682 d'origine, verbatim :

```text
## Consignation sur workspace-CoursIA-3

Le dashboard est la **mémoire de travail à trois**. Chaque consigne porte : quoi (décision/tell/blocker), preuve (comment ID, run ID, mesure), qui attend quoi. Les posts du coordinateur y font foi sur ses arbitrages ; ceux du titulaire sur l'assignation des tranches ; les vôtres sur l'état vérifié. Rien d'éphémère n'est consigné (ça vit dans les rapports de cycle), rien de durable n'est laissé hors dashboard (le secrétaire meurt avec sa session).

## Amélioration continue (mandat user 2026-09-21)

« Gardez sous le coude l'amélioration continue, et mettez à jour vos skills régulièrement. » Chaque tell fondateur mesuré en cycle (garde-fou manquant, anti-pattern, instrument faux) est consigné sur le dashboard **puis** reporté dans cette skill par PR dédiée — pas d'édition directe de `main`. Trois défauts muets à chercher en priorité : un instrument qui réimplémente un organe existant (`git grep` le geste dans `scripts/` avant d'écrire du jq de verdict), une absence observée sur un échantillon prise pour une propriété de l'API, une forme d'appel gh non canonique (`-f body=` interdit, `gh-posting-hygiene` HARD 1).

## Cron

Un seul cron session-only à 30 min portant `/adjoint-secretary`. Vérifier `CronList` avant tout réarmement ; les crons expirent automatiquement après 7 jours — un cron expiré = slot silencieusement idle.
```
