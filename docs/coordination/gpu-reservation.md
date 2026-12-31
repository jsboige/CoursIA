# GPU Reservation Ledger — protocole de la flotte

> REFERENCE — vivante — dernière révision 2026-12-30

> **Tenancier** : `myia-ai-01:CoursIA-2` (mandat user 2026-09-18, mandat régisseur GPU 2026-10-05).
> **Code source** : `scripts/coordination/ledger/debt_ledger.py` (kind `gpu-reservation`, fonction `_summarize_gpu_reservation`).
> **Référence (autorité)** : le dépôt git **privé** `jsboige/coursia-gpu-ledger`, branche `ops/gpu-ledger` — décision du mainteneur du 2026-10-27 (arbitrage rendu sur [#22456](https://github.com/jsboige/CoursIA/issues/22456)) : l'état vivant des réservations GPU de la flotte y est versionné, et le dashboard n'en est plus qu'une copie.
> **Dashboard dédié** : `CoursIA-gpu-reservation-ledger` (un par kind, jamais partagé) — **copie** de la référence.
> **Issue de référence** : [#16737](https://github.com/jsboige/CoursIA/issues/16737).

## Vue d'ensemble

Le ledger `gpu-reservation` catalogue **une entrée par réservation GPU**, cléée par `<machine>#gpu<n>`. Chaque entrée porte **6 champs** (cf. `GPU_RESERVATION_FIELDS` dans `scripts/coordination/ledger/debt_ledger.py`) :

| Champ | Type | Description |
|---|---|---|
| `state` | enum | `'held'` (workload en cours), `'released'` (terminal, GPU libre), `'stale'` (`held` passé `expected_end` sans release). |
| `holder` | lane | la lane qui tient le device (ex : `myia-ai-01:CoursIA-2`). |
| `workload` | text | une ligne décrivant ce qui tourne sur le device ; elle porte l'**identité de la carte** que la réservation désigne (`carte=<UUID>`, cf. [#35490](#la-reservation-nomme-une-carte-pas-un-emplacement-35490)). |
| `started_at` | ISO-8601 UTC | début de la fenêtre d'usage. |
| `expected_end` | ISO-8601 UTC | fin prévue de la fenêtre ; sert de base à la détection `stale`. |
| `issue` | issue-ref | issue d'exécution servie par cette réservation (`owner/repo#N`), si elle existe. |

## Pourquoi un ledger — pas un README

Le **README documente l'intention**, le **ledger documente l'usage réel**. Une réservation GPU consomme une fenêtre de temps qu'aucune autre lane ne doit chevaucher. Sans ledger, deux lanes peuvent exécuter en parallèle sur la même machine et se neutraliser (saturation mémoire, swap, etc.).

Le dépôt privé `jsboige/coursia-gpu-ledger` (branche `ops/gpu-ledger`) est la **seule source de vérité** de l'usage GPU réel de la flotte : chaque machine y publie ses observations et y relit l'état des autres. Le dashboard `CoursIA-gpu-reservation-ledger` n'en est plus qu'une **copie** lisible, et les fichiers `*.ledger.json` dans `scripts/coordination/_local/` un **cache** local — jamais une autorité cross-machine.

Cette référence a été **arbitrée**, pas déduite : le mainteneur a retenu l'option (a) — un dépôt git privé et dédié — le 2026-10-27 (arbitrage consigné sur [#22456](https://github.com/jsboige/CoursIA/issues/22456)). Le dépôt de travail, public, ne peut pas porter cet état ; l'organe le refuse par construction. Le **moyen** (commandes de publication et de lecture) est livré par #22755.

## Quand poster une observation

**Toute lane** qui lance une expérience GPU publie une observation dans la **référence** (dépôt privé `jsboige/coursia-gpu-ledger`, branche `ops/gpu-ledger`) avant `nvidia-smi` (ou équivalent) ; le dashboard dédié en reçoit la copie. Le geste est **rapide**, **atomique** (1 observation = 1 fenêtre), et **idempotent** (une republication remplace l'observation précédente pour la même entité, fenêtre mise à jour).

**Proposition mesurée par `myia-po-2023` le 2026-10-25 — en attente d'arbitrage du coordinateur sur [#16737](https://github.com/jsboige/CoursIA/issues/16737), donc NON en vigueur : le seuil n'est pas la durée, c'est l'annonce.** Un run dont la durée est **annoncée à l'avance** poste un `held` avant son premier appel CUDA et un `released` à la fin, **quelle que soit sa longueur**. Un seuil de 15 min laissait invisibles les runs courts **répétés**, qui occupent le device autant qu'un long — et « machine silencieuse » y devient indiscernable de « machine active » (mesure `myia-po-2023`, 2026-10-25). La règle par l'annonce ne demande aucun jugement sur la durée, ce qui la rend opposable. **Tant que l'arbitrage n'est pas rendu, le seuil des 15 min demeure la règle du protocole.** Restent hors champ les appels d'inférence ponctuels non annoncés, qui ne constituent pas une fenêtre.

Le picker **ne tire plus une expérience GPU** sans qu'une observation existe dans le ledger (cohérence avec [#1454](https://github.com/jsboige/CoursIA/issues/1454) — la file d'expériences GPU).

## Format de l'envelope

L'envelope est un message dashboard d'une ligne, préfixé `[OBS]`, au format JSON. Le body est construit par la sous-commande `append` du `debt_ledger.py` (ou par un script ad-hoc qui passe par `--fields-json`).

**Exemple réel (c.257)** : entité `myia-ai-01#gpu2`, état `released` après un run training :

```json
[OBS] {"schema":"debt-ledger-observation/v1","kind":"gpu-reservation","entity":"myia-ai-01#gpu2","fields":{"state":"released","holder":"myia-ai-01:CoursIA-2","workload":"onset/SAE Qwen3.5-9B-Base (c.247-quater)","started_at":"2026-10-07T16:53:00Z","expected_end":"2026-10-08T00:00:00Z","issue":"jsboige/CoursIA#1454"}}
```

Une observation est **terminale** quand son `state` est `released` ou `stale`. Au-delà, le picker doit incrémenter `observed_at` plutôt que ré-écrire l'historique.

### L'`observation_id` se **calcule**, il ne s'écrit pas

`observation_id` est le **digest du contenu** de l'observation (`observation_id_for()`, `scripts/coordination/ledger/debt_ledger.py:439`) ; il exclut lui-même et `message_id` du digest. Le fold **recalcule** le digest et le compare à celui que porte l'enveloppe : s'ils diffèrent, l'observation est **rejetée** avec la raison `observation_id_mismatch` (`debt_ledger.py:830-838`).

Conséquence : **un `observation_id` écrit à la main n'est jamais accepté**. Seul `debt_ledger.py append` en produit un valide et le scelle au moment du postage. Un id forgé n'est pas une erreur de forme : c'est le signal que *le journal n'est pas append-only ici*.

Le rejet est **silencieux** du point de vue des lignes réduites — l'observation disparaît du snapshot sans y laisser de trace, et n'apparaît que dans le champ `rejections`. Mesure du premier fold effectif (2026-10-20, c.2249) : **4 observations rejetées sur 81 exportées**, toutes les quatre avec `observation_id_mismatch`, toutes les quatre écrites à la main par la lane tenancière.

**Règle** : un envelope `[OBS]` posté à la main **ne porte pas** de champ `observation_id`. S'il est présent, il vient de `debt_ledger.py append` (sous-commande `append --fields-json`) — jamais d'un copier-coller d'un autre envelope.

### La seconde cause de rejet : une prose **collée à l'envelope**

Le reducer parse le `content` du message **entier**. Un envelope `[OBS] {…}` suivi d'une phrase d'explication dans le **même** message produit `unparsable_envelope` (« content is not JSON » — l'erreur tombe sur le premier caractère de la prose) : l'observation est rejetée au même titre qu'un id forgé, et l'état qu'elle porte est perdu.

**Règle** : l'envelope est **seule** dans son message. Si un commentaire accompagne l'observation, il va dans un **message distinct** — ou dans le champ `note` de l'observation, qui fait partie du contenu digesté.

### Mesure du fold du 2026-10-22 : le défaut est **cross-lane**

Fold complet (129 messages : 4 archives + intercom vivant, `window kind=full`) : **10 rejets sur 115 observations**, dont 9 `observation_id_mismatch` et 1 `unparsable_envelope`.

La mesure du fold précédent (c.2249) portait sur **4 rejets, tous écrits par la lane tenancière** — un défaut qu'un lane peut corriger seul. Celle-ci change la portée :

| Entité | Rejets | Effet sur l'état foldé |
|---|---:|---|
| `myia-ai-01#gpu2` | 5 (tenancière) | aucun — historique, supersédé par des observations valides |
| `myia-po-2028#gpu0` | 2 | aucun — ligne actuellement `released` |
| `myia-po-2023#gpu1` | 1 | aucun — ligne actuellement `released` |
| `myia-po-2024#gpu0` | **1** | **ligne vivante figée à `held`** alors que la carte est libre |

Le rejet po-2024 est celui qui compte : son `observation_id` (`obs-po2024-gpu0-released-20261022T0319Z`) est un **id lisible, formaté à la main** — il ressemble à un id de l'outil sans en être un. Sa libération est donc invisible au fold, et le ledger continue d'annoncer une réservation active sur un device libre : c'est le pire mode de panne pour un registre de verrouillage, puisqu'il **bloque à tort** au lieu de libérer trop tôt.

Un rejet qui laisse la ligne dans un état **faux** n'est pas rattrapable par le fold seul : la lane détentrice doit **republier** l'observation via `append`, sous son propre nom d'entité. Le tenancier constate et previent (DM à la lane concernée, 2026-10-22) ; il ne forge pas l'observation d'une entité qu'il ne détient pas.

### La clé machine est **canonicalisée** — un seul nom par machine

La clé d'une réservation est `<machine>#gpu<n>`. La partie machine est **normalisée au parsing** par `canonical_machine()` (`scripts/coordination/ledger/debt_ledger.py`) : elle est ramenée au nom du **roster de la flotte**, et une machine **hors roster est refusée explicitement** (`entity_mismatch`). Le nom court est déduit mécaniquement du roster (`ai-01` → `myia-ai-01`), les formes sans tiret (`ai01`) sont ajoutées à la main dans `MACHINE_ALIASES`.

Avant cette canonicalisation (implémentation : **PR #21684**), le parseur ne faisait qu'un `strip()` : `ai-01#gpu2` et `myia-ai-01#gpu2` étaient **deux lignes distinctes** — le même GPU physique, compté deux fois, avec deux `holder` possibles et deux fenêtres qui ne se verrouillaient jamais l'une contre l'autre.

Au premier fold effectif (c.2249, 2026-10-20), les deux écritures `ai-01#gpu2` (historique) et `myia-ai-01#gpu2` (ligne vivante) coexistaient — pour un seul device. Les compteurs du fold sont dans le tableau « Premier fold effectif » et dans le snapshot publié.

**Règle** : reprendre le nom de machine du **roster de la flotte** (`myia-ai-01`, `myia-po-2023`, …), c'est-à-dire celui que le CLI rappelle lui-même en exemple (`myia-ai-01#gpu2`). Un raccourci (`ai-01`) reste **accepté** — il est normalisé vers le nom canonique, et l'observation porte l'entité canonique.

**Migration** : la canonicalisation change l'entité, donc le digest de l'observation. Une observation **postée avant** la canonicalisation porte le digest de son entité **brute** ; le fold l'accepte sur ce digest historique et la re-keye vers la clé canonique (elle n'est donc **pas perdue**). Un identifiant qui ne correspond ni au digest canonique ni au digest brut reste **rejeté** (`observation_id_mismatch`) : le fail-closed du journal est intact.

Au fold suivant, les deux lignes `ai-01#gpu2` et `myia-ai-01#gpu2` **convergent vers une seule ligne** `myia-ai-01#gpu2`, dont l'`history` par champ conserve les valeurs supersédées. Mesure sur les observations de production : la convergence vers la clé canonique ne perd aucune observation et n'introduit aucun rejet — avant comme après, le fold consomme le même ensemble.

**Étendre le roster** : ajouter le nom canonique à `FLEET_MACHINES` (`scripts/coordination/ledger/debt_ledger.py`). Le nom court (`<nom sans myia->`) est alors déduit automatiquement ; une forme sans tiret s'ajoute à `MACHINE_ALIASES`. Un roster qui ne contient pas la machine **refuse** ses observations — c'est voulu : une faute de frappe ne doit pas créer une ligne fantôme.

## Quand **réduire** (fold)

Le reducer (`python scripts/coordination/ledger/debt_ledger.py reduce --ledger gpu-reservation --events <journal>`) agrège les observations en un **snapshot** signé par le tenancier. Fréquence recommandée :

- **Hebdomadaire** (lundi 09:00Z) : fold de la semaine précédente.
- **Événementiel** : fin d'une expérience marquante (release `c.NNN-quater`, PR mergée sur axe GPU).
- **Ad-hoc** : demande du coordinateur (`myia-ai-01:CoursIA`) ou d'un user.

Le snapshot est publié sur le dashboard `CoursIA-gpu-reservation-ledger` avec le préfixe `[SNAPSHOT]`. Le snapshot **ne supprime pas** les observations — il les réduit (fold canonique). Un snapshot + journal export permet à un auditeur de reconstituer l'historique complet.

### L'export doit couvrir **tout** le journal — le dashboard condensé ne suffit pas

`roosync_dashboard(action:"read")` rend le dashboard **après condensation** : au 2026-10-22, `totalMessages: 122` pour 20 messages listés, dont 15 archivés **sans résumé** (circuit breaker LLM ouverte). Réduire sur cette sortie seule ne replie que la queue et perd l'état porté par les messages disparus — c'est l'échec que le contrat « archive-aware » documente, dont la parade est de réassembler les **archives** avec l'intercom vivant.

Les archives RooSync sont des **markdown verbatim** sur GDrive (`$ROOSYNC_SHARED_PATH/dashboards/archive/<clé>-<ts>.md`), pas un export JSON : un bloc par message, avec `### [ts] machine|workspace`, `[msg: id]`, puis le contenu. Le `llmGenerated: false` du frontmatter (fallback de troncature) **n'altère pas le verbatim** — le contenu est celui du message.

`--window-full` déclare que l'export couvre le journal entier ; sans cette déclaration, le reducer refuse une reconstruction à partir de la queue seule (`MISSING_CHECKPOINT`). Déclarer `full` sur un export incomplet est un **mensonge d'instrument** : la sortie paraîtra saine et l'état sera faux.

**Vérifier avant de réduire** : comparer le nombre de blocs `### [ts]` de chaque archive au `messageCount` de son frontmatter, et le total à `totalMessages` du dashboard lu.

## Gardes de sécurité — ce que la lane qui lance DOIT vérifier

Avant `nvidia-smi` (ou tout autre lancement GPU) :

1. **Charge hôte** : `uptime`, `free -g`, `nvidia-smi` — la charge hôte doit rester **< 90 %** sous l'expérience (seuil relevé de 85 à 90 % par mandat user du 2026-10-29 : 85 % est le régime nominal de la machine, pas son plafond). Au-delà, reporter l'expérience et poster une observation `held` une fois la charge retombée (réservation à venir, pas de geste de lancement). Ce seuil est **porté par le lanceur** (`launch_capped.ps1`) : appelé seul, `run_guarded.py` n'active pas la garde — son `--max-commit-charge-pct` vaut 0 par défaut.

   **Et l'engagement du job compte avec** (#23531, #23546) : le seuil de 90 % compare un état **avant** engagement, et un job plafonné à 48 GiB peut porter l'hôte au-delà de sa limite de commit — ce qui affameraient le vLLM de flotte (GPU 0/1) autant que le job. Le lanceur projette donc en plus la charge **après** engagement, et refuse au-delà du **même seuil de santé** que l'état d'avant (90 %) : 100 % du plafond de commit, c'est la famine même, et le vLLM de flotte n'y a aucune marge. Sur `myia-ai-01` (plafond mesuré : 399,8 GiB), la projection refuse dès **78,0 %** de charge avec un job de 48 GiB — soit **bien plus tôt** que le seuil de 90 %. Le lanceur doit donc porter `--job-memory-limit-gib` (il le fait : 48 Go) : sans plafond de commit du job, l'engagement est sans borne, la projection est indémontrable et le lanceur refuse (fail-CLOSED), sauf `--allow-unbounded-commit` assumé explicitement.
2. **CUDA devices** : `CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=<n>` sur la commande elle-même. Ne pas se fier au seul `CUDA_VISIBLE_DEVICES` (variable d'env du shell sans ordre PCI = risque d'allocation ambigu).
3. **Ledger entry** : publier `[OBS]` (`state: held`) dans la **référence** (dépôt privé `jsboige/coursia-gpu-ledger`, branche `ops/gpu-ledger` ; le dashboard dédié en reçoit la copie) **avant** le geste de lancement (pas après — sinon collision possible). Publier `[OBS]` (`state: released`) à la fin du run, avec `workload` court et `expected_end` réel. **Construire les deux avec `debt_ledger.py append`**, puis publier par `debt_ledger.py publish --git` (moyen livré par #22755) : un envelope écrit à la main est rejeté au fold (les deux causes ci-dessus), et une libération rejetée laisse la ligne **`held` sur un device libre**.
4. **GPU 0/1 réservé** : les GPU 0 et 1 de ai-01 portent le vLLM de la flotte et **ne se réservent pas**. Le GPU 2 est le seul slot GPU de cette machine pour les expériences.

### L'observation `held` est PRE-RUN — l'organe refuse l'annonce tardive (#32537)

La garde 3 ci-dessus exige la réservation **avant** le lancement. L'organe l'applique désormais au **build** : `debt_ledger.py append` refuse une observation `held` dont la fenêtre (`started_at`) commence **avant** sa publication (`observed_at`) — code de sortie 1, motif `PRE_RUN_HOLD` nommé, **rien n'est écrit** (l'appelant corrige l'enveloppe et republie).

- **Au build** : c'est là que l'écart se produit, et une annonce tardive n'a plus de forme écrite possible par `append`.
- **Au verdict** : une enveloppe tardive **déjà publiée**, ou écrite sans passer par `append`, reste **lisible** et reste pliée dans l'état, mais elle n'autorise aucun lancement. Là où `check_pending` aurait rendu `OK_TO_RUN`, il rend `HOLD` (code 1), avec le motif `PRE_RUN_HOLD` et l'écart en secondes. Aucun autre verdict ne change : `STALE`, `RELEASED` et le `HOLD` d'une autre lane priment. Un renouvellement est admis si l'une des annonces publiées de la **même fenêtre** était pre-run ; republier une annonce tardive ne la rend pas valide. Pour en sortir, publier `released`, puis un `held` dont `started_at` est l'instant de la publication. En `--source local`, les annonces se lisent dans l'historique du snapshot, borné à 25 entrées par champ : au-delà, la première annonce d'une fenêtre peut manquer et le verdict est `HOLD`.
- **Le renouvellement est admis, mais seulement ce que la flotte a vu** : ré-annoncer une fenêtre **déjà annoncée ET PUBLIÉE** par le poste local (les archives `spool/posted/`) ne réserve rien de neuf — la flotte connaît déjà cette occupation — et le refuser empêcherait la libération du device. Une annonce encore **PENDING** dans le spool local n'est connue que de ce poste : elle n'accorde pas l'exemption. L'identité d'une fenêtre est le **triplet `(holder, started_at, device)`**, où le device est l'entité `{machine, gpu_index}` : une fenêtre annoncée sur `gpu2` ne rend pas une annonce sur `gpu0` un renouvellement de la sienne (même détenteur, même début).
- **Tolérance d'horloge** : 60 s (`CLOCK_SKEW_SECONDS`), pour absorber le décalage entre l'horloge qui annonce et celle qui publie.

**Mesure sur le registre réel** (relevée le 2026-12-17 sur le registre privé, 307 observations) : **155 enveloppes `held`**, dont **154 avec une fenêtre datée** — la règle ne s'applique pas à la 155ᵉ, qui n'en porte pas — et 1 sans. Sur les 154 : **20 publiées avant le début de leur fenêtre** (réservations pre-run), **123 publiées dans la tolérance de 60 s** (dont 4 avec une dérive de quelques secondes et **119 autres** : 110 quasi simultanées, 9 avec une dérive de 8 à 57 s), et **11 annonces tardives** — dont 7 premières annonces d'une fenêtre déjà commencée (le cas à interdire) et 4 renouvellements (le cas à admettre). Les quatre formes nommées ci-dessus ne désignent donc que **35 des 154** : les **119 autres** sont les enveloppes admises par la tolérance. Incident fondateur : la chaîne 8B du 2026-12-16, lancée à 08:32:24Z, observation `held` publiée à 21:17Z — 12 h 44 de retard, et rien ne le disait.

La décision est dans `scripts/coordination/ledger/debt_ledger_prerun.py` (fonctions pures : l'écart, la tolérance, les fenêtres déjà annoncées, l'identité du device, le motif du refus) ; le temoin est `scripts/tests/test_debt_ledger_prerun.py` : les deux témoins d'organe (annonce tardive sur un **autre device**, renouvellement d'une fenêtre **non publiée**) **échouent sur l'organe d'avant le correctif** — l'enveloppe y était acceptée, sortie 0 — et passent après.

### La reservation nomme une CARTE, pas un emplacement (#35490)

La clé d'une réservation est `<machine>#gpu<n>` : un **emplacement**, pas une carte. Les deux ne divergent qu'au moment où une carte bouge — et le 2026-12-30 à 09:00Z, la visite de `myia-ai-01` a **échangeé deux cartes** : les index ont changé, les UUID non. Une réservation qui ne nomme qu'un emplacement promet alors « le device 2 », sans plus : rien ne garantit plus que le job occupe la carte promise.

La règle, en deux points :

1. **La réservation porte l'identité de la carte qu'elle désigne au moment de la prise.** Le lanceur (`scripts/ci/run_guarded.py`) mesure la carte qui occupe l'emplacement (`scripts/ci/gpu_register.py` lit l'UUID réel) et l'écrit dans la réservation ; `--gpu-uuid` permet à l'appelant de **déclarer** la carte (un emprunt entre machines, que la mesure locale ne voit pas) — la déclaration est une parole, la mesure une mesure, et le lanceur les distingue.
2. **La résolution est fail-CLOSED.** Une réservation vivante qui désigne **une autre carte** que celle que le job va occuper **ne vaut plus rien** : elle ne se déplace pas silencieusement de l'emplacement vers la carte. Le verdict rendu est `HOLD` (code 1), et le motif nomme les deux cartes. Pour sortir de cet état, le détenteur doit **relâcher** sa réservation et en prendre une nouvelle qui nomme la carte voulue — le geste est explicite, jamais automatique.

**Le transport : pourquoi le champ `workload`.** L'identité voyage dans le champ libre `workload`, sous la forme `<charge> carte=<UUID>`. Un champ **dédié** (`fields.gpu_card`) aurait été plus propre — mais les versions **antérieures** de l'organe refusent un champ inconnu (`unknown_field`), et la ligne entière **disparaît** de leur réduction : une réservation invisible vaut **pire** qu'une réservation désignée par convention, parce qu'elle rouvre le double lancement. La convention est donc documentée ici, testée (`scripts/tests/test_debt_ledger_carte.py`) et lisible par un humain sur le tableau de bord.

**Les options nouvelles** :

| Option | Organe | Effet |
|---|---|---|
| `--card-uuid <UUID>` | `debt_ledger.py check_pending` | la carte que l'appelant va occuper ; la réservation vivante doit désigner **cette** carte, sinon `HOLD`. |
| `--gpu-uuid <UUID>` | `run_guarded.py` | la carte **déclarée** par l'appelant ; sans elle, la carte **mesurée** à l'emplacement est désignée. |

**Ce qui ne change pas** : une réservation antérieure à ce protocole ne désigne aucune carte ; elle ne prouve rien, mais elle ne contredit pas non plus — le verdict reste ce qu'il était, et la prise suivante capture l'identité. Le refus est donc **strictement nouveau** pour les réservations qui, elles, désignent une carte.

**La mesure du temoin** (2026-12-30, sur `origin/main` et sur l'arbre de la branche) : une réservation `held` qui désigne `GPU-aaaaaaaa-…`, demandée sur `GPU-bbbbbbbb-…` par son propre détenteur, rendait `OK_TO_RUN` **avant** (l'organe d'avant ne connaissait pas l'identité de carte : `carte_demandee` n'existait pas dans sa signature) et rend `HOLD` **après**. Le contrôle positif (la carte demandée *est* celle désignée) reste `OK_TO_RUN`. La décision est dans `scripts/coordination/ledger/debt_ledger_carte.py` (fonctions pures) ; le temoin est `scripts/tests/test_debt_ledger_carte.py`.

## La preuve des trois etages, et le registre produit par l'organe

Les trois etages sont **codés** dans le lanceur (`scripts/ci/run_guarded.py`,
option `--gpu-entity`) : le gate `check_pending` est consulté, l'observation
`held` est ecrite **avant** le premier appel CUDA, l'observation `released`
est ecrite au teardown. Ce que le mecanisme ne prouveait pas, c'est qu'un run
donne **est passe par les trois etages, dans cet ordre** : un run lance par un
script a la main (le cas mesure : la campagne #15293 du 2026-12-23) occupe le
device sans que le registre le dise.

**Le controle negatif, mesure.** Pendant que la campagne #15293 occupait la
carte 2 (run lance le 2026-12-23T17:46:09Z), le ledger annonçait encore
`released` du 2026-12-22T18:19:03Z pour `myia-ai-01#gpu2` : l'etat du device
etait publie, l'occupation ne l'etait pas. Un registre qui n'est pas adosse
au parcours du run ne prouve donc rien sur le run.

**L'organe de preuve** (`scripts/ci/gpu_stage_proof.py`) lit le **journal** du
lanceur et rend la preuve, etage par etage :

| Etage | Marqueur dans le journal | Ce qu'il prouve |
|---|---|---|
| 1 -- gate d'admission | `admission GPU : verdict <V> pour <entite>` | le ledger a ete consulte **avant** le lancement |
| 2 -- reservation pre-run | `gpu-reservation : held ecrit pour <entite>` | la reservation existe **avant** le premier appel CUDA |
| 3 -- liberation | `gpu-reservation : released ecrit pour <entite>` | la fenetre de reservation est fermee |

L'**ordre** est etabli par la **position des lignes** du journal, pas par les
horodatages : `_say` y ecrit `[%H:%M:%S]` en heure **locale** et sans date, donc
deux lignes a cheval sur minuit se lisaient de facon trompeuse.

```bash
python scripts/ci/gpu_stage_proof.py --journal run.log --registre registre.md
```

Sortie 0 quand les trois etages sont presents **et** dans l'ordre (et que le
registre est coherent) ; sortie 1 sinon, avec la raison nommee. Le temoin est
`scripts/tests/test_gpu_stage_proof.py` : journal complet, etage manquant,
etages hors ordre, refus du lanceur, registre incoherent.

**Le registre, produit et non saisi.** Option `--gpu-register <fichier>` du
lanceur : au teardown, le registre est **rendu** par l'organe de mesure
(`scripts/ci/gpu_register.py`) a partir de la paire mesuree (charge de commit
de l'hote, VRAM du device demande). Un registre qui ne peut pas etre rendu
n'interrompt pas le run -- le travail a deja eu lieu -- et l'absence est
signalee dans le journal. Le fichier produit se controle par
`python scripts/ci/gpu_register.py --check <fichier>` : exit 0 quand le
pourcentage se deduit du couple publie et que la marge en est le complement.

## Périmètre du tenancier

Le tenancier (`myia-ai-01:CoursIA-2`) :

- **Lance** les expériences GPU de sa machine (GPU 2 uniquement).
- **Ne lance PAS** sur les GPU 0/1 (vLLM) ni sur les GPU des autres machines (sauf coordination explicite avec leur lane propriétaire).
- **Récupère** le statut GPU d'autres machines (`poset/disponibilité_gpu`, ticket DM `myia-ai-01 → myia-po-2025 → myia-po-2023`).
- **Réduit** le ledger une fois par semaine (lundi 09:00Z) en fold canonique.
- **Coordonne** la file #1454 avec le picker : une expérience GPU ne va jamais sur la flèche sans observation préalable.

## Liaison picker ↔ file #1454

Le picker (`scripts/pick_idle_grain.py`) croise l'urne `delivered` avec un signal **pre-launch** :

1. Avant de tirer un grain `training` ou `genai` marqué **GPU-bound**, le picker vérifie qu'une observation `[OBS]` existe dans le ledger pour l'entité ciblée via la sous-commande `check_pending --entity <m>#gpu<n>`. **L'heuristique « GPU-bound » est fixée** : un candidat est GPU-borne si son genre est `training` ou `genai` — le genre retenu par le picker est celui que l'auteur a déclaré (tag `Grain:`) quand il existe, sinon celui inféré du titre et des labels (`GENRE_RULES`, qui reste « une aide au tri, pas un verdict »). **L'entité ciblée se résout** dans cet ordre : (1) la **ligne dédiée** `GPU: <machine>#gpu<n>` du **corps** du candidat — la seule forme qui distingue une *déclaration* d'une mention en prose ; (2) **une seule** entité `<machine>#gpu<n>` citée en prose dans le corps ; (3) l'option `--gpu-entity` du tirage (répétable) — la cible que la lane qui tire peut offrir. **Deux entités distinctes** dans la même source rendent la cible **ambiguë** : le grain est alors écarté avec le motif `[DEFER gpu-reservation target-ambiguous]` — le picker ne choisit pas à la place de l'auteur. **Aucune cible** n'est pas un device tenu : le grain est alors **servi**, et le fait est nommé dans la sortie du tirage (`[INFO gpu-reservation target-unresolved]`) — la porte n'avait aucun device à protéger, et rien n'a été vérifié.
2. **Pas d'observation `[OBS]`** (`verdict: NO_OBS`) → le picker saute le grain et log `[SKIP gpu-reservation missing]`. La lane worker qui rencontre ce skip doit poster l'observation OU prendre un grain non-GPU.
3. **Observation `held` par une autre lane** (`verdict: HOLD`) → le picker signale `[DEFER gpu-reservation hold]` et passe au suivant.
4. **Observation `held` par ma lane, dans la fenêtre, annoncée avant son début** (`verdict: OK_TO_RUN`) → le picker tire normalement.
5. **Observation `released`** (`verdict: RELEASED`) → le GPU est libre, le picker peut tirer.
6. **Observation `stale`** (`verdict: STALE`) → cas d'erreur, la lane tenancière doit poster un `[OBS]` de réparation.

Le script `scripts/coordination/ledger/debt_ledger.py check_pending --entity <m>#gpu<n>` rend le verdict (`OK_TO_RUN`, `NO_OBS`, `HOLD`, `RELEASED`, `STALE`, `UNPOSTED`, `UNREADABLE_SPOOL`, `UNREADABLE`) en ~50 ms (cache local). **Implémentation 4e livrable : [PR #19855](https://github.com/jsboige/CoursIA/pull/19855)**, merge de la sous-commande et de `evaluate_gpu_pending()` (113/113 tests passent).

### Ce que le picker en fait (c.2431, #22747)

La section ci-dessus était une **promesse du protocole que le code ne tenait pas** : mesuré le 2026-10-27, `git grep -n check_pending scripts/` ne renvoyait que le ledger, ses tests et cette page — **zéro appelant** du côté du picker. Le gate est maintenant câblé :

- **Où** : au moment de **servir** un candidat, sur les deux chemins de tirage — la voie pondérée (`draw_unclaimed`) et le tapis (`belt_pick_with_replacements`, celui que le cycle `/continue` emprunte). Le gate n'est donc consulté que pour une poignée de candidats, jamais pour tout le pool.
- **Doctrine : fail-CLOSED.** Une observation de device tenu est un fait de **contention matérielle** — deux lanes qui lancent sur le même device se marchent dessus (#22456 : le premier essai de `po-2024` n'a pas été vu par la régie). Un gate **illisible** ne rend donc jamais « libre » : il rend `GATE_UNREAD`, et le grain est écarté avec un motif nommé. C'est l'inverse du fail-OPEN des sondes de claim (là, une lecture ratée ne doit pas inventer un blocage).
- **Le verdict est lu dans le JSON, jamais dans le code de sortie** : `NO_OBS` sort 0 et doit pourtant écarter, `STALE` et une erreur d'usage sortent tous deux 2 — le code de sortie ne décide de rien.
- **Le motif est nommé** : un grain écarté est un grain **dit**, pas un grain absent. Marqueurs : `[SKIP gpu-reservation missing]` (aucune observation), `[DEFER gpu-reservation hold]` (device tenu), `[DEFER gpu-reservation stale]`, `[DEFER gpu-reservation unposted]` (spool non drainé), `[DEFER gpu-reservation gate-unreadable]` (gate illisible), `[DEFER gpu-reservation unreadable]` (le transport git n'a pas pu lire le ledger — siège sans remote `gpu-ledger`), `[DEFER gpu-reservation target-ambiguous]` (plusieurs cibles GPU distinctes, aucune ne fait foi). Un grain **servi sans cible déclarée** laisse une trace d'un autre genre : `[INFO gpu-reservation target-unresolved]` — ce n'est pas un écart, c'est l'absence de device à protéger.
- **Déclarer sa cible** : la forme canonique est une **ligne dédiée** dans le **corps de l'issue** :

  ```text
  GPU: myia-ai-01#gpu2
  ```

  Cette ligne **prime** sur toute mention en prose — une mention en prose est un **contexte**, pas une **déclaration** (« po-2024 avait lancé sur `myia-po-2024#gpu0` […] ce grain tourne sur `myia-ai-01#gpu2` »). Si le corps porte **deux** entités distinctes en prose et **aucune** ligne dédiée, la cible est **ambiguë** : le grain est écarté (`[DEFER gpu-reservation target-ambiguous]`). Lever l'ambiguïté n'est pas choisir à la place de l'auteur : c'est écrire la ligne dédiée.
- **Tests** : `scripts/tests/test_pick_idle_grain_gpu_gate.py` couvre les trois cas d'acceptation de #22747 (device libre → proposé, device tenu → écarté avec motif, gate indisponible → écarté avec motif), les deux non-régressions (verdict lu dans le JSON ; un grain non GPU-borne ne consulte jamais le gate) et les deux chemins de tirage.

**Codes de sortie** (promis par la docstring de la sous-commande, `debt_ledger.py:2663`) :

| Verdict | Code | Lecture |
|---|---|---|
| `OK_TO_RUN` | 0 | la fenêtre est à nous, le lancement est permis |
| `NO_OBS` | 0 | aucune observation — le picker **saute** le grain ; ce n'est pas une erreur |
| `RELEASED` | 0 | GPU libre |
| `HOLD` | **1** | la gate refuse : tenu par une autre lane, par nous hors fenêtre, ou par nous dans une fenêtre annoncée après son début (`PRE_RUN_HOLD`) |
| `STALE` | **2** | `held` dépassé sans release — l'appelant décide (rafraîchir ou bloquer) |
| `UNPOSTED` | **1** | le spool local porte des observations **jamais postées** : le ledger est illisible, pas libre — poster (`flush`) avant de conclure |
| `UNREADABLE_SPOOL` | **1** | un fichier du spool local est **illisible** : il peut porter une réservation, donc le ledger est illisible, pas libre — le verdict nomme chaque fichier et son motif |
| `UNREADABLE` | **1** | la **source primaire git** est injoignable ou périmée (branche absente avec `--source git`, fetch en échec, remote injoignable en `auto`) : un ref de suivi local ne fait que du diagnostic, il n'autorise rien — fail-closed, le device n'est pas libre |

Le code 2 est aussi rendu sur un usage invalide (`--entity` absent, ledger ≠ `gpu-reservation`) : là, il signale une **erreur d'appel**, pas un verdict.

`UNPOSTED` prime sur les autres verdicts : il est rendu **avant** la lecture du snapshot, parce qu'un verdict réduit d'un snapshot ne voit pas ce qui n'a jamais voyagé (deux réservations `held` vivantes, quatre-vingt-quatre heures de spool, et un `RELEASED` rendu avec aplomb — #22456).

`UNREADABLE_SPOOL` prime sur `UNPOSTED` : un fichier illisible peut porter un `held`, et un décompte d'enveloppes saines ne le dirait pas. Le fichier reste sur disque et le verdict en nomme le chemin et le motif — l'archivage des bonnes enveloppes reste possible, la conclusion « libre » ne l'est pas.

`UNREADABLE` est le fail-closed du transport git : un **fetch en échec** ne laisse jamais le dernier ref de suivi local autoriser un lancement (le `held` d'une autre lane publié depuis y serait invisible) — ce ref est lu pour le diagnostic (`stale_ref` dans le JSON, avec le verdict qu'il aurait porté), jamais pour conclure. En `--source auto`, le repli sur le cache local n'a lieu que si la branche est **mesurée absente** sur le remote (`ls-remote` muet) : rien n'a jamais été publié, le cache ne peut manquer aucun hold.

**Le drainage du spool est en deux temps, et aucun n'est optionnel** : `debt_ledger.py flush` liste (ou `--emit` écrit) le lot à poster — le `content` de chaque appel est l'octet du fichier de spool, sans re-sérialisation — puis `flush --mark-posted <id>...` archive les observations effectivement postées. L'archivage est idempotent (l'`observation_id` est la clé) et tout-ou-rien : un id inconnu refuse le lot entier plutôt que d'archiver la moitié, parce qu'un spool à moitié drainé est précisément l'état qui fait mentir `check_pending`.

## Première observation [OBS] — c.257 (2026-10-08T03:25Z)

**Entité** : `myia-ai-01#gpu2`
**Issued by** : `myia-ai-01:CoursIA-2`
**State** : `held` (observation **pré-run** — relevé de l'état machine avant le prochain job, pas de workload en cours au moment de l'observation)
**Workload** : (vide — pas de workload en cours, c'est un snapshot machine)
**Issue** : `#1454` (file GPU 2)

**Mesures firsthand 2026-10-08T03:25Z** (`nvidia-smi`, `Get-CimInstance Win32_OperatingSystem`) :

| GPU | memory.used (MiB) | memory.free (MiB) | util.gpu % | temperature.gpu |
|---:|---:|---:|---:|---:|
| 0 | 20 890 | 3 249 | 6 | 39°C |
| 1 | 19 892 | 4 247 | 0 | 38°C |
| 2 | **252** | **23 887** | **2** | **31°C** |

| Hôte | Valeur | Seuil |
|---|---|---|
| CPU load moyen | **82 %** | < 85 % (sous le seuil, marge mince) |
| Mémoire libre | **43,1 GB** / 191,8 GB total | > 20 GB libre (OK) |
| Conteneurs running | 49 | (pas de seuil) |

**Verdict** : GPU 2 libre (252 MiB used, charge hote à 82 %). **Pas de lancement de job GPU dans l'immédiat** (charge à 82 % = marge trop mince pour un run training 4-bit QLoRA qui ajoute ~6 GB). Observation `held` (snapshot pré-run) = le prochain job `#1454` peut être scheduler dès que la charge hote descend sous 70 %, et **une nouvelle observation `held` avec `workload` non vide** sera postée au moment du lancement.

**Note de provenance** : ces mesures sont localisées au `myia-ai-01#gpu2`. Les GPU des autres machines ne sont pas couverts par cette observation — leur tenancier publie les leurs.

## Fold inaugural (semaine 2026-09-28 → 2026-10-04)

Le **fold inaugural** du ledger survit en parallèle du chantier de livraison (c.255 premier livrable, c.257 première observation). Aucun snapshot antérieur n'existe (le ledger n'existait pas sous cette forme avant le merge de `debt_ledger.py` kind `gpu-reservation`, c.255 livrable code préexistant par po-2023 #17546).

**Statut du fold inaugural** : **non-applicable**. Les semaines 2026-09-28 → 2026-10-04 sont documentées dans `D:/Runs/ICT-onset-9b-c233/onset_qwen35_9b_base.json` (c.233, c.247-quater) et `D:/Runs/ICT-onset-9b-c246/onset_qwen35_9b_base_seeds23.json` (c.246, seeds 2/3) — ces jobs ont été par rapport à une réservation **hors-ledger** (le ledger n'était pas encore actif). Le fold inaugural commence à partir de c.257 (2026-10-08T03:25Z) et la première fenêtre valide est ouverte pour la prochaine expérience GPU.

## Premier fold effectif (c.2249, 2026-10-20)

Le fold inaugural *calendaire* reste non-applicable (section précédente) : la fenêtre 2026-09-28 → 2026-10-04 n'a aucune observation à réduire. Le **premier fold effectif** a été exécuté le 2026-10-20 (c.2249) sur l'ensemble du journal accumulé depuis c.257.

| Mesure | Valeur |
|---|---|
| Observations exportées | 81 — fenêtre `full`, archive `workspace-CoursIA-gpu-reservation-ledger-2026-10-11T16-28-09.md` |
| Lignes réduites | 3 — 1 vivante, 2 historiques, 0 incomplète, 0 périmée |
| Rejets | 4 — `observation_id_mismatch` (ids écrits à la main, cf. section précédente) |
| Ligne vivante | `myia-ai-01#gpu2` — `held`, `holder myia-ai-01:CoursIA-2`, fenêtre jusqu'à 2026-10-22T08:00Z, issues #20560 + #18395 (EOS #13596) |

Le snapshot est publié sur le dashboard `CoursIA-gpu-reservation-ledger` avec le préfixe `[SNAPSHOT]`, **en version compacte** : le snapshot complet (151 Ko, provenance par champ) dépasse la capacité du dashboard (88 % au 2026-10-20). La forme publiée porte les compteurs, les lignes (champs utiles) et les rejets nommés ; le snapshot complet reste dans l'artefact local du ledger, et un snapshot + journal export permet de reconstituer l'historique complet.

### Planification hebdomadaire (acceptance #3 de #16737)

Chaque snapshot publié est **accompagné du plan de la semaine** : une issue par exécution prévue, avec son état et son ETA. Le plan est la partie *éphémère* du ledger (il change chaque semaine) — il vit sur le dashboard, pas dans ce fichier.

| Issue | Exécution | Machine / GPU | État (2026-10-20) |
|---|---|---|---|
| #20377 | re-exécution papermill end-to-end ICT-25 (GRPO réel) | myia-ai-01 / gpu2 | en vol, ETA 2026-10-21T16:00Z |
| #20560 | bras N @120 steps seed 42 + mesure EOS #13596 (2 artefacts) | myia-ai-01 / gpu2 | chaîne armée, en attente de #20377, ETA 2026-10-22T08:00Z |
| #16760 | G2 — carnet ICT-22c Geometry of Truth, échelle R1-R4 | myia-ai-01 / gpu2 | planifié, derrière la chaîne |
| #20369 | re-exécution DDP/FSDP de 3 carnets DSWA | po-2023 / gpu0-1 | fenêtre demandée par la lane po-2023 |

## Liaison cross-machine — récup statut GPU d'autres lanes (c.258)

Le tenancier de `myia-ai-01#gpu2` a besoin de **récupérer le statut GPU des autres machines** pour deux usages opérationnels :

1. **Routage d'une expérience GPU** : si le GPU 2 de `myia-ai-01` est saturé, le picker peut router l'expérience vers `myia-po-2023#gpu1` ou `myia-po-2024#gpu0` selon leur disponibilité.
2. **Coordination de fenêtre** : deux expériences concurrentes sur deux machines doivent être séquencées pour éviter de saturer l'API GitHub (rate limit GraphQL partagé) ou le réseau de téléchargement de modèles.

### Cartes device mesurées

La table du 2026-10-08 portait six lignes « à confirmer » : elle nommait les machines
sans nommer leurs devices, donc le routage ne pouvait pas s'y appuyer. Elle est
remplacée par des **cartes mesurées sur le siège**, une par device, avec leur date,
leur VRAM réelle et les lanes autorisées à lancer.

| Device | Modèle | VRAM | Lanes autorisées à lancer | Réservable par défaut | Mesure | Source |
|---|---|---|---|---|---|---|
| `myia-ai-01#gpu0` | RTX 4090 | 24 564 MiB | **aucune** — vLLM de la flotte | non | 2026-10-26T07:27Z : 22 636 MiB occupés, 80 % | mesure locale (`nvidia-smi`) |
| `myia-ai-01#gpu1` | RTX 4090 | 24 564 MiB | **aucune** — vLLM de la flotte | non | 2026-10-26T07:27Z : 21 508 MiB occupés, 81 % | mesure locale (`nvidia-smi`) |
| `myia-ai-01#gpu2` | RTX 4090 | 24 564 MiB | `myia-ai-01:CoursIA-2` (seul lanceur) | non (tenu) | 2026-10-26T07:27Z : 24 091 MiB occupés, 100 % — chaîne multi-seed #15293 en cours (`held`) | mesure locale (`nvidia-smi`) |
| `myia-po-2023#gpu0` (`CVD=0`) | RTX 3090 | 24,0 GiB | `myia-po-2023:CoursIA`, autres lanes sur accord | oui | 2026-10-25T14:12Z : 22,8 GiB libres | DM po-2023 |
| `myia-po-2023#gpu1` (`CVD=1`) | RTX 3080 Ti Laptop | 16,0 GiB | idem | oui | 2026-10-25T14:12Z : 14,8 GiB libres | DM po-2023 |
| `myia-po-2025#gpu0` | RTX 3080 Ti Laptop | 16 384 MiB | `myia-po-2025:CoursIA`, `myia-po-2025:CoursIA-2` | oui | 2026-10-25T14:19Z — **seul device exposé** (driver 616.92) | DM po-2025 |
| `myia-po-2027#gpu0` | RTX 4060 Laptop | 8 188 MiB | `myia-po-2027:CoursIA`, `myia-po-2027:CoursIA-2` | oui | 2026-10-25T15:26Z | DM po-2027 |
| `myia-po-2028#gpu0` | RTX 3070 Ti Laptop (cc 8.6) | 8 192 MiB | `myia-po-2028:CoursIA`, `myia-po-2028:CoursIA-2` — **politique posée par la régie**, le siège n'en portait aucune | oui | 2026-10-25T14:40Z : 0 compute app | DM po-2028 |
| `myia-po-2024#gpu0` | RTX 3070 Laptop (cc 8.6), driver 610.88, torch 2.14.1+cu126 | 8 191 MiB | `myia-po-2024:CoursIA` — siège **monolane** worker (reporting CoursIA et CoursIA-2) | oui — aucune réservation permanente | 2026-10-25T15:20Z : 7 128 MiB libres, run papermill en vol (~1 GiB, ETA 17:00Z) ; `device_count = 1` | DM po-2024 |
| `myia-po-2026` | — | — | — | **à mesurer** | carte **non reçue** | silence |

**gpu0/gpu1 de ai-01 portent le vLLM de la flotte** et ne se réservent pas (mêmes slots sont consommés par le serving).

Le relevé d'`ai-01` est **daté et instrumenté** : `2026-10-26T07:27Z` (heure UTC machine,
lue sur l'horloge), `nvidia-smi --query-gpu=index,name,memory.total,memory.used,utilization.gpu`.
Le relevé précédent, non horodaté, portait 22 620 / 21 408 / 15 013 MiB occupés : la
seule variation qui compte est **gpu2**, passé de 15 013 à 24 091 MiB — la chaîne
multi-seed #15293 y tourne, ce que le registre des réservations portait déjà (`held`).
L'occupation de gpu0/gpu1 (vLLM) varie de quelques points de pourcentage d'un relevé
à l'autre ; elle n'est pas un indicateur de disponibilité.

Une carte manquante n'est **pas** une carte vide : `myia-po-2026` n'a pas répondu à la
demande, et rien dans ce registre ne dit qu'elle est libre. Sa ligne se remplit à la
réception, pas par déduction.

**`myia-po-2024` a répondu le 2026-10-25T15:20Z, et sa carte corrige la table
d'origine sur un point de structure** : le siège n'expose **qu'un seul device**
(`device_count = 1`), alors que la table du 2026-10-08 lui prêtait `#gpu0` **et**
`#gpu1`. Un second slot n'a jamais existé — il avait été déduit du nom de la machine,
pas mesuré. C'est la raison d'être de la règle ci-dessus : une ligne « à confirmer »
qui se remplit de mémoire fabrique un device.

Le piège d'inversion `CVD`/`nvidia-smi` ne s'applique pas sur ce siège : avec un seul
device, `CUDA_VISIBLE_DEVICES` non posé et `CVD=0` désignent la même carte.

### Piège d'indexation — mesuré sur `myia-po-2023` le 2026-10-25

**L'indice `CUDA_VISIBLE_DEVICES` et le numéro de ligne `nvidia-smi` peuvent être
inversés.** Sur `myia-po-2023`, `CUDA_VISIBLE_DEVICES=0` désigne la **RTX 3090
(24 GiB)** et `=1` la **3080 Ti Laptop (16 GiB)** — alors que la ligne 0 de
`nvidia-smi` est la 3080 Ti. Une régie qui déduirait le device de l'ordre
`nvidia-smi` enverrait les gros runs sur la carte de 16 GiB, et le run échouerait
en OOM après avoir démarré.

**Règle** : l'identité d'un device se mesure **côté torch**
(`torch.cuda.get_device_name(i)` et `torch.cuda.mem_get_info(i)`), jamais depuis le
numéro de ligne `nvidia-smi`. La carte d'un siège est donc publiée avec son indice
`CVD` **et** le nom du modèle, comme ci-dessus.

Deuxième écart, même mesure : sous WDDM, le driver rapporte **plus** de mémoire
occupée que torch n'en voit. On dimensionne un run sur les chiffres torch, pas sur
ceux de `nvidia-smi`.

### Deux contraintes de siège qui ne sont pas des capacités

- `myia-po-2025#gpu0` est **le seul device** exposé par le pilote de ce siège : une
  réservation y consomme tout le GPU, il n'y a pas de second slot où déborder. Et
  c'est une carte **Laptop** : le budget de temps d'un run n'y est pas comparable à
  celui d'une 4090 de station (fréquence variable sous chauffe).
- Aucun run GPU ne se lance sur un siège pendant sa **fenêtre UAC/Maintenance** :
  les deux se marcheraient dessus (constat po-2025).

### Ce que le registre ne voit pas — mesuré sur le run ODM de `myia-po-2024` (#20386)

Le smoke photogrammétrique ODM du 2026-10-25 (237,6 min, rc=0, 569 images) a été
décrit comme un run « CPU-pur » dans le fil de #20386. **Il ne l'était pas** : la
chaîne embarquait un **COLMAP 4.2.1 CUDA** dans le `tools\` de sa copie de travail,
et l'étape SfM tournait sur le `gpu0` du siège. La répartition exacte GPU/CPU des
237,6 min n'est pas re-mesurée — les logs sont locaux, hors dépôt.

Le registre ne l'a pas vu. Ce n'est pas une déclaration manquante : c'est **ce que
le registre est**. Trois raisons, et elles sont structurelles :

1. **Il enregistre des réservations, pas de l'usage.** Un run local sur le siège de
   sa propre lane ne poste pas de `held` — la carte est à lui par défaut. Un device
   peut donc être chargé sans qu'aucune ligne n'existe.
2. **La consommation venait d'une dépendance de la chaîne, pas du sujet déclaré.**
   Le siège a décrit son run par ce qu'il calculait (photogrammétrie), pas par
   l'outil qui allait tenir la carte (COLMAP CUDA). Personne ne mentait.
3. **Le split CPU/GPU n'était mesuré par personne.** « CPU-pur » était une
   **supposition** présentée comme un fait — la seule chose que la régie pouvait
   objecter, et qu'elle n'a pas objectée à temps.

**Deux conséquences, et la seconde est la seule qui se tienne dans le temps :**

- **« CPU-only » sans mesure est une mesure absente, pas un verdict.** Un run de
  plusieurs heures se déclare avec sa **classe de ressource** (CPU seul / GPU
  probable / GPU certain), pas seulement avec son sujet.
- **Une carte de siège doit nommer les toolchains qui embarquent du CUDA**, pas
  seulement les cartes. `po-2024` porte COLMAP CUDA dans ses `tools\` : c'est une
  capacité de consommation GPU qui n'apparaît nulle part dans `nvidia-smi` avant
  le lancement.

**Limite assumée** : la régie ne voit pas, depuis une autre machine, un run local
démarré sans réservation. Il n'existe aucun canal pour sonder `nvidia-smi` à
distance sur ce cluster. Le registre est donc aveugle par construction à tout run
qui ne réserve pas — et la seule parade est que le siège déclare, ce que cet
échange de DM vient précisément d'établir pour les cinq sièges mesurés.

### Protocole de récupération cross-machine (c.258)

Le tenancier publie sa propre observation `[OBS]` dans la **référence** (dépôt privé `jsboige/coursia-gpu-ledger`, branche `ops/gpu-ledger`) ; le dashboard `CoursIA-gpu-reservation-ledger` en reçoit la **copie** lisible. Pour récupérer l'observation d'une autre machine :

1. **DM nominatif** (canal principal) : `roosync_messages send --to myia-po-2023:CoursIA-3 --subject "[gpu-status probe] 2026-10-08T03:55Z" --body "Peux-tu publier un [OBS] rafraîchi pour myia-po-2023#gpu0 et #gpu1 dans la référence (dépôt privé jsboige/coursia-gpu-ledger, branche ops/gpu-ledger) ? Format JSON-LINE sur une ligne. Le dashboard en recevra la copie. Merci."` — réponse attendue < 5 min en session worker active, < 1 h en cron.
2. **Lecture de la référence, puis de sa copie** : la **référence** est lue en premier (c'est l'autorité) ; le dashboard n'en est plus qu'une copie de repli, à lire quand la référence est inaccessible (réseau coupé, secret absent, machine hors ligne) : `roosync_dashboard read --type workspace --section all` puis grep `[OBS]` filtré par entité. Les observations sont tagguées par `entity: "myia-po-2023#gpu0"` dans le JSON, donc matchable.
3. **Cache local** : les observations récentes (< 24 h) sont cachées dans `scripts/coordination/_local/gpu_status_cache.json` pour éviter le ping à chaque décision de routage. Le cache est rafraîchi au prochain DM probe ou à l'expiration du TTL.

### Garde — ne PAS interférer avec le vLLM (c.258)

L'observation `[OBS]` d'un slot gpu0/gpu1 sur ai-01 est **interdite** : ces slots portent le serving de la flotte (LLM endpoint partagé). Le tenancier publie une observation uniquement pour les slots **non-vLLM** (gpu2 sur ai-01, gpu0/gpu1 sur les autres machines selon leur rôle). Une erreur d'aiguillage (lancer un training sur un gpu vLLM) saturerait le serving et bloquerait tous les agents de la flotte.

**Heuristique de discrimination vLLM / training** :
- ai-01 : gpu0/gpu1 = vLLM (à ne **jamais** réserver), gpu2 = training. Seul siège de la flotte dans ce cas à ce jour.
- Tous les autres sièges mesurés (`po-2023`, `po-2024`, `po-2025`, `po-2027`, `po-2028`) exposent leurs devices en **training uniquement**, sans serving : leurs cartes le disent device par device, ce n'est plus une convention. `po-2026` n'a pas encore de carte — l'absence de serving n'y est **pas** établie.

### Trigger de mise à jour

- **Toutes les 6 h** en cron worker (`myia-ai-01:CoursIA-2` active) : DM probe aux tenanciers des autres machines.
- **Sur demande coordinateur** : DM HIGH au tenancier (canal direct).
- **Événement** : nouvelle release d'expérience GPU, ou redirection de job en cours.
- **Carte manquante** : un siège sans carte reste listé comme tel à chaque passage ; il ne se remplit ni par convention ni par déduction. Relance nominative tant que la ligne est vide.

## Liens

- Issue #16737 — Ledger de reservation GPU + planification hebdomadaire des trainings (ai-01 tenancier)
- Issue #1454 — File d'expériences GPU 2
- `scripts/coordination/ledger/debt_ledger.py` — kind `gpu-reservation` (fonction `_summarize_gpu_reservation`, ligne 1490 ; `GPU_RESERVATION_FIELDS` ligne 258)
- `scripts/coordination/ledger/debt_ledger.py` — sous-commandes `append / reduce / check_pending` (4e livrable : PR #19855)
- `myia-po-2023#gpu1` acceptation initiale (c.247-quater GPU 2 release precedent, seeds 0-3 Qwen3.5-9B-Base)
- Mandat user 2026-09-18 — « les GPU devraient être gérées via le ledger de réservation que tu avais conçu »
- Mandat user 2026-10-05 ~11:33Z — régisseur GPU de la flotte

## Historique des livrables (#16737)

- **1er livrable (c.255)** : protocole initial — format `[OBS]`, garde 85 %, CUDA devices explicites, GPU 2 uniquement, fold hebdo, liaison picker / #1454.
- **Garde relevée à 90 % (2026-10-29, mandat user direct)** : la garde d'admission n'est plus 85 % mais **90 %** — 85 % est le régime nominal de la machine, pas son plafond, et un garde posé là refuse des lancements sains. Appliqué dans la règle 1 ci-dessus et dans le défaut `-MaxCommitChargePct` de `launch_capped.ps1`. La mention « garde 85 % » du 1er livrable reste comme **état historique** de ce livrable.
- **2e livrable (c.257)** : 1re observation `[OBS]` + corrections paths + section "Liaison picker ↔ file #1454" + heuristique pre-launch + sous-commande `check_pending --entity`.
- **3e livrable (c.258)** : liaison cross-machine — topologie GPU (ai-01: gpu0/1=vLLM, gpu2=training ; po-* à confirmer), protocole de récupération cross-machine (DM nominatif + dashboard + cache 24h), garde vLLM, trigger de mise à jour.
- **4e livrable (c.260, PR #19855)** : implémentation de la sous-commande `check_pending` + fonction pure `evaluate_gpu_pending()`. **Ce commit (4e livrable doc)** aligne le protocole sur le schéma réel de `debt_ledger.py` (state/holder/workload/started_at/expected_end/issue) et corrige les noms de verdicts (`RELEASED`/`STALE` au lieu de `EXPIRED`).
- **5e livrable (c.2249)** : premier **fold effectif** du ledger (export large, puis réduction ; rejets `observation_id_mismatch` — compteurs dans le tableau « Premier fold effectif ») + les deux règles qui le rendent fiable — `observation_id` **calculé** et jamais écrit à la main, clé machine prise dans le roster de la flotte (`ai-01` et `myia-ai-01` sont deux écritures pour un GPU) — + la planification hebdomadaire publiée avec chaque snapshot.

- **6e livrable (PR #21684)** : canonicalisation de la clé machine au niveau outil (`canonical_machine()`) -- alias vers le nom canonique du roster, machine hors roster refusée, digest historique accepté pour ne perdre aucune observation ; la règle de protocole correspondante est reprise dans la section « La clé machine est canonicalisée ».
- **7e livrable (2026-10-25)** : la topologie du 2026-10-08 (six lignes « à confirmer ») est remplacée par des **cartes device mesurées** — modèle, VRAM réelle, indice `CUDA_VISIBLE_DEVICES`, lanes autorisées, date et source de la mesure, pour quatre sièges (`po-2023` deux devices, `po-2025`, `po-2027`, `po-2028`) plus les trois devices d'ai-01. Deux sièges restent **sans carte** (`po-2024`, `po-2026`) et sont listés comme tels. Deux règles mesurées entrent au protocole : l'indice `CUDA_VISIBLE_DEVICES` peut être **l'inverse** de l'ordre `nvidia-smi` (mesure po-2023, l'identité d'un device se lit côté torch), et un siège sans carte n'est **pas** un siège libre. Le **seuil des 15 min** qui conditionnait l'observation est **proposé** pour être remplacé par « durée annoncée » — un run court répété est indiscernable d'un siège silencieux (proposition mesurée de `myia-po-2023`, **en attente d'arbitrage du coordinateur sur #16737, non appliquée** : le seuil des 15 min reste la règle tant que l'arbitrage n'est pas rendu).
- **8e livrable (#32537, 2026-12-17)** : la règle PRE-RUN devient **opposable** — `debt_ledger.py append` refuse l'observation `held` d'une fenêtre déjà commencée (rien n'est écrit), admet le renouvellement d'une fenêtre déjà annoncée par le poste local, et laisse la **lecture** inchangée. Mesure sur le registre réel : 154 enveloppes `held`, 11 annonces tardives, 4 renouvellements. La règle correspondante entre dans le protocole (section « L'observation `held` est PRE-RUN »).
- **9e livrable (#32538, 2026-12-17)** : l'exemption de renouvellement est **bornée à ce que la flotte a vu** — seules les annonces **publiées** l'accordent (archives `spool/posted/` ; une annonce PENDING dans le spool local ne prouve rien pour les autres) — et l'identité d'une fenêtre porte le **device** `{machine, gpu_index}` : une fenêtre annoncée sur `gpu2` ne rend plus une annonce tardive sur `gpu0` un renouvellement de la sienne. Mesure reprise sur le registre réel : **155 enveloppes `held`** (154 avec fenêtre datée), **20** pre-run, **123** dans la tolérance de 60 s — dont 4 avec une dérive visible et **119 autres** — et **11** annonces tardives (7 premières annonces, 4 renouvellements) ; les quatre formes nommées au protocole ne désignent que **35 des 154**. Deux témoins d'organe échouent sur l'organe d'avant le correctif (l'enveloppe était acceptée, sortie 0) et passent après.
- **10e livrable (#32537, 2026-12-22)** : la règle PRE-RUN vaut aussi au **verdict** — `check_pending` rend `HOLD` (`PRE_RUN_HOLD`) là où il rendait `OK_TO_RUN` sur une fenêtre dont aucune annonce publiée n'était pre-run ; l'enveloppe reste lisible, le renouvellement d'une annonce pre-run reste admis.
