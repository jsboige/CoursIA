# Porte de fusion — la couche de décision de l'attente

> REFERENCE — vivante — dernière révision 2026-12-06

**Tranche T7 de l'issue [#26364](https://github.com/jsboige/CoursIA/issues/26364)** (second rang :
les douze autres scripts du tableau, un par PR, en commençant par les plus longues
fonctions).

La porte de fusion (`scripts/pr_gate.py`) attend que l'ensemble des checks se stabilise, puis
décide. Pendant longtemps, cette attente et cette décision vivaient dans la même fonction,
`wait_and_decide` : le réseau, l'horloge, le journal et les décisions y étaient
entrelacés.

La tranche T7 sépare les deux :

| Ce qui parle au réseau / à l'horloge | Ce qui se décide |
|---|---|
| `wait_and_decide` (`scripts/pr_gate.py`) | `scripts/ci/pr_gate_wait.py` |

Le module extrait ne rend **aucun code de sortie** et **aucun verdict** : un organe propose, il ne
fait pas autorité. `pr_gate.verdict` reste le seul juge, `pr_gate.main` le seul porteur de la
sortie. Le module ne fait que dire *ce qui* doit être fait ; l'organe qui l'applique reste le
seul à parler au réseau, à l'horloge et au journal.

Ce fichier porte le **récit des incidents** qui fondent ces décisions — dates, mesures, jobs. Le
code garde les **invariants** et le numéro de l'issue qui les a motivés. Les deux ne sont jamais
dupliqués : une décision qui change doit changer ici *et* dans le code, et le test
(`scripts/tests/test_pr_gate_wait_decision.py`) sert de témoin entre les deux.

---

## Les décisions extraites

| Décision | Fonction pure | Invariant | Incident fondateur |
|---|---|---|---|
| La re-tentative est-elle encore permise ? | `transient_retry_bound` | bornée par le plafond de tentatives **et** par la deadline absolue ; jamais de PASS sur un état illisible | [#17262](#17262--un-bruit-de-reseau-suffit-a-tuer-une-porte) |
| Quel espacement pour une famille de quota ? | `quota_retry_timing` | escalade 30/120/300/600/900 s, cumul plafonné à 300 s, reset annoncé lu sur l'échelle **epoch** | [#17681](#17681--le-quota-dinstallation-nest-pas-un-bruit) · [#26739](#26739--un-runner-retenu-59-minutes-pour-3-appels-api) · [#26869](#26869--deux-horloges-jamais-melangees) |
| Quel espacement pour un bruit générique ? | `generic_retry_timing` | seule la signature de quota mérite le long repli ; le 5xx garde la cadence du poll | [#17681](#17681--le-quota-dinstallation-nest-pas-un-bruit) |
| Que vaut la re-lecture au deadline ? | `decide_deadline` | le deadline est un **signal de regarder encore**, pas un verdict ; le canari de livraison est consulté sur un ensemble propre | [#11751](#11751--le-phantom-fail) |
| L'ensemble s'est-il stabilisé ? | `advance_quiet_streak` | `settle_polls` polls **consécutifs** sans rien en attente ; un poll muet ne suffit pas | règle de stabilité de la porte |
| La file est-elle saturée ? | `advance_all_queued_streak` | un constituant `in_progress` remet le compteur à zéro ; la sortie anticipe le STARVED du deadline | [#13363](#13363--la-file-saturee) |
| Les messages | `holding_message`, `waiting_message`, `settled_message`, `starved_pool_*(…)` | une seule source par message : le texte lu par l'opérateur ne peut pas dériver de la décision | contrat de la chaîne (le balayage relit ces lignes) |

---

## Les incidents

### #17262 — un bruit de reseau suffit a tuer une porte

*Mesuré le 2026-09-21.* `wait_and_decide` est construite autour du fait de **ne pas conclure trop
vite** : 90 polls de 30 s, un canari de livraison, et même une re-lecture au deadline ajoutée par
[#11751](#11751--le-phantom-fail) précisément parce qu'un timeout tombé entre deux polls
fabricait un faux FAIL. Une **seule** erreur transitoire d'API abandonnait les 90 polls : la
lecture ne portait aucun `try`.

Quatre PRs (#17224, #17228, #17246, #17260) ont porté le rouge qui en a résulté, sans aucun
défaut de contenu, toutes avec la même signature :

    [pr-gate] FAIL -- cannot establish check state: gh api
      repos/jsboige/CoursIA/commits/<sha>/check-runs?per_page=100&page=1
      failed (exit 1): gh: API rate limit exceeded ...

L'asymétrie en une phrase : la porte accorde 90 polls à un workflow qui n'a pas encore démarré,
et zéro à un instant de bruit réseau.

D'où la règle qui tient encore : **un état illisible est un échec, jamais un PASS** (règle 1). La
re-tentative est bornée par la *même* deadline absolue et par un plafond de tentatives
consécutives — jamais par un cumul de tentatives.

### #17681 — le quota d'installation n'est pas un bruit

*Mesuré le 2026-09-24.* `rate limit exceeded for installation` est le quota d'**installation** de
la GitHub App : épuisé côté serveur, partagé par tous les jobs qui tournent sur `GITHUB_TOKEN`
et par toutes les sessions locales qui tiennent le jeton de l'app, réinitialisé chaque heure chez
GitHub. Une re-tentative de 30 s × 5 ne franchit pas cette fenêtre : **7 échecs de checks
requis en 3 minutes**, tous les constituants verts.

Ce qui change n'est pas le *sens* du verdict (l'épuisement reste un échec, jamais un PASS) mais
l'**espacement** : une escalade qui traverse une salve de quelques minutes à l'intérieur de la
même deadline absolue, sans jamais prolonger `--timeout-min`. Depuis #26542, la borne rend un
verdict **INCONCLUSIVE** (code de sortie 3, rejouable) : l'état des checks est *inconnu*, pas
*faux*.

[#30383](#30383--le-second-seau) a ajouté le second seau, celui du **titulaire du jeton**, qui
tombait jusqu'alors sur le chemin générique (5 × `poll_sec`, puis un `GateError` nu) — un état
indiscernable d'un check rouge une fois la porte conclue. Même posture, **nom distinct** : le
message dit quel seau a tari.

### #26739 — un runner retenu 59 minutes pour 3 appels API

*Mesuré le 2026-11-15* (jobs 132806296573 / 132806304780). Dormir jusqu'à un reset **annoncé**
ne paie que si le reset est proche : le sommeil retient un runner — **sur une pool affamée** —
pendant 59 minutes pour 3 appels API, puis rend l'INCONCLUSIVE qu'il aurait pu rendre à la
minute une. `pr-gate-stale-sweep` rejoue ce verdict à son propre rythme : la relecture, pas le
sommeil, est le chemin bon marché vers une jambe verte.

D'où les deux bornes :

- **le reset lointain** (> 300 s) rend l'INCONCLUSIVE immédiatement, sans dormir — le runner est
  relâché ;
- **le repli sans reset** est plafonné à **300 s cumulés** : sans lui, l'escalade
  (30/120/300/600/900 s) retiendrait un runner ~32 minutes sur un 403 sans reset annoncé avant
  que le plafond de tentatives ne rende l'INCONCLUSIVE.

300 s est le palier médian de l'escalade : un reset dans cette fenêtre est une attente que la
porte accepte déjà ; au-delà, c'est un runner retenu pour un verdict déjà décidé.

#### Le cumul traverse un bruit générique

Le cumul du repli sans reset mesure ce que le runner a **déjà dépensé**, pas la dernière
décision. Une 503 sans signature de quota est un bruit : elle garde l'espacement court (le
`poll_sec`), mais elle **ne remet pas le cumul à zéro**.

*Défaut mesuré le 2026-12-08* (#30871) : la 503 rendait la valeur par défaut du chemin
générique (zéro), si bien qu'une 503 intercalée entre deux 403 de quota suffisait à faire
repasser la porte sous le plafond cumulé de 300 s — le plafond était **franchi sans jamais être
atteint**, et le runner était retenu plus longtemps que la borne ne l'autorise. Le cumul est
désormais porté par `generic_retry_timing` en **paramètre requis** : une valeur par défaut
remettrait le cumul à zéro en silence.

Le témoin : `test_le_cumul_du_repli_survit_a_une_503_intercalee` — séquence 403 de quota, 503,
403 de quota ; la porte se ferme au **troisième** échec (30 + 300 = 330 s), sans la conservation
du cumul elle ne se fermait qu'au quatrième.

### #26869 — deux horloges, jamais melangees

*Mesuré le 2026-11-16T02:57:47Z* (job 133062303546) : `announced reset 1794790081s away`.

`now` est **monotonique** (secondes depuis une origine arbitraire) : il mesure le budget de la
porte, la deadline absolue. `epoch_now` est **epoch** (secondes depuis 1970) : c'est la seule
échelle sur laquelle vit l'en-tête `x-ratelimit-reset`, donc la seule sur laquelle le reset
annoncé peut être comparé à « maintenant ».

Les deux ne sont **jamais** soustraites l'une de l'autre. Le faire mesurait une durée de ~1,79e9 s
pour chaque reset et rendait la branche « attendre un reset proche » **inatteignable** : chaque
403 de quota d'installation rendait INCONCLUSIVE à la fois, même quand le reset était à quelques
secondes.

C'est l'invariant que le test `test_le_reset_annonce_ne_se_melange_jamais_a_l_horloge_monotonique`
ancre : le reset se compare à l'horloge epoch, le budget à l'horloge monotone.

### #11751 — le phantom FAIL

Le cas classique : le poll N rapporte un constituant en attente (disons
`Analyze (actions)`) ; la deadline tombe avant le poll N+1 ; `Analyze (actions)` finit dans
l'intervalle ; la porte annonce `FAIL -- timed out waiting for: (none listed)` alors que
l'ensemble est entièrement vert.

D'où la **re-lecture au deadline** : un timeout est un *signal de regarder encore*, pas un verdict
en soi. Cette re-lecture n'est **pas** re-essayée, contrairement à la lecture de la boucle : nous
sommes à la deadline par construction, une re-tentative ne pourrait que prolonger
`--timeout-min`, et revenir à la lecture précédente n'est pas possible non plus — c'est
exactement celle que #11751 a montrée trompeuse.

La branche `empty_wait_set` (rien à attendre **et** la deadline tombée sans stabilisation) est
**inatteignable** sous la classification actuelle ; elle est conservée, bruyante, pour qu'une
régression future ne se lise pas comme un simple problème d'affichage.

### #13363 — la file saturee

Un constituant en attente au statut `queued` n'a **aucun runner** : davantage de polls ne
changeront pas ce qu'il rapporte, puisqu'il n'a pas démarré. Quand tous les constituants en
attente sont `queued` depuis `all_queued_polls` polls consécutifs, passé le plancher de
stabilisation, le verdict est déjà décidé par la file — et continuer d'interroger la file
brûle le budget hébergé pour rien (attentes mesurées à **45 minutes hébergées par attenteur**
sous saturation de pool auto-hébergé).

La sortie porte le jeton `STARVED` : l'auto-annulation de `main` et le remède de jambe annulée
du balayage s'appliquent **inchangés** — même état terminal que le STARVED du deadline, atteint
plus tôt. Le fail-closed vers l'attente tient : un seul constituant `in_progress` (un runner a
pris le job) remet le compteur à zéro, et un ensemble vide aussi — une preuve plus ancienne que
le poll courant ne déclenche jamais la sortie.

### #17031 — la premisse du fail-fast

« Un échec ne peut pas être défait en attendant plus longtemps » — vrai pour un **rouge réel**,
faux pour un check qui n'a jamais conclu. Une annulation par supersession est, elle, défaite en
attendant, exactement aussi longtemps que le run de remplacement met à créer son check-run : c'est
le seul cas où le successeur est **prouvablement** déjà en route (marqueur
`successor_run_inflight`, posé par `mark_inflight_successors`). Ces checks-là rejoignent
l'ensemble des attentes : le fail-fast ne s'applique pas, la machine à stabiliser s'applique.

Ce chemin ne peut pas laisser passer : `verdict` sort en 1 sur **toutes** ses branches (règle 1),
et la branche deadline relit l'ensemble des checks avant de décider.

### #30383 — le second seau

Le quota d'installation appartient à la GitHub App, partagé par tous les jobs sur
`GITHUB_TOKEN` ; le quota **utilisateur** appartient au titulaire du jeton, partagé par toutes
les lanes locales connectées sous le même compte. Avant #30383, la seconde signature tombait sur
le chemin transitoire générique (5 × `poll_sec`, puis un `GateError` nu) — un état
indiscernable d'un check rouge une fois la porte conclue. Même posture (attente bornée,
INCONCLUSIVE rejouable, jamais un PASS), **nom distinct** : le message rend le seau, et
`parse_inconclusive_message` le relit (`quota-installation` / `quota-user`).

---

## Ce qui n'a pas bouge

Le **contrat de la CLI** est la contrainte numéro un d'une porte de fusion, et il est intact :

- mêmes arguments, mêmes codes de sortie (0 / 1 / 3), même verdict rendu sur les mêmes entrées ;
- les messages rendus sont les **mêmes octets** — la chaîne les relit (le sélecteur de titre du
  balayage, `parse_inconclusive_message`), et les tests le vérifient ;
- `wait_and_decide` garde les mêmes paramètres injectables (`sleep`, `fetch`, `now`,
  `epoch_now`, `fetch_job`), donc les tests existants restent hermétiques.

Le contrat est vérifié par les **mêmes** tests qu'avant l'extraction (les douze fichiers
`scripts/tests/test_pr_gate*.py`, inchangés) et par les nouveaux witnesses des décisions
(`scripts/tests/test_pr_gate_wait_decision.py`, sur fixtures enregistrées).
