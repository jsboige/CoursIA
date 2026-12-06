# Purge des worktrees — la couche de décision de la passe

> REFERENCE — vivante — dernière révision 2026-12-06

**Tranche T7 de l'issue [#26364](https://github.com/jsboige/CoursIA/issues/26364)** (second rang :
les douze autres scripts du tableau, un par PR, en commençant par les fonctions de plus de
400 lignes).

L'organe de purge (`scripts/ci/prune_merged_worktrees.py`) retire les worktrees dont la PR est
mergée ou fermée. Pendant longtemps, son `main()` (626 lignes, 178 après la tranche) heldait tout à la fois : ce qui
parle au réseau (`gh`), au disque (les worktrees, la quarantaine, le cache des verdicts PR), à
l'horloge (l'horodatage du rapport, le nom d'archive) et au journal (`stdout`, `stderr`), et ce
qui **se décide** (l'ordre de traitement de la passe `--apply`, la borne `--max-removals`, les
motifs de refus, le compte des événements, la forme du rapport).

La tranche T7 sépare les deux :

| Ce qui parle au réseau / au disque / à l'horloge / au journal | Ce qui se décide |
|---|---|
| `main()` et ses phases (`scripts/ci/prune_merged_worktrees.py`) | `scripts/ci/prune_worktree_decision.py` |

Le module extrait ne rend **aucun code de sortie** et **aucun verdict de worktree** : un organe
propose, il ne fait pas autorité. `prune_merged_worktrees.main` reste le seul à décider du code
de sortie, et `diagnose_worktree` le seul à décider d'un worktree. Le module ne fait que dire
*ce qui* doit être fait ; l'organe qui l'applique reste le seul à parler au réseau, au disque, à
l'horloge et au journal.

Ce fichier porte la **carte des décisions** et les **invariants** que la passe doit tenir. Le
code garde la **raison ligne à ligne** (les incidents y sont cités à leur endroit). Les deux ne
sont jamais dupliqués : une décision qui change doit changer ici *et* dans le code, et le test
(`scripts/tests/test_prune_worktree_decision.py`) sert de témoin entre les deux.

---

## Les dix phases de `main()`

`main()` se lit désormais comme une suite d'étapes : ce qu'elle fait, dans quel ordre, et ce
qu'elle rend à chaque étape.

| # | Phase | Rend |
|---|---|---|
| 1 | les arguments (`_build_parser`) | l'espace de noms des options |
| 2 | la voie **nommée** de purge de la quarantaine (`_purge_quarantine_way`) | le code de sortie ; elle sort de l'organe |
| 3 | la cible de l'analyse (`_resolve_scan_target`) | le chemin canonique de la cible, ou le motif du refus |
| 4 | la collecte de la ferme (`list_worktrees`) | la liste des worktrees |
| 5 | la sonde `gh` et le mémo de la passe | le motif de dégradation, s'il y en a un |
| 6 | le diagnostic de chaque worktree (`_diagnose_worktrees`) | un statut par worktree |
| 7 | la persistance des verdicts PR (`get_pr_resolution().flush`) | le cache des verdicts |
| 8 | l'application (`_apply_pass`) | les entrées de rapport et le compte des événements |
| 9 | le rapport (`build_json_report` ou les lignes de texte) | la sortie |
| 10 | les signaux (MUTE, WARN) et le code de sortie | `0` ou `2` |

---

## Les décisions extraites

| Décision | Fonction pure | Invariant | Issue fondatrice |
|---|---|---|---|
| Quels worktrees sont retirés, et dans quel ordre ? | `plan_apply` | l'ordre est celui du **rapport**, pas celui du disque ; un `REFUSE` n'est jamais planifié | #14195 |
| La borne `--max-removals` | `plan_apply` | les N premiers `REMOVE` sont retirés, les suivants **restent en place** (`DEFERRED`, motif `max-removals-reached:N`) — ni nettoyés ni retirés | #DISK Maintenance 28/11 |
| Le motif d'un lien ignore non détachable | `link_refusal_result` | refus *fail-closed*, motif nommé ; le retrait est annulé | #29365 |
| Le motif d'un refus de quarantaine | `quarantine_refusal_result` | l'absence d'information de quarantaine porte l'erreur — un champ absent se lirait « non mesuré » | #21743 |
| Le motif d'un refus d'archivage | `archive_refusal_result` | un worktree à PR ouverte expirée n'est retirable **que** si sa tête a été archivée ; l'échec annule le retrait, avec son propre décompte | #DISK Maintenance 26/11 |
| Le motif d'un retrait tenté | `removal_result` | seule cette entrée porte les liens détachés — un refus n'a pas de lien à détacher | #29365 |
| Refus ou panne ? | `quarantine_refusal_is_fatal` | un refus est une **décision** (exit 0) ; une restauration ou une décontamination ratée est une **panne** (exit 2) | #3895 |
| Le compte des événements | `count_outcomes` | une classe par compteur ; la quarantaine et le lien ignore ne partagent pas de registre | réserve Hermes du 26/11 |
| Le code de sortie | `exit_code` | seuls les échecs d'application sortent en 2 ; un refus est une décision de l'outil, pas une panne | #3895 |
| La forme du rapport JSON | `build_json_report` | mêmes clés, même ordre, même présence — un champ absent se lirait « non mesuré » | #127, #14195, #15369, #23330 |
| Les lignes de la sortie texte | `apply_summary_line`, `organ_identity_line`, `lock_lines`, `api_stats_line`, `remote_tip_line` | une seule source par message : le texte lu par l'opérateur ne peut pas dériver de la décision | #14195, #15369, #23330 |

---

## Ce qui n'a pas bougé

Le contrat de la CLI est **inchangé** : mêmes arguments, mêmes codes de sortie, même verdict et
même format de sortie sur les mêmes entrées. C'est un organe de CI consommé par la flotte ; un
organe de fusion qui change de forme de sortie casse le journal de la tâche planifiée avant de
casser la purge.

Concrètement, la refonte :

* ne touche à **aucun critère de retrait** — `diagnose_worktree` et `quarantine_worktree_modules`
  ne sont pas touchés ;
* ne touche à **aucune autre fonction** du fichier que `main` et les phases qu'elle délègue ;
* garde le **même rapport JSON**, clé par clé, dans le même ordre, avec la même présence des
  champs d'application (`apply_results`, `applied`, `apply_errors`,
  `apply_quarantine_refusals`, `apply_archive_refusals`, `apply_link_refusals`,
  `max_removals_deferred`) ;
* garde les **mêmes octets** pour les messages que le rendu texte relit
  (`max-removals-reached:`) et pour la ligne de compte de la passe `--apply` ;
* garde le **même code de sortie** pour la voie de purge (`0` ou `1`) et pour la passe (`0` ou
  `2`), y compris le refus de quarantaine *fatal* qui sort en 2.

Le test qui fige cette garantie est `scripts/tests/test_prune_worktree_decision.py` : il vérifie
les décisions du module sur des fixtures **enregistrées** (les chemins, branches et numéros de
PR des worktrees de la ferme décrite dans l'en-tête de l'organe), et il vérifie que le module ne
parle à personne — ni réseau, ni horloge, ni système de fichiers, ni journal — sur l'arbre
syntaxique du module.

---

## La suite de la tranche T7

La cible T7 reste due pour le reste de `scripts/ci/prune_merged_worktrees.py` : le fichier
porte encore des fonctions longues, et `diagnose_worktree` (323 lignes) comme
`quarantine_worktree_modules` ont déjà été décomposées par d'autres tranches. Chaque tranche
suivante bait une fonction de plus de 400 lignes, dans l'ordre de grandeur décroissante.

Le plafond de taille du fichier est dans `scripts/ci/script_size_ceilings.json` : il ne fait que
**retrecir**. Le module extrait porte son propre plafond, pour que la décision puisse grossir
sans faire grossir l'organe.