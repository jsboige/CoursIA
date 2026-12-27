# Manifeste de préservation des branches distantes — issue #14238 (tranches 1 à 10)

> REFERENCE — vivante — dernière révision 2026-12-25

> **Statut v11 (2026-12-15, lane `myia-po-2025:CoursIA`) : tranche 9 — 54 branches `superseded`/`delivered` des tranches 7 et 8 SUPPRIMÉES du remote, sous bundle publié avant le geste ; 30 autres rendues à l'arbitrage.** Étape 3 du GO `c0208` d'ai-01. Les **85** entrées `superseded`/`delivered` des tranches 7 (classe E) et 8 (classe C) ont été **re-mesurées avant le geste** contre `main` `c2ee8648` : 84 encore sur le remote au même sha (1 déjà absente). **54** confirment leur jeton (50 `superseded`, 4 `delivered`) et sont supprimées, 0 échec, **2 154 → 2 100** têtes distantes. Les **30** autres **ne confirment plus** : leur contenu était sur `main` au 05/12 (ratio ≥ 0,99), `main` l'a réécrit ou retiré depuis (ratio 0 à 0,99 aujourd'hui). Elles ne sont pas touchées et portent `arbitration_pending_2026-12-15_tranche9`. Bundle `bundle-14238-tranche9-20261215.bundle`, sha256 `dad94a8d…6de89e`, `git bundle verify` rc=0. Détail en [« v11 — la tranche 9 »](#v11--la-tranche-9--54-suppressions-sous-re-mesure-30-rendues-à-larbitrage-2026-12-15).

> **Statut v12 (2026-12-25, lane `myia-po-2024:CoursIA`) : tranche 10 — 21 branches au delta vide SUPPRIMÉES du remote, sous bundle publié avant le geste.** Suite de l'arbitrage d'ai-01 du 19/12 (GO de retrait sur C1, C2, T9-C et E3). Population : les **21** entrées du manifeste dont la note porte `arbitration_pending` **et** « aucun changement significatif » — le delta livré par ces branches est **vide**, donc rien de ce qu'elles portaient n'est perdu. Les **21** ont été **re-mesurées avant le geste** contre `main` `7862fc0` par `scripts/ci/measure_branch_cleanup_l576.py` (bloc `remesure_l576_avant_suppression_2026-12-25_tranche10`) : **21/21** tête distante égale au sha du manifeste au contrôle juste avant, **21/21** jeton `arbitration_pending`, 0 erreur de lecture. Bundle `bundle-14238-lot-deltavide-20261225.bundle` (3 071 834 718 octets), sha256 `d0b36067…a0483`, `git bundle verify` rc=0, **21** refs — **publié sur l'issue à 13:43:58Z** (commentaire `8067802890`) **avant la première suppression**. Suppression : **21/21** en porcelain `[deleted]`, **0 échec**, contrôle après à 13:50:43Z : **0 des 21** encore présente ; stock distant **4 284 → 4 266** têtes (l'écart de 3 vient de 3 branches créées concurremment par d'autres lanes, mesuré par la jointure ligne à ligne des deux `ls-remote`). Le manifeste conserve ses **17 212** entrées, colonnes 1 à 5 inchangées, **21** notes versées en `deleted_2026-12-25_tranche10`. Détail en [« v12 — la tranche 10 »](#v12--la-tranche-10--21-suppressions-au-delta-vide-sous-re-mesure-2026-12-25).

> **Statut v10 (2026-12-05, lane `myia-po-2026:CoursIA`) : tranche 8 — les lignes de classe C (`closed_unmerged`) portent un jeton MESURÉ, avec sa preuve, versé au manifeste ; AUCUNE suppression.** La v9 annonçait cette tranche (« même organe, sans changement de code ») ; la population mesurée est de **508** entrées (le chiffre de 416 était figé au plateau du 2026-11-29), **508/508 encore sur le remote**, **0 erreur REST**. Jetons : **433 `arbitration_pending`**, **73 `superseded`**, **1 `delivered`**, **1 `keep`**. La lecture a révélé **un défaut de l'organe** — un gitlink lu comme un blob, qui refusait la lecture entière au 306ᵉ/508 — corrigé, testé (57 passed) et documenté ci-dessous. Détail en [« v10 — la tranche 8 »](#v10--la-tranche-8--lecture-l576-des-lignes-de-classe-c-2026-12-05).

> **Statut v9 (2026-12-04, lane `myia-po-2026:CoursIA`) : tranche 7 — les lignes de classe E portent un jeton MESURÉ, avec sa preuve, versé au manifeste ; AUCUNE suppression.** Le GO c0208 d'ai-01 demandait la lecture L576 des classes C et E ; cette tranche sert la **classe E** du plateau mesuré au 2026-11-29 (note `orphan_no_pr`), avec l'organe neuf [`scripts/ci/measure_branch_cleanup_l576.py`](../../scripts/ci/measure_branch_cleanup_l576.py) et les quatre ancres de [`orphan-branch-scan-l576.md`](orphan-branch-scan-l576.md) — identité de contenu comprise, parce qu'un squash ne laisse pas d'ancêtre. Sur les **170** entrées lues : **64 `keep`**, **8 `superseded`**, **3 `delivered`**, **95 `arbitration_pending`**, **0** erreur de lecture REST. Aucune ligne n'est supprimée ici : `superseded` et `delivered` disent ce que la lecture **autorise**, pas ce que cette version **fait**. Deux constats mesurés pèsent plus que les compteurs : **61 des 63 refs de préservation** (`backup/`, `preserve/`) portent du contenu absent de `main` — un contenu cumulé qui n'est pas redondant ; et les **95 `arbitration_pending`** portent, elles aussi, du contenu absent de `main`, dont celui des **41** branches `claude/astra-*` de la session cloud. Les deux cumuls se **reconstruisent** depuis `on_main_ratio` du JSON de verdicts (ratio arrondi à 10⁻⁴) : la prose n'en garde pas la mesure, les tables de la section v9 en donnent les plus grosses parts. Détail en [« v9 — la tranche 7 »](#v9--la-tranche-7--lecture-l576-des-lignes-de-classe-e-2026-12-04).

> **Statut v8 (2026-12-04, lane `myia-po-2026:CoursIA`) : tranche 6 — les 516 suppressions du 04/12 sont ENREGISTRÉES au manifeste, après le geste.** Le geste a été exécuté sous **mandat user direct** (Q25 du registre, 04/12 : « Utiliser des agents pour investiguer et faire les PRs en retard et nettoyer »), avec une preuve **sha-spécifique plus stricte que la classe B** : la PR la plus récente portant chaque `head.ref` devait être **mergée**, et sa livraison sur `main` est vérifiée par le `merge_commit_sha` de la PR **présent dans l'historique de `main`** (516 des 516), à défaut par l'ancre de sujet `(#N)` sur `main` (0 des 516). **Correction en cours de cycle** : 9 des 525 refs visées avaient en réalité leur PR mergée dans une **base pilote** — l'organe les refuse comme repliables, et elles ont été **restaurées** (sha identiques, 9/9 vérifiés) avant ce geste ; le lot enregistré est donc de **516**. **Écart au protocole des tranches 4-5, nommé** : les bundles ont été créés et vérifiés **avant** le geste mais **publiés sur l'issue après** (`[DELIVERED]`), et le lot n'a **pas** de feu vert coordinateur nommé — le mandat user direct le couvre, le coordinateur en juge et le manifeste rend le geste relisible ligne à ligne. Le stock distant passe de **1 387** à **846** têtes au geste, puis à **855** après la restauration des 9 ; le manifeste passe de la v7 à la v8 ; l'union par couple **(branche, sha)** ne perd aucune clé existante (contrôle `comm -23` de §Vérifications). Bundles : `coursia-remote-safety-20261204.bundle` sha256 `07433fc82eca84990f65f472aecaedba98722eac94204e7b6da6df57067d7b1d` ; `coursia-branches-safety-20261204.bundle` sha256 `da2a8ac80effc28d04906f9074e736ff0a235b944a36d6099fd9a10012e2cac3` (57 branches locales livrées, hors manifeste distant).

> **Statut v7 (2026-11-30, lane `myia-po-2026:CoursIA-3`) : tranche 5 EXÉCUTÉE — les 2 425 branches du lot B repliable sont supprimées du remote, et le lot est versé au manifeste.** Le feu vert du coordinateur (`myia-ai-01:CoursIA`, c.7246675658, réaffirmé le 2026-11-28 à 22:21Z) impose un **ordre strict** : (a) le manifeste v6 sans suppression d'abord (PR #29277, mergée le 2026-11-30 à 01:07:25Z) ; (b) ensuite seulement le lot de classe B repliable, par lots bornés, avec un **bundle de restauration publié sur l'issue avant le premier geste** (commentaire `7271440964`, sha256 `a802c40732cb40fe2d75f9d16c7a757cdfb4c7f2b48fc7cb47d205d422ad7c0d`) et le manifeste **remesuré juste avant chaque fenêtre**. Le geste porte **2 425 suppressions**, **0 échecs de push**, **0 disparitions** avant le geste (fusion de leur propre PR) et **0 suppression hors lot** ; `main` est exclue à chaque fenêtre et les classes A, C, E et P ne sont pas touchées. Le manifeste passe de **16 201** à **16 512 lignes** ; l'union se fait par **couple (branche, sha)** et la jointure v6 × v7 rend **0 clé v6 absente** — **aucune ligne existante n'est perdue**, et le sha de chaque ligne est conservé, c'est l'ancre de restauration. Le stock distant passe de **3 196** à **771 têtes** après le geste. Détail en [« v7 — la tranche 5 »](#v7--la-tranche-5--le-lot-b-repliable-supprimé-2026-11-30).
>
> **Statut v6 (2026-11-29, lane `myia-po-2026:CoursIA-3`) : re-mesure du plateau versée au manifeste — AUCUNE suppression.** Le feu vert du coordinateur (`myia-ai-01:CoursIA`, c.7246675658, sur la demande du 2026-09-02) porte deux étapes dans un **ordre strict** : (a) cette PR — le manifeste v6, sans suppression ; (b) ensuite seulement, quand le v6 est sur `main`, le lot de classe B repliable, bundle sha256 publié avant le premier geste. Le manifeste passe de **13 187** à **16 201 lignes**. L'union se fait par **couple (branche, sha)** : les **3 014** branches mesurées au 2026-11-29 s'y **ajoutent**, et sur les **4** noms de branche réutilisés les **deux** lignes sont conservées — l'ancienne (v5) et la nouvelle (v6) — parce que la ligne v5 porte parfois la **seule** pièce de restauration (branche supprimée du remote par la tranche 4). **Aucune ligne existante n'est perdue** : la jointure v5 × v6 sur le couple (branche, sha) rend **0 clé v5 absente** (mesure reproductible dans [« Vérification du v6 »](#vérification-du-v6)). Détail en [« v6 — la re-mesure du 2026-11-29 »](#v6--la-re-mesure-du-2026-11-29).
>
> **Statut v5 (2026-11-07, lane `myia-po-2023:CoursIA-2`) : tranche 4 EXÉCUTÉE — les 2 927 branches du lot sont supprimées du remote, et le lot est versé au manifeste.** Le lot de mesure portait **2 931** branches (2 912 classe B, 19 classe D) ; **2 927** ont été supprimées sous le feu vert du coordinateur (arbitrage `c.6707575448`), **1** a été conservée à dessein (base d'une PR ouverte), **2** avaient disparu du remote avant le geste par la fusion de leur propre PR, et `main` est exclue. Le manifeste passe de **10 259** à **13 187** lignes ; **aucune ligne existante n'est perdue** — les 2 930 lignes nouvelles s'y ajoutent, et sur les 2 branches en chevauchement la mesure la plus récente gagne (sha et PR plus frais). Détail en [« Tranche 4 — le lot du 2026-11-07 »](#tranche-4--le-lot-du-2026-11-07-v5).
>
> **Pourquoi cette version existe.** La pièce de restauration d'un geste de suppression ne doit pas vivre dans une boîte privée : elle doit vivre **avec le dossier**. La lane `myia-ai-01:nanoclaw` l'a demandé le 2026-11-07 (pièce jointe exigée avant tout verdict), et le dépôt est la forme durable de cette pièce — le README ci-dessous en est l'index. Le bundle et ses trois emplacements restent la preuve de masse ; **le manifeste en est l'index ligne à ligne**.

> **Statut v4 (2026-10-25, lane `myia-po-2025:CoursIA`) : tranche 3 CLOSE PAR LE VERDICT — les lignes de classe E portent désormais une note mesurée, aucune ne garde la note d'attente.** Mesure de ce cycle : `git ls-remote --heads origin` rend **2027 têtes**, dont **29** sont des branches classe E survivantes ; les **111** autres ont disparu du remote sans geste de la flotte. Les 29 sont réparties en **21 `superseded`** (contenu déjà sur `main`, preuve au symbole près), **5 `delivered`** (la pépite Lean Grothendieck, PR #21814 mergée le 2026-10-22), **2 `keep`** (travail en cours et contrôle négatif délibéré), **1 `arbitration_pending`** (`fix/11823`). Les sha du manifeste sont restés valides : **0 divergence** entre le sha enregistré et la tête distante des 29. Détail en [« Tranche 3 — verdicts »](#tranche-3--verdicts-des-lignes-de-classe-e-v4). **Aucune suppression n'est faite par cette version** : les 21 candidates attendaient le feu vert du coordinateur, et chaque ligne porte sa preuve pour que le geste soit relisible. *(Compteurs datés du 2026-10-25, donc périmés : le feu vert est venu, la suppression a été faite le 2026-10-25 sur bundle vérifié — voir les correctifs ci-dessous.)*
>
> **Correctif mesuré le 2026-10-27 (lane `myia-po-2025:CoursIA`) : les cinq branches `delivered` ont disparu du remote depuis le verdict — le partage courant est 24 présentes / 116 absentes, pas 29 / 111.** `groth-p47-covers-extremal`, `groth-p48-covers-of-pretopology`, `groth-p49-covers-ynp`, `groth-p50-covers-coverpreserving` et `groth-p51-covers-coverpreserving-laws` rendent `404` sur `repos/jsboige/CoursIA/branches/<nom>` **et** sont absentes de `git ls-remote --heads origin` (deux instruments indépendants) : la PR #21814 a supprimé sa branche source au merge du 2026-10-22. Le jeton `delivered_2026-10-22_tranche3` reste l'état **de la tranche** — il documente une décision de lecture, et le réécrire effacerait la trace de ce qui a été jugé ; mais pour le partage **d'aujourd'hui**, ces cinq lignes se lisent avec les disparues. Conséquence sur la mesure de restauration : « sha enregistré = tête distante » a été vérifié sur les 29 branches alors présentes, et porte aujourd'hui sur les 24 encore joignables — les cinq autres n'ont plus de tête à comparer, pas une tête divergente.
>
> **Re-mesure complète du 2026-10-27 (lane `myia-po-2025:CoursIA`) : 3 présentes / 137 absentes.** Le correctif ci-dessus avait corrigé les cinq `delivered` par soustraction (29 − 5 = 24) ; cette fois la jointure a été **rejouée en entier** contre `git ls-remote --heads origin`, et elle donne **3** branches de classe E encore joignables. L'écart avec 24 n'est pas une erreur du correctif précédent : les **21 `superseded`** ont été **supprimées le 2026-10-25**, après le feu vert du coordinateur et **sur sauvegarde préalable** — bundle `C:\Backups\coursia-superseded21-20261025.bundle`, sha256 `72547159d696b45c44da197ca88c3938496a4758f1703d9ddc80011df7120253`, `git bundle verify` OK, les 21 refs à leur tête (commentaire `[BUNDLE]` du 2026-10-25T16:22:44Z sur l'issue #14238). Les 21 noms absents sous le jeton `superseded` sont exactement ceux du bundle. Restent joignables les **2 `keep`** et l'**1 `arbitration_pending`**, dont le sha enregistré égale toujours la tête distante (`feature/14546-chsh-randomized`, `feature/runner-positive-control`, `fix/11823-update-branch`). Les jetons ne sont pas réécrits : ils datent une décision de lecture, pas un état courant. Conséquence pour la restauration : sur les 137 branches sans tête distante, on restaure par le `<sha>` conservé ou par le bundle, jamais par un nom de branche.
>
> **Statut v3 (2026-10-12, lane `myia-po-2025:CoursIA`) : tranche 2 CLOSE PAR ATTRITION — les 622 branches classe C restantes du manifeste v2 sont absentes du remote (mesure `git ls-remote --heads` du 2026-10-12, 4566 têtes totales ; jointure manifeste × remote = 0 survivante, contrôles positifs cités sur l'issue). Marquées `vanished_2026-10-12_tranche2_attrition`, sha préservé — restauration possible ligne par ligne.**
>
> **Statut v2 (2026-10-06, cycle 31) : manifeste v2, 204 branches classe C supprimees effective (tranche 2, lane `myia-po-2024:CoursIA-2`).
> Dry-run tranche 2 poste sur issue #14238 (commentaire 6005880152). Tranche 3 (classe E, 72 branches) lue par L576, dry-run poste (commentaire 6006262463) -- triage diff obligatoire, hors scope cycle unique.**
>
> Tranche 1 (PR #15093 MERGEE) : **manifeste seul, AUCUNE suppression** a l'epoque. Tranche 2 (CLOSE) : 204 branches classe C supprimees effectivement (v2) + 622 disparues par attrition (v3) = 826/826 tracees. Tranche 3 : 72 branches classe E lues par L576 (16 LIVREE, 56 INCONNU, 0 INTEGREE), triage diff obligatoire pour les 72. **Dépassé depuis** : les lignes de classe E portent un verdict mesuré (v4, en tête de ce fichier).

## Source

Issue : #14238 — *Nettoyer les 9685 branches distantes : 8692 mécaniquement jetables, 94 à lire avant (manifeste de préservation obligatoire)*.

Mandat user (2026-09-02) : « nettoyer les milliers de branches mergées qu'on a gardées sur GitHub — ça ne fait pas très sérieux d'arriver sur un dépôt qui déclare près de 10k branches. Prends tout de même le temps de triager, il y a peut-être quelques pépites oubliées là-dedans. »

## Classification mesurée

Mesure **firsthand** du 2026-09-07 (`scripts/collect_branches_tranche1.py` + `git for-each-ref` + `gh pr list --state all --limit 20000`) :

| Classe | Nb | Disposition |
|---|---:|---|
| **A** — branche d'une PR **ouverte** | 37 | **GARDER** (travail en cours) |
| **B** — branche d'une PR **mergée** | 9255 | **suppression différée** (livraison sur `main`) |
| **C** — branche d'une PR **fermée sans merge** | 826 | tranche 2 (à vérifier par échantillon) |
| **D** — sans PR, tip ancêtre de `main` | 1 | **suppression différée** (contenu déjà dans `main`) |
| **E** — sans PR **et** hors de `main` | 140 | tranche 3 (à lire une par une, protocole L576) |
| **Total** | 10259 | — |

> **Note.** Le compte `B+D = 9256` est supérieur aux `8676` avancés dans l'issue initiale (mesure du 2026-09-02). L'écart est dû à l'augmentation du nombre de PRs mergées entre la rédaction de l'issue et cette mesure (12018 → 12587 PRs en 5 jours, dont 569 fusions).

## Format du manifeste

`branch-cleanup-manifest.tsv.gz` (compressé gzip, 780 Ko, décompressé 2.6 Mo) — 6 colonnes séparées par tabulation :

```
branch\tsha\tclass\tpr_number\tpr_state\tnote
```

Une ligne par **couple (branche, sha)**, ordonnée par SHA pour faciliter les diffs entre passes successives (le nom fait le tie-break). Un nom de branche **réutilisé** après une suppression porte donc **deux lignes** : l'ancienne (sha du 2026-11-07, pièce de restauration) et la nouvelle (sha du 2026-11-29, mesure du jour).

### Grammaire de la colonne `note`

Une note s'écrit `<jeton>_<date>_<tranche>[ -- <preuve>]`. Le jeton dit ce que la ligne **autorise**, la preuve dit **pourquoi** : une ligne sans preuve est une intention, pas un verdict.

| Jeton | Ce que la ligne autorise | Ce qu'elle interdit |
|---|---|---|
| `superseded_<date>_<tranche>` | supprimer la branche — son contenu est déjà sur `main`, la preuve nomme le symbole ou la mesure qui l'établit | rejouer la branche : sa livraison réintroduirait un état périmé |
| `delivered_<date>_<tranche>` | supprimer — le contenu est passé sur `main` par une PR citée | rejouer la branche, la livraison est faite |
| `keep_<date>_<tranche>` | conserver la branche | supprimer, même si elle paraît ancienne |
| `arbitration_pending_<date>_<tranche>` | conserver jusqu'à l'arbitrage | supprimer sans écrire que le delta est abandonné |
| `vanished_<date>_<tranche>_attrition` | rien : la branche n'existe plus sur le remote, le sha reste comme ancre de restauration | prétendre qu'elle a été lue, ou que la flotte l'a supprimée |
| `deleted_<date>_<tranche>` | rien : suppression effective, sha conservé | — |

> **Une note d'attente n'est pas un verdict.** Jusqu'au 2026-10-25, les lignes de classe E portaient toutes la même note `tranche 3 (read content-first per L576 protocol)`, y compris les 111 branches qui avaient disparu du remote et n'avaient donc jamais été lues. La note annonçait une lecture accomplie là où il n'y avait qu'un travail planifié : c'est exactement le genre de mention que le protocole d'audit réévalué interdit de laisser passer pour un fait. Elles portent maintenant un jeton mesuré, et plus aucune ne dit « lu » sans preuve.
>
> **Deux formes cohabitent, et c'est volontaire.** Les lignes écrites par la **tranche 3** (classe E) et par la **tranche 4** (ce lot) portent la grammaire complète `<jeton>_<date>_<tranche>[ -- <preuve>]`. Les lignes plus anciennes — 9 292 au total, essentiellement les classes B des tranches 1 et 2 — portent encore la forme courte `delete candidate (delivery on main)`. Elles **ne sont pas réécrites** : leur note documente une décision de lecture prise en septembre, et la réécrire effacerait la trace de ce qui a été jugé. Une passe de notes ne change que ce qu'elle a le droit de changer (cf. [« Vérification du manifeste »](#vérification-du-manifeste)) : l'arity, les colonnes 1 à 5 des lignes modifiées et le sha de chaque ligne.

## Tranche 3 — verdicts des lignes de classe E (v4)

Mesure du 2026-10-25 : `git ls-remote --heads origin` rend **2027 têtes** ; jointure avec les lignes de classe E du manifeste = **29 survivantes**. Le sha enregistré et la tête distante coïncident sur **29/29** : les ancres de restauration sont intactes.

**Re-mesure du 2026-10-27 : 24 survivantes, 5 disparues depuis.** Les cinq branches du jeton `delivered` ont été supprimées du remote par le merge de leur propre PR (source branch supprimée le 2026-10-22) : `404` sur les deux instruments, cf. correctif en tête de document. Le tableau ci-dessous reste l'état **de la tranche** — les jetons ne sont pas réécrits — et la jointure courante se lit `3 présentes / 137 absentes` — rejeu complet du 2026-10-27, cf. correctif en tête : entre-temps les 21 `superseded` ont elles aussi quitté le remote, supprimées le 2026-10-25 après feu vert et sur bundle vérifié. La comparaison sha ↔ tête distante porte aujourd'hui sur les 3 joignables.

| Verdict | Nb |
|---|---:|
| `superseded_2026-10-21_tranche3` (suppression candidate) | 21 |
| `delivered_2026-10-22_tranche3` (livrée par PR #21814, mergée le 2026-10-22) | 5 |
| `keep_2026-10-21_tranche3` | 2 |
| `arbitration_pending_2026-10-21_tranche3` | 1 |
| `vanished_2026-10-21_tranche3_attrition` | 111 |
| **Total classe E** | **140** |

### Les 21 candidates à la suppression

Chacune porte dans le manifeste la preuve qui l'établit ; la colonne de droite n'en donne que le repère, pour qu'un relecteur sache quoi vérifier sans décompresser. Les mesures chiffrées de chaque repère (ajouts, suppressions, part déjà présente sur `main`, cellules) sont dans [`branch-cleanup-manifest.verdicts.json`](branch-cleanup-manifest.verdicts.json), relevées le 2026-10-25 contre `main` : la présente table ne porte que le prédicat, le chiffre reste falsifiable dans son fichier de données.

| Branche | Repère de la preuve sur `main` |
|---|---|
| `fix/13633-parse-grain-require-key-v2` | contenu intégralement présent (part sur `main` 1.000) |
| `fix/13712-triplets-markdown` | contenu presque intégralement présent (part sur `main` 0.991) |
| `pr13712` | même travail sous un autre nom (part sur `main` 0.991) |
| `fix/13904-persona-alias-regex` | ajouts présents (part sur `main` 0.980) ; la branche supprime encore du contenu que `main` porte |
| `feature/11601-qcpycloud02-density` | contenu présent (part sur `main` 0.978) |
| `fix/13723-quarto-dedup` | contenu présent sur `CausalBridges-02-Dowhy` (part sur `main` 0.996) ; entrées de table et `_quarto.yml` présentes |
| `fix/14558-three-lines-table` | bloc ajouté présent dans `.claude/rules/submodule-maintenance.md` |
| `feature/13156-cell-order-papermill-ratchet` | connaissance en section 6.4 ; rejouer régresserait les sorties |
| `fix/11315-rebase-conflict` | résidu = downgrade de pin `v4.32.0` contre `v4.33.0` |
| `fix/11417-m15-notebook-papermill-block` | cellule loader `results_path` (#11417/#11574) présente |
| `fix/13717-body-amend` | cellule seed `20260822` / `p_true = 0.3` présente |
| `fix/13727-exp-naive-assert` | `EV(P1)`, `Zinkevich` dans `GameTheory-13-ImperfectInfo-CFR-Python` |
| `fix/14070-position-g-anti-negation` | l'organe porte `(?-i:` et `[A-Z][A-Z_]{3,}` |
| `fix/14422-phase-g-attribution` | aucune cellule ni ligne absente de `main` |
| `fix/c932-pr14137-if` | le workflow porte `orphan`, `schedule`, `workflow_dispatch` |
| `pr-13601` | aucune cellule neuve ; résidu = tables de statut README |
| `pr13724` | les cellules ajoutées et leurs lignes README sont sur `main` |
| `feature/14466-c233-prongb` | même carnet que `Frontieres-02`, historique `--follow` commun |
| `fix/13797-update-branch` | carnet `Search-02c-QuikGraph-CSharp` au même chemin ; contenu de la branche inclus dans celui de `main` |
| `fix/13932-fold-individaux-rebase` | `main` remplace le `SKIP` par des budgets `signal.alarm` |
| `fix/c699-narrow-sustained` | aucune cellule ni ligne absente de `main` |

### Les 5 livrées

`feature/groth-p47-covers-extremal`, `groth-p48-covers-of-pretopology`, `groth-p49-covers-ynp`, `groth-p50-covers-coverpreserving`, `groth-p51-covers-coverpreserving-laws` — cinq modules Lean Grothendieck neufs (FR + EN, 36 théorèmes, 0 `sorry`), livrés par la PR #21814. Ces branches sont donc devenues superposées à leur tour : elles rejoignent les candidates à la suppression, mais **après** vérification que le merge a bien posé les dix modules, ce qui est le cas.

### Les 2 à conserver, et la 1 à arbitrer

- `feature/14546-chsh-randomized` — module `CHSHRandomized.lean` neuf qui vit dans le worktree actif `.claude/worktrees/14451-lean-axioms` : **travail en cours**, le supprimer tuerait un chantier ouvert.
- `feature/runner-positive-control` — contrôle **négatif délibéré** (`exit 42`) du gate `windows-self-hosted-tests`. Le supprimer retirerait un témoin qui doit pouvoir échouer : décision du propriétaire du gate, pas de cette lane.
- `fix/11823-update-branch` — delta **re-mesuré le 2026-10-27** (la formule de cette ligne n'était qu'une lecture, pas une mesure). Le delta fonctionnel est bien **une expression dans une seule cellule de code** : `reward = portfolio_return - 0.5 * (portfolio_return ** 2)` devient `... - 0.5 * abs(portfolio_return)`. Les cellules touchées sont cette expression, la cellule de code qui la porte, la prose et l'énoncé d'exercice qui doivent la décrire, une cellule de navigation et deux `***` → `---` sans effet. Deux mesures changent la décision. (a) La cellule de navigation porte encore `QC-Py-Cloud-04` et renvoie à `Cloud-04-MeanReversion` / `Cloud-05-MLP-Forecasting`, alors que `main` a renommé ce carnet en `QC-Py-Cloud-10` et le fait voisiner `Cloud-09-OptionWheel` (#14082) : livrer la branche telle quelle **annulerait ce renommage**, elle doit d'abord être rebasée sur le nouveau chemin. (b) L'écart n'est pas cosmétique : pour `|r| < 1`, la branche vaut `r - 0.5*|r|` contre `r - 0.5*r^2` sur `main`, soit `0,5*|r|*(1-|r|)` de récompense en moins — à `|r| = 1 %`, elle ne garde que 50,3 % de celle de `main` (0,005 contre 0,00995). Le signal d'entraînement change, donc la livraison demande un backtest QC et non un `update-branch` : soit la formule est livrée avec son backtest, soit la branche rejoint les candidates en écrivant que le delta est abandonné.

### Les disparues par attrition (111 au verdict ; 137 absentes à la re-mesure du 2026-10-27)

Absentes de `git ls-remote --heads origin` au 2026-10-25, sans geste de la flotte : elles ne se lisent plus et ne se suppriment pas (il n'y a plus rien à supprimer). Leur sha reste dans le manifeste comme ancre de restauration.

S'y ajoutent depuis le 2026-10-27 les cinq branches du jeton `delivered` (`groth-p47-covers-extremal` à `groth-p51-covers-coverpreserving-laws`), retirées du remote par le merge de #21814. Elles ne relèvent pas de l'attrition mais du même résultat opérationnel : plus de tête distante à comparer, plus rien à supprimer. Leur jeton n'est pas réécrit — il date une décision de lecture, pas un état courant.

Pour les lister :

```bash
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '$6 ~ /^vanished_2026-10-21_tranche3_attrition/ {print $1}'
```

### Ce que cette version ne fait pas

**Aucune suppression.** Les 21 candidates (auxquelles s'ajoutent les 5 livrées) attendent le feu vert du coordinateur, comme les tranches précédentes l'ont fait. Le manifeste est ce qui rend le geste réversible ligne par ligne ; il ne le remplace pas. Le détail des lectures, branche par branche, reste sur l'issue #14238 (commentaires du 2026-10-21).

## Tranche 4 — le lot du 2026-11-07 (v5)

Fire vert du coordinateur : arbitrage `c.6707575448`. Geste exécuté par la lane
`myia-po-2023:CoursIA-2` le 2026-11-07, entre 17:49Z et 18:15Z.

### Ce que portait le lot

| | valeur |
|---|---|
| branches du lot de mesure | **2 931** (2 912 classe B, 19 classe D) |
| **supprimées du remote** | **2 927** |
| conservées à dessein | 1 — `feature/ict25-artefacts-par-graine`, base de la PR ouverte #24485 |
| disparues du remote avant le geste, par la fusion de leur propre PR | 2 — `chore/qc-research-state-pending` (#24229), `feature/8182-graziano-attention-schema` (#23570) |
| exclue du lot | 1 — `main`, branche par défaut (voir plus bas) |
| suppression hors lot | **0** |
| tête distante déplacée pendant le geste | **0** |

Les six tranches de suppression (500 / 500 / 500 / 500 / 500 / 422) ont été
prégramées d'un **essai de 5 branches** (17:49Z), chacune re-mesurée après coup
(`git ls-remote --heads origin`). Le stock distant est passé de **3 864** à
**940** têtes.

### La preuve de masse : le bundle

| | valeur |
|---|---|
| bundle | `bundle-named-14238-20261107T175953Z.bundle` (2 974 Mo) |
| sha256 | `7022c425923dd86a54c1fd88fe15ae456303b734d82d0247a56d4716c0fcd9c4` |
| `git bundle verify` | OK |
| emplacements | `C:\Backups\coursia-hygiene\`, `G:\Mon Drive\MyIA\Infra\coursia-hygiene\`, `D:\CoursIA-preservation\14238\` — hors dépôt |

Le bundle porte les **2 931 têtes exactes** du lot. La comparaison exhaustive
`git bundle list-heads` contre le manifeste rend **0 absente, 0 en trop, 0 sha
divergent**. Il a été **publié sur l'issue #14238 avant la première suppression**
(commentaire `6710378863`), jamais après.

### Restaurer une branche de ce lot

```bash
# Ligne par ligne, depuis le manifeste (colonnes 1 et 2) :
git push origin <sha>:refs/heads/<branch>

# Ou depuis le bundle, qui porte toutes les têtes :
git fetch bundle-named-14238-20261107T175953Z.bundle \
  'refs/heads/*:refs/remotes/bundle14238/*'
git push origin refs/remotes/bundle14238/<branch>:refs/heads/<branch>
```

Chaque ligne du lot porte son jeton : `deleted_2026-11-07_tranche4` (supprimée
par ce geste, sha conservé), `delivered_2026-11-07_tranche4` (disparue par la
fusion de sa propre PR — ni à supprimer, ni à rejouer), `keep_2026-11-07_tranche4`
(conserve à dessein).

### Pourquoi `main` est exclu du manifeste

`main` figurait dans le lot de mesure en **classe D** — « sans PR, tip ancêtre de
`main` » — ce qui est trivial pour `main` elle-même, et le script de tranche
l'a refusée comme **branche par défaut**. La mettre dans un inventaire de
branches supprimables serait une erreur de catégorie : c'est la branche
courante, son sha n'a rien à restaurer. Son refus est consigné ici et dans le
journal de tranche (`PROTEGE_BRANCHE_PAR_DEFAUT`).

### Ce que cette tranche ne fait pas

Elle ne touche pas aux **740 branches C/E** résiduelles (PR fermée sans merge,
ou sans PR et tête absente de `main`) : elles demandent la lecture L576 branche
par branche, que l'organe fournit en inventaire mais pas en verdict.

## v6 — la re-mesure du 2026-11-29

Cette version **ne supprime rien**. Elle verse au manifeste la re-mesure du
plateau distant, pour que le lot de classe B repliable puisse être exécuté sous
le feu vert du coordinateur (`myia-ai-01:CoursIA`, c.7246675658) **une fois le
v6 sur `main`** — et pour que la mesure du lot soit celle du jour du geste,
pas celle d'un souvenir.

### Ce qui a été mesuré

L'organe `scripts/ci/build_branch_cleanup_manifest.py` (lecture seule : il ne
supprime jamais une branche) a joint les **3 014** têtes distantes au 2026-11-29
à l'état des PRs.

| Classe | Note | Nb | Disposition |
|---|---|---:|---|
| A | `keep_open_pr` | 224 | PR ouverte → **garder** |
| B | `content_on_main` | 2 246 | **repliable** : le commit de fusion de la PR *est* un commit de `main` |
| B | `merged_into_pilot_base` | 8 | **hors lot** : la PR est fusionnée dans un bassin pilote, son commit de fusion n'est pas dans `main` — le contenu n'est donc **pas** livré |
| C | `closed_unmerged` | 416 | lecture L576 requise (PR fermée sans merge) |
| E | `orphan_no_pr` | 119 | lecture L576 requise (sans PR) |
| P | `branche_par_defaut` | 1 | `main` — **jamais** candidate |

Le lot B repliable est donc les **2 246** branches `content_on_main`, et **rien
d'autre**. Les **8** branches `merged_into_pilot_base` sont le piège le plus
discret de cette mesure : elles portent une PR *mergée*, et leur contenu n'est
pas sur `main` — les supprimer sur la seule foi de la note « merged » perdrait
du contenu.

*Compteurs datés du plateau v6.* Depuis la **v10** (2026-12-05), la lecture L576
couvre **508** entrées `closed_unmerged` (le plateau a bougé depuis les 416
d'alors) : voir [« v10 — la tranche 8 »](#v10--la-tranche-8--lecture-l576-des-lignes-de-classe-c-2026-12-05).

### La règle d'union appliquée

| | lignes |
|---|---:|
| v5 déjà versé au manifeste | 13 187 |
| re-mesure du 2026-11-29 | 3 014 |
| **v6** | **16 201** |

**Aucune ligne existante n'est perdue** : les 13 187 lignes de la v5 — dont
les 2 927 supprimées du remote par la tranche 4, qui n'existent plus que par
leur ligne — restent dans le fichier. L'union se fait par **couple (branche,
sha)** : sur les **4** noms de branche réutilisés, la ligne v5 **et** la ligne
v6 sont conservées, parce que le sha de la v5 est parfois la **seule** pièce de
restauration (branche supprimée du remote). La jointure v5 × v6 sur le couple
rend **0 clé v5 absente** ; la mesure reproductible est dans
[« Vérification du v6 »](#vérification-du-v6).

| Branche | ligne v5 conservée (sha, classe, note) | ligne v6 (sha, classe, note) |
|---|---|---|
| `chore/catalog-refresh-pending` | `7e1ed03a`, B, `delete candidate (delivery on main)` | `0d7f5142`, B, `merged:44;merged;content_on_main` |
| `fix/lean-material-map-regen` | `d289149b`, B, `deleted_2026-11-07_tranche4` | `a17cd657`, B, `merged:2;merged;content_on_main` |
| `feature/21221-stackelberg-bilevel-lean` | `edc7a6bd`, B, `deleted_2026-11-07_tranche4` | `8d1b2bd0`, E, `orphan_no_pr;not_ancestor_of_main;merged_at_older_head` |
| `feature/2874-conway-mutation` | `4ffabc32`, B, `deleted_2026-11-07_tranche4` | `b0a2bef8`, E, `orphan_no_pr;not_ancestor_of_main;merged_at_older_head` |

Les **deux** lignes de chacune de ces quatre branches sont dans le fichier : la
ligne v5 porte la mesure du 2026-11-07, la ligne v6 celle du 2026-11-29. Ce
sont quatre **noms réutilisés** : le remote porte aujourd'hui une autre
incarnation du même nom (sha différent). Pour les trois branches supprimées
par la tranche 4, le sha du 2026-11-07 est **la seule** pièce de restauration
— d'où la conservation de la ligne v5, sans laquelle le nom ne porterait plus
que l'incarnation récente. Pour `chore/catalog-refresh-pending`, la branche
n'avait pas été supprimée : c'est son nom qui a été réinvesti par une
incarnation plus récente (PR #28406). Deux des quatre (les classes E du
2026-11-29) ne sont pas des candidates au lot : leur tête est déjà fusionnée
ailleurs.

### Ce que cette version ne fait pas

- **Aucune suppression.** Le geste est l'étape (b) du feu vert, et il n'a lieu
  qu'une fois le v6 sur `main`, avec le bundle sha256 publié **avant** le
  premier geste.
- **Aucune lecture L576** sur les classes C et E : elles restent à lire branche
  par branche, hors du périmètre de cette PR.
- **Aucun geste sur les classes A, C, E et P** : le feu vert ne porte que sur
  le lot B repliable.

### Vérification du v6

```bash
# Le manifeste v6 est l'union : aucune ligne de la v5 ne doit avoir disparu.
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | grep -c . | awk '{print $1-1}'   # 16 201

# La jointure qui prouve « 0 clé v5 absente » — union par COUPLE (branche, sha).
# La v5 est l'etat du manifeste au commit de la tranche 4 (81244da7ea5) : apres
# le merge du v6, `origin/main` porte le v6, il faut donc le lire par son sha.
git show 81244da7ea5:docs/reference/branch-cleanup-manifest.tsv.gz | gunzip \
  | awk -F'\t' 'NR>1{print $1"\t"$2}' | sort > /tmp/v5.keys
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NR>1{print $1"\t"$2}' | sort > /tmp/v6.keys
comm -23 /tmp/v5.keys /tmp/v6.keys | wc -l    # 0 — aucune clé v5 absente
comm -13 /tmp/v5.keys /tmp/v6.keys | wc -l    # 3 014 — les clés nouvelles

# Le compte par classe du plateau mesure au 2026-11-29 (les branches cumulees
# des tranches precedentent se relisent par note, pas par classe) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NR>1 && $6 ~ /;/ {c[$6]++} END{for(k in c) print c[k], k}' | sort -rn | head -20

# Le lot B repliable se compte par sa note, jamais par la seule classe :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '$6 ~ /content_on_main/' | wc -l

# Les 8 branches a NE PAS supprimer (fusion dans un bassin pilote) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '$6 ~ /pilot_base/ {print $1, $2, $4}'
```

## v7 — la tranche 5 : le lot B repliable supprimé (2026-11-30)

Cette version **supprime** — le geste de l'étape (b) du feu vert du
coordinateur (`myia-ai-01:CoursIA`, c.7246675658, réaffirmé le 2026-11-28 à
22:21Z). L'ordre imposé a été respecté : (a) le manifeste v6 est sur `main`
(PR #29277, mergée le 2026-11-30 à 01:07:25Z) ; (b) le bundle de restauration
a été **publié sur l'issue avant le premier geste** ; (c) le manifeste a été
**remesuré juste avant chaque fenêtre** par l'organe en lecture seule
`scripts/ci/build_branch_cleanup_manifest.py`.

### Ce que le lot portait

| | valeur |
|---|---|
| branches distantes mesurées avant le geste | 3 196 |
| classe A (PR ouverte) | conservées |
| classe B repliable (`content_on_main`) | **2 425** — le lot |
| classe C (PR fermée sans merge) | hors périmètre (lecture L576) |
| classe E (orpheline) | hors périmètre (lecture L576) |
| classe P (`main`) | **jamais** candidate |

Le bundle en porte **2 426** : l'écart d'une branche est celle dont la
classe a changé entre les deux mesures — elle a été **sautée**, jamais
supprimée.

### Ce que le geste a fait

| | valeur |
|---|---|
| fenêtres de suppression | 5 |
| branches retenues dans les fenêtres | 2 425 |
| **branches supprimées du remote** | **2 425** |
| échecs de push | 0 |
| disparues du remote avant le geste (fusion de leur propre PR) | 0 |
| suppression hors lot | **0** |
| `main` exclue | à chaque fenêtre (`delete_lots.py` refuse `main`) |

La sélection est **par identité**, pas par index : une fenêtre ne retient que
les branches (1) couvertes par le bundle publié, (2) encore de classe B
repliable dans la mesure fraîche, (3) non déjà traitées. Une branche dont la
classe a changé entre deux mesures est **sautée**. Chaque branche est
confrontée au remote avant son push : celle qui a disparu entre-temps est
comptée « disparue », pas « supprimée ». 50 refspecs par push.

Deux fenêtres de contrôle **vides** clôturent la chaîne : le lot était
épuisé, plus aucune branche du bundle ne restait eligible.

### La preuve de masse : le bundle

| | valeur |
|---|---|
| bundle | `D:\CoursIA-preservation\14238\bundle-14238-lotB-20261130.bundle` |
| emplacements | `D:\CoursIA-preservation\14238\` et `G:\Mon Drive\MyIA\Infra\coursia-hygiene\` — hors dépôt |
| sha256 | `a802c40732cb40fe2d75f9d16c7a757cdfb4c7f2b48fc7cb47d205d422ad7c0d` |
| taille | 209,3 Mo |
| `git bundle verify` | is okay |
| `git bundle list-heads` | 2 426 refs · 0 absente · 0 divergente · 0 en trop |
| base négative | `^origin/main` — le bundle ne porte que le delta |

Le bundle a été **publié sur l'issue #14238 avant la première suppression**
(commentaire `7271440964`), jamais après. Les deux copies hors dépôt portent
le même sha256.

### Restaurer une branche de ce lot

```bash
# Ligne par ligne, depuis le manifeste (colonnes 1 et 2) :
git push origin <sha>:refs/heads/<branch>

# Ou depuis le bundle, qui porte toutes les têtes (le bundle nomme ses refs
# `refs/tmp14238/<branche>`) :
git fetch 'D:/CoursIA-preservation/14238/bundle-14238-lotB-20261130.bundle' \
  'refs/tmp14238/*:refs/remotes/bundle14238/*'
git push origin refs/remotes/bundle14238/<branche>:refs/heads/<branche>
```

Chaque ligne du lot porte son jeton : `deleted_2026-11-30_tranche5` (supprimée
par ce geste, sha conservé), `delivered_2026-11-30_tranche5` (disparue par la
fusion de sa propre PR — ni à supprimer, ni à rejouer).

Parmi les lignes du lot, **77** portent les colonnes `class`/`pr_state` de
`A`/`OPEN` de la v6 **et** le jeton `deleted_2026-11-30_tranche5` : leur PR
s'est fusionnée entre la mesure v6 et le geste, si bien que la re-mesure les
a trouvées supprimables. Les colonnes gardent les valeurs de la v6 — la
règle de conservation (colonnes 1 à 5 byte-identiques dans la jointure
v6 × v7) prime sur la réécriture de classe ; filtrer la classe A par la
colonne 3 renvoie donc aussi ces mêmes lignes, et leur jeton fait foi du geste.

### La règle d'union appliquée

| | lignes |
|---|---:|
| v6 déjà versé au manifeste | 16 201 |
| re-mesure du 2026-11-30 | 311 |
| **v7** | **16 512** |

**Aucune ligne existante n'est perdue** : la jointure v6 × v7 sur le couple
(branche, sha) rend **0 clé v6 absente**, et les lignes d'arité fausse sont
**0**. Le sha de chaque ligne est conservé — c'est l'ancre de restauration.

### Ce que cette version ne fait pas

- **Aucune suppression de classes A, C, E ou P** : le feu vert ne porte que le
  lot B repliable ; les classes C et E demandent la lecture L576 branche par
  branche, hors périmètre.
- **Aucune réécriture de note existante** hors les lignes du lot : une note
  d'attente n'est pas un verdict, et la réécrire effacerait la trace.
- **Aucun changement de l'organe** : `build_branch_cleanup_manifest.py` reste
  en lecture seule.

### Vérification du v7

```bash
# Le manifeste v7 est l'union : aucune clé v6 ne doit avoir disparu.
git show <sha-v6>:docs/reference/branch-cleanup-manifest.tsv.gz | gunzip \
  | awk -F'\t' 'NR>1{print $1"\t"$2}' | sort > /tmp/v6.keys
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NR>1{print $1"\t"$2}' | sort > /tmp/v7.keys
comm -23 /tmp/v6.keys /tmp/v7.keys | wc -l    # 0

# Arité 6 partout, sha conservé :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NF!=6{bad++} END{print (bad?bad" lignes a arité fausse":"arité 6 partout")}'

# Les jetons de la tranche 5 :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '{split($6,a," -- "); c[a[1]]++} END{for(k in c) print c[k], k}' \
  | grep -E 'tranche5' | sort -rn

# Le bundle : verify + list-heads
git bundle verify 'D:/CoursIA-preservation/14238/bundle-14238-lotB-20261130.bundle'
git bundle list-heads 'D:/CoursIA-preservation/14238/bundle-14238-lotB-20261130.bundle' | wc -l
```

## v8 — la tranche 6 : les 516 suppressions enregistrées (2026-12-04)

### Ce que le lot portait

516 têtes distantes. Pour chacune, la PR la plus récente portant ce `head.ref`
est **mergée**, et sa livraison sur `main` est vérifiée par l'un de deux
témoins — le premier prime :

| Témoin | Critère | Lignes |
|---|---|---:|
| `merge_sha_in_main` | le `merge_commit_sha` de la PR est dans `git rev-list origin/main` | 516 |
| `squash_ancre_sujet` | un commit de `main` porte le sujet `… (#N)` (ou `Merge pull request #N from …`) | 0 |

Les refs dont la tête avait bougé après le merge sont **exclues** : leur contenu
d'après-merge n'est prouvé par rien.

### La correction du cycle : 9 refs restaurées

La première liste de 525 incluait **9 branches dont la PR avait été mergée dans
une base pilote**, pas dans `main`. L'organe lui-même refuse ces branches comme
repliables (note `;merged_into_pilot_base:<base>`), et la v7 portait déjà cette
note pour les 9. Elles ont été **restaurées** (push de création sha-identique,
absent avant ⇒ jamais d'écrasement), et leurs lignes du manifeste sont
**laissées intactes** dans la v8 — ni supprimées, ni re-notées.

Le témoin de contenu de la PR (patch ajouté, testé au commit de livraison) situe
le travail des 9 : 6 ont l'essentiel sur `main` par une autre route, 2
partiellement, 1 entièrement dans la branche survivante
`fix/26783-svg-factorgraph` — travail à porter par une PR, jamais à supprimer.

### Les classes non touchées

Sur les 855 têtes restantes (845 hors `main`, mesure de l'organe après le geste) : 140 portent une PR **ouverte** à leur tête (classe A — travail vivant), 536 n'ont que des PR **fermées sans merge** (classe C — le contenu peut être livré par une autre PR, ou abandonné : lecture requise), 168 n'ont **aucune PR à leur tête** (classe E — protocole L576 requis) et 1 est en classe P. Aucune n'est prouvée : leur suppression demande la lecture branche par branche, hors périmètre de ce lot. `main` est exclue à chaque fenêtre.

### Les filets

- Distant : `coursia-remote-safety-20261204.bundle`, refs couvertes **525/525**, `git bundle verify` rc=0, sha256 `07433fc82eca84990f65f472aecaedba98722eac94204e7b6da6df57067d7b1d`. Double ceinture : chaque commit reste atteignable par `refs/pull/<N>/head`.
- Local : `coursia-branches-safety-20261204.bundle`, refs couvertes **57/57**, rc=0, sha256 `da2a8ac80effc28d04906f9074e736ff0a235b944a36d6099fd9a10012e2cac3`.
- Manifestes de restauration : `coursia-remote-safety-20261204-manifest.txt` (branche | sha | PR) et `coursia-branches-safety-20261204-manifest.txt`.

### La règle d'union appliquée

La v7 est **conservée** : toutes ses lignes existantes restent intactes
(colonnes 1 à 5 et sha inchangés sur toute ligne déjà présente) ; les 516
suppressions entrent comme lignes `deleted_2026-12-04_tranche6` (431 ajouts,
85 notes mises à jour sur des couples déjà connus) ; la re-mesure apporte
269 couples nouveaux.

### Vérification du v8

- Jointure v7 × v8 sur le couple (branche, sha) : **0 clé v7 absente**.
- Arité 6 partout ; tri par (sha, branche) conservé ; `gzip -t` sur le fichier écrit.
- Les lignes restaurées : **byte-identiques** à la v7 (contrôlé à la construction).
- Rejeu : `scripts/ci/build_branch_cleanup_manifest.py --out <fichier.tsv>` puis union par couple, comme ci-dessus.

### Ce que cette version ne fait pas

Elle ne supprime **plus rien** (les 855 restantes ne sont pas prouvées), ne
triage pas les classes C et E, ne réécrit aucune note antérieure hors les lignes
du lot, et ne publie pas les bundles dans un emplacement partagé de la flotte —
ils vivent sous `D:\Dev\` sur po-2026, à recopier.

## v9 — la tranche 7 : lecture L576 des lignes de classe E (2026-12-04)

### Pourquoi cette tranche

Le GO `c0208` d'ai-01 demande la lecture L576 des branches de classe **C** et **E**
avant toute suppression : les quatre ancres, un jeton **mesuré** par ligne avec sa
preuve, versé au manifeste par PR. Cette tranche-ci sert la **classe E** du plateau
mesuré au 2026-11-29 — la population `orphan_no_pr`, **170** couples
(branche, sha), dont **168** encore sur le remote. La classe C (**416** entrées
`closed_unmerged` figées au 2026-11-29) suit avec **le même organe, sans
changement de code**.

### L'organe

[`scripts/ci/measure_branch_cleanup_l576.py`](../../scripts/ci/measure_branch_cleanup_l576.py),
neuf dans cette tranche. `build_branch_cleanup_manifest.py` **classe** (classes A
à P) mais ne lit pas le contenu ; celui-ci **lit**. Il est en **lecture seule**
sur le dépôt et le remote : aucun `git push`, aucune suppression distante ; seul
`--apply` réécrit le manifeste **local**, et c'est la PR qui le porte.

Les deux livres que la lecture **écrit** — le manifeste (gzip déterministe) et le
JSON des verdicts — vivent dans le module voisin
[`scripts/ci/l576_ledgers.py`](../../scripts/ci/l576_ledgers.py), extrait le
2026-12-04 quand l'organe a dépassé le plafond des scripts neufs du cliquet
#26364. Les contrats sont inchangés : l'organe ré-exporte les noms, et
les tests passent par lui. La **relecture d'un bloc versé** — ancres PR relues
chez GitHub à la base de la lecture, jeton re-dérivé de la ligne seule — vit
dans [`scripts/ci/l576_relecture.py`](../../scripts/ci/l576_relecture.py),
extrait le 2026-12-05 pour la même raison ; la mesure et la décision restent
dans l'organe et lui sont injectées.

| Option | Effet |
|---|---|
| `--repo-dir . --out-json <fichier>` | mesure le lot filtré et écrit les preuves chiffrées |
| `--apply --from-json <fichier>` | verse les jetons au manifeste ; **refuse** si l'union des clés (branche, sha) change, si une ligne n'a pas 6 colonnes ou si une clé mesurée n'a pas de ligne |
| `--verdicts-json <fichier> --bloc <nom> --lane <lane>` | verse les preuves chiffrées au JSON de verdicts : le bloc du même nom est créé ou remplacé, **le reste du fichier reste byte-identique** — l'organe refuse d'écrire s'il ne peut le garantir |
| `--limit N` / `--skip M` | lots bornés — un plateau long se mesure par tranches de 20 à 30 |
| `--offline` | ancres 2, 3 et 4a non mesurées : chaque ligne concernée tombe en `arbitration_pending`, fail-CLOSED |
| `--rejouer <verdicts.json> --bloc <nom>` | relit les ancres PR d'un bloc **versé**, à sa base `_measured_against` : chaque PR déjà versée doit être confirmée (numéro, état, base, preuve de fusion) et chaque jeton re-dérivé de sa ligne. Un écart **refuse** la relecture ; une PR trouvée sur une ligne qui n'en avait aucune est dite **postérieure** (la ligne garde sa lecture, la PR est consignée dans `_relecture`) |

Sorties : `0` lecture faite (un `arbitration_pending` n'est **pas** un échec) ;
`1` lecture incomplète, rien n'est versé ; `2` usage.

### Les quatre ancres — et ce que chacune ne prouve pas

| Ancre | Mesure | Ce qu'elle prouve | Ce qu'elle ne prouve pas |
|---|---|---|---|
| 1 | `git merge-base --is-ancestor <sha> main` | la tête de la ligne est dans `main` → `delivered` | rien sur une branche **squash-mergée** : un squash ne laisse aucun ancêtre |
| 2 | `repos/<repo>/commits/<sha>/pulls` | une PR contient ce commit | faux négatif REST documenté ([L576](orphan-branch-scan-l576.md)) |
| 3 | `pulls?state=all&head=<owner>:<branche>` | une PR porte ce nom de branche | ne dit pas que sa `head_sha` est **ce** sha |
| 4a | le nom encode un numéro de PR (`tmp8549`, `pr13724`…) | une PR probable | rien sur le contenu |
| 4b | les sujets des commits de la branche sont dans les sujets de `main` | un squash a **probablement** absorbé la branche | exige que **tous** les sujets soient retrouvés **et** `SEUIL_SUJET = 0,5` sur le contenu |
| 4c | les lignes ajoutées sont déjà dans le fichier correspondant de `main` | contenu livré, au symbole près | ne pèse que les lignes **significatives** (≥ 8 caractères) : `}` ou `end` se trouve partout |

**L'identité de contenu est une égalité, jamais une inclusion.** Une ligne
ajoutée est « sur `main` » quand le fichier en contient une **ligne entière
égale** (indentation ignorée) ; un sujet est « sur `main` » quand un sujet de
`main` lui est **égal**, ou le suit du suffixe de squash ` (#N)`. La première
mesure de cette tranche comparait par **inclusion** (`    return x` trouvé dans
`        return x + 1`) : c'est la direction fail-open, celle d'un `superseded`
faux. La lecture a donc été **refaite entière** après durcissement, sur la même
base : **aucun des 170 verdicts ne change** ; 40 ratios se déplacent d'au plus
4,1 points et 9 comptages de sujets perdent une inclusion — l'inclusion gonflait
la preuve sans jamais la renverser, et c'est mesuré, pas supposé.

Deux gardes méritent d'être nommées, parce qu'elles ont changé des verdicts :

- **`delivered` exige le commit de fusion, pas le mot « merged ».** Le
  `merge_commit_sha` de la PR doit exister localement **et** être ancêtre de
  `main` (leçon de la base pilote, v8). C'est ce garde qui explique
  `fix/26448-marathon-reserves` : la tête de la ligne est **égale** à la
  `head_sha` de sa PR (#26448, fusionnée le 2026-11-14, commit de fusion
  `b905fe0fb6` ancêtre de `main`) et son ratio de contenu tombe pourtant à
  **0,049** — parce que le dossier du carnet a été déplacé (`Complexity/` →
  `InformationCalcul/Complexity/`) et que l'ancre 4c cherche chaque ligne « dans
  le fichier correspondant de `main` », au **même chemin** : relu au nouveau
  chemin, le même contenu monte à 402/528. Seule l'ancre du merge commit la
  déclare livrée.
- **Une branche qui ne fait que supprimer se mesure à l'envers** : ses
  suppressions sont « déjà sur `main` » quand les lignes ont **disparu** du
  fichier de `main`. Sans ce sens de lecture, un nettoyage livré passerait pour
  un delta non livré.

Deux limites de lecture, mesurées le 2026-12-05 après la revue Hermes
`6202120011` et écrites ici parce qu'elles changent la portée d'une note, pas
le code :

- **Un jeton porte une date : celle du `main` mesuré (`_measured_against`).**
  La note versée dit « déjà sur `main` » au présent ; elle est vraie à cette
  base-là, pas au `main` du jour. `repair/27814-search02c` est le cas mesuré :
  son ratio passait le seuil à la base de la lecture et ne le passe plus
  aujourd'hui, les lignes d'horodatage d'exécution du carnet ayant toutes
  disparu du `main` du jour après la ré-exécution de `Search-02c` (`80a67d384b`,
  2026-12-05). **Avant tout geste de suppression, relire la ligne contre le
  `main` du jour**, jamais contre le manifeste.
- **Sur un carnet, l'ancre 4c pèse surtout des sorties.** Ces horodatages
  (`start_time`, `duration`, `iopub.*`) comptaient parmi les ajouts « déjà sur
  `main` » ; une ré-exécution du carnet cible, sans changement de contenu
  authored, suffit à faire tomber un `superseded` sous son seuil. Le contenu
  authored, lui, reste livré — les trois mesures, au même instrument :

| Lecture | Horodatage d'exécution | Contenu authored | Total |
|---|---:|---:|---:|
| base `94e83bd` | 113/113 | 346/350 | 459/463 (0,991) |
| `main` du 2026-12-05 | 0/113 | 296/350 | 296/463 (0,639) |

### La population lue

- **170** entrées `orphan_no_pr` au manifeste **v8** ;
- **887** têtes rendues par `git ls-remote --heads origin` au moment de la
  mesure (**890** à la rédaction de cette note — le plateau bouge pendant qu'on
  le lit) ;
- **168** présentes, **2** absentes du remote : `feature/29162-sw11b-analyse`
  (PR #29542, delta non livré) et `fix/29163-census-pyodide-main` (sujets
  absorbés, contenu à 0,579 sur `main`). Une ligne absente du remote reste
  **mesurable** : les objets sont dans le clone, et le sha du manifeste est
  l'ancre de restauration. C'est la tête qu'on ne peut plus re-joindre, pas la
  mesure qu'on ne peut plus faire.

### Le plateau rendu

| Jeton | Lignes | Part | Ce que la lecture autorise |
|---|---:|---:|---|
| `keep` | 64 | 37,6 % | ne pas toucher : 63 refs de préservation + 1 PR **ouverte** (#30377) |
| `arbitration_pending` | 95 | 55,9 % | **rien** — fail-CLOSED, à arbitrer |
| `superseded` | 8 | 4,7 % | replier : le contenu est déjà sur `main` |
| `delivered` | 3 | 1,8 % | replier : la tête **est** dans `main` |
| **total** | **170** | | **0 erreur de lecture REST** |

Versement : **170** notes remplacées, le reste du fichier **intact**, **aucune**
note sans correspondance ; colonnes 1 à 5 et sha **inchangés** sur les 170 ; union des clés
(branche, sha) **inchangée**.

### Les 8 `superseded` — ce que la lecture autorise à replier

| Branche | Preuve de contenu | Ancre PR | À noter |
|---|---|---|---|
| `nb-coder/27104-gibbard-csharp-ci` | 991/997 (0,994), 2 commits d'avance | aucune | le plus gros delta reversé, réparti sur plusieurs fichiers |
| `fix/29030-exposition-profitabilite-15d` | 752/752 (1,000), 2, 4 | aucune | — |
| `repair/27814-search02c` | 459/463 (0,991), 4, 1 | #27814 fusionnée à une autre tête (`97815ca7ca`) | — |
| `docs/22532-budget-convention` | 1/1 (1,000), 1, 1 | aucune | une seule ligne significative |
| `wt/mistral-tellc-g6-notebook-tools` | 1/1, 1, 1 | aucune | une seule ligne significative |
| `wt/mistral-autopreserve/g3-notebook-tools-9ad234743b0d` | 1/1, 3, 1 | aucune | une seule ligne significative |
| `rescue/19322/wt/mistral-tellc-g3-b0-ci-organs` | 1/1, 13, 1 | aucune | une seule ligne significative |
| `fix/29163-census-pyodide-main` | sujets sur `main` (4b) + 11/19 (0,579), 1, 2 | #29272 fusionnée à une autre tête (`79ded77772`) | **absente du remote** |

**Quatre de ces huit reposent sur une seule ligne significative (1/1).** La
lecture est littéralement vraie — cette ligne est déjà sur `main` — et **mince** :
c'est pourquoi chaque note porte le compte et le total, pas seulement le
pourcentage. Le nombre se lit **avant** le ratio. Le plus mince des quatre
autres est `fix/29163-census-pyodide-main` : 11/19 (0,579) **et** ses sujets sur
`main` (ancre 4b) — un tableau de census absorbé par squash, sur une branche
absente du remote ; 0,579 passe `SEUIL_SUJET` (0,5) de neuf centièmes, et c'est
pourquoi il est nommé ici alors qu'un ratio seul ne l'aurait pas suffi.

### Les 3 `delivered` — la tête de la ligne est dans `main`

| Branche | PR | Fusionnée le | Commit de fusion |
|---|---|---|---|
| `archive/22740-portage-22741` | #22811 | 2026-10-31 | `b1c11dc6a2` |
| `fix/26448-marathon-reserves` | #26448 | 2026-11-14 | `b905fe0fb6` |
| `feature/5105-ict25-arms-main` | #29894 | 2026-12-03 | `cd4b4e0f95` |

Les trois ont leur tête de ligne **égale** à la `head_sha` de la PR et leur
commit de fusion **ancêtre de `main`** — c'est le garde de la v8, durci ici en
condition d'un seul `delivered`.

### Les 64 `keep`

63 refs de préservation (`backup/` 40, `preserve/` 23) et **une** PR ouverte
(`docs/iit-finition-19297`, PR #30377). Le `keep` des préfixes est **mécanique**
— il reprend `PREFIXES_PRESERVATION` de `scripts/coordination/claims_sans_avancee.py`
(lignes 39-40 et 87) : la lecture ne juge pas leur contenu, elle constate
qu'elles ne sont **pas du travail parqué**. La mesure de contenu, elle, donne le
résultat de la section suivante.

### Le constat qui compte : ces refs ne sont pas redondantes

**61 des 63 refs de préservation portent du contenu absent de `main`** — cumul
reconstruit depuis `on_main_ratio` du JSON (arrondi à 10⁻⁴), que la prose ne répète pas.
Les plus grosses :

| Ref | Lignes absentes | Ajouts mesurés sur `main` |
|---|---:|---:|
| `backup/prune-w24584-rebase` | 19 309 | 71,3 % |
| `backup/prune-w_c616-21881` | 15 267 | **0,2 %** |
| `backup/18211-exploitation-po2024` | 9 440 | 77,0 % |
| `backup/prune-w_c308-socle` | 7 358 | **0,0 %** |
| `backup/prune-w_22522` | 4 323 | 19,8 % |
| `backup/app34-po2024` | 1 137 | **0,0 %** |

`backup/prune-w24584-rebase` est un **rebase** sauvegardé avant réécriture : 71 %
de son contenu est sur `main`, donc un tri par ratio seul l'aurait déclaré
« presque livré » — sa colonne « Lignes absentes » du tableau ci-dessus est la part
qui a réellement disparu de l'historique. Trois refs (`…_c616-21881`, `…_c308-socle`,
`app34-po2024`) portent un contenu **presque entièrement** absent de `main` :
la mesure contredit l'intuition qu'un `backup/` est forcément périmé.

### Ce que les 95 `arbitration_pending` portent

Par ce que les ancres ont trouvé — deux axes indépendants, une ligne peut
appartenir à plusieurs :

- **73** entrées **sans aucune PR** (ancres 2, 3 et 4a mesurées) ;
- **22** entrées avec PR(s), aucune vivante ni livrante : **18** PR fusionnées
  dans `main` à une **autre tête**, **4** PR **fermées sans fusion**, **2** PR
  fusionnées dans une **autre base**
  (`fix/27242-non-tente-couverture`, `fix/26783-svg-factorgraph` — le piège de
  la base pilote de la v8) ; deux de ces lignes portent deux PR ;
- **1** témoin de gate : `witness/slow-lane-positive-control` — la suppression
  est la décision du propriétaire du gate, pas de la lecture ;
- **1** absente du remote : `feature/29162-sw11b-analyse` ;
- **6** entrées sans **aucun** delta significatif (ajouté = supprimé = 0,
  commits vides ou déjà absorbés) : rien à livrer, rien qui prouve non plus leur
  contenu — donc `arbitration_pending`.

En volume, ces entrées portent du contenu absent de `main`, dont celles des **41**
branches `claude/astra-*` de la session cloud ; le cumul vit dans le bloc du JSON
de verdicts. Les plus grosses :

| Branche | Lignes absentes | Commits d'avance | PR |
|---|---:|---:|---|
| `rescue/20260927-switchfix-wip` | 8 349 | 2 | aucune |
| `fix/26783-svg-factorgraph` | 4 767 | 4 | #28046 (fusionnée dans une base pilote), #28029 (fusionnée à une autre tête) |
| `docs/decision-models-sota-8-2-nuance` | 2 668 | 45 | aucune |
| `feature/2874-conway-mutation` | 2 207 | 2 | #21107 (fusionnée à une autre tête) |
| `nbcoder/auto-27781-app-33-rushhour-admissible-astar-rust-73d4f0b` | 1 853 | 1 | aucune |
| `claude/astra-closure-distances-calendrier` | 1 236 | 2 | aucune |

Ces lignes ne sont **pas** des candidates à la suppression : ce sont des
**candidatures à une PR** — `fix/26783-svg-factorgraph` est déjà nommée comme
telle dans la v8 (l'unique travail des 9 refs restaurées), et les `claude/astra-*`
portent la production d'une session cloud que la flotte doit relire, pas jeter.

### Vérification du v9

```bash
# 1. Les 170 notes de la tranche 7, par jeton :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '{split($6,a," -- "); if (a[1] ~ /tranche7/) {sub(/_20[0-9][0-9]-.*/, "", a[1]); c[a[1]]++}} END{for(k in c) print c[k], k}' \
  | sort -rn          # 95 arbitration_pending, 64 keep, 8 superseded, 3 delivered

# 2. Plus aucune note d'attente sur une ligne lue :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | awk -F'\t' '$6 ~ /^orphan_no_pr/ {n++} END{print n+0}'   # 0

# 3. Arité 6 partout, gzip valide :
gzip -t docs/reference/branch-cleanup-manifest.tsv.gz
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | awk -F'\t' 'NF!=6{bad++} END{print bad+0}'   # 0

# 4. Seule la colonne 6 a bougé, et sur exactement les 170 entrées lues (v8 = tête de #30385 ;
#    au moment de la fusion de `main` dans la branche, le manifeste de `main` portait
#    le même blob, 8122d74bf53e) :
git show 65a0c412de:docs/reference/branch-cleanup-manifest.tsv.gz | gunzip | cut -f1-5 | sort > /tmp/v8.c15
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | cut -f1-5 | sort > /tmp/v9.c15
cmp /tmp/v8.c15 /tmp/v9.c15 && echo "colonnes 1-5 identiques"
diff <(git show 65a0c412de:docs/reference/branch-cleanup-manifest.tsv.gz | gunzip | cut -f6) \
     <(gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | cut -f6) | grep -c '^<'   # 170

# 5. Rejouer la lecture (lecture seule, aucun geste sur le remote), puis la reverser
#    au JSON de verdicts -- le bloc du même nom est remplacé, le reste du fichier
#    reste byte-identique (l'organe refuse d'écrire si ce n'est pas garanti) :
python scripts/ci/measure_branch_cleanup_l576.py --repo-dir . --out-json /tmp/l576.json \
    --filtre-note _tranche7
python scripts/ci/measure_branch_cleanup_l576.py --repo-dir . --from-json /tmp/l576.json \
    --out-json /tmp/l576-roundtrip.json \
    --verdicts-json docs/reference/branch-cleanup-manifest.verdicts.json \
    --bloc lecture_l576_classe_e_2026-12-04 --lane <machine:workspace> \
    --population "<la population lue, en clair>"

# 6. Relire les ancres PR du bloc verse, a la meme base (aucune re-mesure de
#    contenu) : chaque PR versee est confirmee, chaque jeton re-derive de sa
#    ligne seule ; la relecture refuse au premier ecart et laisse dehors les PR
#    posterieures a la lecture (_prs_posterieures du bloc).
python scripts/ci/measure_branch_cleanup_l576.py --repo-dir . \
    --rejouer docs/reference/branch-cleanup-manifest.verdicts.json \
    --bloc lecture_l576_classe_e_2026-12-04 --out-json /tmp/l576-relu.json \
    --verdicts-json docs/reference/branch-cleanup-manifest.verdicts.json
```

### Ce que la v9 ne fait pas

- Elle ne **supprime rien** : `superseded` et `delivered` disent ce que la
  lecture **autorise**, pas ce que cette version **fait**. Le geste demandera son
  propre feu vert et son bundle, comme les tranches 4 à 6.
- Elle ne lit **pas** la classe C (**416** entrées `closed_unmerged`) : ce sera la
  tranche 8, même organe.
- Elle ne réécrit aucune note hors des 170 entrées lues.
- Elle s'est construite empilée sur #30385 (manifeste v8). Depuis la fusion de
  celle-ci, la PR est à base `main` : le versement porte sur le manifeste v8,
  byte-identique à celui de `main`, et la jambe `pr-gate.yml` est due à la tête
  — elle ne l'était pas tant que la base était une branche.

## v10 — la tranche 8 : lecture L576 des lignes de classe C (2026-12-05)

### Pourquoi cette tranche

La v9 annonçait la tranche 8 en une ligne : « la classe C (**416** entrées
`closed_unmerged` figées au 2026-11-29) suit avec **le même organe, sans
changement de code** ». C'est celle-ci. Population **mesurée au départ**, pas
reprise du chiffre figé : le manifeste v9 porte **508** lignes dont la note
contient `closed_unmerged` (505 en forme canonique, plus 3 cas particuliers —
un `ancestor_of_main`, une tête à deux PR fermées, une PR fermée doublée d'une
fusion à une tête plus ancienne), et **508/508 sont encore sur le remote**.

Comme la tranche 7 : **aucune suppression**, un jeton **mesuré** par ligne avec
sa preuve, versé au manifeste et au JSON de verdicts.

### Le défaut que la lecture a trouvé dans l'organe

La première lecture est tombée au **306ᵉ/508** sur
`LECTURE INCOMPLETE : invalid literal for int() with base 10: 'submodule'`.
Cause mesurée : `git cat-file --batch` rend, pour l'entrée d'un sous-module dont
l'objet n'est pas dans le dépôt, l'en-tête `<sha> submodule` — **sans taille ni
contenu**. `blobs()` supposait `<sha> <type> <taille>` et lisait le dernier champ
comme un entier. Une entrée au milieu du lot refusait **la lecture entière** :
le fail-closed a fait son travail, rien n'a été versé sur une lecture partielle.

Correctif : une en-tête dont le dernier champ n'est pas numérique rend `None`
(absent, jamais un contenu supposé) et ne consomme rien derrière l'en-tête,
puisque git n'émet rien pour cet objet ; le fichier suivant reprend sa lecture.
Test dédié construit par `update-index --cacheinfo 160000,<sha absent>,sub`.
Mesures : `pytest scripts/tests/test_measure_branch_cleanup_l576.py` = **57
passed**.

### Les résultats

| Jeton | Lignes | Ce qu'il dit |
|---|---:|---|
| `arbitration_pending` | **433** | le contenu mesuré ne permet pas de conclure : la branche porte une part non livrée, l'arbitrage est humain |
| `superseded` | **73** | le contenu des ajouts est déjà sur `main` : la branche est **repliable** |
| `delivered` | **1** | tête ancêtre de `main` (ancre 1) : `feature/informationcalcul-subtrees` |
| `keep` | **1** | travail vivant : `feature/29162-sw11c-qualite-graph` est la **base** d'une PR ouverte (#30293) |
| **Total** | **508** | 0 erreur REST, 508/508 sur le remote |

Ce que les compteurs ne disent pas, et qu'il faut lire avant tout geste :

- Les **73 `superseded`** portent ensemble **7 842** lignes ajoutées, dont
  **7 805 déjà sur `main`** (99,5 %), sur 165 fichiers. Mais leurs diffs
  suppriment aussi **1 584** lignes **absentes de `main`** : replier une branche
  sans regarder le côté suppression reste un geste qui perd du contenu.
- Les **433 `arbitration_pending`** portent **177 233** lignes ajoutées, dont
  **67 712** mesurées présentes sur `main` (38,2 %), et **42 392** lignes
  supprimées absentes. Les plus lourdes : `feature/27544-kernel-manifest`
  (6 465 lignes absentes), `claude/marathon2-sav16-complexity-05b-06b-06d`
  (5 737), `feature/20298-p13-arrowoftime` (2 660), `feature/25013-chaines-16`
  (2 389). Ce ne sont pas des branches mortes : ce sont des deltas non livrés.
- Le **`keep`** est un cas que l'ancêtre et le nom n'auraient pas vu : la branche
  est la base d'une PR ouverte, sa suppression casserait la PR.

### Une étiquette corrigée, sans re-mesure

La lecture a été produite avec la valeur par défaut de `--tranche` (`tranche7`),
donc ses jetons portaient `_2026-12-05_tranche7`. Avant `--apply`, seule la
chaîne du jeton a été réétiquetée en `_2026-12-05_tranche8` (champ `verdict` des
508 entrées et `_tranche` du document) : **aucune mesure n'a bougé** — ni jeton,
ni preuve, ni ratio. La re-mesure complète aurait coûté 25 minutes de REST pour
changer une étiquette.

### Vérification

- Manifeste : **17 212** lignes avant et après, en-tête identique, **colonnes 1
  à 5 identiques sur 17 212/17 212**, exactement **508** lignes modifiées.
  `--apply` rapporte `{"remplacees": 508, "intactes": 16704, "sans_ligne": 0}`.
- JSON de verdicts : bloc `lecture_l576_classe_c_2026-12-05` **créé**, 508
  branches, le reste du fichier byte-identique.
- Lecture : `{"superseded": 73, "delivered": 1, "arbitration_pending": 433,
  "keep": 1}`, `exit 0`.

### Ce que cette tranche ne fait pas

- Elle ne **supprime rien** : `superseded` et `delivered` disent ce que la
  lecture **autorise**.
- Elle **n'arbitre pas** les 433 `arbitration_pending` : chaque ligne porte sa
  preuve, mais la décision (livrer, abandonner, garder) appartient au
  coordinateur, et le côté suppression absent de `main` doit être lu avant tout
  geste, comme pour les `superseded`.
- Elle ne **relit pas** les ancres PR d'un bloc versé (`--rejouer`) : la
  relecture a été écrite et testée en tranche 7, elle reste disponible.

## v11 — la tranche 9 : 54 suppressions sous re-mesure, 30 rendues à l'arbitrage (2026-12-15)

### Pourquoi cette tranche

Les tranches 7 et 8 ont posé des jetons **sans rien supprimer** : `superseded`
et `delivered` disaient ce que la lecture **autorisait**. L'étape 3 du GO
`c0208` d'ai-01 fixe le geste : supprimer **seulement** les lignes `superseded`
et `delivered`, sous un bundle publié sur l'issue **avant** le premier geste,
par lots bornés, avec une **re-mesure avant chaque lot**. L'étape 4 renvoie à
ai-01, en liste, chaque ligne qui ne se confirme pas, avec la question posée.

### La re-mesure avant le geste

Population : les **85** entrées du manifeste v10 qui portent
`superseded_2026-12-04_tranche7` (8), `delivered_2026-12-04_tranche7` (3),
`superseded_2026-12-05_tranche8` (73) ou `delivered_2026-12-05_tranche8` (1).
Jointure avec `git ls-remote --heads origin` le 2026-12-15 : **84** encore sur le
remote au **même sha**, **1** absente (`fix/29163-census-pyodide-main`, classe
E — plus de tête distante, rien à supprimer, sa ligne n'est pas touchée).

Les 84 ont été re-lues par le même organe (`measure_branch_cleanup_l576.py`,
quatre ancres) contre `main` `c2ee86484b72`, avec les seuils inchangés (`livre`
0,99) ; 0 erreur REST, ancres PR mesurées sur 84/84. Le bloc
`remesure_l576_avant_suppression_2026-12-15_tranche9` du JSON de verdicts porte
les 84 mesures chiffrées.

| Jeton re-mesuré | Lignes | Geste |
|---|---:|---|
| `superseded` | **50** | supprimées |
| `delivered` | **4** | supprimées |
| `arbitration_pending` | **30** | **non touchées**, rendues à ai-01 |
| **Total** | **84** | 54 suppressions |

Les 54 supprimées : **45** de classe C, **9** de classe E ; **21** sont des
branches `wt/vibe-relay-*`. Les ajouts des 50 `superseded` sont déjà sur
`main` à 99 % au moins (ratio minimal 0,9909) ; le décompte par branche est
dans le bloc de re-mesure du JSON (champs `added` et `on_main_ratio`). Les 4
`delivered` tiennent par une ancre de livraison, pas par le ratio :
`feature/informationcalcul-subtrees` (tête ancêtre de `main`, ancre 1),
`archive/22740-portage-22741` (PR #22811), `fix/26448-marathon-reserves` (PR
#26448) et `feature/5105-ict25-arms-main` (PR #29894), trois PR fusionnées
dont le commit de fusion est ancêtre de `main` et la tête égale au sha de la
ligne (ancre 2).

Le côté suppression, que la v10 demandait de lire avant tout repli : les 54
diffs retirent aussi du contenu absent de `main` (champ `deleted` du même
bloc, par branche). Ce contenu n'est pas perdu :
chaque tête est dans le bundle (ou ancêtre de `main`), et la ligne du manifeste
garde son sha.

### Ce que les 30 `arbitration_pending` disent

Les 30 avaient été jugées `superseded` les 04 et 05/12 avec un ratio de 0,991 à
1,0. Leur sha n'a pas bougé : les lignes ajoutées par la branche sont les
mêmes. Si le ratio a chuté, c'est donc que **`main` ne contient plus ces lignes
telles quelles** — elles y ont été réécrites ou retirées depuis. La lecture
`superseded` d'il y a dix jours ne vaut plus, et l'organe ne conclut plus à
lui seul : la branche porte un état que `main` a abandonné, ou une version
antérieure de ce que `main` porte aujourd'hui. 25 des 30 sont des branches
`wt/vibe-relay-*`.

| Branche | sha | Classe | Ratio 04-05/12 | Ratio 15/12 | Lignes sur `main` / ajoutées | Suppressions absentes |
|---|---|---|---:|---:|---:|---:|
| `wt/vibe-relay-g30-informationcalcul-6-202611301446` | `244b9925607d` | C | 1,000 | 0,0000 | 0 / 11 | 0 |
| `wt/vibe-relay-g7-genai-1-202612031926` | `47431f267510` | C | 1,000 | 0,0000 | 0 / 12 | 1 |
| `fix/gt16i-counteraudit` | `6523d4d5dbd6` | C | 1,000 | 0,0000 | 0 / 1 | 1 |
| `wt/vibe-relay-g10-genai-4-202612040001` | `7b6aaee286cb` | C | 1,000 | 0,0000 | 0 / 6 | 6 |
| `wt/vibe-relay-g25-informationcalcul-1-202612030409` | `88bfc9bfffe8` | C | 1,000 | 0,0000 | 0 / 29 | 5 |
| `wt/vibe-relay-g5-informationcalcul-2-20261204T0516` | `9eabb4a10e08` | C | 1,000 | 0,0000 | 0 / 64 | 72 |
| `wt/vibe-relay-g52-genai-3-202611301345` | `a62961510d0b` | C | 1,000 | 0,0000 | 0 / 25 | 0 |
| `wt/vibe-relay-g14-genai-2-202612030338` | `b58cc6aa9586` | C | 1,000 | 0,0000 | 0 / 37 | 1 |
| `wt/vibe-relay-g10-informationcalcul-3-202611301633` | `db5be4db8231` | C | 1,000 | 0,0000 | 0 / 1 | 1 |
| `fix/gt18c-counteraudit` | `f5770bdd6b01` | C | 1,000 | 0,0000 | 0 / 4 | 4 |
| `wt/vibe-relay-g6-genai-4-202611301505` | `f6ee99f21d7f` | C | 1,000 | 0,0000 | 0 / 30 | 0 |
| `wt/vibe-relay-g8-informationcalcul-1-202611301558` | `f1e15d0bc113` | C | 1,000 | 0,0723 | 6 / 83 | 16 |
| `wt/vibe-relay-g3-genai-1-202611301433` | `cca20fd7f777` | C | 1,000 | 0,1000 | 6 / 60 | 0 |
| `wt/vibe-relay-g8-genai-12-202611301341` | `9b218dea14c6` | C | 1,000 | 0,1143 | 12 / 105 | 87 |
| `wt/vibe-relay-g23-informationcalcul-5-202611301222` | `a79ed18dfd7c` | C | 1,000 | 0,2000 | 6 / 30 | 0 |
| `wt/vibe-relay-g53-physique-1-202611282035` | `08df63182a4e` | C | 1,000 | 0,2222 | 6 / 27 | 0 |
| `wt/vibe-relay-g25-informationcalcul-1-202611281556` | `7249a0b56e22` | C | 0,991 | 0,2752 | 30 / 109 | 31 |
| `wt/vibe-relay-g19-informationcalcul-2-202611301005` | `b0d1a24a4c84` | C | 1,000 | 0,3000 | 6 / 20 | 13 |
| `wt/vibe-relay-g38-physique-3-202611301232` | `fd44dd1bc791` | C | 1,000 | 0,3000 | 6 / 20 | 0 |
| `fix/11508-l2-deck06` | `99916b45708f` | C | 1,000 | 0,5000 | 30 / 60 | 2 |
| `wt/vibe-relay-g48-physique-2-202611301354` | `b082f4fde0cc` | C | 1,000 | 0,5000 | 6 / 12 | 0 |
| `wt/vibe-relay-g37-physique-2-202611301042` | `3a4b5760e58e` | C | 1,000 | 0,5455 | 6 / 11 | 0 |
| `wt/vibe-relay-g44-nlp-2-202611300505` | `9335246001b9` | C | 1,000 | 0,5652 | 13 / 23 | 12 |
| `repair/27814-search02c` | `654fbda10f35` | E | 0,991 | 0,6393 | 296 / 463 | 217 |
| `wt/vibe-relay-g7-genai-11-202611301242` | `9fb07bae3f18` | C | 1,000 | 0,8000 | 12 / 15 | 4 |
| `wt/vibe-relay-g44-rl-3-202611301250` | `ff337bdc3583` | C | 1,000 | 0,8214 | 23 / 28 | 4 |
| `wt/vibe-relay-g51-symbolicai-1-202611301259` | `255b19a8d60d` | C | 1,000 | 0,8421 | 32 / 38 | 18 |
| `wt/vibe-relay-g61-symbolicai-2-202611300944` | `70fea05705d1` | C | 1,000 | 0,9351 | 72 / 77 | 4 |
| `wt/vibe-relay-g7-genai-5-202611301530` | `51b9d26c70db` | C | 1,000 | 0,9744 | 38 / 39 | 5 |
| `claude/marathon2-sav16-gametheory04` | `af38a18ae448` | C | 0,993 | 0,9895 | 5 084 / 5 138 | 552 |

La question posée à ai-01 pour chacune : son contenu était sur `main` au 05/12,
`main` l'a réécrit depuis — **supprimer sous bundle, ou garder ?** La liste est
aussi sur l'issue, dans le `[DELIVERED]` de cette tranche.

### Le geste

1. **Bundle avant tout** : `git bundle create` sur les 54 têtes, rangées sous
   `refs/tmp14238t9/<branche>`, base négative `^c2ee86484b72` (`main` au moment
   du geste). `git bundle verify` rc=0 ; `list-heads` rend **53** refs, toutes
   au sha de leur ligne. La 54ᵉ, `feature/informationcalcul-subtrees`
   (`014ca33d1ab5`), est exclue par `git bundle` lui-même : sa tête est ancêtre
   de la base négative, donc de `main`. Elle se restaure sans bundle.
2. **Publication sur l'issue avant la première suppression** : commentaire
   `[BUNDLE]` du 2026-12-15 à 19:52:08Z
   ([#14238](https://github.com/jsboige/CoursIA/issues/14238#issuecomment-7747808535)),
   avec le sha256 et la liste des 54.
3. **Contrôle juste avant** : `git ls-remote` — 54/54 au même sha, 0 déplacée,
   0 disparue.
4. **Deux lots de 27** (terminés à 19:52:39Z et 19:52:48Z), chaque branche par
   `--force-with-lease=refs/heads/<branche>:<sha>` : une tête qui aurait bougé
   entre la mesure et le geste aurait été refusée, pas écrasée. Porcelain :
   `[deleted]` 27 + 27, **0 échec**.
5. **Contrôle après** : `git ls-remote` à 19:52:56Z — 0 des 54 encore présente,
   `main` présente, **2 154 → 2 100** têtes.

### Restaurer une branche de ce lot

```bash
# Le bundle exige le prérequis c2ee86484b72 (main au moment du geste) :
git bundle verify bundle-14238-tranche9-20261215.bundle
# Une branche, depuis le bundle (ref rangée sous refs/tmp14238t9/) :
git fetch bundle-14238-tranche9-20261215.bundle \
  "refs/tmp14238t9/<branche>:refs/tmp14238t9/<branche>"
git push origin "<sha>:refs/heads/<branche>"
# La 54e, ancêtre de main, sans bundle :
git push origin 014ca33d1ab58b91919f39f410b6db5292106aec:refs/heads/feature/informationcalcul-subtrees
```

Le bundle vit à deux endroits, même sha256
(`dad94a8ded9b105cbb7470301f0a017654eadb16966bcb8ced4a969f306de89e`, 22 487 165
octets) : `D:\CoursIA-preservation\14238\` sur po-2025 et
`G:\Mon Drive\MyIA\Infra\coursia-hygiene\` (partagé).

### Ce qui est versé au manifeste

- Les **54** supprimées : `deleted_2026-12-15_tranche9 -- lu <jeton
  précédent> ; re-mesure du 2026-12-15 avant le geste : <jeton> (preuve : bloc
  …) ; restauration : <bundle et sha256, ou git branch pour l'ancêtre>`.
- Les **30** non confirmées : `arbitration_pending_2026-12-15_tranche9 --
  <preuve de l'organe>`, versées par `--apply`
  (`{"remplacees": 30, "intactes": 17182, "sans_ligne": 0}`).
- La ligne absente du remote (`fix/29163-census-pyodide-main`) et toutes les
  autres : **intactes**.

### Vérification

- Manifeste : même nombre d'entrées avant et après, en-tête
  identique, **colonnes 1 à 5 identiques sur 17 212/17 212**, exactement **84**
  notes modifiées (54 `deleted_2026-12-15_tranche9`, 30
  `arbitration_pending_2026-12-15_tranche9`), arité 6 partout, gzip à
  `mtime=0`.
- JSON de verdicts : bloc `remesure_l576_avant_suppression_2026-12-15_tranche9`
  **créé**, 84 branches, le reste du fichier inchangé.

```bash
# Compter les jetons de la tranche 9 (doit rendre 54 deleted, 30 arbitration_pending) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NR>1{split($6,a," -- "); c[a[1]]++} END{for(k in c) print c[k], k}' \
  | grep -E 'tranche9' | sort -rn
```

### Ce que cette tranche ne fait pas

- Elle ne **touche pas** les 30 `arbitration_pending` : la décision revient à
  ai-01 (étape 4 du GO).
- Elle ne supprime **aucune** ligne de jeton `keep` ou `arbitration_pending`
  d'une tranche antérieure, ni `main`, ni les classes A et P.
- Elle ne **réécrit pas** les jetons des tranches 7 et 8 : la note de chaque
  ligne supprimée cite le jeton lu (`lu superseded_2026-12-05_tranche8`), qui
  reste la trace de la décision de lecture.

## v12 — la tranche 10 : 21 suppressions au delta vide, sous re-mesure (2026-12-25)

### Pourquoi cette tranche

L'arbitrage d'ai-01 du 19/12 (commentaire du 2026-12-19T12:07Z sur l'issue)
autorise le retrait des lignes de classe C1, C2, T9-C et E3. Ces lignes sont
toutes en `arbitration_pending` : leur lecture des 04-05/12 constatait un delta
non livré, et l'arbitrage en a tiré la conséquence — un delta non livré n'a
rien à perdre, la branche peut être supprimée.

Cette tranche prend la **lecture la plus sûre** de cet arbitrage : les lignes
dont la note porte **« aucun changement significatif »**, c'est-à-dire un delta
**vide** — aucune ligne significative. Le contenu qu'elles portaient est déjà sur
`main` ou n'a jamais existé ; rien n'y peut être perdu, et le bundle les garde
par ailleurs.

Population : les **21** entrées du manifeste `origin/main` (**17 212**
entrées) dont la note contient `arbitration_pending` **et**
`aucun changement significatif` : **15** de classe C, **6** de classe E.

### La re-mesure avant le geste

- `git ls-remote --heads origin` du 2026-12-25 à 13:39Z : **4 284** têtes
  distantes ; `git ls-remote origin 'refs/pull/*/head'` : **26 880** refs de PR.
- Jointure manifeste × remote sur les 21 entrées : **21/21** tête distante
  **égale** au sha de la ligne (aucune tête n'a bougé depuis la lecture).
- **15/15** entrées de classe C : la ref `refs/pull/<N>/head` de la PR fermée est
  vivante et porte **exactement** le sha du manifeste — le contenu reste
  joignable par cette ref après la suppression.
- **6/6** entrées de classe E : la PR nommée par la note (#27683, #28801,
  #29831, #27616, #27880, #26685) est fusionnée à une autre tête ; le delta est
  vide et le sha reste dans le bundle.
- Relecture par le même organe (`scripts/ci/measure_branch_cleanup_l576.py`,
  `--filtre-note "aucun changement significatif"`, `--heads-file` issu du
  `ls-remote` du même tour) : **21/21** jeton `arbitration_pending`, ancres PR
  mesurées 21/21, 0 erreur REST, base `main` `7862fc00730`. Les 21 mesures
  chiffrées sont dans `branch-cleanup-manifest.verdicts.json`, bloc
  `remesure_l576_avant_suppression_2026-12-25_tranche10`.
- **Mandat du 23/12** (une branche des tables de #34019 ne se supprime
  qu'après verdict écrit là-bas) : **aucune des 21 branches n'apparaît dans les
  62 commentaires de #34019** — le mandat ne bloque rien de ce lot.
- Classes E1, E4, E7, E8 : **non touchées** par ce lot.

### Le geste

1. **Bundle avant tout** : `git bundle create` sur les 21 têtes, rangées sous
   `refs/preserv/14238/deltavide/<branche>`. Fichier
   `D:\CoursIA-preservation\14238\bundle-14238-lot-deltavide-20261225.bundle`,
   **3 071 834 718 octets** ; `git bundle verify` rc=0 (« The bundle records a
   complete history », « is okay ») ; `git bundle list-heads` rend **21** refs,
   toutes au sha de leur ligne ; sha256
   `d0b36067d8655414a9129ed09bf7457ecfacf551e5172f129b69c986f24a0483`.
2. **Publication sur l'issue avant la première suppression** : commentaire
   `[BUNDLE]` du 2026-12-25 à 13:43:58Z
   ([#14238](https://github.com/jsboige/CoursIA/issues/14238#issuecomment-8067802890)),
   avec le sha256 et les 21 branches.
3. **Contrôle juste avant** : les 21 suppressions par
   `--force-with-lease=<branche>:<sha>` — une tête qui aurait bougé entre la
   mesure et le geste aurait été refusée, pas écrasée. Porcelain : `[deleted]`
   21, **0 échec** ; lot terminé à 13:50:31Z.
4. **Contrôle après** : `git ls-remote --heads origin` à 13:50:43Z — **0 des 21**
   encore présente ; stock **4 284 → 4 266** têtes. L'écart de 3 vient de **3
   branches créées concurremment** par d'autres lanes
   (`feature/30968-lean10-leandojo-csharp`, `feature/31806-ai-engine-canon`,
   `fix/27130-15d-retouches`) : la jointure ligne à ligne des deux `ls-remote`
   montre **exactement 21 disparues, toutes du lot**, et 3 apparues hors lot.

### Restaurer une branche de ce lot

```bash
git bundle verify D:/CoursIA-preservation/14238/bundle-14238-lot-deltavide-20261225.bundle
git fetch D:/CoursIA-preservation/14238/bundle-14238-lot-deltavide-20261225.bundle \
  "refs/preserv/14238/deltavide/<branche>:refs/heads/<branche>"
```

Le sha de chaque ligne reste l'ancre de restauration (`git push origin
<sha>:refs/heads/<branche>`).

### Ce qui est versé au manifeste

- Les **21** supprimées : `deleted_2026-12-25_tranche10 -- lu <jeton
  précédent> ; re-mesure du 2026-12-25 avant le geste : arbitration_pending
  (preuve : bloc remesure_l576_avant_suppression_2026-12-25_tranche10) ;
  suppression effective le 2026-12-25T13:50:31Z, tête distante = sha du
  manifeste au contrôle juste avant (13:50:43Z : 0 des 21 encore présente) ;
  restauration : bundle-14238-lot-deltavide-20261225.bundle (sha256
  d0b36067…a0483, ref refs/preserv/14238/deltavide/<branche>), publié sur #14238
  (commentaire 8067802890) ; <preuve d'origine conservée>`.
- Les **21** entrées portent à la fois l'identifiant `deleted_2026-12-25_tranche10`
  et la preuve du bundle ; le reste du fichier est **intact**.

### Vérification

- Manifeste : même nombre d'entrées avant et après (17 212), en-tête identique,
  **colonnes 1 à 5 identiques sur 17 212/17 212**, exactement **21** notes
  modifiées, arité 6 partout, gzip à `mtime=0`.
- JSON de verdicts : bloc `remesure_l576_avant_suppression_2026-12-25_tranche10`
  **créé**, 21 branches, le reste du fichier inchangé.

```bash
# Compter les jetons de la tranche 10 (doit rendre 21 deleted) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NR>1{split($6,a," -- "); c[a[1]]++} END{for(k in c) print c[k], k}' \
  | grep -E 'tranche10'
```

### Ce que cette tranche ne fait pas

- Elle ne **touche pas** les lignes `arbitration_pending` dont le delta n'est pas
  vide : elles restent à l'arbitrage d'ai-01.
- Elle ne supprime **aucune** ligne de jeton `keep`, ni `main`, ni les classes A
  et P.
- Elle ne **réécrit pas** les jetons antérieurs : la note de chaque ligne
  supprimée cite le jeton lu (`lu arbitration_pending_2026-12-05_tranche8`),
  qui reste la trace de la décision de lecture.

## Pourquoi versionner ce manifeste

**CLAUDE.md global §"Consolider != Archiver"** : aucune suppression sans preuve de préservation. Sans manifeste, une branche supprimée par erreur devient irrécupérable dès le GC GitHub. Avec, elle se restaure par :

```bash
# Pour chaque ligne (sha, branch) en classe B ou D :
git push origin <sha>:refs/heads/<branch>
```

Le manifeste est la **clé de voûte** de l'opération réversible. Le committer sur `main` est délibéré : c'est l'inventaire qui survit à n'importe quel cycle.

## Pourquoi **PAS** de suppression dans cette PR

1. **Le delta entre les deux mesures (issue vs cette PR)** demande vérification. Si 580 fusions en 5 jours ont effectivement rapproché B de 9255, l'arbitrage de la classe E (140 branches sans PR) demande d'être refait sur le plateau actuel — pas celui de 2026-09-02.
2. **Le protocole L576** sur les 140 orphelines demande de les lire une par une (cf. le faux positif `feat/lean-median-voter-strict-args` cité dans l'issue — `banks_set_condorcet` était déjà sur `main` via squash). Mélanger cette lecture avec une suppression en bloc serait **récidive**.
3. **La tranche 2** (826 PR fermées sans merge) demande aussi une lecture par échantillon avant suppression.
4. **Aucun geste coord n'a été posé sur cette question** dans le pool de dispatches récent. La suppression effective est un geste **coordination-visible** qui mérite un signal explicite ai-01.

## Suites proposées (PR à venir)

- **PR suivante — tranche 1 effective** : suppression des classes B + D après validation ai-01 et après relecture des 140 orphelines (E) en protocole L576 (une PR par lot de 50 pour blast radius borné).
- **Tranche 2 (cycle 31, partial)** : 204/276 branches classe C supprimees effective (v2 du manifeste, note `deleted_2026-10-06_tranche2`). 60 restantes a traiter en cycle suivant (rate-limit GitHub + timeouts sur push de 50 refspecs -- delestage a la sous-tranche).
- **Tranche 3 (cycle 31, dry-run)** : 72/140 branches classe E lues par L576 v1 (verdict 16 LIVREE + 56 INCONNU, 0 INTEGREE). Triage diff obligatoire pour les 72 -- hors du périmètre d'un cycle worker, le triage par branche dépassant son budget. **Dépassé** : les lignes de classe E portent un verdict mesuré (v4, 2026-10-25) ; les 21 suppressions ont été faites le 2026-10-25 sur bundle vérifié, et il reste l'arbitrage de `fix/11823`.
- **Cron de nettoyage** (post-rattrapage) : un script hebdomadaire qui joint `gh pr list` + `git for-each-ref` et pousse les nouvelles candidates, **après** que le rattrapage initial ait livré ses leçons.

## Vérification du manifeste

```bash
# Décompresser pour lecture locale :
gunzip -k docs/reference/branch-cleanup-manifest.tsv.gz
head -10 docs/reference/branch-cleanup-manifest.tsv

# Filtrer une classe :
awk -F'\t' '$3=="B"' docs/reference/branch-cleanup-manifest.tsv | head -5

# Compter par classe :
awk -F'\t' 'NR>1{c[$3]++} END{for(k in c) print k, c[k]}' docs/reference/branch-cleanup-manifest.tsv

# Compter les verdicts de la tranche 3 (doit rendre 111/21/5/2/1, total 140) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '$3=="E"{split($6,a," -- "); c[a[1]]++} END{for(k in c) print c[k], k}' | sort -rn

# Compter les jetons de la tranche 4 (doit rendre 2927 deleted, 2 delivered, 1 keep) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' 'NR>1{split($6,a," -- "); c[a[1]]++} END{for(k in c) print c[k], k}' \
  | grep -E 'tranche4' | sort -rn

# Compter toutes les lignes (doit rendre 16 512) :
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | grep -c . | awk '{print $1-1}'

# Ce qu'une passe sur les notes a le droit de changer, et rien d'autre :
#  - l'arité reste celle d'origine (entête comprise) ;
#  - seules les colonnes 1 à 5 des lignes modifiées sont byte-identiques ;
#  - le sha de chaque ligne est inchangé (c'est l'ancre de restauration).
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz | awk -F'\t' 'NF!=6{bad++} END{print (bad?bad" lignes a arite fausse":"arite 6 partout")}'

# Re-lire ce que la PR PUBLIE, et non le fichier du disque : sans ce contrôle,
# une recompression locale ratée passerait inaperçue (NanoClaw, #22509).
gh api "repos/jsboige/CoursIA/contents/docs/reference/branch-cleanup-manifest.tsv.gz?ref=<sha-de-la-tete>" \
  --jq .content | base64 -d | gunzip \
  | awk -F'\t' 'NF!=6{bad++} END{print (bad?bad" lignes a arite fausse":"arite 6 partout")}'

# Jointure manifeste x têtes distantes -- d'où viennent les compteurs du statut v4
# et des correctifs. Le résultat dépend de l'INSTANT de la mesure : la citer.
gunzip -c docs/reference/branch-cleanup-manifest.tsv.gz \
  | awk -F'\t' '$3=="E"{print $1}' | sort -u > /tmp/e.txt
git ls-remote --heads origin | sed 's#.*refs/heads/##' | sort -u > /tmp/heads.txt
echo "présentes: $(comm -12 /tmp/e.txt /tmp/heads.txt | wc -l)"; echo "absentes: $(comm -23 /tmp/e.txt /tmp/heads.txt | wc -l)"
```

## Provenance

### Tranche 1 (v1 du manifeste, 2026-09-07)
- Lane : `myia-po-2024:CoursIA-2`
- Cycle : c.966 (2026-09-07T17:43Z)
- Issue claim : https://github.com/jsboige/CoursIA/issues/14238#issuecomment-5573966809
- Script de collecte : `scratchpad/collect_branches_tranche1.py` (HORS worktree — référence, non versionné ici)
- PR : #15093 MERGEE (squash 8aeca9360e15, 2026-09-08T09:55:27Z)

### Tranche 2 (v2 du manifeste, 2026-10-06)
- Lane : `myia-po-2024:CoursIA-2`
- Cycle : 31 (2026-10-05T22:00Z → 2026-10-06T02:30Z)
- Dispatch ai-01 : DM `ai01-po2024b-c459-tapis` (2026-10-05T21:35:53Z)
- Claim cycle 31 : https://github.com/jsboige/CoursIA/issues/14238#issuecomment-6003439050
- Dry-run tranche 2 : https://github.com/jsboige/CoursIA/issues/14238#issuecomment-6005880152 (276 planifiees, 204 effective, 60 restantes)
- Dry-run tranche 3 : https://github.com/jsboige/CoursIA/issues/14238#issuecomment-6006262463 (72 classe E, triage diff obligatoire, hors scope cycle unique)
- Branche de travail : `fix/14238-tranche2-classe-c`
- Methode : 50 refspecs par push (5-6 sec par batch), throttling par taille de lot (push de 100+ timeout sur GitHub). Rate-limit observe sur les dernieres 60.
- Hash au commit : a completer apres merge.

### Tranche 4 (v5 du manifeste, 2026-11-07)
- Lane : `myia-po-2023:CoursIA-2`
- Arbitrage : `c.6707575448` (feu vert du coordinateur)
- Preservation publiee AVANT le premier geste : https://github.com/jsboige/CoursIA/issues/14238#issuecomment-6710378863
- Journal de tranche (6 tranches + l'essai de 5) : `D:\CoursIA-preservation\14238\tranche-*.log`
- Selection reellement poussee (2 927 lignes) : `D:\CoursIA-preservation\14238\selected_*.tsv`
- Refus motives (9 lignes) : `D:\CoursIA-preservation\14238\refused_*.tsv`
- Bundle : `bundle-named-14238-20261107T175953Z.bundle`, sha256 `7022c425923dd86a54c1fd88fe15ae456303b734d82d0247a56d4716c0fcd9c4`
- Demande de la piece de restauration sur l'issue : lane `myia-ai-01:nanoclaw`, 2026-11-07
- Branche de travail : `chore/14238-manifest-tranche4`

### v6 du manifeste (2026-11-29) — re-mesure, aucune suppression
- Lane : `myia-po-2026:CoursIA-3`
- Feu vert du coordinateur : `c.7246675658` (claim pose sur l'issue #14238 au nom de la lane) ; DM `msg-20261128T222128-8hhd74`
- Ordre impose : (a) cette PR — le manifeste v6, sans suppression ; (b) ensuite seulement, le lot B repliable, bundle sha256 publie avant le premier geste
- Organe de mesure : `scripts/ci/build_branch_cleanup_manifest.py` (lecture seule) — 3 014 tetes distantes au 2026-11-29
- Regle d'union : la v5 (13 187 lignes) est **conservee** ; les 3 014 mesurees s'y ajoutent ; l'union se fait par **couple (branche, sha)** — sur les 4 noms reutilises, les **deux** lignes sont conservees (la v5 porte parfois la seule piece de restauration) — total **16 201** lignes
- Jointure v5 x v6 sur le couple : **0 cle v5 absente** (commande dans le README, section « Verification du v6 »)
- Branche de travail : `feature/14238-branch-cleanup-manifest-v6`

### v8 du manifeste (2026-12-04) — 516 suppressions enregistrées
- Lane : `myia-po-2026:CoursIA`
- Mandat : user direct du 2026-12-04 (Q25) ; **aucun feu vert coordinateur nommé** pour ce lot (écart nommé au protocole des tranches 4-5)
- Preuve : PR la plus récente par `head.ref` mergée **et** livraison sur `main` (merge_sha dans l'historique, à défaut ancre de sujet) ; 9 refs à base pilote restaurées et laissées intactes
- Bundles : distant sha256 `07433fc82eca84990f65f472aecaedba98722eac94204e7b6da6df57067d7b1d` ; local sha256 `da2a8ac80effc28d04906f9074e736ff0a235b944a36d6099fd9a10012e2cac3`
- Stock distant : 1 387 -> 846 têtes au geste, 855 après restauration des 9 ; manifeste : aucune clé v7 perdue
- Branche de travail : `chore/14238-tranche6-manifest`

### v9 du manifeste (2026-12-04) — lecture L576 des lignes de classe E, aucune suppression
- Lane : `myia-po-2026:CoursIA`
- Ordre : GO `c0208` d'ai-01 (issue #14238) — lecture L576 des classes C et E ; cette tranche sert la classe E, la classe C suit avec le même organe
- Organe : `scripts/ci/measure_branch_cleanup_l576.py` (lecture seule sur le dépôt et le remote ; `--apply` ne réécrit que le manifeste local)
- Population : **170** notes `orphan_no_pr` au manifeste v8, contre 887 têtes `git ls-remote --heads origin` au moment de la mesure (168 présentes, 2 absentes)
- Preuve : quatre ancres, dont l'identité de contenu (égalité de ligne entière, égalité de sujet) et la livraison par `merge_commit_sha` ancêtre de `main` ; les 170 mesures chiffrées sont dans `branch-cleanup-manifest.verdicts.json`, bloc `lecture_l576_classe_e_2026-12-04`, écrit par l'organe (`--verdicts-json`)
- Re-mesure après durcissement des ancres 4b et 4c (première lecture par inclusion) : 0 verdict changé sur 170, 40 ratios déplacés d'au plus 4,1 points, 9 comptages de sujets corrigés
- Versement : 170 notes remplacées, reste du fichier intact, aucune note sans correspondance ; colonnes 1-5 et sha inchangés ; union des clés (branche, sha) inchangée
- Relecture du bloc versé (2026-12-05) : les ancres PR de chaque ligne relues à la base `94e83bd`, chaque jeton re-dérivé de sa ligne seule — la ligne compacte porte désormais ancre, tête, date de fusion et commit de fusion de chaque PR. Seule exception, mesurée : quinze branches `claude/astra-*` ont reçu une PR **après** la lecture (de 17:21Z le 04/12 à 06:10Z le 05/12) ; elles gardent leur lecture et la PR est consignée dans `_prs_posterieures`, pour la relecture suivante
- Empile sur : #30385 (manifeste v8), fusionnée depuis — la PR est à base `main`, la jambe `pr-gate.yml` est due à la tête
- Branche de travail : `chore/14238-tranche7-classe-e-l576`

### v11 du manifeste (2026-12-15) — 54 suppressions sous re-mesure
- Lane : `myia-po-2025:CoursIA`
- Ordre : GO `c0208` d'ai-01 (issue #14238), étapes 3 (suppression des seules lignes `superseded`/`delivered`, bundle publié avant, re-mesure avant le geste) et 4 (les lignes non confirmées rendues en liste)
- Re-mesure : `scripts/ci/measure_branch_cleanup_l576.py` contre `main` `c2ee86484b72`, 84 entrées, bloc `remesure_l576_avant_suppression_2026-12-15_tranche9`
- Bundle : `bundle-14238-tranche9-20261215.bundle`, sha256 `dad94a8ded9b105cbb7470301f0a017654eadb16966bcb8ced4a969f306de89e`, publié sur l'issue à 19:52:08Z (commentaire `7747808535`) avant la première suppression
- Stock distant : 2 154 -> 2 100 têtes ; 0 échec ; manifeste : union des clés (branche, sha) inchangée
- Branche de travail : `chore/14238-tranche9-suppression`

### v12 du manifeste (2026-12-25) — 21 suppressions au delta vide, sous re-mesure
- Lane : `myia-po-2024:CoursIA`
- Ordre : arbitrage d'ai-01 du 19/12 (GO de retrait sur C1, C2, T9-C, E3) ; mandat du 23/12 sur #34019 (aucune des 21 branches n'y figure)
- Re-mesure : `scripts/ci/measure_branch_cleanup_l576.py` contre `main` `7862fc00730`, 21 entrées, bloc `remesure_l576_avant_suppression_2026-12-25_tranche10`
- Bundle : `bundle-14238-lot-deltavide-20261225.bundle`, sha256 `d0b36067d8655414a9129ed09bf7457ecfacf551e5172f129b69c986f24a0483`, publié sur l'issue à 13:43:58Z (commentaire `8067802890`) avant la première suppression
- Stock distant : 4 284 -> 4 266 têtes (3 branches créées concurremment par d'autres lanes) ; 0 échec ; manifeste : union des clés (branche, sha) inchangée
- Branche de travail : `feature/14238-tranche10-lot-deltavide`
