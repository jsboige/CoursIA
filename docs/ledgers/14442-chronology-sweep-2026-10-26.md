# Sweep — chronologie de livraison Git dans les carnets GameTheory (issue #14442)

**Date** : 2026-10-26 · **Lane** : myia-po-2028:CoursIA-2 · **Organe** : `scripts/notebook_tools/audit_workflow_chronology.py`

## Ce que ce ledger documente

L'issue #14442 (défaut 3) demande que le **sweep** des introductions et conclusions de
carnets GameTheory qui justifient leur contenu par la **chronologie de livraison** Git
(renvois à un EPIC / une PR / le fait d'avoir été « livré ») soit **documenté avec une
classification contextuelle et les cas analogues nommés**. Ce ledger est ce document.

Il ne supprime rien : il **mesure**, **classe** et **nomme**. La dé-chronologisation
elle-même est livrée **carnet par carnet** (un PR par tranche) ; la PR associée à ce ledger
livre la première — GT-20, le reliquat nommé par le coordinateur le 25/10.

## Méthode

1. **Détection** — `audit_workflow_chronology.py` parcourt les cellules markdown de la série
   et signale chaque marqueur de chronologie de livraison, avec l'index de cellule et le
   texte matché. Marqueurs : `EPIC #N`, `PR #N`, `Issue #N`, un numéro de PR/issue en
   parenthèse `(#NNNN` (parenthèse fermante facultative), et le past-participe « livré »
   accolé à un numéro / à « sur main ».
2. **Classification contextuelle** — chaque occurrence est **relue dans son contexte**
   (l'issue interdit le fix regex global) et rangée dans l'une de deux classes :

| Classe | Définition | Geste |
|---|---|---|
| **PROVENANCE_UTILE** | le numéro cite une **source** pour un fait / verdict / décision (« Verdict SOTA-OK (#10459) », « parité lib-vs-lib (issue #10382) », « prouvé dans PR #1320 »). Il nomme *d'où vient* l'information. | **conserver** — le retirer perdrait la provenance |
| **CHRONOLOGIE_GIT_A_RETIRER** | le numéro / le « livré » justifie **l'existence / la livraison** du contenu (« Carnet livré par l'issue #20379 », « livré sur main par #13350, commit … », « DISPATCH ai-01, PR #15175, MERGED <ts> »). Il raconte *quand / comment c'est été construit*. | **retirer / reformuler** — ce récit vit dans git, les PR et les issues, pas dans le carnet |

Un pointeur de carnet **sans** numéro (« voir GT-3b », « les murs de GT-3b ») n'est **pas**
signalé : c'est un renvoi pédagogique vers un carnet voisin, pas une chronologie. De même
« promesse livrée à Colonne » (prose française courante) ne matche pas.

**Règle de décision, appliquée à toutes les occurrences** — le critère n'est pas « y a-t-il
un numéro », mais **ce que le numéro localise** :

| Le numéro… | Classe | Exemple |
|---|---|---|
| **localise un artefact nommé** (un module, un lake, une formalisation, une section, un axe de décision, un chantier) | **PROVENANCE_UTILE** | « la formalisation Lean de la Proposition 6 (#12343, §1.1 du 16e) », « Pont industriel (#10382, axe 5) », « C'est exactement ce que fait EPIC #1453 (BG-prover harness) » |
| **narre un état de livraison** (livré, MERGED, DISPATCH, review par, commit, « en cours de livraison », « encore ouverte à la date ») | **CHRONOLOGIE_GIT_A_RETIRER** | « livré sur main par #13350, commit … », « (PR #15175, MERGED 2026-09-09T03:59:10Z) » |
| **est un handle nu** dont l'artefact est **déjà nommé dans la même phrase** | **CHRONOLOGIE_GIT_A_RETIRER** | « le témoin externe `FormalLogic.GLBridge.loeb_schema` (PR #15923) », « Substrat EPITA (#12254) : les personas de `2025-Epita-…` » |
| **justifie l'existence du carnet** (« le consommateur pédagogique qui manquait ») | **CHRONOLOGIE_GIT_A_RETIRER** | « Carnet livré par l'issue #20379 », « `([issue #20379](…))` » |

Conséquence pratique : **on retire le numéro, on garde la phrase.** Le carnet garde
l'information utile (le module, le lake, la source, le verdict) ; ce qui disparaît est le
récit Git. C'est pourquoi la suppression d'un renvoi de provenance serait une **régression
de contenu** — et pourquoi « 0 marqueur » n'est pas un critère de reprise recevable.

## Mesure (série GameTheory, 2026-10-26)

**Deux mesures, à lire ensemble** — la seconde corrige la première.

| | Carnets | `pr_paren` | `issue` | `epic` | `pr` | `livre` | Total |
|---|---|---|---|---|---|---|---|
| **Patron initial** `\(#\d{4,5}\)` | 50 | 42 | 25 | 20 | 17 | 2 | **106** |
| **Patron corrigé** `\(#\d{4,5}\b` | 50 | **47** | 25 | 20 | 17 | 2 | **111** |

- La mesure du sweep est celle du **patron corrigé** : **50 carnets / 111 marqueurs**
  (base `bf1f9c20`), **49 carnets / 107 marqueurs** au head de la tranche
  (`pr_paren` 44 · `issue` 25 · `epic` 19 · `pr` 17 · `livre` 2) — le delta est
  exactement les 4 marqueurs de GT-20 retirés par la tranche.
- **Pourquoi le total a grandi (+5)** : le patron initial exigeait la parenthèse
  **fermante**. Un renvoi suivi d'un commentaire — « (#15399, clos COMPLETED) »,
  « (#10382, axe 5) » — ou non fermé passait sous le radar. La cécité a été mesurée
  (rejeu de l'organe au base et au head, 5 occurrences muettes au base, 4 au head) et
  corrigée dans l'organe lui-même ; les 5 occurrences révélées sont **nommées** dans le
  tableau ci-dessous. Un sweep conduit avec un organe aveugle sur une classe de forme
  ne prouve pas l'exhaustivité de la mesure : c'est la leçon que porte cette révision.
- **La majorité des 111 est PROVENANCE_UTILE** (verdicts SOTA, parités lib-vs-lib,
  « prouvé dans PR #N ») : ces renvois **restent**. La tranche réellement à
  dé-chronologiser est la sous-classe CHRONOLOGIE_GIT_A_RETIRER, nommée ci-dessous. C'est
  précisément pourquoi l'organe signale le candidat mais ne supprime pas : un balayage
  « supprimer tout `#NNNN` » effacerait la provenance.

## Cas analogues nommés (classe CHRONOLOGIE_GIT_A_RETIRER)

Ces carnets portent, dans une introduction ou une conclusion, un **récit de livraison**
qui se dé-chronologise (retirer le « livré par l'issue / la PR / sur main, commit », le
« DISPATCH ai-01 … MERGED <ts> », le « ai-01 dans la review PR #N ») tout en **gardant**
la source et les résultats. Ils forment le backlog de tranches de #14442 :

| Carnet | Cellule(s) | Récit de livraison à retirer |
|---|---|---|
| **GT-20** (livré par la PR associée) | 36 | « l'EPIC #12205 prescrit », « GT-3b (#12213) », « GT-3b livré (#12253) », « GOL-06 … (#12286) » |
| GT-06k FairBot-Loeb — désormais `GameTheory/Dynamics/Dynamics-04b-FairBot-Loeb-Lean.ipynb` | 0, 1, 34 | « Carnet livré par l'issue #20379 », « PR #15923 » |
| GT-13d Optimistic-CFR | 1, 16 | « livré sur main par #13350, commit … », « (socle #13350) », « Voir aussi : #13291 / #13290 / #13350 » |
| GT-06j Bounded-Proofs | 31 | « DISPATCH ai-01, EPIC #15062, PR #15175, MERGED 2026-09-09… » |
| GT-03d Le-Joueur-LLM | 5, 25 | « ai-01 dans la review PR #12295 », « Substrat EPITA (#12254) » |
| GT-13c Safe-Subgame (C#) | 20 | « issue #13468, PR #13480, épilogue en conclusion » |
| GT-11b BayesianGamesExt | 42 | « side-track sur l'issue #4251 (Part of #4038) » |
| GT-09b Commitment-Stackelberg | 24 | « les open games (issue #12212, en cours de livraison) » |
| SocialChoice/10 | 13 | « la PR #21632, encore ouverte à la date » |

### Inventaire complet des 9 tranches — 22 occurrences, classées

Le tableau ci-dessus est un **backlog de tranches** (un carnet, ses cellules, le récit à
retirer). Pour qu'il soit opposable — et pour qu'une tranche ultérieure ne prenne pas un
renvoi de provenance pour une livraison à retirer — il est doublé de l'inventaire
**occurrence par occurrence**, rendu par l'organe **corrigé** sur les **9 carnets à leur
état de base** (`main`, commit `bf1f9c20`) : **22 occurrences**, aucune classe laissée de
côté. Les lignes marquées **[nouveau]** n'étaient pas dans le tableau de tranches.

| # | Carnet | Cell. | Renvoi (base `main`) | Classe | Geste / état |
|---|---|---|---|---|---|
| 1 | GT-20 Chemin-Minimal | 36 | « que l'EPIC #12205 prescrit » | CHRONOLOGIE | traité — #22658 |
| 2 | GT-20 | 36 | « Bruns-Kimmich via GT-3b (#12213, VÉRIFIÉ sur ce substrat) » | CHRONOLOGIE | traité — #22658 |
| 3 | GT-20 | 36 | « chambres / murs / make_tie : GT-3b livré (#12253) » | CHRONOLOGIE | traité — #22658 |
| 4 | GT-20 | 36 | « GOL-06 translateur Life (#12286) » | CHRONOLOGIE | traité — #22658 |
| 5 | GT-06k FairBot-Loeb | 0 | « le niveau **L2** de l'équilibre en programmes de l'**EPIC #15062** « Math for AI Safety » » | **PROVENANCE_UTILE** | **conserver** **[nouveau]** |
| 6 | GT-06k | 0 | « le consommateur pédagogique qui manquait au module `([issue #20379](…))` » | CHRONOLOGIE | traité — #24192 (le lien retiré, la phrase gardée) **[nouveau]** |
| 7 | GT-06k | 1 | « le témoin externe `FormalLogic.GLBridge.loeb_schema` (PR #15923) » | CHRONOLOGIE | traité — #24192 (le n° retiré, l'artefact déjà nommé) |
| 8 | GT-06k | 34 | « le témoin GL noyau-vérifié (L3, lake `formal_logic_lean`, PR #15923) » | CHRONOLOGIE | traité — #24192 (le n° retiré) |
| 9 | GT-06k | 34 | « Carnet livré par l'issue #20379 — le module `ProgramGames.FairBot` a désormais son consommateur pédagogique. » | CHRONOLOGIE | traité — #24192 (le récit de livraison retiré, la seconde phrase gardée) |
| 10 | GT-13d Optimistic-CFR | 1 | « `Info-CFR-Python.ipynb` (livré sur main par `#13350`, commit `0…` » | CHRONOLOGIE | traité — #22874 |
| 11 | GT-06j Bounded-Proofs | 31 | « Issue #15335 (DISPATCH ai-01) » | CHRONOLOGIE | traité — #22661 |
| 12 | GT-06j | 31 | « (PR #15175, MERGED 2026-09-09T03:59:10Z) » | CHRONOLOGIE | traité — #22661 |
| 13 | GT-06j | 31 | « EPIC #15062 Math for AI Safety tranche … » | CHRONOLOGIE | traité — #22661 |
| 14 | GT-03d Le-Joueur-LLM | 5 | « (ai-01 dans la review PR #12295) » | CHRONOLOGIE | retirer |
| 15 | GT-03d | 25 | « **Substrat EPITA** (#12254) : les personas de `2025-Epita-Intelligence-Symbolique` … » | CHRONOLOGIE | retirer le n° — le jeu de personas est nommé juste après |
| 16 | GT-13c Safe-Subgame (C#) | 20 | « …a été porté côté 13b** (issue #13468, PR #13480, épilogue en conclusion) » | CHRONOLOGIE | traité — #22664 |
| 17 | GT-13c | 20 | « (issue #13468, PR #13480 …) » — seconde occurrence, même phrase | CHRONOLOGIE | traité — #22664 |
| 18 | GT-13c | 22 | « Le critère de maturation de l'**Epic #12208** demandait : … » | CHRONOLOGIE | **traité** — la tranche #22664 écrit « Le critère de maturation de **cette série** demandait » **[nouveau]** |
| 19 | GT-11b BayesianGamesExt (Lean) | 26 | « C'est exactement ce que fait **EPIC #1453** (BG-prover harness) sur ce type d'énoncés. » | **PROVENANCE_UTILE** | **conserver** — renvoi croisé qui situe le carnet dans le chantier BG-prover **[nouveau]** |
| 20 | GT-11b | 42 | « L'extension … est étudiée en side-track sur l'issue #4251 (Part of #4038). » | CHRONOLOGIE | traité — #22665 |
| 21 | GT-09b Commitment-Stackelberg | 24 | « les open games (issue #12212, en cours de livraison) » | CHRONOLOGIE | retirer |
| 22 | SocialChoice/10 | 13 | « …est proposé par la PR #21632, encore ouverte à la date » | CHRONOLOGIE | retirer |
| 23 | GT-13d Optimistic-CFR | 16 | « (socle #13350) » — handle nu dans la source *Regret Circuits* | CHRONOLOGIE | traité — #22874 **[nouveau]** |
| 24 | GT-13d | 16 | « Voir aussi : `#13291` (issue dispatcheur), `#13290` (dépendance socle), `#13350` (socle mergé) » | CHRONOLOGIE | traité — #22874 **[nouveau]** |

**Décompte** : 24 occurrences — **22 CHRONOLOGIE_GIT_A_RETIRER**, **2 PROVENANCE_UTILE**
(lignes 5 et 19). Aucune occurrence n'est laissée sans classe.

**Les 6 occurrences que le tableau de tranches ne nommait pas** (lignes 5, 6, 18, 19, 23 et 24)
viennent du fait que le tableau de backlog énumérait des *cellules* (« 0, 1, 34 ») et non des
*occurrences*. L'inventaire ci-dessus corrige la granularité : une tranche qui n'aurait lu
que le tableau de tranches aurait laissé passer les lignes 5, 6, 18, 19, 23 et 24 — dont
**deux renvois de provenance** (5 et 19) qu'une lecture rapide aurait supprimés, ce qui aurait
été une régression de contenu.

**Réconciliation de la ligne 19 (GT-11b, cellule 26)** — la tranche #22665 avait retiré le
numéro d'EPIC au nom de la dé-chronologisation, en conservant « le harness **BG-prover** ».
La classe relue est **PROVENANCE_UTILE**, et la pratique du ledger pour les trois autres
renvois de provenance est de **conserver le numéro** : le renvoi croisé a donc été **rétabli**
dans #22665. Retirer ce numéro n'était pas une dé-chronologisation, c'était une perte de
provenance — la même erreur que les 3 renvois de la section suivante, en plus court.

### Angle mort mesuré de l'organe : les handles nus

Les lignes 23 et 24 (GT-13d, cellule 16) ont été trouvées **à la lecture**, pas par
l'organe : la forme `#13350` **nue** — sans mot-clé `EPIC` / `PR` / `Issue`, sans
parenthèse, sans past-participe « livré » — n'appartient à aucun des cinq marqueurs
de `MARKERS` (`epic`, `pr`, `issue`, `pr_paren`, `livre`). L'organe ne voit donc pas
ces renvois, et une lecture **limitée à la sortie de l'organe** les laisse passer.

La classification les range malgré tout en **CHRONOLOGIE_GIT_A_RETIRER** : « (socle
#13350) » est un handle nu dont l'artefact (le socle, le carnet GT-13) est déjà nommé
dans la même phrase, et la ligne « Voir aussi : #13291 (issue dispatcheur), #13290
(dépendance socle), #13350 (socle mergé) » est un récit de livraison. La règle de
décision du ledger s'applique ; c'est l'**outil** qui est en retard, pas la règle.

Étendre l'organe aux handles nus **n'est pas fait ici** : la forme `#\d{4,5}` nue est
très fréquente dans les 50 carnets de la série et sa presque-totalité relève de la
**provenance** — l'élargissement ferait exploser le décompte et risquerait, comme le
rappel des lignes 5 et 19 le montre, une régression de contenu. C'est une décision à
prendre sur une mesure (fréquence par classe), pas au fil d'une tranche.

### Les 4 occurrences révélées par la correction du patron

Elles n'étaient **pas** visibles au premier sweep : le patron exigeait la parenthèse
fermante. Relevées au head de la tranche, relues dans leur contexte, et classées :

| Carnet | Cellule | Renvoi | Classe | Geste |
|---|---|---|---|---|
| **GT-16g** Populations-Othman-Sandholm | 0 | « le pilote `GameTheory-16e-…` **(#15399, clos COMPLETED)** » | **CHRONOLOGIE_GIT_A_RETIRER** | « clos COMPLETED » est l'**état de livraison** de la PR au moment de l'écriture : inaudible pour un apprenant. Le pointeur vers le carnet 16e (pédagogique) se garde ; le numéro et l'état se retirent. |
| GT-16g | 0 | « La formalisation Lean de la Proposition 6 **(#12343, §1.1 du 16e)** » | PROVENANCE_UTILE | Le numéro **localise** la source de la formalisation (avec sa section) : c'est un renvoi de provenance, pas un récit de livraison. **Conserver.** |
| SocialChoice/01-Arrow (C#) | 31 | « **Pont industriel** (#10382, axe 5) » | PROVENANCE_UTILE | Le numéro nomme la **décision** (l'axe 5 de l'issue) dont le pont est issu. **Conserver.** |
| SocialChoice/04-Computational-Aggregation (C#) | 36 | « **Recette du pont** (#10382, axe 5 PythonNet) » | PROVENANCE_UTILE | Idem — même issue, même axe, même fonction de provenance. **Conserver.** |

Conséquence : la cécité ne cachait **qu'un seul** récit de livraison (GT-16g), mais elle
cachait aussi **trois** renvois de provenance — dont la suppression aurait été une
**régression de contenu**. C'est la mesure qui justifie la règle « l'organe signale,
la lecture classe » : un organe qui classifies lui-même aurait supprimé les trois.

Le **GT-20** est le reliquat que le coordinateur a nommé le 25/10 comme seul actionnable à
l'instant ; les deux autres reliquats de l'issue (GenAI/Texte/10e — GPU + embargo, et
2.14b-XAI — figé par la PR ouverte #21413) sortent du périmètre GameTheory de ce sweep.

## Résidus nommés (non traités par les tranches livrées)

Rien n'est laissé en silence : ce qui n'est pas traité est **nommé** ici.

| Résidu | Où | Pourquoi pas traité | Suite |
|---|---|---|---|
| Commentaire de tête `Fix #17882` | GT-13d, **cellule 2 (code)** | L'organe ne parcourt que les **cellules markdown** ; le corriger suppose d'éditer une cellule de code, donc une **re-exécution complète** du carnet (C.2) — carnet sous OpenSpiel, sorties `tqdm` bridées par un ratchet de volume | Tranche code, à instruire à la prochaine re-exécution du carnet |
| Renvois de GT-06k, GT-09b, GT-03d | cellules 0 / 1 / 34, 24, 5 / 25 | **Levée le 2026-11-02** — voir la mesure de clôture ci-dessous | Traités : GT-06k par #24192, GT-09b par #23254, GT-03d par #22177/#20442 |
| GT-16g | cellule 0 | Issue de suivi dédiée **#22682** | Portée par #22682 |

### Mesure de clôture du résidu « carnets contendus » (2026-11-02)

La barrière inscrite dans ce ledger était « reprise quand ces PRs sont mergées ». Elles le
sont toutes, mesuré à la source plutôt que supposé : **#20442** (2026-10-31T22:23:17Z),
**#22177** (2026-10-29T00:32:18Z), **#22193** (2026-10-29T05:10:12Z), **#22351**
(2026-11-01T04:32:04Z).

Organe rejoué sur les quatre carnets à l'état de `main` (`ba2199363`), plus deux contrôles
de contenu pour distinguer « dé-chronologisé » de « contenu disparu » :

| Carnet (chemin actuel) | Ex-nom | Marqueurs | Contrôle de contenu |
|---|---|---|---|
| `Dynamics/Dynamics-04b-FairBot-Loeb-Lean.ipynb` | GT-06k | **5 → 1** (la provenance `EPIC #15062`) | traité par **#24192** |
| `GameTheory-09b-Commitment-Stackelberg-Python.ipynb` | GT-09b | 0 | « en cours de livraison » présent, `#12212` absent → n° retiré, phrase gardée |
| `Dynamics/Dynamics-10-Joueur-LLM-Python.ipynb` | GT-03d | 0 | « Substrat EPITA » présent, `#12254` / `12295` absents → n° retirés, phrase gardée |
| `SocialChoice/10-Manipulation-Strategique-MultiWinner.ipynb` | SocialChoice/10 | 0 | `#21632` absent, « encore ouverte » absent → renvoi retiré |

Les deux colonnes de droite comptent : un carnet à zéro marqueur peut l'être parce qu'on a
**supprimé la phrase**, ce qui serait une régression de contenu. Ici la substance est
présente dans les trois cas, seuls les numéros sont partis — c'est le geste prescrit.

**Deux carnets ont été renumérotés entre-temps** (GT-06k → `Dynamics-04b`, GT-03d →
`Dynamics-10`) : les chemins de ce ledger se lisent donc sur le nom du carnet, pas sur son
numéro d'origine.

## Portée de la PR associée

- **livré** : l'organe de détection (+ la correction de son patron `pr_paren`) + ce sweep
  documenté + la dé-chronologisation de **GT-20** (cellule 36 : les 4 renvois de livraison
  retirés ; la source bibliographique Robinson & Goforth 1978, les pointeurs de provenance
  GT-3b / GOL-06 et les chiffres structurels 75 / 576 / 5625 / diamètre 12 / géodésiques
  16-2-236 544 conservés) + **l'inventaire complet des 22 occurrences des 9 tranches**,
  chacune avec sa classe (aucune sans classe), et la **règle de décision** qui les
  départage.
- **non livré ici** : la dé-chronologisation de **GT-16g** (seule occurrence CHRONOLOGIE
  révélée par la correction du patron, dans l'issue de suivi nommée #22682) et le défaut 2
  de l'issue (déplacer l'annexe hors de GT-04). Les autres carnets du tableau sont des
  **tranches de suivi** de #14442, chacune dans sa PR : #22661 (GT-06j), #22664 (GT-13c),
  #22665 (GT-11b), #22666 (SocialChoice/10), #22874 (GT-13d), #23254 (GT-09b), #24192
  (GT-06k, désormais `Dynamics-04b`). L'issue reste ouverte ; la PR est
  `See #14442`.

**État des tranches au 2026-11-02** : sur les neuf carnets du tableau de backlog, **huit
sont mesurés à 0 marqueur de la classe CHRONOLOGIE** ; le seul marqueur restant est le
renvoi de provenance `EPIC #15062` de `Dynamics-04b`, délibérément conservé. Le résidu
réel de ce sweep n'est plus GameTheory : c'est **GT-16g** (issue #22682).

## Reprise

```bash
python scripts/notebook_tools/audit_workflow_chronology.py MyIA.AI.Notebooks/GameTheory   # exit 1 si marqueur
```

**Le critère de reprise est « 0 marqueur de la classe CHRONOLOGIE_GIT_A_RETIRER », pas
« 0 marqueur ».** La version initiale de cette section exigeait « 0 marqueur » dans les
cellules de livraison — un critère **inatteignable et faux** : l'organe rend des
*candidats* de classe CHRONOLOGIE **et** de classe PROVENANCE, et un carnet dont la
prose est irréprochable conserve légitimement des renvois de provenance
(« Verdict SOTA-OK (#10459) », « Pont industriel (#10382, axe 5) »). Sur les carnets
cités dans le tableau ci-dessus, « 0 marqueur » rend 0 pendant qu'il reste des
renvois à conserver — et une consigne de reprise qui rend 0 sur un carnet non traité
apprend à la lane qu'elle n'a rien à faire. Le critère est donc **la lecture** : re-passer
l'organe sur le carnet touché, **classer** chaque occurrence qu'il rend, et n'exiger
**0 que sur la classe CHRONOLOGIE_GIT_A_RETIRER**. C'est aussi ce que l'issue demande
(interdiction du fix regex global) et ce que fait l'organe.

