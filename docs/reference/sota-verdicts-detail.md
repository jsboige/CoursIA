# SOTA — détail : mandat verbatim, incidents d'axes, mesures anti-fabrication

> REFERENCE — vivante — dernière révision 2026-12-17

Détail durable de [`.claude/rules/sota-not-workaround.md`](../../.claude/rules/sota-not-workaround.md) (harness-hygiene tier 2). La règle porte les tables opératoires (5 verdicts, interdit, enforcement) et l'exigence nominative des 6 axes ; ce fichier porte la **grille des 6 questions (§2)**, les verbatims, les incidents fondateurs et les mesures qui les justifient.

Registre des audits par famille : [`docs/ledgers/3801-sota-axe2.md`](../ledgers/3801-sota-axe2.md).

## 1. Mandat user 2026-06-21 — les trois messages

> **[msg1]** outil SOTA approprie proprement **installe ou invoque** s'il s'agit d'un service ; sinon, **le brancher avec un coup de main user**, ou **le rebrancher** s'il l'a ete dans le passe, typiquement sur une **machine particuliere avec le bon environnement**.
>
> **[msg2]** tenir un **registre** et **resserrer le harnais ET le comportement de review des bots** (le leur signaler) — pour l'heure le **reflexe reste de chercher des workarounds degrades** plutot qu'installer et corriger ce qu'il faut.
>
> **[msg3]** **qualite des problemes souvent trop basiques** (cf BFS vs A*) — complexifier les pbs actuels ou proposer des pbs additionnels plus complexes pour **faire valoir toutes les capacites des moteurs externes**, la ou des exemples triviaux ne les mettent pas en valeur ; **modulo un temps de traitement raisonnable**.

Les trois prongs de la règle en dérivent directement : msg1 → Prong A (5 verdicts), msg2 → registre #3801 + enforcement bots, msg3 → Prong B (problème non-trivial).

## 2. Checklist 6 axes — grille nominative et origine de la 6ᵉ entrée (#10459)

**Grille de référence — la règle y renvoie par « [detail §2](../../docs/reference/sota-verdicts-detail.md) ».**

`INTRINSIC` déclare une impossibilité : il justifie une substitution durable, invisible pour les auditeurs suivants — d'où la grille nominative, qui rend l'omission visible au reviewer.

**Condition d'entrée, avant la grille** : prouver que l'outil visé n'est pas disponible, par une recherche à la source (dépôt, registre de paquets, page du projet), URL et date dans le body. Une grille remplie « N/A » sur un outil qui existe est un faux `INTRINSIC` (#21121 : TorchLean, public depuis le 2026-05-11).

Chaque verdict `INTRINSIC` doit répondre **nominativement** les 6 axes suivants, par « non applicable, parce que… » ou « oui, mais testé, résultat : ... ». Une réponse « N/A » valide **nomme sa preuve** — ex : « axe 5 N/A parce que la cible n'a pas de binding Python, vérifié sur PyPI au commit SHA … » :

| # | Axe | Question a repondre dans le body PR |
|---|---|---|
| 1 | **Binding .NET / NuGet** | Un package officiel existe-t-il pour la cible ? (ex : `OR-Tools`, `Accord.NET`) |
| 2 | **`P/Invoke`** | Une API C stable est-elle exposee par la lib ? (cf `libtesseract`, `libsodium`) |
| 3 | **CLI `Process.Start`** | Un binaire invocable existe-t-il ? (ex : `gambit`, `minizinc`, `clingo`) |
| 4 | **`IKVM`** (pont Java) | La lib est-elle en Java ? Si oui, est-elle deja shadee ? ([`../ledgers/3801-sota-axe2.md`](../ledgers/3801-sota-axe2.md)) |
| 5 | **`PythonNet`** (pont CPython) **(NEW c.8243)** | **La lib a-t-elle un binding Python ?** Si oui, le pont `.NET → CPython → pyspiel`-like est disponible via `pythonnet 3.0.5` + `Runtime.PythonDLL` — pas d'`INTRINSIC` sans l'avoir teste. |
| 6 | **Lib differente a role equivalent** | Un autre moteur SOTA .NET tient-il le role ? (cf PyMC ↔ Infer.NET, OR-Tools ↔ choco, mealpy ↔ MetaGeneticSharp) |

### Origine de la grille — la 6ᵉ entrée

Trois verdicts `INTRINSIC` OpenSpiel **convergents** dans 3 PRs distinctes (#10390 / #10394 / #10454) — aucun n'avait examiné l'axe **PythonNet**. Aucun des trois auteurs n'a menti ni bâclé : l'axe était simplement absent de la taxonomie d'audit, donc sauté par tous.

Le dépôt certifiait pourtant déjà le pont ailleurs : `MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-09-Building-CLR-Python.ipynb` (PythonNet 3.0.5 + `Runtime.PythonDLL` loading), verdict `SOTA-OK` au ledger #3801. Le user l'a rappelé verbatim le 2026-08-11 :

> « PythonNet pour bridger est tout a fait acceptable, fonctionne plutot bien … overhead negligeable »

**Preuve d'exécution par l'axe 5** — 5 PRs **MERGED** sur `main` posant le pont `.NET → CPython → pyspiel` :

| PR | Mesure livrée |
|---|---|
| #10464 | CFR exploitability **0.008226** |
| #10470 | MCTS **action = 4** |
| #10496 | rollout Kuhn poker |
| #10585 | `kuhn_poker` **NashConv 0.0230** |
| #10598 | stratégie axelrod |

Plus la précédente SK-09 (documentée au ledger). La porte était fermée à tort ; elle est désormais **prouvée**, avec cinq mesures distinctes.

**Ce que l'incident enseigne.** C'est la **deuxième** omission d'axe (la première était `IKVM`, pont Java). Deux occurrences de la même classe démontrent qu'une règle non explicite ne se corrige pas par plus de vigilance : elle demande un **organe** — ici la checklist nominative, qui rend l'omission visible au reviewer au lieu de dépendre de ce que l'auteur pense à examiner. Cf [[taxonomy-omission-propagates-to-every-auditor]] et [[rule-needs-an-organ-not-more-vigilance]].

## 3. Prong B — mesurer la discrimination AVANT de clamer « l'heuristique échoue »

Un enrichissement Prong-B ne se déclare pas sur un **pitch plausible** : on **mesure** d'abord la discrimination firsthand (installer le solveur — règle F — et comparer résultat-heuristique vs optimum exact sur le graphe candidat). Un pitch non mesuré est une violation G.9 en attente d'être livrée.

### Cas canonique corrigé — BFS vs A* sur coût uniforme (planners-3)

L'instance qui fonde la formulation Prong-B de la règle : un notebook `planners-3` démontrait **A\*** sur un graphe à **coût uniforme**, où A\* **dégénère exactement en BFS** — l'heuristique n'y discrimine rien, et la sortie ne montrait donc pas la capacité annoncée. Le correctif (commit `8905f8845`) remplace le terrain par un graphe **pondéré** où l'heuristique change l'ordre d'exploration, rendant la supériorité d'A\* **visible dans la sortie**.

C'est le gabarit des pièges de la même famille : un Z3 sur une contrainte qu'un `if` résout, un planner sur un plan linéaire sans parallélisme, une métaheuristique sur une fonction convexe à optimum unique. Dans chacun, le moteur SOTA *tourne* — il n'est simplement mis en valeur par rien.

### Anti-exemple vérifié firsthand (c.598, ortools 9.15 + networkx 3.4.2)

Le pitch : « les heuristiques gloutonnes ratent le nombre chromatique sur les graphes de Mycielski, donc CP-SAT est essentiel ».

La mesure : sur M_3 (C5), M_4 (Grötzsch), M_5, la coloration gloutonne **et** DSATUR **avec l'ordre networkx par défaut** trouvent **le** χ exact (3 / 4 / 5). Le folklore « greedy rattrape sur Mycielski » **ne reproduit pas** ici — il exige des ordres de sommets adversariaux qu'un notebook pédagogique ne construit pas. S'en servir comme cas Prong-B de coloration = fabriquer un enrichissement faux.

Le vrai cas discriminant pour CP-SAT en coloration est le **graphe aléatoire dense Erdős-Rényi G(n, p ≥ 0.3)**, où greedy utilise strictement plus de couleurs que χ — et `App-02-GraphColoring-Python` le démontre déjà (cellule benchmark : n = 200, greedy = 22 / DSATUR = 19 / CP-SAT = 18).

### Faux signal technique — grep MiniZinc

Un notebook MiniZinc couvre l'optimisation via la syntaxe `solve minimize obj;` (**chaîne dans le modèle**), pas via `.minimize(` Python. Un `grep '.minimize('` renvoie `opt=0` sur des notebooks qui traitent bel et bien l'optimisation. Pour MiniZinc, grepper `solve (min|max)imize` dans les chaînes de modèle.

## 4. Registre axe-2 — critère de fin et pièges de dénombrement

Une entrée de registre est une **section `## Entry #NNN — <Famille> (owner <lane>, c.NNN)`** dans
[`docs/ledgers/3801-sota-axe2.md`](../ledgers/3801-sota-axe2.md), la « Convention d'entrée » se lit en
tête du fichier, et l'entrée arrive **par PR** — jamais en commentaire d'issue : sept entrées ont été
postées sur l'EPIC #3801 après sa fermeture (la dernière le 2026-08-07) ; aucune requête `--state open`
ne les atteint et un `grep` d'auditeur sur le dépôt ne les voit pas.

**Critère de fin de l'axe-2** — trois conditions, toutes vérifiables :

1. **chaque famille de notebooks du dépôt porte une entrée** ;
2. **chaque entrée porte un verdict agrégé** (un des 5) ;
3. **chaque verdict != `SOTA-OK` est soldé** : soit une PR de fix **mergée** citée dans l'entrée, soit un
   `INTRINSIC` établi par la checklist 6 axes (section 2).

La condition 1 se **mesure**, elle ne se recopie pas :

```bash
grep -c '^## Entry #' docs/ledgers/3801-sota-axe2.md          # entrées au registre
grep -oE '^## Entry #[0-9]+ — [^(]+' docs/ledgers/3801-sota-axe2.md   | sed 's/^## Entry #[0-9]* — //;s/ *$//' | sort -u          # familles couvertes
```

**Piège du grain** : le ledger indexe par **famille** (`Search`, `Tweety`), pas par répertoire — comparer
son compte à un `find MyIA.AI.Notebooks -name '*.ipynb'` agrégé par répertoire donne deux nombres qui ne
se soustraient pas.

**Piège des « Cumul entries »** : il y en a **deux**, tous deux périmés (mesure du 2026-09-03) — `## Cumul
entries` (l.485) s'arrête à l'entrée **8** (2026-07-10) et `### Cumul entries (registre axe-2 SOTA)`
(l.854) à l'entrée **22** (2026-07-11), alors que le fichier porte **30** entrées. Le plus récent
sous-compte d'un facteur ~1,4 ; le plus ancien, d'un facteur ~3,8. Rafraîchir et **fusionner les deux
tableaux en un seul** est un grain à part (le fichier dépasse #14519).

## 5. Évaluer un claim externe — la source réelle n'est pas le papier qu'une issue cite

Un audit d'axe-2 part parfois d'une **issue qui cite un papier**. Le premier geste n'est pas de lire le papier : c'est de **vérifier que les chiffres invoqués y sont**. Sur l'évaluation BDH (Dragon Hatchling, #14489, 2026-09), les trois nombres mis en avant par l'issue étaient **tous absents** du papier de 62 pages cité — recherche du fulltext extrait (~250 K caractères) sur `ARC`, `Sudoku`, `BABILong`, `pass@2`, `29.5`, `97.4`, `150M`, `134M` → **0 occurrence**. Ils venaient de trois endroits différents : un **second papier** et son blog (ARC-AGI), le **README d'un dépôt** qui déclare lui-même ne pas reproduire le résultat (Sudoku), et la **page d'accueil commerciale** (BABILong, ni papier ni méthodologie).

Trois conséquences durables, applicables à tout audit de claim externe :

1. **Tracer chaque headline à sa source réelle, une par une.** Une issue qui cite un papier ne prouve pas que le papier porte ses chiffres ; les regrouper en un seul « le papier dit » fabrique un verdict faux, dans les deux sens — on crédite le papier d'un résultat qu'il n'a pas, et on instruit à charge un travail qui divulgue honnêtement ses limites.
2. **Lire ce que la source avoue.** Les nombres étaient exacts et les préconditions écrites noir sur blanc ; c'est la reprise qui les efface : coût calculé comparé à des coûts d'API, « independent evaluation » conduite par des co-auteurs sans accès aux poids, page d'accueil portant elle-même « pending final contamination checks », mixture d'entraînement incluant le set d'évaluation. **Fidèle sur les nombres, perte par complaisance sur le contexte** est un verdict distinct de **fabriqué** — confondre les deux disqualifie l'audit au lieu du claim.
3. **Séparer le claim du produit.** Un artefact reproductible (un dépôt public qui tourne) et des benchmarks produit non reproductibles (implémentation interne, recipe propriétaire) coexistent dans le même dossier : le verdict est `RECOVERABLE-LOCAL` sur l'un et `INTRINSIC` sur l'autre, établis par l'**échec des voies d'accès** — la voie manquante est l'**artefact** (poids, recipe), pas un binding (section 2).

La forme du livrable qui rend ces verdicts relisibles est une **note datée**, avec son axe de révision échéancé : l'évaluation BDH se re-joue vers 2027-03 sous quatre conditions nommées, et elle le dit elle-même. Protocoles, mesures et conditions : [`2026-09-15-bdh-evaluation.md`](../transients/2026-09-15-bdh-evaluation.md).

## Voir aussi

- [`.claude/rules/sota-not-workaround.md`](../../.claude/rules/sota-not-workaround.md) — la règle (tables opératoires)
- [`docs/ledgers/3801-sota-axe2.md`](../ledgers/3801-sota-axe2.md) — registre des audits par famille
- [`.claude/rules/secrets-hygiene.md`](../../.claude/rules/secrets-hygiene.md) règle 6 — Stop & Repair (triage cause A/B/C + incidents)
- [`.claude/rules/pr-review-discipline.md`](../../.claude/rules/pr-review-discipline.md) §H — enforcement bots

## Déporté de .claude/rules/organ-first-implementation.md — amincissement #29600 (2026-11-30)

Passages retirés du fichier auto-chargé `.claude/rules/organ-first-implementation.md` (base `83ea37b2d36c`), recopiés verbatim avec leur numéro de ligne d'origine. Le fichier garde la prescription ; ce qui part ici, ce sont les récits, motifs, historiques datés et renvois de provenance.

### slim-29600-organ-source-13564

Ligne(s) 3 d'origine, verbatim :

```text
S'applique à toute PR qui ajoute ou modifie une implémentation de sémantique dans une série de notebooks, quand une **autre série du dépôt possède déjà l'organe** correspondant (librairie, lake, module, service). Source : proposition #13564 (sign-off user requis à l'ajout — voir l'issue pour le constat et les trois occurrences fondatrices).
```

### slim-29600-organ-forme-13568

Ligne(s) 21 d'origine, verbatim :

```text
Toute série, pas seulement `IIT/` — le défaut existe partout (« un notebook Search qui refait du SMT plutôt que d'appeler Z3 »). La forme visée, validée par #13568/#13569 : **la série demandeuse pose le problème, l'organe natif calcule**, et l'écart entre organes est rapporté plutôt que moyenné.
```

### slim-29600-organ-greffe2

Ligne(s) 25 d'origine, verbatim :

```text
Une **copie pédagogique déclarée** (montrer comment marche Dung en quelques lignes) est légitime : elle se déclare par **une phrase dans le body** (« copie pédagogique déclarée, motif : … ») et satisfait alors les questions 1-2 par construction. Jamais de skip silencieux ; une copie déclarée qui **dure** (plusieurs notebooks consommateurs) devient une extraction à demander à la série source (question 3) — cf. le cas Greffe2/STRIPS, contrôle positif de l'audit 2026-09-10.
```

### slim-29600-organ-wikilink

Ligne(s) 29 d'origine, verbatim :

```text
La règle ne vit que par son détecteur ([[rule-needs-an-organ-not-more-vigilance]]) : `scripts/audit/detect_organ_duplication.py` (spec, contrôles et acceptance : **#16776**) — repère dans un diff les symboles qui collisionnent avec l'API publique des organes de séries (`grounded_extension`, `sparql_update`, `plan`, `posterior`, …), avec contrôle positif sur le cas Greffe2 et exemption des copies déclarées. Jusqu'à son merge, les reviewers appliquent les 5 questions à la main.
```
