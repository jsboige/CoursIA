# sudoku_lean — soundness de la propagation de contraintes (Lean 4)

## Hook

`naked single` et `hidden single` accélèrent les solveurs Sudoku en **éliminant des
candidats impossibles** dès qu'une valeur est placée. Mais cette élimination est-elle
**sûre** ? Ce lake prouve formellement que la réponse est **oui** : aucune solution
valide n'est perdue par propagation — la règle ne fait que rendre **explicite** ce que
l'invariant « toutes-distinctes par portée » impose déjà.

Voir `See #4055` (roadmap Lean `See #4038`). Coordination `See #2978` vérifiée :
l'angle Lean de #2978 est la terminaison de reconnaisseur regex (`finiteness-derivatives`),
sans chevauchement avec la propagation/exact-cover formalisés ici.

## Comment lire ce README — que préserve une élimination ?

Partez d'une solution complète compatible avec les indices, puis masquez les chiffres que le joueur ignore. Une règle de propagation retire un candidat. La preuve doit permettre d'affirmer que le chiffre masqué de **toute** solution compatible reste dans le domaine. Gardez cette formulation en tête en passant du [solveur de Norvig](../Sudoku-07-Norvig-Python.ipynb) aux [stratégies humaines](../Sudoku-08-HumanStrategies-Python.ipynb).

Un chiffre imposé dans une case exclut sa présence chez les voisines. Un chiffre qui ne peut apparaître qu'à un endroit d'une ligne impose à son tour la valeur de cette case. Dans le [module des singles](Sudoku/Singles.lean), cherchez à quel endroit de la seconde justification intervient l'obligation de placer le chiffre quelque part. L'absence de répétition prend ici toute sa force parce que la portée doit être complète.

## À qui

Ce lake s'adresse à trois publics, par ordre de dépendance :

- **Lecteur du cours Sudoku** qui veut comprendre **pourquoi** les règles de
  propagation fonctionnent — pas seulement les utiliser.
- **Lecteur intéressé par la formalisation en Lean 4** d'un problème CSP concret et
  minimal : un Sudoku (ou plus généralement tout CSP « à portées toutes-distinctes »)
  tient en quelques types de base, deux théorèmes de soundness, et une clé de voûte.
- **Lecteur venant d'un autre lake frère** (`Coherence`, `Utility`) qui cherche un
  exemple du **pattern commun** « une direction prouvée, la réciproque ouverte
  documentée ».

## Objectifs

1. Prouver la **soundness** des deux règles canoniques (`naked_single_sound`,
   `hidden_single_sound`) sans `sorry` ni axiome non standard.
2. Formaliser **abstraitement** la structure de contraintes — le 9×9 concret (27 portées)
   est une instance, non un cas spécial.
3. Identifier la **clé de voûte** (`peer_excludes_value`) sur laquelle reposent les deux
   théorèmes, pour rendre la déduction auditable d'un seul coup d'œil.
4. Documenter honnêtement les **jalons ouverts** (complétude du système de règles,
   minimum 17 indices) — non `sorry`-backed.

## Notebooks

Ce lake est un **livrable formel**, pas une série de notebooks. Il **fonde** les
solveurs pédagogiques de la série `Sudoku` :

- `Sudoku-01-Backtracking-CSharp.ipynb` — backtracking C#/.NET.
- `Sudoku-10-ORTools-CSharp.ipynb` — OR-Tools.
- Solveurs Python et Infer.NET (voir `Sudoku/README.md`).

Lake = livrable formel, `lake build` = preuve d'exécution (convention des lakes frères).

## Parcours

| Profil | Étapes |
|--------|--------|
| **Lecteur du cours** | Motivation → Concepts → Théorie → [Statut](#statut) |
| **Lecteur Lean** | Concepts → Théorie → [Modules](#modules) → [Build](#build) |
| **Lecteur déjà familiarisé avec un lake frère** | Théorie → [Statut](#statut) → [Annexes](#annexes) |

## Prérequis

- **Lean 4** `v4.33.0` (`leanprover/lean4`) — toolchain (migrée par #14773 ; le README
  documentait encore `v4.31.0-rc1` alors que le fichier portait `v4.32.1`).
- **Mathlib4** `db584cd6d46c92f209a44c0f1c829460d327499d` (pin FLT, #14773) — théorie des
  `Finset`, injectivité sur un ensemble, images finies.
- **`lake`** (via `elan`) — orchestrateur de build.
- **WSL** requis pour un build complet sur Windows (WDAC workaround sur le filesystem
  natif). Depuis WSL : `lake build Sudoku`.

Aucune autre dépendance que Mathlib4. Le premier build est lourd (cache Mathlib) ;
les builds suivants utilisent le cache.

## Limitations

- **Réduction Sudoku ⇔ couverture exacte** (Knuth, 4 familles de contraintes :
  cellule, ligne-valeur, colonne-valeur, bloc-valeur) — l'équivalence des ensembles de
  solutions est **prouvée** (`Sudoku.ExactCover.sudoku_iff_exact_cover`, sous
  l'hypothèse « pleine maison » que le 9×9 satisfait) ; le paragraphe d'octobre qui la
  disait ouverte était périmé.
- **Complétude** du système des règles — les naked/hidden singles ne suffisent pas à
  résoudre tout Sudoku (d'où le recours au backtracking). `Sudoku.Stalled` établit un
  témoin d'arrêt : un état qui garde des solutions compatibles alors qu'aucune des
  quinze règles comptées par `rule_class_coverage.py` ne s'y applique. Ce témoin a
  deux solutions. `Sudoku.StalledUnique` formalise l'instance **non dégénérée** que
  la mesure fournit — un état 9×9 réel à **solution unique** (23 cases libres,
  48 candidats) dont le noyau Lean **refuse** les prémisses du naked single et du
  hidden single (`stalledUnique_singles_stop`) ; l'unicité y est certifiée par
  l'organe `scripts/stalled_unique_witness.py`, pas prouvée en Lean, et les six
  autres familles de règles (ensembles nus et cachés, candidats verrouillés,
  poissons, ailes) n'y sont pas réfutées. La complétude du système reste donc
  **ouverte**, non `sorry`-backed.
- **Minimum 17 indices** — résultat de calcul massif (recherche exhaustive),
  **non formalisable**, explicitement **hors scope**.
- Cette structure (soundness prouvée + réduction prouvée + complétude ouverte
  documentée) est cohérente avec les lakes frères `Coherence` / `Utility` du même
  programme : une direction prouvée, la réciproque ouverte.

## Concepts

- **Naked single** — une cellule dont le seul candidat restant est `v` doit contenir
  `v`.
- **Hidden single** — une valeur qui ne peut aller que dans une seule cellule d'une
  portée doit y aller.
- **Portée (scope)** — un sous-ensemble de cellules soumises à la contrainte
  toutes-distinctes (ligne, colonne, bloc dans un Sudoku 9×9).
- **IsSolution** — invariant fondamental : `σ` (affectation candidate) est injective sur
  chaque portée.
- **Peer** — deux cellules distinctes partageant au moins une portée.
- **Soundness** — propriété d'une règle : **aucune solution valide n'est éliminée**.

## Motivation

Les solveurs Sudoku enseignés dans la série `Sudoku` (backtracking, OR-Tools, .NET,
Infer.NET) accélèrent la résolution en **propageant** les contraintes : dès qu'une
valeur est placée, on élimine les candidats devenus impossibles. Deux règles
canoniques :

- **Naked single** — une cellule dont le seul candidat restant est `v` doit contenir `v`.
- **Hidden single** — une valeur qui ne peut aller que dans une seule cellule d'une
  portée doit y aller.

Ce module prouve que ces règles sont **saines** : éliminer un candidat par propagation,
c'est éliminer une affectation qu'**aucune solution n'utilise**. La propagation ne
« devine » jamais — elle ne fait que rendre explicite ce que l'invariant
« toutes-distinctes par portée » impose déjà.

## Théorie

### Modèle abstrait (0 sorry)

La modélisation est **abstraite sur la structure de contraintes** : un Sudoku (plus
généralement tout CSP « à portées toutes-distinctes ») = un type de cellules `ι`, un type
de valeurs `V` (tous deux finis), et un ensemble de **portées** `Scopes` (chacune un
`Finset` de cellules). Le 9×9 concret (27 portées : 9 lignes, 9 colonnes, 9 blocs) en
est une **instance**, non un cas spécial — les théorèmes valent pour toute structure de
ce type.

*La pyramide abstraite du modèle : les types de base `ι`/`V` et les portées `Scopes`
portent l'invariant toutes-distinctes `IsSolution`, dont découlent les deux outils de
propagation `IsPeer` et `PresentIn` :*

```mermaid
flowchart TD
    TYPES["Types de base<br/>cellules ι, valeurs V  <i>(finis)</i>"]
    SCOPES["Scopes = Finset (Finset ι)<br/>portées toutes-distinctes"]
    AD["AllDistinctOn σ s<br/><i>σ injective sur la portée s</i>"]
    SOL["IsSolution scopes σ<br/><i>invariant fondamental : toutes-distinctes sur chaque portée</i>"]
    PEER["IsPeer scopes c c'<br/><i>c, c' distinctes partageant une portée</i>"]
    PRES["PresentIn σ s v<br/><i>v apparaît dans la portée s</i>"]
    INST["9×9 concret<br/>27 portées (9 lignes · 9 colonnes · 9 blocs)<br/><i>instance, non cas spécial</i>"]

    TYPES --> SCOPES --> AD --> SOL
    SOL --> PEER
    SOL --> PRES
    SOL -.-> INST
```

### Soundness prouvée

**`Sudoku/Basic.lean`** — primitives :
- `Scopes` (= `Finset (Finset ι)`), `Solution` (= `ι → V`).
- `AllDistinctOn σ s` — `σ` injective sur la portée `s` (aucune valeur répétée).
- `IsSolution scopes σ` — `σ` toutes-distinctes sur chaque portée (invariant fondamental).
- `IsPeer scopes c c'` — `c` et `c'` distinctes partageant une portée.
- `PresentIn σ s v` — `v` apparaît dans la portée `s`.

**`Sudoku/Propagation.lean`** — soundness (0 sorry) :
- `peer_excludes_value` — **clé de voûte** : une cellule `c` portant `v` exclut `v` de
  toute cellule paire `c'` dans toute solution (`σ c' ≠ v`). Preuve : `c, c'` partagent
  une portée `s` ; toutes-distinctes sur `s` ⟹ `σ c = σ c'` impliquerait `c = c'`,
  contredisant `c ≠ c'`.
- `naked_single_sound` — si toutes les valeurs sauf `v` sont portées par des paires de
  `c`, toute solution place `v` en `c` (la cellule n'a plus que `v` comme candidat).
- `hidden_single_sound` — si `v` est présente dans la portée `s` et exclue de toute
  autre cellule de `s`, toute solution place `v` en l'unique cellule restante `c`.

Chaque théorème se réduit à la clé de voûte `peer_excludes_value` par un argument par
l'absurde : un candidat « exclu » apparaîtrait sur une paire, ce que la clé de voûte
interdit.

*La déduction sound, de la clé de voûte jusqu'aux deux règles canoniques — chacune
réduite à `peer_excludes_value` par l'absurde :*

```mermaid
flowchart TD
    INVAR["IsSolution scopes σ<br/><i>toutes-distinctes par portée</i>"]
    KEY["peer_excludes_value  <b>— clé de voûte</b><br/>c porte v ∧ c' paire de c  ⟹  σ c' ≠ v<br/><i>partagent une portée ⟹ σ c = σ c' ⟹ c = c'</i>"]
    NAKED["naked_single_sound<br/><i>toutes valeurs ≠ v portées par des paires de c</i><br/>⟹ σ c = v"]
    HIDDEN["hidden_single_sound<br/><i>v présente en s, exclue ailleurs dans s</i><br/>⟹ σ c = v (unique restante)"]

    INVAR --> KEY
    KEY -->|"absurde : candidat exclu apparaîtrait sur une paire"| NAKED
    KEY -->|"absurde : idem sur la cellule restante"| HIDDEN
```

## Approfondissements — passer d'une case à un ensemble

Deux cases d'une ligne n'admettent toutes deux que 3 et 7. On ignore laquelle vaut 3, mais ces deux chiffres sont réservés et disparaissent des autres domaines de la ligne. Renversez maintenant le point de vue. Si 3 et 7 n'ont de place que dans ces deux cases, on peut en retirer les autres chiffres. La paire nue et la paire cachée partent de deux informations différentes pour exploiter la même obligation de placement.

Les [candidats verrouillés](Sudoku/LockedCandidates.lean) font intervenir deux portées. Si, dans un bloc, toutes les places possibles du 7 tombent sur une même ligne, le reste de la ligne peut perdre ce candidat. Dans le [carnet Lean](../Sudoku-19-Lean-Propagation-Lean.ipynb), identifiez les hypothèses sur les domaines et sur le recouvrement des portées. Revenez ensuite au tableau de couverture des règles. Chaque résultat autorise une transformation locale. La terminaison d'une stratégie qui les enchaîne et l'unicité de la solution initiale demandent chacune leur propre argument.

## Portée

La formalisation porte sur **tout CSP à portées toutes-distinctes** : pas seulement
le Sudoku 9×9 (qui n'est qu'une instance), mais aussi :

- **Sudoku NxN** — généralisation triviale (même `Scopes` 3·N portées, valeurs
  `{1, ..., N²}`).
- **Latin squares** — cas limite du Sudoku NxN sans blocs.
- **Tout CSP où les contraintes s'expriment comme `AllDistinctOn σ s`** — le théorème
  reste valide sans modification.

Le 9×9 concret est strictement une **instance**, non un cas spécial — c'est la force
de la modélisation abstraite sur `Finset (Finset ι)`.

## FAQ

### Pourquoi `peer_excludes_value` est-elle la « clé de voûte » ?

Parce qu'elle **factorise** les deux théorèmes de soundness. Naked et hidden single
se réduisent à « un candidat exclu ne peut pas apparaître sur une paire » par
l'absurde — ce que `peer_excludes_value` garantit exactement. Une seule preuve, deux
applications.

### Pourquoi formaliser `IsPeer` et `PresentIn` séparément ?

`IsPeer` = relation structurelle entre cellules (calculable à partir de `Scopes`).
`PresentIn` = prédicat sur l'affectation candidate (`σ c ∈ s ?`). Les deux jouent
des rôles distincts dans la soundness : `IsPeer` pour exclure une valeur d'une paire,
`PresentIn` pour vérifier qu'une valeur est dans une portée donnée.

### Pourquoi Mathlib et pas une réimplémentation ?

`Finset`, `injective`, `Set.image` — toutes les briques élémentaires sont dans
Mathlib et bien auditées. Réimplémenter exposerait à des bugs subtils sur la
finitude (utilisée dans la preuve de `hidden_single_sound`) et violerait la
convention lakes frères (Mathlib4 obligatoire).

### Pourquoi pas `decide` / `decidable` ?

Le module n'utilise pas `decide` car la soundness est une **propriété universelle**
(« pour toute solution, … ») et non une **décision booléenne**. `decide` ne
s'applique pas aux quantifications universelles sur des types non-`Decidable`.

### Pourquoi 0 axiome non standard ?

Les axiomes utilisés sont `[propext, Classical.choice, Quot.sound]` — les standards
Mathlib4 (cf. `mathlib4/Mathlib/Init.lean`). Pas de `sorryAx`, pas d'axiome ad-hoc.
La soundness est **prouvée**, pas postulée.

## Conclusion

`sudoku_lean` prouve que les règles de propagation `naked single` et `hidden single`
sont **sound** : aucune solution valide n'est éliminée. La modélisation abstraite
(`Scopes`, `IsSolution`, `IsPeer`, `PresentIn`) sur `Finset (Finset ι)` permet de
couvrir tout CSP à portées toutes-distinctes, dont le Sudoku 9×9 n'est qu'une
instance. La clé de voûte `peer_excludes_value` factorise les deux théorèmes —
auditable en un coup d'œil. La réduction exact-cover est prouvée ; les jalons ouverts
(complétude du système de règles, minimum 17 indices) sont documentés honnêtement,
**non `sorry`-backed**.

Pattern réutilisable pour les lakes frères : **une direction prouvée + la réciproque
ouverte documentée**.

## Annexes

### Statut

- **Toolchain** : `leanprover/lean4:v4.33.0` (migrée par #14773)
- **Sorry** : **0** sur l'ensemble du module.
- **Build** : `lake build Sudoku` (dépend de Mathlib4)
- **Dépendances** : Mathlib4 (`db584cd6d46c92f209a44c0f1c829460d327499d`, pin FLT #14773) —
  théorie des `Finset`, injectivité sur un ensemble, images finies.
- **Axiomes** : `[propext, Classical.choice, Quot.sound]` (standards Mathlib, pas de
  `sorryAx`) sur les théorèmes du lake.

### Modules

| Fichier | Contenu |
|---------|---------|
| `Sudoku/Basic.lean` | Types abstraits — `Scopes`, `Solution`, `AllDistinctOn`, `IsSolution`, `IsPeer`, `PresentIn`. |
| `Sudoku/Propagation.lean` | **Clé de voûte** `peer_excludes_value` + soundness `naked_single_sound`, `hidden_single_sound` (0 sorry). |
| `Sudoku/ExactCover.lean` | Réduction Sudoku ⇔ couverture exacte (Knuth) — `sudoku_iff_exact_cover`, `solution_imp_exact_cover`, `exact_cover_imp_solution`. |
| `Sudoku/Certificate.lean` | Certificats DLX concrets vérifiés par le lake — `sudokuScopes`, `checkCertificate`, `checkOk_givesSolution`. |
| `Sudoku/State.lean` | États partiels — `State`, `Compatible`, `HasUniqueSolution`, `Candidate`, `Extends`. |
| `Sudoku/Step.lean` | Étapes d'inférence justifiées — `Board`, `Effect`, `Justified`, `justified_preserves`, `traceJustified_preserves`. |
| `Sudoku/Singles.lean` | Les deux singles reliés à l'état — `candidateBoard`, `CandidatesComplete`, `naked_single_justified`, `hidden_single_justified`. |
| `Sudoku/NakedSets.lean` | Les ensembles nus — `NakedCombo`, `naked_combo_elim_justified`, `naked_pair_elim_justified`, `naked_triple_elim_justified`, `naked_quad_elim_justified`. |
| `Sudoku/HiddenSets.lean` | Les ensembles cachés — `HiddenCombo`, `hidden_present_of_full_house`, `hidden_combo_elim_justified`, `hidden_pair_elim_justified`, `hidden_triple_elim_justified`, `hidden_quad_elim_justified`. |
| `Sudoku/LockedCandidates.lean` | Les candidats verrouillés — `Locked`, `Locked.cell_of`, `locked_elim_justified`, `pointing_elim_justified`, `claiming_elim_justified`, `locked_elim_justified_nine`. |
| `Sudoku/Chains.lean` | Chaînes et motifs associés : `skyscraper`, `two_string_kite`, `remote_pairs`, `x_chain` et `simple_coloring`. |
| `Sudoku/CaseBounded.lean` | Chaîne XY, W-Wing et rectangle vide — `xy_chain_elim_justified`, `w_wing_elim_justified`, `empty_rectangle_elim_justified`, avec témoins et contre-exemples. |
| `Sudoku/FinnedFish.lean` | Poissons à ailerons — `finned_elim_justified`, `finned_x_wing_elim_justified`, `finned_swordfish_elim_justified`, avec témoin et contre-exemples. |
| `Sudoku/Fish.lean` | Les poissons — `Fish`, `Fish.IsSpot`, `fish_elim_justified` (n bases → n couvertures), `fish_preserves`, les instances `x_wing_elim_justified`, `swordfish_elim_justified`, `jellyfish_elim_justified`, `fish_elim_justified_nine` + témoins et contre-exemples. |
| `Sudoku/Rectangles.lean` | Rectangles d'unicité : types 1 à 4 et 6 de `UniqueRectangle` (le type 2 : deux coins lâches portant `{a, b, c}` ; le type 3 : deux coins lâches alignés et `|E| - 1` cases de la ligne portant des candidats de `E` ; le type 4 : deux coins lâches alignés dont la valeur visée n'a, dans la portée, que ces deux places possibles — la portée est une maison pleine et aucune case fixée de la portée ne porte déjà `v` ; le type 6 : deux coins serrés en diagonale dont la valeur visée n'a, dans les deux lignes et les deux colonnes, que les coins pour places possibles — les deux lignes et les deux colonnes sont des maisons pleines et aucune case fixée ne porte déjà `v`), `HiddenRectangle`, type 1 d'`AvoidableRectangle` (sous unicité de l'état initial) ; `RectangleGeometry.partner`, `unique_rectangle_elim_justified`, `unique_rectangle_type2_elim_justified`, `unique_rectangle_type3_elim_justified`, `unique_rectangle_type4_elim_justified`, `unique_rectangle_type6_elim_justified`, `hidden_rectangle_elim_justified`, `avoidable_rectangle_elim_justified` + témoins et contre-témoins. |
| `Sudoku/Uniqueness.lean` | L'unicité de solution — `UniqueSolution`, `UniqueExactCover`, `unique_solution_iff_unique_exact_cover`, `notUniqueSolution_of_two` + cas négatif `uniqueSolution_not_imp_uniqueExactCover`. |
| `Sudoku/Wings.lean` | Les ailes — motifs `XYWing`/`XYZWing`, soundness `xy_wing_elim_justified`, `xy_wing_preserves`, `xyz_wing_elim_justified`, `xyz_wing_preserves` + témoins (`witness_*_fires`) et contre-exemples (cible aveugle à l'aile / au pivot). |
| `Sudoku/TraceCheck.lean` | Le checker calculable des prémisses et le rejeu d'une trace — `Scope9`, `isPeer9`, `candB`, `StepCert` des quinze règles, `checkStep`, `checkTrace` ; témoins décidés par le noyau : `trace_corpus_acceptee` (52 pas), `trace_faussee_valeur`, `trace_faussee_portee`. |
| `Sudoku/Stalled.lean` | Le témoin d'un état où les règles s'arrêtent — `stalledScopes` / `stalledState` (`Fin 2`), `stalled_two_solutions`, `stalled_not_unique`, `stalled_no_place`, `stalled_no_elim`, `stalled_system_stops`, huit enveloppes `stalled_no_*` pour les quinze règles ; la question d'un arrêt à solution unique est écrite dans la docstring. |
| `Sudoku/StalledUnique.lean` | Le témoin d'arrêt **non dégénéré** de T7 étape 2 — un état 9×9 réel (23 cases libres, 48 candidats), sa solution unique, la compatibilité, la réfutation par `decide` des prémisses du naked single et du hidden single (`stalledUnique_no_naked_single`, `stalledUnique_no_hidden_single`), et `stalledUnique_singles_stop` ; l'unicité est certifiée par l'organe `scripts/stalled_unique_witness.py`, pas prouvée en Lean. |
| `Sudoku.lean` | Imports parapluie + doc de statut. |

Chaque module a un jumeau anglais `Sudoku/*_en.lean` (même code, docstrings en
anglais) et une racine `Sudoku_en.lean` — convention i18n de l'EPIC #4980.

### Couverture des règles d'inférence

La référence du décompte est `RULE_ORDER` dans
`MyIA.AI.Notebooks/Sudoku/scripts/inference_trace.py` (**33 règles** au 02/01/2027 ;
la partition `RULE_CLASSES` de `rule_class_coverage.py` le confirme), et non
le compte de l'inventaire initial (#29197 : quinze règles gelées). À cette date, le
lake formalise **28 des 33** :
les singles nus et cachés, les ensembles nus et cachés (paire/triple/quad), les
candidats verrouillés (pointing/claiming), les trois poissons ordinaires
(x-wing, swordfish, jellyfish), `finned_x_wing`, `finned_swordfish`, `skyscraper`,
`two_string_kite`, `empty_rectangle`, `remote_pairs`, `xy_chain`, `x_chain`,
`simple_coloring`, `w_wing`, `unique_rectangle` (types 1 à 4 et 6), `hidden_rectangle`,
`avoidable_rectangle` (type 1), et les ailes (`xy_wing`/`xyz_wing`). Restent non
couverts : `bug_plus_one`, `xor_coloring`, `aic`, `als_xz` et `sue_de_coq`.
`rule_class_coverage.py` mesure en plus la frontière des **quinze** règles de l'objectif
T7 sur 186 grilles du pilote : 104 résolues, 82 états d'arrêt (tous à solution unique,
le plus simple à 23 cases vides) — c'est l'arrière-plan de `Sudoku.Stalled` (témoin
dégénéré à deux solutions) et de `Sudoku.StalledUnique` (témoin 9×9 à solution
unique, certifié par `scripts/stalled_unique_witness.py`).
Ce décompte porte sur les entrées de `RULE_ORDER` : pour `unique_rectangle`, les
types 1 à 4 et 6 sont formalisés (le type 5 n'est pas formé ; le type 6 est formé
(#34578)) ; pour `avoidable_rectangle`, seul le type 1 l'est.

### Build

```bash
# Depuis ce répertoire (WSL requis pour un build complet ; WDAC workaround sur Windows)
lake build Sudoku
# Dépend de Mathlib4 — le premier build est lourd, les builds suivants utilisent le cache
```

### Référence croisée

- Série `Sudoku` (`Sudoku-01-Backtracking-CSharp.ipynb`, `Sudoku-10-ORTools-CSharp.ipynb`,
  …) : les solveurs C#/.NET + Python dont ce lake fonde formellement l'étape de
  propagation. Lake = livrable formel, `lake build` = preuve d'exécution (convention des
  lakes frères).
- `See #2978` (Sudoku comme regex symbolique) : angle Lean = terminaison de
  reconnaisseur, sans chevauchement.
