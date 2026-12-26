# Inventaire des projets Lean 4 — `Search`

Inventaire transverse des projets de formalisation Lean 4 sous `Search/`, sur le modèle de
[`GameTheory/LEAN_INVENTORY.md`](../GameTheory/LEAN_INVENTORY.md) et
[`SymbolicAI/Lean/LEAN_INVENTORY.md`](../SymbolicAI/Lean/LEAN_INVENTORY.md). Source de
vérité : corps de l'Epic
[#4038](https://github.com/jsboige/CoursIA/issues/4038) + vérification `firsthand`. Colonne
*Sorry (production)* = métrique CI `real` (commentaires strippés, `\bsorry\b`, fichiers FR
hors `_en` ; bascule #11688 — historiquement `standalone-tactic` ; les mentions prose
« 0 sorry » n'entrent pas dans ce compte).

## Résumé

| Lake | Toolchain | sorry (production) | Modules | Notebook câblé | Classe | Suivi |
|------|-----------|--------------------:|--------:|---------------:|--------|-------|
| `search_lean` | v4.33.0 | 0 | 7 | 1¹ | PEDA/REF | #4048, #4038, #3801, #34880 |
| `discrepancy_lean` | v4.33.0 | 0 | 8 | 1² | PEDA/REF | #12823 |
| **Total** | — | **0** | **15** | **2** | — | — |

¹ Notebook câblé : **Search-03e-AStar-Optimality-Lean-Python.ipynb**
(`Search/Part1-Foundations/`, descente tranche 1 #13662 depuis
`SymbolicAI/Lean/`, rename par #13841). Companion conceptuel = la série **Search** (CSP/Foundations,
A* vs BFS sur terrain pondéré — convention sibling-lake). Répond aussi au prong-B de l'Epic
[#3801](https://github.com/jsboige/CoursIA/issues/3801) : démontrer le moteur A* sur un
problème non-trivial (heuristique discriminante), pas un graphe à coût uniforme où A*
dégénère en BFS.

² Notebook câblé : **Search-09e-Komlos-Lean.ipynb** (`Search/Part1-Foundations/`, kernel
`lean4-wsl`, descendu le 2026-10-04 de l'ancien chemin
`Search/Part1-Foundations/Search-09d-Lean-Discrepancy-Komlos.ipynb` par #19151) — `#check` des
énoncés du lake (Komlós, Beck–Fiala, régimes Bansal–Jiang 2025) et
témoins coloriés ±1 énumérés exhaustivement sur des instances jouet.

Le livrable A de [#12823](https://github.com/jsboige/CoursIA/issues/12823) est
**Search-09d-BeckFiala-Lean-Python.ipynb** (kernel `python3`) : un **pont Python vers le lake**, sans
Lean au runtime — il ne compte donc pas dans la colonne *Notebook câblé*, qui mesure l'invocation
effective du lake. Il exécute un squelette de Beck–Fiala et mesure ce qui lui manque pour tenir la
borne 2k−1 ; la direction du noyau et l'oracle exact (Z3) y sont deux exercices.

---

## Par lake

### search_lean — PEDAGOGIQUE / REFERENCE

**Objectif** : correction de l'algorithme A* sous une heuristique **admissible** puis
**consistante**. Lake de la série Search (roadmap #4038 Tier 1, #4048), déployé en 3 phases
(phase-1 modélisation, phase-2 admissibilité, phase-3 consistance).

- **Toolchain** : v4.33.0 · **Dépendance** : Mathlib4
- **lib** : `Astar` (`globs := #[.submodules \`Astar]`)
- **Modules** : `Astar/Graph.lean`, `Astar/Heuristic.lean`, `Astar/Optimality.lean`,
  `Astar/OptimalCost.lean`, `Astar/Consistency.lean`, `Astar/Examples.lean` + umbrella
  `Astar.lean` (chaque module a son jumeau `_en.lean`, #4980 ; racine `Astar_en.lean`)
- **sorry (production)** : **0** (real-mode). CI verte sur main
  (`lean-ci-matrix.yml`, clé `search`).

#### Théorèmes prouvés (0 sorry)

- **`admissible_le_suffix_cost`** (flagship, phase-1, anciennement `admissible_implies_optimal`) :
  borne en `f` — sous heuristique admissible, `h(nœud)` ne dépasse jamais le coût du
  suffixe restant du chemin allant au but (le cœur de l'argument d'optimalité de A*,
  pas la garantie « chemin optimal renvoyé », cf #14824).
- **`consistent_implies_path_bound`** / **`consistent_implies_admissible_bound`** (phase-2) :
  consistance ⟹ admissibilité par téléscopage.
- **`consistent_implies_f_monotone`** (phase-3) : consistance ⟹ la fonction d'évaluation
  `f = g + h` est non-décroissante le long des **arcs existants** (`harc : G.HasArc n n'`).
- **`admissible_prefix_bound`** (`Optimality.lean`), **`consistent_prefix_bound`**,
  **`consistent_le_optimalCost`** (`Consistency.lean`, #34880) : borne complète en `g + h`
  (`pathCost(pre) + h(x) ≤ pathCost(pre ++ x :: suf)`), `g` = coût du préfixe parcouru.
- **`optimalCost`** (`OptimalCost.lean`, #34880) : coût optimal comme borne inférieure des
  coûts des chemins **valides**, **atteint** sur `Fintype V` (`exists_optimal_pathFrom`),
  `optimal_suffix_le`, `exists_nodup_pathFrom` (suppression des boucles),
  `isTrueRemainingCost_iff` (une borne inférieure arbitraire n'est pas un coût :
  `zero_isTrueRemainingCost`).
- **`Astar/Examples.lean`** (#34880) : témoins sur `u --0--> v --2--> w` — arc absent
  rejeté (`exGraph_path_uw_invalid`), arc de poids nul accepté (`exGraph_path_uv_valid`),
  chaîne valide, but inatteignable (`exGraph_not_reaches_wu`), consistance restreinte aux
  arcs existants (`exHeuristic_consistent`, `exHeuristic_not_unrestricted`).
- `admissible_head_bound` (borne en `f` au départ), `suffix_pathFrom` (un suffixe
  d'un chemin allant au but va encore au but), lemmes de support sur `head?`/`getLast?`.

#### Honnêteté du périmètre (G.3/G.9)

La **correction sous admissibilité et consistance** est prouvée 0 sorry, et le **coût
optimal** est désormais **construit et atteint** (#34880). Ce qui reste **OPEN (non
sorry-backed)**, documenté honnêtement :

- **Optimalité opérationnelle de l'algorithme** — « A* renvoie un chemin de coût
  optimal » : exige la sélection dans la file de priorité, la gestion des sommets
  fermés, la condition d'arrêt, et la variante de recherche (arborescente vs graphe,
  avec ou sans réouverture). Le lac n'en modélise aucune (cf #14824).
- **Phase-4 : modélisation de la priority-queue** (le « no-re-expansion » lui-même comme
  invariant opérationnel) — différée.

Axiomes `[propext, Classical.choice, Quot.sound]` (Mathlib standard, **pas de `sorryAx`**).

### discrepancy_lean — PEDAGOGIQUE / REFERENCE

**Objectif** : formalisation de la **discrépance combinatoire** (issue #12823,
distillation Bansal–Jiang 2025, arXiv:2508.03961) : colorations `±1` de
systèmes d'ensembles de degré `≤ k`, bornes de la pire somme colorée.
Première formalisation du sujet (dépôt + Mathlib : 0 hit, vérifié 2026-08-24).
Désambiguïsation : sans rapport avec la Limited Discrepancy Search de Search-13.

- **Toolchain** : v4.33.0 · **Dépendance** : Mathlib4 (rev `db584cd6`) +
  cross-lake `learning_theory_lean` (kernel `PacLearning.Hoeffding` importé, P2)
- **lib** : `Discrepancy` (`globs := #[.submodules \`Discrepancy, \`Discrepancy]`)
- **Modules** : `Discrepancy/Basic.lean`, `Discrepancy/Komlos.lean`,
  `Discrepancy/Kernel.lean` (b1), `Discrepancy/Partial.lean` (b2),
  `Discrepancy/Progress.lean` (b3), `Discrepancy/BeckFiala.lean` (b4),
  `Discrepancy/ErdosSpencer.lean` (P2), `Discrepancy/Komlos/` (voie élémentaire du
  théorème de Komlós, assemblée dans `Komlos/Main.lean`) + umbrella `Discrepancy.lean`
- **sorry (production)** : **0** (un énoncé non prouvé reste une `def ... : Prop` nommée,
  jamais un théorème tronqué).

#### Prouvé (P0+P1+P2) vs ouvert

- **Prouvé** (P0) : 3 lemmes-limites — `discrepancy_empty`,
  `discrepancy_singleton_empty`, `degree_le_card`.
- **Prouvé** (P1, b1–b4) : **`theorem beck_fiala_classic`** — Beck–Fiala
  classique `disc ≤ 2k − 1` assemblé (chaîne b1 double comptage → b2
  invariant partiel → b3 progrès → b4 terminaison + induction `bf_loop`).
- **Prouvé** (P2, p1a–p4) : **`theorem erdos_spencer_lb_explicit`** — borne
  inférieure Erdős–Spencer à constante explicite `√k/14` (moments de
  Rademacher, 4ᵉ moment `3n²−2n`, Paley–Zygmund, familles aléatoires,
  union bound, contrôle du degré par blocs appariés).
- **Prouvé** (Komlós, voie élémentaire de Karingula–Lovett, arXiv:2609.20979) :
  `komlosConjecture_holds` (témoin `36`), `beckFialaConjecture_holds` (`O(√k)`,
  témoin `72`, sans hypothèse de régularité) et `bansalJiangLargeDegree_holds`
  (`Komlos/Main.lean`).
- **Réfuté tel qu'énoncé** : `KomlosBansalJiangWeak` est fausse à `n = 1`
  (`not_komlosBansalJiangWeak`) et vraie pour tout `n ≠ 1`.
- **Ouvert** (registre
  [`FORMAL_STATUS.md`](discrepancy_lean/FORMAL_STATUS.md)) :
  `ErdosSpencerLB` (`√k/2`, obstruction structurelle documentée).

## Notes transverses

- **WDAC workaround** (RECOVERABLE-LOCAL) : `lake exe cache get` bloqué → réutilise les
  oleans `.lake/packages/` d'un lake frère binairement compatible. Cf.
  `lean-wdac-olean-wholesale-copy`.
- **Mathlib v4.31.0-rc1 tactic learnings** (documentés durably) : `subst` sur l'égalité de
  tête d'induction élimine l'AUTRE variable → utiliser `hd` dans le corps ; lemmes de
  `head?`/`getLast?` non nommés → `simp`/`simp_all` plutôt que lemme nommé ; warnings
  `simp only [..]` unused-arg → préférer `linarith`/`rw` ; le glob `.submodules Astar` build
  les sous-modules, PAS l'umbrella `.olean`.
- CI : `.github/workflows/lean-ci-matrix.yml` (clé `search` ; `sorry-filter-mode: real`, baseline `"0"` ;
  historiquement `lean-astar.yml` en `standalone-tactic`, renommé, bascule mode #11688).
- **EPIC #3801 prong-B** : le lake pose un graphe pondéré où l'heuristique discrimine, en
  réponse au grief BFS-vs-A* sur terrain à coût uniforme (commit `8905f8845`).
