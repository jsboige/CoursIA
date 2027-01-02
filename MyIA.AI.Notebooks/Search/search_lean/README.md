# `search_lean` — Bornes pour A* en Lean 4 · ancrage Szpiro--Pasten 2026

Mini-projet Lean 4 (avec [Mathlib](https://github.com/leanprover-community/mathlib4))
formalisant le **cœur mathématique de l'optimalité de A*** : la borne en `f` sous
heuristique *admissible* — le mécanisme exact de l'argument d'optimalité
([Hart, Nilsson & Raphael, 1968](https://doi.org/10.1109/TSSC.1968.300136)) —
et, depuis [#16549](https://github.com/jsboige/CoursIA/issues/16549), le module
`Szpiro` qui ancre dans Mathlib les bornes de Szpiro--Pasten 2026 (hommage à Serre).

> **Issue** : [#4048](https://github.com/jsboige/CoursIA/issues/4048) —
> **Roadmap** : [#4038](https://github.com/jsboige/CoursIA/issues/4038) —
> **Registre** : [#3801](https://github.com/jsboige/CoursIA/issues/3801) (prong B
> « problème non-trivial ») — **Arcs valides et coût optimal** :
> [#34880](https://github.com/jsboige/CoursIA/issues/34880).

---

## Motivation pédagogique : BFS vs A* sur un graphe pondéré

Le grief fondateur (registre #3801) : démontrer A* sur un **graphe à coût uniforme**
est un cas **dégénéré** — l'heuristique n'y discrimine rien et A* dégénère en BFS,
si bien qu'on ne *voit* pas la capacité distinctive de l'algorithme. Ce projet pose
au contraire le cadre **pondéré non-uniforme** où l'heuristique *sert* réellement,
et formalise des **bornes sur les chemins** sous admissibilité. Ces bornes
participent à l'argument usuel d'optimalité, sans démontrer ici l'algorithme A*.

Le notebook compagnon historique
[`Exploration_non_informée_et_informée_intro.ipynb`](../_archive/Exploration_non_informée_et_informée_intro.ipynb)
(archivé en 2026-07-03, tranche 8/8 du plan #5081) puis ses successeurs officiels
[`Search-02-Uninformed-Python.ipynb`](../Part1-Foundations/Search-02-Uninformed-Python.ipynb)
et [`Search-03-Informed-Python.ipynb`](../Part1-Foundations/Search-03-Informed-Python.ipynb)
illustrent ceci en Python sur un terrain pondéré où A* exploite
l'heuristique pour explorer moins de nœuds que BFS.

## Approche : ce qui est prouvé, et à quel niveau

Le lac comprend un modèle **relationnel partiel** de recherche : sélection minimale en
`g + h`, frontière, ensemble fermé et arrêt. Il distingue les politiques arborescente,
sans réouverture et avec réouverture, sans implémenter une file exécutable. La politique
avec réouverture ne compare pas encore les meilleurs coûts connus. Trois niveaux
d'énoncés sont à distinguer ([#34880](https://github.com/jsboige/CoursIA/issues/34880)) :

| Niveau | Énoncé | Où |
|---|---|---|
| 1. Lemme de chemin | sous heuristique admissible, `h(nœud) ≤ pathCost(suffixe)` : l'heuristique en un sommet d'un chemin valide ne dépasse pas le coût du suffixe restant | `admissible_le_suffix_cost` (`Astar/Optimality.lean`) ; sous consistance seule, `consistent_implies_path_bound` |
| 2. Borne en `g + h` | sur un chemin valide `pre ++ x :: suf`, `pathCost(pre) + h(x) ≤ pathCost(pre ++ x :: suf)` : `g` est le coût du **préfixe déjà parcouru** | `admissible_prefix_bound` (`Astar/Optimality.lean`, via `hStar`) ; `consistent_prefix_bound` (`Astar/Consistency.lean`, sans `hStar`) |
| 3. Optimalité opérationnelle | « A* renvoie un chemin de coût optimal » | **non démontrée** : le modèle partiel prouve la validité et le coût exact d'un chemin renvoyé, pas son optimalité ni l'existence d'une exécution qui termine |

Le niveau 2 ne se déduit pas du niveau 1 seul : il ajoute le coût du préfixe parcouru.
Le coût optimal est lui-même **construit** (`optimalCost`, `Astar/OptimalCost.lean`) :
borne inférieure des coûts des chemins valides, **atteinte** par un chemin quand le type
des sommets est fini (`exists_optimal_pathFrom`). Aucun de ces énoncés n'est la garantie
opérationnelle : ils portent sur les chemins et le coût optimal.

## Modèle

| Concept | Formalisation |
|---|---|
| Sommets | type abstrait `V` |
| Graphe pondéré | `WeightedGraph V` : `edge : V → V → Option NNReal` — `some w` : arc existant de poids `w` (éventuellement nul) ; `none` : pas d'arc |
| Existence d'un arc | `G.HasArc a b := ∃ w, G.edge a b = some w` — distincte du coût nul |
| Coût d'un arc | `G.cost a b := (G.edge a b).getD 0` — convention `0` en l'absence d'arc, d'où le besoin de `HasArc` |
| Chemin | `Path V := List V` |
| Chemin valide | `IsValidPath G p` : chacun des arcs consécutifs existe |
| Coût d'un chemin | `pathCost` : somme des coûts des arcs consécutifs |
| Chemin `start → goal` | `PathFrom` (non-vide, débute en `start`, finit en `goal`, **valide**) |
| Vrai coût restant | `hStar : V → ℝ≥0`, muni de `IsTrueRemainingCost` (borne inférieure sur le coût des chemins menant au but) |
| Admissible | `Admissible h hStar := ∀ n, h n ≤ hStar n` |
| Consistante | `Consistent h := ∀ n n', G.HasArc n n' → h n ≤ G.cost n n' + h n'` (arcs existants seulement ; sans cette restriction, `unrestricted_consistency_eq` force `h a = h b` pour deux sommets non reliés) |
| Coût optimal | `optimalCost G start goal := sInf` des coûts des chemins valides de `start` à `goal` ; `0` par convention si le but est inatteignable ; **atteint** si `Fintype V` |

## Modules

- [`Astar/Graph.lean`](Astar/Graph.lean) — `WeightedGraph` (`edge : Option NNReal`), `HasArc`, `cost`, `IsValidPath`, `pathCost`, `PathFrom`.
- [`Astar/Heuristic.lean`](Astar/Heuristic.lean) — `Admissible`, `Consistent`, `unrestricted_consistency_eq`.
- [`Astar/Optimality.lean`](Astar/Optimality.lean) — théorème phare (`admissible_le_suffix_cost`, anciennement `admissible_implies_optimal`), `admissible_prefix_bound` (borne en `g + h`).
- [`Astar/OptimalCost.lean`](Astar/OptimalCost.lean) — `Reaches`, `optimalCost`, suppression des boucles, `exists_optimal_pathFrom` (atteinte), `optimal_suffix_le`.
- [`Astar/Consistency.lean`](Astar/Consistency.lean) — `consistent_implies_path_bound` (consistance ⟹ admissibilité, téléscopage), `consistent_prefix_bound`, `consistent_implies_f_monotone`, `consistent_le_optimalCost`.
- [`Astar/Examples.lean`](Astar/Examples.lean) — témoins contrôlés sur `u --0--> v --2--> w` : arc absent rejeté, arc de poids nul accepté, chaîne valide, but inatteignable, consistance restreinte aux arcs existants.
- [`Astar/SearchState.lean`](Astar/SearchState.lean) — transitions relationnelles, invariants de validité sur les exécutions finies et témoins de sélection.
- [`Astar/Termination.lean`](Astar/Termination.lean) — terminaison de la variante `graphNoReopen` sur un type de sommets fini, par mesure lexicographique (`NoReopenMeasure`) ; complétude et optimalité d'une exécution restent ouvertes.
- Fichiers jumeaux anglais `_en.lean` pour chaque module (convention #4980, même corps hors docstrings).
- [`Szpiro.lean`](Szpiro.lean) / [`Szpiro_en.lean`](Szpiro_en.lean) — ancrage Mathlib des bornes de Pasten 2026 (#16549, voir section dédiée).

## Théorème phare

```lean
theorem admissible_le_suffix_cost
    (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start : V) (p : Path V) (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal p) (i : Fin p.length) :
    h (p.get i) ≤ pathCost G (p.drop i.val)
```

Sous heuristique admissible, pour tout nœud `p.get i` d'un chemin valide allant au but,
l'heuristique ne dépasse jamais le coût du suffixe restant `pathCost (p.drop i)`.
C'est le **lemme de chemin** : une inégalité sur le suffixe, pas la borne complète en
`g + h` (qui s'en déduit en ajoutant le coût du préfixe : `admissible_prefix_bound`)
et pas davantage l'optimalité opérationnelle de l'algorithme.

**Preuve** (0 `sorry`) : `h(p.get i) ≤ hStar(p.get i)` (admissibilité) `≤ pathCost(p.drop i)`
(`hStar` borne inférieure, le suffixe étant lui-même un chemin allant au but). Deux
pas via `le_trans`. Le fait clé : un suffixe d'un chemin valide allant au but va encore au
but (`suffix_pathFrom`).

*Mécanisme de la borne en `f` — pourquoi l'admissibilité garantit l'optimalité de A\** :
la sélection minimale est modélisée par une relation ; l'optimalité du résultat reste
**non démontrée**. Ce schéma situe l'énoncé dans l'argument d'optimalité.*

```mermaid
flowchart TD
    WG["Graphe pondéré WeightedGraph V<br/>edge : V → V → Option NNReal (HasArc, cost)"]
    PATH["Chemin start → goal<br/>PathFrom (G := G) start goal p · coût pathCost p"]
    HADM["Heuristique admissible<br/>Admissible h hStar : ∀ n, h n ≤ hStar n"]
    BOUND["Lemme de chemin en chaque nœud<br/>h(p.get i) ≤ pathCost(p.drop i)<br/><i>admissible_le_suffix_cost (phase 1)</i>"]
    STAR["Sélection minimale en f = g + h<br/><i>relation partielle : SearchState</i>"]
    OPT["Chemin optimal renvoyé<br/><i>hors lac : non formalisé</i>"]

    WG --> PATH
    PATH --> HADM
    HADM --> BOUND
    BOUND -.-> STAR
    STAR -.-> OPT
```

## Consistance ⟹ admissibilité (téléscopage) — phase 2

```lean
theorem consistent_implies_path_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0)
    (start : V) (p : Path V) (hp : PathFrom (G := G) start goal p) :
    h start ≤ pathCost G p
```

La **consistance** (`h n ≤ cost n n' + h n'` sur les **arcs existants**, condition
*locale* par arc) implique l'**admissibilité** (*globale*) par un **téléscopage** le
long des arcs d'un chemin valide `start = v₀ → v₁ → … → vₖ = goal` :

```text
h(start) ≤ cost(v₀,v₁) + h(v₁) ≤ cost(v₀,v₁) + cost(v₁,v₂) + h(v₂) ≤ … ≤ pathCost(p) + h(goal).
```

Sous l'hypothèse naturelle `h(goal) = 0`, il vient **`h(start) ≤ pathCost(p)` pour tout
chemin valide `p` allant au but** — exactement la borne globale que l'admissibilité
fournit aussi (`admissible_head_bound`), atteinte ici sans hypothèse sur `hStar`.
C'est une inégalité **sur les chemins** : la monotonie de `f` le long des arcs
(`consistent_implies_f_monotone`) en est la forme locale, et la non-ré-expansion
opérationnelle des sommets fermés reste hors lac.

**Preuve** (0 `sorry`, axiomes `[propext, Classical.choice, Quot.sound]`) : récurrence sur
la liste-chemin. Cas singleton `[goal]` : `pathCost = 0` et `h(goal) = 0`. Cas
`hd :: w :: rest'` : récurrence sur la queue donne `h w ≤ pathCost(w :: rest')`, la
consistance à l'arc `(hd, w)` donne `h hd ≤ cost(hd, w) + h w`, et
`pathCost(hd :: w :: rest') = cost(hd, w) + pathCost(w :: rest')` ; `linarith` conclut.

**Cadrage honnête.** La « réalisabilité de `hStar` » est désormais **construite** :
`optimalCost` (`Astar/OptimalCost.lean`) est la borne inférieure des coûts des chemins
valides, et un chemin valide l'atteint quand `V` est fini (`exists_optimal_pathFrom`) ;
`isTrueRemainingCost_iff` relie les deux notions. Une heuristique consistante nulle au but
minore ce coût optimal (`consistent_le_optimalCost`). Ce que le lake ne démontre toujours
pas est l'optimalité opérationnelle de l'algorithme : le modèle relationnel de sélection,
sommets fermés et arrêt reste partiel ; voir la section « Approche ».

## Consistance ⟹ `f = g + h` monotone (pas de ré-expansion) — phase 3

```lean
theorem consistent_implies_f_monotone (h : V → NNReal)
    (hCons : Consistent G h)
    (g : V → NNReal) (n n' : V)
    (harc : G.HasArc n n') (hg : g n' = g n + G.cost n n') :
    g n + h n ≤ g n' + h n'
```

Sous une heuristique **consistante**, la fonction d'évaluation `f = g + h` (coût déjà
parcouru `g` + heuristique `h`) est **croissante** le long des **arcs existants** : si `g`
progresse du poids de l'arc (`g n' = g n + cost n n'`, `HasArc n n'`), alors `f` ne diminue
pas (`f n ≤ f n'`). C'est la forme locale, par arc, du téléscopage ci-dessus ; elle fonde
l'absence de ré-expansion des sommets fermés dans les présentations usuelles de A*, sans
la démontrer : le modèle relationnel de frontière et d'ensemble fermé ne prouve pas encore
la propriété d'optimalité qui justifie cette politique.

**Preuve** (0 `sorry`, axiomes `[propext, Classical.choice, Quot.sound]`) :
`g n' + h n' = g n + cost n n' + h n' ≥ g n + h n` par consistance
(`h n ≤ cost n n' + h n'`), donc `linarith` après réécriture de `g n'`.

**Abstraction.** `g` est laissé paramètre (non calculé) : le résultat vaut pour toute
fonction de coût déjà parcouru satisfaisant la relation d'avancement par arc,
indépendamment du chemin spécifique. La formalisation de la **« non-ré-expansion »
elle-même** reste à démontrer (cf #4048), malgré le modèle relationnel partiel des
frontières et ensembles fermés — on prouve ici un lemme mathématique, pas l'algorithme complet.

*Synthèse — hiérarchie des propriétés d'heuristique : la consistance (forte, locale par
arc) donne l'admissibilité par téléscopage et la monotonie de `f` le long des arcs ;
la non-ré-expansion opérationnelle n'est pas démontrée :*

```mermaid
flowchart TD
    CONS["Heuristique consistante<br/>Consistent G h : h n ≤ cost n n' + h n'<br/><i>arcs existants (relaxation de Bellman)</i>"]
    TELE["consistent_implies_path_bound<br/><i>téléscopage le long du chemin valide</i><br/>h(start) ≤ pathCost(p)"]
    ADM["Heuristique admissible<br/>Admissible h hStar : h n ≤ hStar n<br/><i>globale</i>"]
    OPT["admissible_le_suffix_cost<br/><i>phase 1 — lemme de chemin (suffixe)</i>"]
    MONO["consistent_implies_f_monotone<br/><i>phase 3 — f = g + h croissante sur les arcs</i>"]
    EFF["Non-ré-expansion opérationnelle<br/><i>hors lac : non formalisée</i>"]

    CONS --> TELE
    TELE --> ADM
    ADM --> OPT
    CONS --> MONO
    MONO -.-> EFF
```

## Coût optimal construit et atteint — #34880

[`Astar/OptimalCost.lean`](Astar/OptimalCost.lean) définit le **coût optimal** comme la
borne inférieure des coûts des chemins **valides** (`optimalCost`) et non plus comme une
fonction abstraite `hStar` :

- `Reaches G start goal` : il existe un chemin valide de `start` à `goal` ;
- `optimalCost_le`, `le_optimalCost` : `optimalCost` est le plus grand minorant des coûts
  de chemins valides (et `0` par convention si le but est inatteignable) ;
- `zero_isTrueRemainingCost` : une borne inférieure arbitraire (la fonction nulle) vérifie
  `IsTrueRemainingCost` sans être un coût de chemin — `isTrueRemainingCost_iff` relie les
  deux notions ;
- **atteinte** : `exists_nodup_pathFrom` (supprimer une boucle ne coûte rien, les poids
  étant non négatifs) puis, sur `Fintype V`, `exists_optimal_pathFrom` — un chemin valide
  coûte exactement `optimalCost` ;
- `optimal_suffix_le` : dans un chemin valide passant par `x`, remplacer le suffixe par un
  suffixe de coût optimal ne peut qu'améliorer.

## Témoins contrôlés — `Astar/Examples.lean`

Graphe `u --0--> v --2--> w`, entièrement exécutable : arc absent rejeté (`[u, w]`
invalide alors que `cost u w = 0`), arc de poids nul accepté (`[u, v]` valide), chaîne
valide (`[u, v, w]`, coût `2`), but inatteignable (`w ↝ u` : `optimalCost = 0` par
convention), et consistance restreinte aux arcs existants (`exHeuristic` consistante
avec `h u ≠ h w`, qu'une consistance non restreinte refuserait).

## Szpiro — ancrage Mathlib des bornes de Pasten 2026 (#16549)

Le module [`Szpiro.lean`](Szpiro.lean) (miroir EN : [`Szpiro_en.lean`](Szpiro_en.lean))
est le sibling Lean du carnet
[`LANGLANDS-05-szpiro-pasten-2026-Python.ipynb`](../../SciencesCalcul/Mathematiques/Langlands/LANGLANDS-05-szpiro-pasten-2026-Python.ipynb) :
Pasten 2026, *Improved Bounds for Szpiro's Conjecture* (arXiv 2609.17390) rend la borne
`h(E) ≪ N·log log N` **inconditionnelle** — elle était connue sous GRH — et prouve
`h(E) ≪_S N` pour les courbes semistables hors d'un ensemble fini.

La hauteur de Faltings `h(E)` n'existant pas dans Mathlib, les énoncés du papier sont
cités en prose fidèle (théorème 1.1, corollaires 1.2-1.3) **sans être formellement
prouvés** ; le module ancre ce qui, lui, se vérifie mécaniquement :

- la **factorisation admissible** `N = DM` (`AdmissibleFactorization` : `gcd(D,M) = 1`,
  `D` sans facteur carré, nombre **pair** de facteurs premiers), contrôlée sur les
  exemples `N = 30` du carnet — dont le contre-exemple de parité `D = 2` ;
- l'**identité `M·φ(D) ≤ N`** (`borne_shape_le_N`, conséquence de `φ(D) ≤ D`) : la
  quantité du théorème 1.1 ne dépasse jamais `N` ;
- le **discriminant** de la courbe témoin `E : y² = x³ + x + 1` (`delta_E : Δ = -496`,
  même convention que `delta_modele` du carnet) et sa non-singularité (`E_est_elliptique`).

## Construction

```bash
lake exe cache get   # récupère les .olean de Mathlib (pin db584cd6)
lake build Astar     # build de la librairie
```

Prérequis : [elan](https://github.com/leanprover/elan) (toolchain
`leanprover/lean4:v4.33.0`, voir `lean-toolchain`).

## État et suite

Ce livrable couvre les phases 1-3 (#4048) :

- [x] Scaffolding du lake (lakefile, toolchain, `.gitignore`)
- [x] Modèle (`WeightedGraph`, `pathCost`, `PathFrom`)
- [x] Définitions (`Admissible`, `Consistent`, `IsTrueRemainingCost`)
- [x] **Théorème phare `admissible_le_suffix_cost` (anciennement `admissible_implies_optimal`) — 0 `sorry`** (phase 1, PR #4090)
- [x] **`consistent_implies_admissible_bound`** (corollaire de `consistent_implies_path_bound`) — 0 `sorry` (phase 2, téléscopage de la consistance le long du chemin)
- [x] **`consistent_implies_f_monotone` — 0 `sorry`** (phase 3, `f = g + h` croissante sur les arcs existants)
- [x] **Arcs valides distincts du poids nul — 0 `sorry`** (#34880) : `edge : V → V → Option NNReal`, `HasArc`, `IsValidPath`, `PathFrom` restreint aux chemins valides, `Consistent` restreint aux arcs existants, borne en `g + h` (`admissible_prefix_bound`, `consistent_prefix_bound`)
- [x] **Coût optimal construit et atteint — 0 `sorry`** (#34880) : `optimalCost`, `exists_optimal_pathFrom` (sur `Fintype V`), `optimal_suffix_le`, `consistent_le_optimalCost` (`Astar/OptimalCost.lean`)
- [x] **Témoins contrôlés** (`Astar/Examples.lean`, #34880) : arc absent rejeté, arc de poids nul accepté, but inatteignable, consistance restreinte

Phases suivantes (suivi #4048, #34880) :

- [x] Modèle relationnel partiel de sélection, frontière, sommets fermés et arrêt ; validité des chemins renvoyés sur les exécutions finies (`Astar/SearchState.lean`).
- [x] Terminaison de la variante `graphNoReopen` sur un type de sommets fini, par mesure lexicographique (`Astar/Termination.lean`).
- [ ] File exécutable, complétude et preuve « A* renvoie un chemin optimal ».
- [ ] Compléter la politique avec réouverture : génération des successeurs et comparaison des meilleurs coûts connus.

## Références

- P. E. Hart, N. J. Nilsson, B. Raphael, *A Formal Basis for the Heuristic Determination
  of Minimum Cost Paths*, IEEE Trans. Syst. Sci. Cybern. **4**(2), 1968.
- H. Pasten, *Improved Bounds for Szpiro's Conjecture*, arXiv 2609.17390 (2026),
  archivé `G:\Mon Drive\MyIA\IA\Bibliographie IA\NumberTheory\` — carnet compagnon
  [`LANGLANDS-05-szpiro-pasten-2026-Python.ipynb`](../../SciencesCalcul/Mathematiques/Langlands/LANGLANDS-05-szpiro-pasten-2026-Python.ipynb).
- S. Russell, P. Norvig, *Artificial Intelligence: A Modern Approach*, §3.5 (A* Search).
- Notebooks compagnons : [`Search-02-Uninformed-Python.ipynb`](../Part1-Foundations/Search-02-Uninformed-Python.ipynb), [`Search-03-Informed-Python.ipynb`](../Part1-Foundations/Search-03-Informed-Python.ipynb) (le notebook historique [`Exploration_non_informée_et_informée_intro.ipynb`](../_archive/Exploration_non_informée_et_informée_intro.ipynb) est archivé depuis 2026-07-03).
