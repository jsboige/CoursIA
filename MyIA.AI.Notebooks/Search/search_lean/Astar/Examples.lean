import Mathlib
import Astar.Graph
import Astar.Heuristic
import Astar.Optimality
import Astar.OptimalCost
import Astar.Consistency

/-!
# Astar.Examples — témoins contrôlés sur un graphe à trois sommets

Tout ce module est exécutable : le graphe `exGraph` est fini, ses arcs sont donnés par
une fonction explicite, et chaque énoncé se vérifie par le calcul.

Le graphe :

```
u --0--> v --2--> w
```

- l'arc `u → v` existe et coûte `0` ;
- l'arc `v → w` existe et coûte `2` ;
- il n'y a aucun autre arc : ni `u → w`, ni arc revenant en arrière, ni boucle.

C'est le contre-exemple minimal à la confusion « arc absent = coût nul » (#34880).
Dans l'ancienne modélisation (`edge : V → V → ℝ≥0`, `0` signifiant « pas d'arc »), les
couples `(u, v)` et `(u, w)` portaient le même poids `0`, et le chemin invalide `[u, w]`
n'était distingué du chemin valide `[u, v]` que par une hypothèse annexe. Ici,
`exGraph.cost u v` et `exGraph.cost u w` valent encore toutes deux `0`
(`exGraph_cost_uv`, `exGraph_cost_uw`), et pourtant `IsValidPath exGraph [u, v]` tandis
que `¬ IsValidPath exGraph [u, w]`.

Les témoins :

1. **Arc absent rejeté** : `[u, w]` n'est pas un chemin valide (`exGraph_path_uw_invalid`).
2. **Arc de poids nul accepté** : `[u, v]` est valide (`exGraph_path_uv_valid`).
3. **Chaîne valide acceptée** : `[u, v, w]` est un chemin valide de `u` à `w`
   (`exGraph_path_uvw`), de coût `2` (`exGraph_cost_uvw`).
4. **But inatteignable** : aucun chemin valide ne va de `w` à `u` (`exGraph_not_reaches_wu`) ;
   le coût optimal vaut alors `0`, par convention (`exGraph_optimalCost_wu`).
5. **Consistance restreinte aux arcs existants** : `exHeuristic` vaut `1` en `u` et en `v`,
   `0` en `w`. Elle est consistante (`exHeuristic_consistent`) alors que `u` et `w`, non
   reliés, portent des valeurs différentes — la consistance non restreinte la
   refuserait (`exHeuristic_not_unrestricted`).
-/

namespace Astar

/-- Les trois sommets du graphe d'exemple. -/
inductive ExVertex where
  | u : ExVertex
  | v : ExVertex
  | w : ExVertex
  deriving DecidableEq

/-- Les trois sommets sont fins. -/
instance : Fintype ExVertex where
  elems := {.u, .v, .w}
  complete := by
    intro x
    cases x <;> decide

/-- Graphe d'exemple `u --0--> v --2--> w` : un arc de poids nul, un arc de poids `2`,
    et aucun autre. -/
def exGraph : WeightedGraph ExVertex where
  edge
    | .u, .v => some 0
    | .v, .w => some 2
    | _, _ => none

/-- L'arc `u → v` existe, de poids nul. -/
theorem exGraph_edge_uv : exGraph.edge .u .v = some 0 := rfl

/-- L'arc `v → w` existe, de poids `2`. -/
theorem exGraph_edge_vw : exGraph.edge .v .w = some 2 := rfl

/-- Il n'y a pas d'arc `u → w`. -/
theorem exGraph_edge_uw : exGraph.edge .u .w = none := rfl

/-- Aucun arc ne sort de `w`. -/
theorem exGraph_edge_w (y : ExVertex) : exGraph.edge .w y = none := by
  cases y <;> rfl

/-- Aucun arc n'entre en `u`. -/
theorem exGraph_edge_au (y : ExVertex) : exGraph.edge y .u = none := by
  cases y <;> rfl

/-- Aucun arc ne relie `v` à `v`. -/
theorem exGraph_edge_vv : exGraph.edge .v .v = none := rfl

/-- **Le même coût conventionnel, deux situations opposées.** `exGraph.cost u v` et
    `exGraph.cost u w` valent toutes deux `0` : lire le coût seul ne dit pas si l'arc
    existe. -/
theorem exGraph_cost_uv : exGraph.cost .u .v = 0 := rfl

/-- Voir `exGraph_cost_uv`. -/
theorem exGraph_cost_uw : exGraph.cost .u .w = 0 := rfl

/-- Le coût de l'arc `v → w` est `2`. -/
theorem exGraph_cost_vw : exGraph.cost .v .w = 2 := rfl

/-- L'arc `u → v` existe. -/
theorem exGraph_arc_uv : exGraph.HasArc .u .v := ⟨0, rfl⟩

/-- L'arc `v → w` existe. -/
theorem exGraph_arc_vw : exGraph.HasArc .v .w := ⟨2, rfl⟩

/-- Aucun arc là où `edge` vaut `none`. -/
theorem exGraph_no_arc_of_edge_none {a b : ExVertex} (h : exGraph.edge a b = none) :
    ¬ exGraph.HasArc a b := by
  rintro ⟨c, hc⟩
  rw [h] at hc
  cases hc

/-- Il n'y a pas d'arc `u → w`. -/
theorem exGraph_no_arc_uw : ¬ exGraph.HasArc .u .w :=
  exGraph_no_arc_of_edge_none exGraph_edge_uw

/-- Il n'y a pas d'arc `w → u`. -/
theorem exGraph_no_arc_wu : ¬ exGraph.HasArc .w .u :=
  exGraph_no_arc_of_edge_none (exGraph_edge_w .u)

/-- Aucun arc ne sort de `w`. -/
theorem exGraph_no_arc_out_w (y : ExVertex) : ¬ exGraph.HasArc .w y :=
  exGraph_no_arc_of_edge_none (exGraph_edge_w y)

/-- Depuis `u`, le seul arc existant va vers `v`. -/
theorem exGraph_arc_u_iff (y : ExVertex) : exGraph.HasArc .u y ↔ y = .v := by
  cases y with
  | u =>
      exact ⟨fun h => absurd h (exGraph_no_arc_of_edge_none (exGraph_edge_au .u)),
        fun h => absurd h (by decide)⟩
  | v =>
      exact ⟨fun _ => rfl, fun _ => exGraph_arc_uv⟩
  | w =>
      exact ⟨fun h => absurd h exGraph_no_arc_uw, fun h => absurd h (by decide)⟩

/-- Depuis `v`, le seul arc existant va vers `w`. -/
theorem exGraph_arc_v_iff (y : ExVertex) : exGraph.HasArc .v y ↔ y = .w := by
  cases y with
  | u =>
      exact ⟨fun h => absurd h (exGraph_no_arc_of_edge_none (exGraph_edge_au .v)),
        fun h => absurd h (by decide)⟩
  | v =>
      exact ⟨fun h => absurd h (exGraph_no_arc_of_edge_none (exGraph_edge_vv)),
        fun h => absurd h (by decide)⟩
  | w =>
      exact ⟨fun _ => rfl, fun _ => exGraph_arc_vw⟩

/-- **Témoin 1 — un arc absent est rejeté.** `[u, w]` n'est pas un chemin valide, bien
    que `exGraph.cost u w = 0`. -/
theorem exGraph_path_uw_invalid : ¬ IsValidPath exGraph [.u, .w] := by
  intro h
  exact exGraph_no_arc_uw ((isValidPath_cons_cons _ _ _).mp h).1

/-- **Témoin 2 — un arc de poids nul est accepté.** `[u, v]` est un chemin valide. -/
theorem exGraph_path_uv_valid : IsValidPath exGraph [.u, .v] :=
  (isValidPath_cons_cons _ _ _).mpr ⟨exGraph_arc_uv, isValidPath_singleton _⟩

/-- **Témoin 3 — une chaîne valide est acceptée.** `[u, v, w]` est un chemin valide de
    `u` à `w`. -/
theorem exGraph_path_uvw : PathFrom (G := exGraph) .u .w [.u, .v, .w] :=
  ⟨List.cons_ne_nil _ _, rfl, rfl,
    (isValidPath_cons_cons _ _ _).mpr
      ⟨exGraph_arc_uv, (isValidPath_cons_cons _ _ _).mpr ⟨exGraph_arc_vw, True.intro⟩⟩⟩

/-- Le chemin `[u, v, w]` coûte `2` : l'arc de poids nul ne compte pas. -/
theorem exGraph_cost_uvw : pathCost exGraph [.u, .v, .w] = 2 := by
  rw [pathCost_cons_cons, pathCost_cons_cons, pathCost_singleton, exGraph_cost_uv,
    exGraph_cost_vw]
  norm_num

/-- Tout chemin valide de `u` à `w` coûte au moins `2` : depuis `u`, il faut passer par
    `v` (arc de poids nul), puis prendre l'arc `v → w`. -/
theorem exGraph_cost_ge_two {p : Path ExVertex} (hp : PathFrom (G := exGraph) .u .w p) :
    2 ≤ pathCost exGraph p := by
  cases p with
  | nil => exact absurd rfl hp.1
  | cons x t =>
      have hx : x = .u := by simpa using hp.head?
      subst x
      cases t with
      | nil =>
          have h := hp.getLast?
          simp at h
      | cons y t' =>
          have hy : y = .v :=
            (exGraph_arc_u_iff y).mp ((isValidPath_cons_cons _ _ _).mp hp.valid).1
          subst y
          cases t' with
          | nil =>
              have h := hp.getLast?
              simp at h
          | cons z t'' =>
              have hz : z = .w :=
                (exGraph_arc_v_iff z).mp ((isValidPath_cons_cons _ _ _).mp hp.valid.2).1
              subst z
              cases t'' with
              | nil => rw [exGraph_cost_uvw]
              | cons _ _ =>
                  exact absurd ((isValidPath_cons_cons _ _ _).mp hp.valid.2.2).1
                    (exGraph_no_arc_out_w _)

/-- **Témoin 4 — but inatteignable.** Aucun chemin valide ne va de `w` à `u` : `w` n'a
    aucun arc sortant, donc seul `[w]` est valide depuis `w`, et il ne finit pas en
    `u`. -/
theorem exGraph_not_reaches_wu : ¬ Reaches exGraph .w .u := by
  rintro ⟨p, hp⟩
  cases p with
  | nil => exact absurd rfl hp.1
  | cons x t =>
      have hx : x = .w := by simpa using hp.head?
      subst x
      cases t with
      | nil =>
          have h := hp.getLast?
          simp at h
      | cons y t' =>
          exact exGraph_no_arc_out_w y ((isValidPath_cons_cons _ _ _).mp hp.valid).1

/-- Heuristique d'exemple : `1` en `u` et en `v`, `0` au but `w`. -/
def exHeuristic : ExVertex → NNReal
  | .u => 1
  | .v => 1
  | .w => 0

/-- **Témoin 5 — la consistance, restreinte aux arcs existants, accepte `exHeuristic`.**
    L'inégalité de consistance n'a à être vérifiée que sur les deux arcs du graphe. -/
theorem exHeuristic_consistent : Consistent exGraph exHeuristic := by
  intro n n' harc
  cases n with
  | u =>
      have hn' : n' = .v := (exGraph_arc_u_iff n').mp harc
      subst hn'
      rw [exGraph_cost_uv]
      simp only [exHeuristic]
      norm_num
  | v =>
      have hn' : n' = .w := (exGraph_arc_v_iff n').mp harc
      subst hn'
      rw [exGraph_cost_vw]
      simp only [exHeuristic]
      norm_num
  | w => exact absurd harc (exGraph_no_arc_out_w n')

/-- Les sommets `u` et `w` ne sont reliés par aucun arc, dans aucun sens, et portent des
    valeurs heuristiques différentes. -/
theorem exHeuristic_uw : ¬ exGraph.HasArc .u .w ∧ ¬ exGraph.HasArc .w .u ∧
    exHeuristic .u ≠ exHeuristic .w := by
  refine ⟨exGraph_no_arc_uw, exGraph_no_arc_wu, ?_⟩
  intro h
  norm_num [exHeuristic] at h

/-- **La consistance non restreinte est trop forte.** Si l'inégalité
    `h n ≤ cost n n' + h n'` était exigée pour *tous* les couples de sommets, elle
    forcerait `h u = h w` (`unrestricted_consistency_eq`) ; `exHeuristic`, consistante,
    la violerait. -/
theorem exHeuristic_not_unrestricted :
    ¬ ∀ n n' : ExVertex, exHeuristic n ≤ exGraph.cost n n' + exHeuristic n' := by
  intro h
  exact (exHeuristic_uw).2.2 (unrestricted_consistency_eq exGraph h exGraph_no_arc_uw
    exGraph_no_arc_wu)

/-- **Le coût optimal de `u` à `w` est `2`, et il est atteint** — par `[u, v, w]`. -/
theorem exGraph_optimalCost_uw : optimalCost exGraph .u .w = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← exGraph_cost_uvw]
    exact optimalCost_le exGraph_path_uvw
  · exact le_optimalCost ⟨[.u, .v, .w], exGraph_path_uvw⟩ (fun p hp => exGraph_cost_ge_two hp)

/-- **But inatteignable : coût optimal nul, sans chemin.** Aucun chemin ne va de `w`
    à `u` ; le coût optimal vaut `0`, par convention. -/
theorem exGraph_optimalCost_wu : optimalCost exGraph .w .u = 0 :=
  optimalCost_eq_zero_of_not_reaches exGraph_not_reaches_wu

/-- **Une borne inférieure arbitraire n'est pas le coût optimal.** La fonction nulle est
    une borne inférieure des coûts de chemins (`zero_isTrueRemainingCost`) alors que le
    coût optimal de `u` à `w` vaut `2` : `IsTrueRemainingCost` seul ne dit rien du
    chemin à trouver. -/
theorem exGraph_zero_is_not_optimalCost :
    IsTrueRemainingCost exGraph (fun _ => (0 : NNReal)) .w ∧
      optimalCost exGraph .u .w = 2 :=
  ⟨zero_isTrueRemainingCost _, exGraph_optimalCost_uw⟩

/-- Une heuristique consistante nulle au but minore le coût optimal : ici
    `exHeuristic u = 1 ≤ 2`. -/
theorem exHeuristic_le_optimalCost : exHeuristic .u ≤ optimalCost exGraph .u .w :=
  consistent_le_optimalCost exGraph exHeuristic .w exHeuristic_consistent rfl .u
    ⟨[.u, .v, .w], exGraph_path_uvw⟩

/-- **Témoin de la borne en `g + h`.** Sur le chemin `[u, v, w]`, au sommet `v` : le coût
    du préfixe déjà parcouru `[u]` (`g = 0`), plus `h v = 1`, ne dépasse pas le coût `2`
    du chemin. -/
theorem exGraph_prefix_bound :
    pathCost exGraph [.u] + exHeuristic .v ≤ pathCost exGraph [.u, .v, .w] :=
  consistent_prefix_bound exGraph exHeuristic .w exHeuristic_consistent rfl .u .v [.u] [.w]
    exGraph_path_uvw

/-- Heuristique **parfaite** pour le but `w` : le coût optimal restant. -/
def exPotential : ExVertex → NNReal
  | .u => 2
  | .v => 2
  | .w => 0

/-- L'heuristique parfaite est consistante. -/
theorem exPotential_consistent : Consistent exGraph exPotential := by
  intro n n' harc
  cases n with
  | u =>
      have hn' : n' = .v := (exGraph_arc_u_iff n').mp harc
      subst hn'
      rw [exGraph_cost_uv]
      simp only [exPotential]
      norm_num
  | v =>
      have hn' : n' = .w := (exGraph_arc_v_iff n').mp harc
      subst hn'
      rw [exGraph_cost_vw]
      simp only [exPotential]
      norm_num
  | w => exact absurd harc (exGraph_no_arc_out_w n')

/-- En `u`, l'heuristique parfaite est le coût optimal. -/
theorem exPotential_u : exPotential .u = optimalCost exGraph .u .w := by
  rw [exGraph_optimalCost_uw]
  rfl

end Astar
