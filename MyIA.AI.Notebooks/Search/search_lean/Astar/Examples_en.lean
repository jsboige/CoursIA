import Mathlib
import Astar.Graph_en
import Astar.Heuristic_en
import Astar.Optimality_en
import Astar.OptimalCost_en
import Astar.Consistency_en

/-!
# Astar.Examples — controlled witnesses on a three-vertex graph

English mirror of `Astar/Examples.lean` (FR-first canonical), EPIC #4980
(search_lean). Convention i18n Lean ratified by ai-01 (2026-07-04, #4980
comment-4881909354): distinct FR + EN sibling files in the same lake, both compile;
namespace `Astar_en` (anti-collision with FR `Astar`); non-docstring content
byte-identical (CI drift-detectable); EN docstrings manually translated.

Everything in this module is executable: the graph `exGraph` is finite, its arcs are
given by an explicit function, and each statement is checked by computation.

The graph:

```
u --0--> v --2--> w
```

- the arc `u → v` exists and costs `0`;
- the arc `v → w` exists and costs `2`;
- there is no other arc: neither `u → w`, nor any backward arc, nor any loop.

This is the minimal counterexample to the confusion "absent arc = zero cost" (#34880).
In the old model (`edge : V → V → ℝ≥0`, `0` meaning "no arc"), the pairs `(u, v)` and
`(u, w)` carried the same weight `0`, and the invalid path `[u, w]` was distinguished
from the valid path `[u, v]` only by a side hypothesis. Here, `exGraph.cost u v` and
`exGraph.cost u w` still both equal `0` (`exGraph_cost_uv`, `exGraph_cost_uw`), and yet
`IsValidPath exGraph [u, v]` holds while `¬ IsValidPath exGraph [u, w]`.

The witnesses:

1. **Absent arc rejected**: `[u, w]` is not a valid path (`exGraph_path_uw_invalid`).
2. **Zero-weight arc accepted**: `[u, v]` is valid (`exGraph_path_uv_valid`).
3. **Valid chain accepted**: `[u, v, w]` is a valid path from `u` to `w`
   (`exGraph_path_uvw`), of cost `2` (`exGraph_cost_uvw`).
4. **Unreachable goal**: no valid path goes from `w` to `u` (`exGraph_not_reaches_wu`);
   the optimal cost then equals `0`, by convention (`exGraph_optimalCost_wu`).
5. **Consistency restricted to existing arcs**: `exHeuristic` equals `1` at `u` and at
   `v`, `0` at `w`. It is consistent (`exHeuristic_consistent`) although `u` and `w`,
   not linked, carry different values — unrestricted consistency would reject it
   (`exHeuristic_not_unrestricted`).
-/

namespace Astar_en

open Astar_en

/-- The three vertices of the example graph. -/
inductive ExVertex where
  | u : ExVertex
  | v : ExVertex
  | w : ExVertex
  deriving DecidableEq

/-- The three vertices are finite. -/
instance : Fintype ExVertex where
  elems := {.u, .v, .w}
  complete := by
    intro x
    cases x <;> decide

/-- Example graph `u --0--> v --2--> w`: one zero-weight arc, one arc of weight `2`,
    and no other. -/
def exGraph : WeightedGraph ExVertex where
  edge
    | .u, .v => some 0
    | .v, .w => some 2
    | _, _ => none

/-- The arc `u → v` exists, with zero weight. -/
theorem exGraph_edge_uv : exGraph.edge .u .v = some 0 := rfl

/-- The arc `v → w` exists, with weight `2`. -/
theorem exGraph_edge_vw : exGraph.edge .v .w = some 2 := rfl

/-- There is no arc `u → w`. -/
theorem exGraph_edge_uw : exGraph.edge .u .w = none := rfl

/-- No arc leaves `w`. -/
theorem exGraph_edge_w (y : ExVertex) : exGraph.edge .w y = none := by
  cases y <;> rfl

/-- No arc enters `u`. -/
theorem exGraph_edge_au (y : ExVertex) : exGraph.edge y .u = none := by
  cases y <;> rfl

/-- No arc links `v` to `v`. -/
theorem exGraph_edge_vv : exGraph.edge .v .v = none := rfl

/-- **The same conventional cost, two opposite situations.** `exGraph.cost u v` and
    `exGraph.cost u w` both equal `0`: reading the cost alone does not say whether the
    arc exists. -/
theorem exGraph_cost_uv : exGraph.cost .u .v = 0 := rfl

/-- See `exGraph_cost_uv`. -/
theorem exGraph_cost_uw : exGraph.cost .u .w = 0 := rfl

/-- The cost of the arc `v → w` is `2`. -/
theorem exGraph_cost_vw : exGraph.cost .v .w = 2 := rfl

/-- The arc `u → v` exists. -/
theorem exGraph_arc_uv : exGraph.HasArc .u .v := ⟨0, rfl⟩

/-- The arc `v → w` exists. -/
theorem exGraph_arc_vw : exGraph.HasArc .v .w := ⟨2, rfl⟩

/-- No arc where `edge` equals `none`. -/
theorem exGraph_no_arc_of_edge_none {a b : ExVertex} (h : exGraph.edge a b = none) :
    ¬ exGraph.HasArc a b := by
  rintro ⟨c, hc⟩
  rw [h] at hc
  cases hc

/-- There is no arc `u → w`. -/
theorem exGraph_no_arc_uw : ¬ exGraph.HasArc .u .w :=
  exGraph_no_arc_of_edge_none exGraph_edge_uw

/-- There is no arc `w → u`. -/
theorem exGraph_no_arc_wu : ¬ exGraph.HasArc .w .u :=
  exGraph_no_arc_of_edge_none (exGraph_edge_w .u)

/-- No arc leaves `w`. -/
theorem exGraph_no_arc_out_w (y : ExVertex) : ¬ exGraph.HasArc .w y :=
  exGraph_no_arc_of_edge_none (exGraph_edge_w y)

/-- From `u`, the only existing arc goes to `v`. -/
theorem exGraph_arc_u_iff (y : ExVertex) : exGraph.HasArc .u y ↔ y = .v := by
  cases y with
  | u =>
      exact ⟨fun h => absurd h (exGraph_no_arc_of_edge_none (exGraph_edge_au .u)),
        fun h => absurd h (by decide)⟩
  | v =>
      exact ⟨fun _ => rfl, fun _ => exGraph_arc_uv⟩
  | w =>
      exact ⟨fun h => absurd h exGraph_no_arc_uw, fun h => absurd h (by decide)⟩

/-- From `v`, the only existing arc goes to `w`. -/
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

/-- **Witness 1 — an absent arc is rejected.** `[u, w]` is not a valid path, even
    though `exGraph.cost u w = 0`. -/
theorem exGraph_path_uw_invalid : ¬ IsValidPath exGraph [.u, .w] := by
  intro h
  exact exGraph_no_arc_uw ((isValidPath_cons_cons _ _ _).mp h).1

/-- **Witness 2 — a zero-weight arc is accepted.** `[u, v]` is a valid path. -/
theorem exGraph_path_uv_valid : IsValidPath exGraph [.u, .v] :=
  (isValidPath_cons_cons _ _ _).mpr ⟨exGraph_arc_uv, isValidPath_singleton _⟩

/-- **Witness 3 — a valid chain is accepted.** `[u, v, w]` is a valid path from `u` to
    `w`. -/
theorem exGraph_path_uvw : PathFrom (G := exGraph) .u .w [.u, .v, .w] :=
  ⟨List.cons_ne_nil _ _, rfl, rfl,
    (isValidPath_cons_cons _ _ _).mpr
      ⟨exGraph_arc_uv, (isValidPath_cons_cons _ _ _).mpr ⟨exGraph_arc_vw, True.intro⟩⟩⟩

/-- The path `[u, v, w]` costs `2`: the zero-weight arc does not count. -/
theorem exGraph_cost_uvw : pathCost exGraph [.u, .v, .w] = 2 := by
  rw [pathCost_cons_cons, pathCost_cons_cons, pathCost_singleton, exGraph_cost_uv,
    exGraph_cost_vw]
  norm_num

/-- Every valid path from `u` to `w` costs at least `2`: from `u`, one must go through
    `v` (zero-weight arc), then take the arc `v → w`. -/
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

/-- **Witness 4 — unreachable goal.** No valid path goes from `w` to `u`: `w` has no
    outgoing arc, so only `[w]` is valid from `w`, and it does not end at `u`. -/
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

/-- Example heuristic: `1` at `u` and at `v`, `0` at the goal `w`. -/
def exHeuristic : ExVertex → NNReal
  | .u => 1
  | .v => 1
  | .w => 0

/-- **Witness 5 — consistency, restricted to existing arcs, accepts `exHeuristic`.**
    The consistency inequality only has to be checked on the two arcs of the graph. -/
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

/-- The vertices `u` and `w` are linked by no arc, in either direction, and carry
    different heuristic values. -/
theorem exHeuristic_uw : ¬ exGraph.HasArc .u .w ∧ ¬ exGraph.HasArc .w .u ∧
    exHeuristic .u ≠ exHeuristic .w := by
  refine ⟨exGraph_no_arc_uw, exGraph_no_arc_wu, ?_⟩
  intro h
  norm_num [exHeuristic] at h

/-- **Unrestricted consistency is too strong.** If the inequality
    `h n ≤ cost n n' + h n'` were required for *all* pairs of vertices, it would force
    `h u = h w` (`unrestricted_consistency_eq`); `exHeuristic`, consistent, would
    violate it. -/
theorem exHeuristic_not_unrestricted :
    ¬ ∀ n n' : ExVertex, exHeuristic n ≤ exGraph.cost n n' + exHeuristic n' := by
  intro h
  exact (exHeuristic_uw).2.2 (unrestricted_consistency_eq exGraph h exGraph_no_arc_uw
    exGraph_no_arc_wu)

/-- **The optimal cost from `u` to `w` is `2`, and it is attained** — by `[u, v, w]`. -/
theorem exGraph_optimalCost_uw : optimalCost exGraph .u .w = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← exGraph_cost_uvw]
    exact optimalCost_le exGraph_path_uvw
  · exact le_optimalCost ⟨[.u, .v, .w], exGraph_path_uvw⟩ (fun p hp => exGraph_cost_ge_two hp)

/-- **Unreachable goal: zero optimal cost, without a path.** No path goes from `w` to
    `u`; the optimal cost equals `0`, by convention. -/
theorem exGraph_optimalCost_wu : optimalCost exGraph .w .u = 0 :=
  optimalCost_eq_zero_of_not_reaches exGraph_not_reaches_wu

/-- **An arbitrary lower bound is not the optimal cost.** The zero function is a lower
    bound of path costs (`zero_isTrueRemainingCost`) whereas the optimal cost from `u`
    to `w` equals `2`: `IsTrueRemainingCost` alone says nothing about the path to be
    found. -/
theorem exGraph_zero_is_not_optimalCost :
    IsTrueRemainingCost exGraph (fun _ => (0 : NNReal)) .w ∧
      optimalCost exGraph .u .w = 2 :=
  ⟨zero_isTrueRemainingCost _, exGraph_optimalCost_uw⟩

/-- A consistent heuristic zero at the goal bounds from below the optimal cost: here
    `exHeuristic u = 1 ≤ 2`. -/
theorem exHeuristic_le_optimalCost : exHeuristic .u ≤ optimalCost exGraph .u .w :=
  consistent_le_optimalCost exGraph exHeuristic .w exHeuristic_consistent rfl .u
    ⟨[.u, .v, .w], exGraph_path_uvw⟩

/-- **Witness of the `g + h` bound.** On the path `[u, v, w]`, at vertex `v`: the cost
    of the prefix already traversed `[u]` (`g = 0`), plus `h v = 1`, does not exceed
    the cost `2` of the path. -/
theorem exGraph_prefix_bound :
    pathCost exGraph [.u] + exHeuristic .v ≤ pathCost exGraph [.u, .v, .w] :=
  consistent_prefix_bound exGraph exHeuristic .w exHeuristic_consistent rfl .u .v [.u] [.w]
    exGraph_path_uvw

/-- **Perfect** heuristic for the goal `w`: the remaining optimal cost. -/
def exPotential : ExVertex → NNReal
  | .u => 2
  | .v => 2
  | .w => 0

/-- The perfect heuristic is consistent. -/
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

/-- At `u`, the perfect heuristic is the optimal cost. -/
theorem exPotential_u : exPotential .u = optimalCost exGraph .u .w := by
  rw [exGraph_optimalCost_uw]
  rfl

end Astar_en
