import Mathlib
import Astar.Graph_en

/-!
# Astar.Heuristic — admissibility and consistency

English mirror of `AStar/Heuristic.lean` (FR-first canonical), tranche 2 EPIC #4980
(search_lean). Convention i18n Lean ratified by ai-01 (2026-07-04, #4980
comment-4881909354): distinct FR + EN sibling files in the same lake, both compile;
namespace `Astar_en` (anti-collision with FR `Astar`); non-docstring content
byte-identical (CI drift-detectable); EN docstrings manually translated.

Central definitions of A*. Let `hStar : V → NNReal` be the "true remaining optimal
cost" (the minimal cost to reach the goal from each vertex). A heuristic `h : V → NNReal`
is:

- **admissible** if `h n ≤ hStar n` for every vertex `n`: it never overestimates the
  remaining optimal cost;
- **consistent** (or monotone) if `h n ≤ cost n n' + h n'` for every **existing arc**
  `n → n'`: this is the "relaxation" of the Bellman equation (dynamic programming).
  Consistency implies admissibility (see `Consistency.lean`).

**Existing arcs only** (#34880). An absent arc is not a zero-cost arc: the consistency
inequality only bears on pairs joined by an arc (`G.HasArc n n'`). Between two vertices
with no arc in either direction, nothing relates `h n` to `h n'`. Requiring the
inequality for *all* pairs of vertices would on the contrary force `h n = h n'`
(`unrestricted_consistency_eq`) and forbid every non-constant heuristic on a
sparse-arc graph (witness `exHeuristic_consistent` in `Astar/Examples.lean`).

`hStar` remains abstract here; its characteristic property of lower-bounding the cost
of paths leading to the goal is stated in `Optimality.lean` (`IsTrueRemainingCost`).
The optimal cost itself — a lower bound **attained** by a path, under explicit
hypotheses — is constructed in `OptimalCost.lean` (`optimalCost`,
`exists_optimal_pathFrom`).
-/

namespace Astar_en

open Astar_en

variable {V : Type*} (G : WeightedGraph V)

/-- **Admissible** heuristic: never overestimates `hStar` (the true remaining optimal
    cost). Key assumption for the optimality of A*. -/
def Admissible (h hStar : V → NNReal) : Prop :=
  ∀ n : V, h n ≤ hStar n

/-- **Consistent** (monotone) heuristic: relaxation of the Bellman equation along
    each **existing arc**. Consistency implies admissibility (`consistent_implies_admissible_bound`, cf `Astar/Consistency_en.lean`),
    and makes the quantity `f = g + h` grow along a path (`consistent_prefix_bound`). -/
def Consistent (h : V → NNReal) : Prop :=
  ∀ n n' : V, G.HasArc n n' → h n ≤ G.cost n n' + h n'

/-! ## Basic properties of the `Admissible` / `Consistent` predicates

Foundational companion lemmas (issue #4048): elementary properties of the two
central predicates. We notably establish the **connection to Dijkstra**: with the
zero heuristic `h ≡ 0`, A* reduces to Dijkstra's algorithm (uniform-cost search) —
a standard textbook fact (Russell & Norvig, §3.5). All proved 0 `sorry`. -/

/-- **Monotonicity of admissibility.** A heuristic bounded everywhere by an
    admissible heuristic is itself admissible. Reusable combinator: to "shave down"
    an overly optimistic heuristic while staying admissible. -/
theorem admissible_mono (h₁ h₂ hStar : V → NNReal) (hle : ∀ n, h₁ n ≤ h₂ n)
    (hadm : Admissible h₂ hStar) : Admissible h₁ hStar :=
  fun n => le_trans (hle n) (hadm n)

/-- **Closure under minimum.** The pointwise minimum of two admissible heuristics
    is admissible. This is the theoretical basis for combining heuristics: taking the
    `min` of several admissible heuristics preserves admissibility (and the optimality
    of A* that follows from it). -/
theorem admissible_min (h₁ h₂ hStar : V → NNReal) (hA : Admissible h₁ hStar)
    (_hB : Admissible h₂ hStar) : Admissible (fun n => min (h₁ n) (h₂ n)) hStar :=
  fun n => le_trans (min_le_left (h₁ n) (h₂ n)) (hA n)

/-- **The perfect heuristic is admissible.** The "true remaining optimal cost" `hStar`
    is itself admissible (upper bound of the set of admissible heuristics, in the sense
    that every admissible heuristic lower-bounds it). -/
theorem hStar_admissible (hStar : V → NNReal) : Admissible hStar hStar :=
  fun _ => le_rfl

/-- **Connection to Dijkstra (admissibility).** The zero heuristic `h ≡ 0` is
    admissible (`0 ≤ hStar` everywhere, trivial in `NNReal` ≡ ℝ≥0). A* with the zero
    heuristic reduces to uniform-cost search (Dijkstra). -/
theorem zero_admissible (hStar : V → NNReal) : Admissible (fun _ => (0 : NNReal)) hStar :=
  fun _ => zero_le

/-- **Connection to Dijkstra (consistency).** The zero heuristic `h ≡ 0` is consistent
    (`0 ≤ cost + 0` on each arc, trivial in `NNReal`). The companion of `zero_admissible`. -/
theorem zero_consistent : Consistent G (fun _ => (0 : NNReal)) :=
  fun _ _ _ => zero_le

/-- **Unrestricted consistency forbids any variation between non-adjacent vertices.**
    If the inequality `h n ≤ cost n n' + h n'` were required for *all* pairs of vertices,
    two vertices with no arc in either direction would have equal values: this is why
    `Consistent` quantifies over existing arcs. -/
theorem unrestricted_consistency_eq {h : V → NNReal}
    (hall : ∀ n n' : V, h n ≤ G.cost n n' + h n') {a b : V}
    (hab : ¬ G.HasArc a b) (hba : ¬ G.HasArc b a) : h a = h b := by
  have h₁ := hall a b
  have h₂ := hall b a
  rw [cost_eq_zero_of_not_hasArc hab] at h₁
  rw [cost_eq_zero_of_not_hasArc hba] at h₂
  simp only [zero_add] at h₁ h₂
  exact le_antisymm h₁ h₂

end Astar_en
