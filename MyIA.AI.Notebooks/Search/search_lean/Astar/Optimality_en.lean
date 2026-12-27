import Mathlib
import Astar.Graph_en
import Astar.Heuristic_en

/-!
# Astar.Optimality — f-bound (abstract lemma: suffix bound)

English mirror of `AStar/Optimality.lean` (FR-first canonical), tranche 3 EPIC #4980
(search_lean). Convention i18n Lean ratified by ai-01 (2026-07-04, #4980
comment-4881909354): distinct FR + EN sibling files in the same lake, both compile;
namespace `Astar_en` (anti-collision with FR `Astar`); non-docstring content
byte-identical (CI drift-detectable); EN docstrings manually translated.

Brick of the series (issue #4048, register #3801 — prong B "non-trivial problem").
We prove the **f-bound**: under an admissible heuristic, for any node `p.get i` of a
path `p` to the goal, `h(p.get i)` never exceeds the cost of the remaining suffix
`pathCost (p.drop i)`. This is the mathematical core of the A* optimality argument
(Hart, Nilsson & Raphael, 1968) — but **only that core**, in abstract form.

The lake does **not** model the A* algorithm (no priority queue, no closed set, no
returned path): there is therefore **no A* optimality theorem** here. The guarantee
"admissible heuristic ⇒ A* returns a path of optimal cost" — **false** for the
Graph-Search variant without re-opening (cf #14824) — is not proved.

`hStar` is a "true remaining optimal cost": the lower-bound property
`IsTrueRemainingCost` (the abstract form, cf #4048).

**Three things not to be confused** (#34880). (1) The lemma below bounds `h` by the
cost of the **suffix** of a path. (2) The `g + h` bound — where `g` is the cost of the
prefix already traversed — follows by adding the cost of the prefix
(`admissible_prefix_bound`, below); under a **consistent** heuristic it is also
obtained without `hStar` (`consistent_prefix_bound`, in
`Astar/Consistency.lean`). (3) The optimal cost is not `hStar`: it is the
**attained** lower bound constructed in `Astar/OptimalCost.lean`.
None of these bounds is a theorem about the algorithm.
-/

namespace Astar_en

open Astar_en

variable {V : Type*} (G : WeightedGraph V)

/-! ## The "true remaining optimal cost" `hStar` -/

/-- `hStar` is a **lower bound** on the cost of any valid path going from its first
    vertex to the goal. We keep the abstract form (hypothesis) here, cleaner
    pedagogically (cf #4048).

    **An arbitrary lower bound is not the optimal cost.** The hypothesis holds for any
    function lower-bounding path costs — the zero function (`zero_isTrueRemainingCost`),
    for instance. The optimal cost is the **attained** lower bound: `optimalCost G n goal`
    in `Astar/OptimalCost.lean`, defined for an arbitrary graph and realised by a valid
    path when `V` is finite and the goal reachable (`exists_optimal_pathFrom`). -/
def IsTrueRemainingCost (hStar : V → NNReal) (goal : V) : Prop :=
  ∀ (start : V) (p : Path V), PathFrom (G := G) start goal p → hStar start ≤ pathCost G p

/-! ## Auxiliary lemma: a suffix of a path to the goal still goes to the goal -/

/-- If `p` goes from `start` to `goal`, then for any index `i`, the suffix `p.drop i`
    goes from `p.get i` to `goal`, and it is valid. -/
lemma suffix_pathFrom (p : Path V) (i : Fin p.length) (start goal : V)
    (hp : PathFrom (G := G) start goal p) : PathFrom (G := G) (p.get i) goal (p.drop i.val) := by
  obtain ⟨hnil, hhead, hlast, hvalid⟩ := hp
  have hi : i.val < p.length := i.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
 -- (p.drop i.val) ≠ []
    rw [Ne, List.drop_eq_nil_iff]
    omega
  ·
 -- head? (p.drop i.val) = some (p.get i)
    rw [List.head?_drop, List.getElem?_eq_getElem hi]
    rfl
  ·
 -- getLast? (p.drop i.val) = some goal
    have hne : ¬(p.length ≤ i.val) := by omega
    rw [List.getLast?_drop, if_neg hne]
    exact hlast
  ·
 -- a suffix of a valid path is valid
    exact hvalid.drop i.val

/-! ## Headline theorem: f-bound (suffix bound) -/

/-- **f-bound at the start.** Admissible heuristic + `hStar` lower bound ⇒
    `h(start) ≤ pathCost(p)` for any path `p` going to the goal from `start`.
    This is the f-bound (`f = g + h`) at the starting point. -/
theorem admissible_head_bound (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start : V) (p : Path V) (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal p) : h start ≤ pathCost G p :=
  le_trans (hAdm start) (hStar_lb start p hp)

/-- **f-bound on a suffix (admissible heuristic).** For any node `p.get i` of a path
    `p` to the goal, `h(p.get i) ≤ pathCost(p.drop i)`: the admissible heuristic
    value never exceeds the cost of the remaining suffix. This is the f-bound
    (`f = g + h`) at each node — the abstract core of the A* optimality argument
    (Hart, Nilsson & Raphael, 1968).

    **Scope — what this theorem does not say.** It bounds the heuristic by the
    suffix cost; it does **not** prove that A* returns a path of optimal cost. The
    lake models neither a priority queue, nor a closed set, nor a returned path:
    the guarantee "admissible heuristic ⇒ A* optimal" (false for the Graph-Search
    variant without re-opening, cf #14824) is not a theorem of this lake. The
    `g + h` bound (prefix already traversed plus heuristic) follows by adding the
    cost of the prefix: `admissible_prefix_bound` below. -/
theorem admissible_le_suffix_cost (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start : V) (p : Path V) (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal p) (i : Fin p.length) :
    h (p.get i) ≤ pathCost G (p.drop i.val) := by
  apply le_trans (hAdm (p.get i))
  exact hStar_lb (p.get i) (p.drop i.val) (suffix_pathFrom G p i start goal hp)

/-- **`g + h` bound on a prefix (admissible heuristic).** On a valid path
    `pre ++ x :: suf` going to the goal, the sum of the cost `g` of the **prefix
    already traversed** (`pathCost(pre)`) and of the heuristic at `x` never exceeds
    the cost of the whole path. Here `g` is the cost of the current prefix, not some
    other cost.

    This is the suffix lemma above, to which the cost of the prefix is added. Under
    a **consistent** heuristic the same bound holds without `hStar`
    (`consistent_prefix_bound`, in `Astar/Consistency.lean`). This is not an
    optimality theorem about the algorithm. -/
theorem admissible_prefix_bound (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start x : V) {pre suf : Path V} (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    pathCost G pre + h x ≤ pathCost G (pre ++ x :: suf) := by
  have hsub : PathFrom (G := G) x goal (x :: suf) :=
    PathFrom.of_append_right pre (x :: suf) (List.cons_ne_nil _ _) hp
  have hle := hStar_lb x (x :: suf) hsub
  have hadm := hAdm x
  have hpre := pathCost_append_le (G := G) pre (x :: suf)
  linarith

end Astar_en
