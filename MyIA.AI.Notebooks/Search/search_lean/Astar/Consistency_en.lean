import Mathlib
import Astar.Graph_en
import Astar.Heuristic_en
import Astar.Optimality_en
import Astar.OptimalCost_en

/-!
# Astar.Consistency — consistency ⟹ admissibility (telescoping over valid paths)

English mirror of `Astar/Consistency.lean` (FR-first canonical), tranche 4 EPIC #4980
(search_lean). Convention i18n Lean ratified by ai-01 (2026-07-04, #4980
comment-4881909354): distinct FR + EN sibling files in the same lake, both compile;
namespace `Astar_en` (anti-collision with FR `Astar`); non-docstring content
byte-identical (CI drift-detectable); EN docstrings manually translated.

Issue #4048 (target: admissibility from consistency — theorem `consistent_implies_admissible_bound`, corollary of `consistent_implies_path_bound`). **Consistency**
(monotonicity per arc: `h n ≤ cost n n' + h n'`, on **existing arcs**) is a **local**
condition; **admissibility** (`h n ≤ hStar n`) is a **global** condition. The bridge
between the two is a **telescoping**: along the arcs of a valid path
`start = v₀ → v₁ → … → vₖ = goal`, consistency composes into

```
h(start) ≤ cost(v₀,v₁) + h(v₁)
         ≤ cost(v₀,v₁) + cost(v₁,v₂) + h(v₂)
         ≤ …
         ≤ pathCost(p) + h(goal).
```

Under the natural assumption `h(goal) = 0` (the heuristic is zero at the goal), it
follows that **`h(start) ≤ pathCost(p)` for any valid path `p` going to the goal** —
this is the global bound that admissibility also provides (cf `admissible_head_bound`
in `Optimality.lean`), obtained here without `hStar`.

**Three things not to confuse** (#34880).

1. **The whole-path lemma** (`consistent_implies_path_bound`): `h(start) ≤ pathCost(p)`.
2. **The `g + h` bound** (`consistent_prefix_bound`): on a valid path
   `pre ++ x :: suf`, `pathCost(pre) + h(x) ≤ pathCost(pre ++ x :: suf)`, where `g` is
   the cost of the **prefix already traversed**. The same inequality already holds
   under admissibility alone (`admissible_prefix_bound`, in `Optimality.lean`); what
   consistency adds is obtaining it without `hStar`, and the growth of `f = g + h`
   along arcs (`consistent_implies_f_monotone`).
3. **The optimal cost** (`optimalCost`, in `Astar/OptimalCost.lean`): the infimum of
   the costs of valid paths, **attained** by a path when the vertex type is finite
   (`exists_optimal_pathFrom`). A consistent heuristic zero at the goal is a lower
   bound of it (`consistent_le_optimalCost`).

None of these statements is a theorem about the **algorithm** of A*: the lake models
neither the selection in the priority queue, nor the handling of closed vertices, nor
the stopping conditions, and does not distinguish tree search from graph search, with
or without reopening. The guarantee "admissible heuristic ⇒ A* returns a
cost-optimal path" is not proved there. See Hart, Nilsson & Raphael (1968).
-/

namespace Astar_en

open Astar_en

variable {V : Type*} (G : WeightedGraph V)

/-- **Telescoping along a valid path.** For a **consistent** heuristic, the value at
    the head of a valid path `q` going from `a` to `b` does not exceed the cost of `q`
    plus the value at the end: `h(a) ≤ pathCost(q) + h(b)`. Only the **existing** arcs
    of `q` occur, since `q` is valid. -/
theorem consistent_telescope (h : V → NNReal) (hCons : Consistent G h) (a b : V)
    (q : Path V) (hq : PathFrom (G := G) a b q) :
    h a ≤ pathCost G q + h b := by
  have key : ∀ (q : Path V), IsValidPath G q → q.getLast? = some b →
      ∀ s : V, q.head? = some s → h s ≤ pathCost G q + h b := by
    intro q
    induction q with
    | nil => intro _ hlast; simp at hlast
    | cons hd tl ih =>
        intro hvalid hlast s hs
        have hhd : hd = s := by simpa using hs
        subst s
        cases tl with
        | nil =>
            have hdb : hd = b := by simpa using hlast
            rw [hdb]
            simp only [pathCost_singleton, zero_add, le_refl]
        | cons w rest' =>
            have hl2 : (hd :: w :: rest').getLast? = (w :: rest').getLast? :=
              getLast?_cons_ne_nil (List.cons_ne_nil _ _)
            have hlast' : (w :: rest').getLast? = some b := hl2.symm.trans hlast
            have hihw : h w ≤ pathCost G (w :: rest') + h b :=
              ih hvalid.2 hlast' w rfl
            have hcons := hCons hd w hvalid.1
            simp only [pathCost_cons_cons]
            linarith
  exact key q hq.valid hq.getLast? a hq.head?

/-- **Consistency ⟹ path bound (telescoping).** Target theorem #4048
    (`consistent_implies_admissible_bound`). A **consistent** heuristic zero at the
    goal (`h goal = 0`) never exceeds the cost of a valid path to the goal: for any
    valid path `p` from `start` to `goal`, `h(start) ≤ pathCost(p)`.

    Consistency is local (per arc); by telescoping along the arcs of the path, it
    attains the same global bound as admissibility (`h ≤ hStar ≤ pathCost`), with no
    assumption on `hStar`. **Scope**: this is an inequality on paths, not a theorem of
    optimality of the algorithm (see the framing note of the module). -/
theorem consistent_implies_path_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0)
    (start : V) (p : Path V) (hp : PathFrom (G := G) start goal p) :
    h start ≤ pathCost G p := by
  have htel := consistent_telescope G h hCons start goal p hp
  rw [hGoal, add_zero] at htel
  exact htel

/-- **Consistency ⟹ admissibility in the path sense.** Immediate corollary of the
    telescoping: under a consistent heuristic zero at the goal, the heuristic at the
    start never exceeds the cost of a valid path leading to the goal — exactly the
    bound that admissibility provides (`admissible_head_bound`), attained here without
    any assumption on `hStar`. -/
theorem consistent_implies_admissible_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0)
    (start : V) (p : Path V) (hp : PathFrom (G := G) start goal p) :
    h start ≤ pathCost G p :=
  consistent_implies_path_bound G h goal hCons hGoal start p hp

/-- **A consistent heuristic zero at the goal is a lower bound of the optimal cost.**
    As soon as the goal is reachable from `start`, `h(start) ≤ optimalCost(start, goal)`. -/
theorem consistent_le_optimalCost (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0) (start : V)
    (hr : Reaches G start goal) :
    h start ≤ optimalCost G start goal :=
  le_optimalCost hr (fun p hp => consistent_implies_path_bound G h goal hCons hGoal start p hp)

/-! ## Phase 3: monotonicity of `f = g + h` -/

/-- **`g + h` bound under consistency.** On a valid path `pre ++ x :: suf` going to the
    goal, the sum of the cost `g` of the **prefix already traversed** (`pathCost(pre)`)
    and of the heuristic at `x` does not exceed the cost of the whole path. Here `g` is
    the cost of the current prefix, not another cost.

    The same inequality holds under admissibility alone (`admissible_prefix_bound`, in
    `Optimality.lean`); consistency obtains it without `hStar`. This is not a theorem
    of optimality of the algorithm: see the framing note of the module. -/
theorem consistent_prefix_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0) (start x : V) (pre suf : Path V)
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    pathCost G pre + h x ≤ pathCost G (pre ++ x :: suf) := by
  have hsub : PathFrom (G := G) x goal (x :: suf) :=
    PathFrom.of_append_right pre (x :: suf) (List.cons_ne_nil _ _) hp
  have htel := consistent_telescope G h hCons x goal (x :: suf) hsub
  rw [hGoal, add_zero] at htel
  exact le_trans (add_le_add_right htel (pathCost G pre))
    (pathCost_append_le (G := G) pre (x :: suf))

/-- **Consistency ⟹ `f = g + h` monotone.** Target theorem #4048 phase 3
    (`consistent_implies_monotone_f`). Under a **consistent** heuristic, the evaluation
    function `f = g + h` (cost already traversed `g` + heuristic `h`) is **increasing**
    along existing arcs: if the cost already traversed progresses by the weight of the
    arc (`g n' = g n + cost n n'`), then `f` does not increase (`f n ≤ f n'`).

    **Scope — what this theorem does not say.** This is the mathematical inequality on
    which the usual presentations of A* base the absence of re-expansion of closed
    vertices. "Non-re-expansion" itself assumes a priority queue and a closed set,
    which the lake does not model: it is not a theorem of this lake.

    **Proof** (1 line): `g n' + h n' = g n + cost n n' + h n' ≥ g n + h n` by
    consistency (`h n ≤ cost n n' + h n'`), hence `linarith` after rewriting `g n'`.

    Abstraction note: `g` is left a parameter (not computed) — the result holds for
    any cost-already-traversed function satisfying the per-arc advancement relation,
    independently of the specific path taken to reach it. -/
theorem consistent_implies_f_monotone (h : V → NNReal)
    (hCons : Consistent G h)
    (g : V → NNReal) (n n' : V) (harc : G.HasArc n n')
    (hg : g n' = g n + G.cost n n') :
    g n + h n ≤ g n' + h n' := by
  rw [hg]
  linarith [hCons n n' harc]

end Astar_en
