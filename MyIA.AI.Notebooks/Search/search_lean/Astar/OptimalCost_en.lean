import Mathlib
import Astar.Graph_en
import Astar.Heuristic_en
import Astar.Optimality_en

/-!
# Astar.OptimalCost — the optimal cost, constructed and attained

English mirror of `Astar/OptimalCost.lean` (FR-first canonical), EPIC #4980
(search_lean). Convention i18n Lean ratified by ai-01 (2026-07-04, #4980
comment-4881909354): distinct FR + EN sibling files in the same lake, both compile;
namespace `Astar_en` (anti-collision with FR `Astar`); non-docstring content
byte-identical (CI drift-detectable); EN docstrings manually translated.

The "optimal cost" from `start` to `goal` is defined here as the infimum of the costs
of the **valid** paths going from `start` to `goal` (`optimalCost`), no longer as an
abstract function `hStar` subject only to the hypothesis of being a lower bound
(`IsTrueRemainingCost`). The distinction is substantive (#34880): every function
bounding path costs from below satisfies `IsTrueRemainingCost` — the zero function,
for instance — without being the cost of a path.

**Existence.** In `ℝ≥0`, the infimum always exists. When the goal is unreachable
(`¬ Reaches G start goal`), it equals `0` by convention: that is not the cost of a
path.

**Attainment.** When the goal is reachable and the vertex type is finite, the infimum
is the cost of a valid path (`exists_optimal_pathFrom`). The argument takes two steps,
and the first holds for any vertex type:

1. every valid path is dominated by a valid path **without repetition**, of lesser or
   equal cost (`exists_nodup_pathFrom`): removing a loop costs nothing, weights being
   non-negative;
2. over a finite type, paths without repetition are finite in number, so among their
   costs there is a least one.

**Optimal suffix** (`optimal_suffix_le`): in a valid path going through `x`, replacing
the suffix starting at `x` by an optimal-cost suffix can only improve.

Nothing here speaks of the **algorithm** of A*: `optimalCost` is the quantity a
correct search must find, not what it finds.
-/

namespace Astar_en

open Astar_en

variable {V : Type*}

/-- `Reaches G start goal`: there exists a valid path from `start` to `goal`. -/
def Reaches (G : WeightedGraph V) (start goal : V) : Prop :=
  ∃ p : Path V, PathFrom (G := G) start goal p

/-- Set of the costs of the valid paths from `start` to `goal`. -/
def pathCostSet (G : WeightedGraph V) (start goal : V) : Set NNReal :=
  {c | ∃ p : Path V, PathFrom (G := G) start goal p ∧ pathCost G p = c}

/-- **Optimal cost** from `start` to `goal`: infimum of the costs of the valid paths.
    It always exists in `ℝ≥0`, and equals `0` when the goal is unreachable — by
    convention, not because a path leads there. -/
noncomputable def optimalCost (G : WeightedGraph V) (start goal : V) : NNReal :=
  sInf (pathCostSet G start goal)

section

variable {G : WeightedGraph V}

/-- Membership condition for `pathCostSet`. -/
theorem mem_pathCostSet {start goal : V} {c : NNReal} :
    c ∈ pathCostSet G start goal ↔
      ∃ p : Path V, PathFrom (G := G) start goal p ∧ pathCost G p = c :=
  Iff.rfl

/-- The goal is reachable exactly when the set of the costs of its paths is non-empty. -/
theorem pathCostSet_nonempty_iff {start goal : V} :
    (pathCostSet G start goal).Nonempty ↔ Reaches G start goal := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨p, hp, -⟩ := mem_pathCostSet.mp hc
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨pathCost G p, mem_pathCostSet.mpr ⟨p, hp, rfl⟩⟩

/-- Every valid path from `start` to `goal` costs at least the optimal cost. -/
theorem optimalCost_le {start goal : V} {p : Path V} (hp : PathFrom (G := G) start goal p) :
    optimalCost G start goal ≤ pathCost G p :=
  csInf_le' (mem_pathCostSet.mpr ⟨p, hp, rfl⟩)

/-- A quantity bounding from below the cost of every valid path from `start` to `goal`
    is at most the optimal cost — provided the goal is reachable: otherwise the optimal
    cost equals `0`, and a positive quantity does not bound it from below. -/
theorem le_optimalCost {start goal : V} (hr : Reaches G start goal) {c : NNReal}
    (h : ∀ p : Path V, PathFrom (G := G) start goal p → c ≤ pathCost G p) :
    c ≤ optimalCost G start goal := by
  apply (le_csInf_iff'' (pathCostSet_nonempty_iff.mpr hr)).mpr
  rintro c' hc'
  obtain ⟨p, hp, rfl⟩ := mem_pathCostSet.mp hc'
  exact h p hp

/-- Characterisation: a function is a lower bound of path costs exactly when it bounds
    from below the optimal cost of every departure from which the goal is reachable. -/
theorem isTrueRemainingCost_iff {hStar : V → NNReal} {goal : V} :
    IsTrueRemainingCost G hStar goal ↔ ∀ start : V, Reaches G start goal →
      hStar start ≤ optimalCost G start goal := by
  constructor
  · intro h start hr
    exact le_optimalCost hr (fun p hp => h start p hp)
  · intro h start p hp
    exact le_trans (h start ⟨p, hp⟩) (optimalCost_le hp)

/-- The optimal cost is a lower bound of path costs. -/
theorem optimalCost_isTrueRemainingCost (goal : V) :
    IsTrueRemainingCost G (fun n => optimalCost G n goal) goal :=
  fun _ _ hp => optimalCost_le hp

/-- **An arbitrary lower bound is not a cost.** The zero function satisfies
    `IsTrueRemainingCost`, whatever the graph: that hypothesis alone says nothing about
    the cost of reaching the goal (compare with `optimalCost`). -/
theorem zero_isTrueRemainingCost (goal : V) :
    IsTrueRemainingCost G (fun _ => (0 : NNReal)) goal :=
  fun _ _ _ => zero_le

/-- The optimal cost to stay in place is zero. -/
theorem optimalCost_self (start : V) : optimalCost G start start = 0 :=
  le_antisymm (optimalCost_le (show PathFrom (G := G) start start [start] from
    ⟨List.cons_ne_nil _ _, rfl, rfl, isValidPath_singleton start⟩))
    (zero_le : (0 : NNReal) ≤ optimalCost G start start)

/-- Unreachable goal: the optimal cost equals `0`, by convention. No path has that cost
    for all that. -/
theorem optimalCost_eq_zero_of_not_reaches {start goal : V} (h : ¬ Reaches G start goal) :
    optimalCost G start goal = 0 := by
  have he : pathCostSet G start goal = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨p, hp, -⟩ := mem_pathCostSet.mp hc
    exact h ⟨p, hp⟩
  show sInf (pathCostSet G start goal) = 0
  rw [he]
  simp

/-! ## Loop removal -/

/-- A path that goes through a vertex twice writes as `l₁ ++ a :: l₃ ++ a :: l₄`: a
    first passage through `a`, the loop `a :: l₃`, then a second passage through `a`. -/
theorem exists_repeat_of_not_nodup {p : Path V} (h : ¬ p.Nodup) :
    ∃ (l₁ : Path V) (a : V) (l₃ l₄ : Path V), p = l₁ ++ a :: l₃ ++ a :: l₄ := by
  induction p with
  | nil => simp at h
  | cons x t ih =>
    simp only [List.nodup_cons, not_and_or, not_not] at h
    rcases h with hmem | hnd
    · obtain ⟨s, t', rfl⟩ := List.append_of_mem hmem
      exact ⟨[], x, s, t', rfl⟩
    · obtain ⟨l₁, a, l₃, l₄, rfl⟩ := ih hnd
      exact ⟨x :: l₁, a, l₃, l₄, rfl⟩

/-- Removing a loop: if `l₁ ++ a :: l₃ ++ a :: l₄` is a valid path from `start` to
    `goal`, the path `l₁ ++ a :: l₄`, where the loop `a :: l₃` is removed, is one of
    lesser or equal cost, strictly shorter. -/
theorem exists_shorter_pathFrom {l₁ l₃ l₄ : Path V} {a start goal : V}
    (hp : PathFrom (G := G) start goal (l₁ ++ a :: l₃ ++ a :: l₄)) :
    ∃ q : Path V, PathFrom (G := G) start goal q ∧
      q.length < (l₁ ++ a :: l₃ ++ a :: l₄).length ∧
      pathCost G q ≤ pathCost G (l₁ ++ a :: l₃ ++ a :: l₄) := by
  have hvalid : IsValidPath G ((l₁ ++ a :: l₃) ++ (a :: l₄)) := hp.valid
  have hL : IsValidPath G (l₁ ++ a :: l₃) := hvalid.of_append_left
  have hR : IsValidPath G (a :: l₄) :=
    IsValidPath.of_append_right (l₁ ++ a :: l₃) (a :: l₄) hvalid (List.cons_ne_nil _ _)
  have hl₁ : IsValidPath G l₁ := hL.of_append_left
  have hj : ∀ x y : V, l₁.getLast? = some x → (a :: l₄).head? = some y → G.HasArc x y := by
    intro x y hx hy
    rw [← Option.some.inj hy]
    exact hL.last_arc x hx
  have hlast : (l₁ ++ a :: l₄).getLast? = some goal := by
    have ht := hp.getLast?
    rw [List.getLast?_append_of_ne_nil (l₁ ++ a :: l₃) (List.cons_ne_nil _ _)] at ht
    rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil _ _)]
    exact ht
  have hj : ∀ x y : V, l₁.getLast? = some x → (a :: l₄).head? = some y → G.HasArc x y := by
    intro x y hx hy
    rw [← Option.some.inj hy]
    exact hL.last_arc x hx
  have hq : PathFrom (G := G) start goal (l₁ ++ a :: l₄) := by
    have hh := hp.head?
    refine ⟨by simp, ?_, hlast, IsValidPath.append l₁ (a :: l₄) hl₁ hR hj⟩
    · cases l₁ with
      | nil => simpa using hh
      | cons y t =>
        rw [List.head?_append_of_ne_nil (y :: t) (List.cons_ne_nil _ _)]
        rw [List.head?_append_of_ne_nil (y :: t ++ a :: l₃) (List.cons_ne_nil _ _)] at hh
        rwa [List.head?_append_of_ne_nil (y :: t) (List.cons_ne_nil _ _)] at hh
  refine ⟨l₁ ++ a :: l₄, hq, ?_, pathCost_remove_loop l₁ l₃ l₄ a⟩
  simp only [List.length_append, List.length_cons]
  omega

/-- **Loop removal.** Every valid path from `start` to `goal` is dominated by a valid
    path **without repetition** from `start` to `goal`, of lesser or equal cost. No
    finiteness hypothesis: loops are merely removed. -/
theorem exists_nodup_pathFrom {p : Path V} {start goal : V} (hp : PathFrom (G := G) start goal p) :
    ∃ q : Path V, q.Nodup ∧ PathFrom (G := G) start goal q ∧ pathCost G q ≤ pathCost G p := by
  have aux : ∀ (n : ℕ) (p : Path V), p.length ≤ n → ∀ (start goal : V),
      PathFrom (G := G) start goal p →
      ∃ q : Path V, q.Nodup ∧ PathFrom (G := G) start goal q ∧ pathCost G q ≤ pathCost G p := by
    intro n
    induction n with
    | zero =>
        intro p hlen start goal hp
        exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)) hp.1
    | succ n ih =>
        intro p hlen start goal hp
        by_cases hnd : p.Nodup
        · exact ⟨p, hnd, hp, le_rfl⟩
        · obtain ⟨l₁, a, l₃, l₄, rfl⟩ := exists_repeat_of_not_nodup hnd
          obtain ⟨q, hq, hqlen, hle⟩ := exists_shorter_pathFrom hp
          have hlen' : q.length < n + 1 := by
            simp only [List.length_append, List.length_cons] at hlen hqlen ⊢
            omega
          obtain ⟨q₁, hq₁nd, hq₁, hq₁le⟩ := ih q (Nat.le_of_lt_succ hlen') start goal hq
          exact ⟨q₁, hq₁nd, hq₁, le_trans hq₁le hle⟩
  exact aux p.length p (Nat.le_refl p.length) start goal hp

/-- **The optimal cost is attained** when the vertex type is finite and the goal is
    reachable: a valid path from `start` to `goal` costs exactly `optimalCost`. Without
    finiteness, an infimum of `ℝ≥0` may fail to be attained. -/
theorem exists_optimal_pathFrom [Fintype V] {start goal : V} (hr : Reaches G start goal) :
    ∃ p : Path V, PathFrom (G := G) start goal p ∧ pathCost G p = optimalCost G start goal := by
  classical
  set nodupCosts : Set NNReal :=
    {c | ∃ q : Path V, q.Nodup ∧ PathFrom (G := G) start goal q ∧ pathCost G q = c} with hnodup
  have hfin : nodupCosts.Finite := by
    have hsub : nodupCosts ⊆
        (fun q : { l : Path V // l.Nodup } => pathCost G (q : Path V)) '' Set.univ := by
      rw [hnodup]
      intro c hc
      obtain ⟨q, hqnd, _, rfl⟩ := hc
      exact ⟨⟨q, hqnd⟩, Set.mem_univ _, rfl⟩
    exact Set.Finite.subset (Set.Finite.image _ Set.finite_univ) hsub
  have hne : nodupCosts.Nonempty := by
    obtain ⟨p, hp⟩ := hr
    obtain ⟨q, hqnd, hq, _⟩ := exists_nodup_pathFrom hp
    exact ⟨pathCost G q, q, hqnd, hq, rfl⟩
  obtain ⟨q, hqnd, hq, hmin⟩ := hne.csInf_mem hfin
  have hle : pathCost G q ≤ optimalCost G start goal := by
    apply (le_csInf_iff'' (pathCostSet_nonempty_iff.mpr hr)).mpr
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_pathCostSet.mp hc
    obtain ⟨q', hq'nd, hq', hq'le⟩ := exists_nodup_pathFrom hp
    have hmem : pathCost G q' ∈ nodupCosts := ⟨q', hq'nd, hq', rfl⟩
    have hinf := csInf_le' hmem
    linarith
  exact ⟨q, hq, le_antisymm hle (optimalCost_le hq)⟩

/-- **Optimal suffix.** In a valid path `pre ++ x :: suf` going to the goal, replacing
    the suffix `x :: suf` by an optimal-cost suffix from `x` can only improve:
    `pathCost pre + optimalCost x goal ≤ pathCost (pre ++ x :: suf)`. -/
theorem optimal_suffix_le {start goal x : V} {pre suf : Path V}
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    pathCost G pre + optimalCost G x goal ≤ pathCost G (pre ++ x :: suf) := by
  have hsub : PathFrom (G := G) x goal (x :: suf) :=
    PathFrom.of_append_right pre (x :: suf) (List.cons_ne_nil _ _) hp
  have hle := optimalCost_le hsub
  have hle2 := pathCost_append_le (G := G) pre (x :: suf)
  linarith

end

end Astar_en
