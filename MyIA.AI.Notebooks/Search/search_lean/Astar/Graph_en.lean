import Mathlib

/-!
# Astar.Graph — weighted graphs, arcs, valid paths, cost of a path

English mirror of `AStar/Graph.lean` (FR-first canonical), tranche 1 EPIC #4980
(search_lean). Convention i18n Lean ratified by ai-01 (2026-07-04, #4980
comment-4881909354): distinct FR + EN sibling files in the same lake, both
compile; namespace `Astar_en` (anti-collision with FR `Astar`); non-docstring
content byte-identical (CI drift-detectable); EN docstrings manually translated.

Abstract model for the optimality proof of A* (issue #4048). A weighted directed
graph with non-negative edges (`NNReal` ≡ ℝ≥0), paths seen as lists of vertices,
and the cost of a path as the sum of the costs of its consecutive arcs.

An **absent arc** and a **zero-cost arc** are two distinct things (#34880):
`edge a b` is `none` in the first case, `some 0` in the second. A path leads
from `start` to `goal` only if each of its consecutive arcs exists
(`IsValidPath`).
-/

namespace Astar_en

/- Abstract vertices: `V` is the vertex type, a parameter of the model. -/
variable {V : Type*}

/-- Weighted directed graph. `edge a b = some w`: the arc `a → b` exists and costs `w`
    (non-negative, possibly zero); `edge a b = none`: there is no arc `a → b`.
    The non-negativity assumption (`NNReal`) is exactly the assumption required
    for the optimality of A*. -/
structure WeightedGraph (V : Type*) where
  /-- Cost (non-negative) of each directed arc, or `none` in the absence of an arc. -/
  edge : V → V → Option NNReal

/-- The arc `a → b` exists. To be distinguished from `G.cost a b = 0`, which also holds
    for a zero-cost arc and, by convention, in the absence of an arc. -/
def WeightedGraph.HasArc (G : WeightedGraph V) (a b : V) : Prop :=
  ∃ w : NNReal, G.edge a b = some w

/-- Cost of the arc `a → b`. By convention `0` in the absence of an arc: `pathCost` reads
    this value only on the arcs of a valid path, which all exist. -/
def WeightedGraph.cost (G : WeightedGraph V) (a b : V) : NNReal :=
  (G.edge a b).getD 0

/-- A path is a list of consecutive vertices. -/
abbrev Path (V : Type*) := List V

/-- **Valid** path: each of its consecutive arcs exists. -/
def IsValidPath (G : WeightedGraph V) : Path V → Prop
  | [] => True
  | [_] => True
  | v₀ :: v₁ :: rest => G.HasArc v₀ v₁ ∧ IsValidPath G (v₁ :: rest)

/-- Cost of a path = sum of the costs of its consecutive arcs.

    `pathCost [] = 0`, `pathCost [v] = 0` (a lone vertex has no arc),
    `pathCost [v₀, v₁, v₂, ...] = cost v₀ v₁ + cost v₁ v₂ + ...`. -/
def pathCost (G : WeightedGraph V) : Path V → NNReal
  | [] => 0
  | [_] => 0
  | v₀ :: v₁ :: rest => G.cost v₀ v₁ + pathCost G (v₁ :: rest)

/-- A path `p` goes from `start` to `goal`: it is non-empty, its first vertex is
    `start`, its last vertex is `goal`, and it is valid (each of its consecutive
    arcs exists). -/
def PathFrom {G : WeightedGraph V} (start goal : V) (p : Path V) : Prop :=
  p ≠ [] ∧ p.head? = some start ∧ p.getLast? = some goal ∧ IsValidPath G p

/- In the lemmas, `G` is implicit: the dotted notation (`hp.valid`,
`h.tail_of_ne_nil`) then reads naturally. -/
section

variable {G : WeightedGraph V}

@[simp]
theorem isValidPath_nil : IsValidPath G ([] : Path V) := True.intro

@[simp]
theorem isValidPath_singleton (v : V) : IsValidPath G [v] := True.intro

@[simp]
theorem isValidPath_cons_cons (v₀ v₁ : V) (rest : Path V) :
    IsValidPath G (v₀ :: v₁ :: rest) ↔ (G.HasArc v₀ v₁ ∧ IsValidPath G (v₁ :: rest)) :=
  Iff.rfl

/-- The tail of a valid path of length at least two is a valid path. -/
theorem IsValidPath.tail {v₀ v₁ : V} {rest : Path V} (h : IsValidPath G (v₀ :: v₁ :: rest)) :
    IsValidPath G (v₁ :: rest) :=
  ((isValidPath_cons_cons v₀ v₁ rest).mp h).2

/-- The non-empty tail of a valid path is a valid path. -/
theorem IsValidPath.tail_of_ne_nil {a : V} {l : Path V} (h : IsValidPath G (a :: l))
    (hne : l ≠ []) : IsValidPath G l := by
  cases l with
  | nil => exact absurd (rfl : ([] : Path V) = []) hne
  | cons c t => exact h.2

/-- Every non-empty contiguous block of a valid path is a valid path. -/
theorem IsValidPath.of_append_right (l₁ l₂ : Path V) (h : IsValidPath G (l₁ ++ l₂))
    (hne : l₂ ≠ []) : IsValidPath G l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a l₁ ih =>
    rw [List.cons_append] at h
    have h' : l₁ ++ l₂ ≠ [] := by
      intro hc
      exact hne (List.append_eq_nil_iff.mp hc).2
    exact ih (h.tail_of_ne_nil h')

/-- A suffix `p.drop i` of a valid path is a valid path. -/
theorem IsValidPath.drop {p : Path V} (h : IsValidPath G p) (i : ℕ) :
    IsValidPath G (p.drop i) := by
  induction i generalizing p with
  | zero => simpa using h
  | succ i ih =>
    cases p with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b l => exact ih h.2

@[simp]
theorem pathCost_nil : pathCost G ([] : Path V) = 0 := rfl

@[simp]
theorem pathCost_singleton (v : V) : pathCost G [v] = 0 := rfl

@[simp]
theorem pathCost_cons_cons (v₀ v₁ : V) (rest : Path V) :
    pathCost G (v₀ :: v₁ :: rest) = G.cost v₀ v₁ + pathCost G (v₁ :: rest) := rfl

/-- The cost of a path `a :: l` is that of `l`, increased by the cost of the arc from `a`
    to the first vertex of `l` (`0` if `l` is empty). -/
theorem pathCost_cons (a : V) (l : Path V) :
    pathCost G (a :: l) = (l.head?.map (G.cost a)).getD 0 + pathCost G l := by
  cases l with
  | nil => simp only [List.head?_nil, Option.map_none, Option.getD_none, pathCost_nil,
      pathCost_singleton, add_zero]
  | cons c t => rfl

/-- Cost of a path `a :: l` whose first vertex of `l` is known. -/
theorem pathCost_cons_head {a b : V} {l : Path V} (hl : l.head? = some b) :
    pathCost G (a :: l) = G.cost a b + pathCost G l := by
  rw [pathCost_cons, hl]
  rfl

/-- On an existing arc, `cost` is the weight carried by `edge`. -/
theorem cost_eq_of_edge {a b : V} {w : NNReal} (h : G.edge a b = some w) :
    G.cost a b = w := by
  unfold WeightedGraph.cost
  rw [h]
  rfl

/-- In the absence of an arc, the conventional cost is zero. -/
theorem cost_eq_zero_of_not_hasArc {a b : V} (h : ¬ G.HasArc a b) : G.cost a b = 0 := by
  unfold WeightedGraph.cost
  cases he : G.edge a b with
  | none => rfl
  | some w => exact absurd ⟨w, he⟩ h

/-- Last vertex of a path `a :: l` not reduced to `a`: that of `l`. -/
theorem getLast?_cons_ne_nil {a : V} {l : Path V} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  rw [List.getLast?_cons]
  cases hl : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h
  | some z => rfl

/-- A path leading to the goal is valid. -/
theorem PathFrom.valid {start goal : V} {p : Path V} (hp : PathFrom (G := G) start goal p) :
    IsValidPath G p := hp.2.2.2

/-- First vertex of a path going from `start` to the goal. -/
theorem PathFrom.head? {start goal : V} {p : Path V} (hp : PathFrom (G := G) start goal p) :
    p.head? = some start := hp.2.1

/-- Last vertex of a path leading to the goal. -/
theorem PathFrom.getLast? {start goal : V} {p : Path V} (hp : PathFrom (G := G) start goal p) :
    p.getLast? = some goal := hp.2.2.1

/-- An existing arc `a → b`, followed by a valid path from `b` to the goal, gives a
    valid path from `a` to the goal. -/
theorem PathFrom.cons {a b goal : V} {q : Path V} (harc : G.HasArc a b)
    (hq : PathFrom (G := G) b goal q) : PathFrom (G := G) a goal (a :: q) := by
  cases q with
  | nil => exact absurd (rfl : ([] : Path V) = []) hq.1
  | cons c t =>
    have hcb : c = b := by simpa using hq.head?
    subst hcb
    refine ⟨List.cons_ne_nil _ _, rfl, ?_, ⟨harc, hq.valid⟩⟩
    rw [getLast?_cons_ne_nil (List.cons_ne_nil _ _)]
    exact hq.getLast?

/-- Every non-empty suffix `x :: suf` of a valid path `pre ++ x :: suf` leading to the
    goal is a valid path from `x` to the goal, of lower or equal cost: the cost of a
    path grows with its prefixes. -/
theorem pathFrom_of_suffix {start goal x : V} {pre suf : Path V}
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    PathFrom (G := G) x goal (x :: suf) ∧
      pathCost G (x :: suf) ≤ pathCost G (pre ++ x :: suf) := by
  induction pre generalizing start with
  | nil =>
    have hx : x = start := by simpa using hp.head?
    subst hx
    exact ⟨hp, le_rfl⟩
  | cons a pre ih =>
    have hne : pre ++ x :: suf ≠ [] := by simp
    have hvalid : IsValidPath G (pre ++ x :: suf) := hp.valid.tail_of_ne_nil hne
    have hlast : (pre ++ x :: suf).getLast? = some goal := by
      rw [← getLast?_cons_ne_nil hne]
      exact hp.getLast?
    obtain ⟨s, hs⟩ : ∃ s : V, (pre ++ x :: suf).head? = some s := by
      cases hh : (pre ++ x :: suf).head? with
      | none => exact absurd (List.head?_eq_none_iff.mp hh) hne
      | some s => exact ⟨s, rfl⟩
    obtain ⟨hsuf, hle⟩ := ih (start := s) ⟨hne, hs, hlast, hvalid⟩
    have hc : pathCost G (a :: (pre ++ x :: suf)) = G.cost a s + pathCost G (pre ++ x :: suf) :=
      pathCost_cons_head (a := a) (b := s) hs
    refine ⟨hsuf, ?_⟩
    rw [List.cons_append, hc]
    linarith

/-- Every prefix of a valid path is a valid path. -/
theorem IsValidPath.of_append_left {l₁ l₂ : Path V} (h : IsValidPath G (l₁ ++ l₂)) :
    IsValidPath G l₁ := by
  induction l₁ with
  | nil => exact True.intro
  | cons a l₁ ih =>
    cases l₁ with
    | nil => exact True.intro
    | cons b l₁ =>
      rw [List.cons_append] at h
      exact ⟨h.1, ih h.2⟩

/-- The arc going from the last vertex of a prefix `l₁` to the vertex `a` that follows it
    in a valid path `l₁ ++ a :: r` exists. -/
theorem IsValidPath.last_arc {l₁ : Path V} {a : V} {r : Path V}
    (h : IsValidPath G (l₁ ++ a :: r)) : ∀ x : V, l₁.getLast? = some x → G.HasArc x a := by
  induction l₁ with
  | nil => intro x hx; simp at hx
  | cons y t ih =>
    intro x hx
    cases t with
    | nil =>
      rw [List.singleton_append] at h
      have hy : y = x := by simpa using hx
      rw [hy] at h
      exact h.1
    | cons z t' =>
      rw [List.cons_append] at h
      have h' : IsValidPath G ((z :: t') ++ a :: r) := by
        rw [List.cons_append]
        exact h.2
      rw [getLast?_cons_ne_nil (List.cons_ne_nil _ _)] at hx
      exact ih h' x hx

/-- Two valid paths concatenate into a valid path as soon as their junction is an
    existing arc. The junction hypothesis is vacuous if either of the two is empty. -/
theorem IsValidPath.append : ∀ (l₁ l₂ : Path V), IsValidPath G l₁ → IsValidPath G l₂ →
    (∀ a b : V, l₁.getLast? = some a → l₂.head? = some b → G.HasArc a b) →
    IsValidPath G (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ h₂ _; exact h₂
  | cons x t ih =>
    intro l₂ h₁ h₂ harc
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact True.intro
      | cons y s => exact ⟨harc x y rfl rfl, h₂⟩
    | cons y s =>
      have hl : (x :: y :: s).getLast? = (y :: s).getLast? :=
        getLast?_cons_ne_nil (List.cons_ne_nil _ _)
      refine ⟨h₁.1, ih l₂ h₁.2 h₂ (fun a b ha hb => harc a b (by rw [hl]; exact ha) hb)⟩

/-- The cost of a concatenation is at least the sum of the costs of its two parts. -/
theorem pathCost_append_le (l₁ l₂ : Path V) :
    pathCost G l₁ + pathCost G l₂ ≤ pathCost G (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil =>
      have hle : pathCost G l₂ ≤ pathCost G (x :: l₂) := by
        rw [pathCost_cons]
        exact le_add_of_nonneg_left zero_le
      simpa using hle
    | cons y s =>
      simp only [List.cons_append] at ih ⊢
      rw [pathCost_cons_cons, pathCost_cons_cons]
      linarith

/-- Cost of a concatenation of two non-empty paths: cost of the first one, cost of the
    junction arc, cost of the second one. -/
theorem pathCost_append {l₁ l₂ : Path V} {a b : V} (hlast : l₁.getLast? = some a)
    (hhead : l₂.head? = some b) :
    pathCost G (l₁ ++ l₂) = pathCost G l₁ + G.cost a b + pathCost G l₂ := by
  induction l₁ generalizing a with
  | nil => simp at hlast
  | cons x t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp at hhead
      | cons y s =>
        have hxa : x = a := by simpa using hlast
        have hyb : y = b := by simpa using hhead
        subst hxa
        subst hyb
        simp only [List.singleton_append, pathCost_cons_cons, pathCost_singleton, zero_add]
    | cons y s =>
      have hl : (x :: y :: s).getLast? = (y :: s).getLast? :=
        getLast?_cons_ne_nil (List.cons_ne_nil _ _)
      have hhead' : (((y :: s) ++ l₂) : Path V).head? = some y := by simp
      rw [List.cons_append, pathCost_cons_head (a := x) hhead',
        ih (a := a) (by rw [← hl]; exact hlast), pathCost_cons_cons]
      ring

/-- Concatenating a non-empty valid path `l₁` from `start` to `a` and a non-empty valid
    path `l₂` from `b` to the goal, where `a → b` is an existing arc, gives a valid
    path from `start` to the goal. -/
theorem PathFrom.append {l₁ l₂ : Path V} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (h₁ : IsValidPath G l₁) (h₂ : IsValidPath G l₂)
    (harc : ∀ a b : V, l₁.getLast? = some a → l₂.head? = some b → G.HasArc a b)
    {start goal : V} (hstart : l₁.head? = some start) (hgoal : l₂.getLast? = some goal) :
    PathFrom (G := G) start goal (l₁ ++ l₂) :=
  ⟨fun hc => hne₁ (List.append_eq_nil_iff.mp hc).1,
   (List.head?_append_of_ne_nil l₁ hne₁).trans hstart,
   (List.getLast?_append_of_ne_nil l₁ hne₂).trans hgoal,
   IsValidPath.append l₁ l₂ h₁ h₂ harc⟩

/-- The non-empty block `l₂` of a path to the goal is a path from its head to the goal. -/
theorem PathFrom.of_append_right (l₁ l₂ : Path V) {start goal : V} (hne : l₂ ≠ [])
    (hp : PathFrom (G := G) start goal (l₁ ++ l₂)) :
    PathFrom (G := G) (l₂.headD start) goal l₂ := by
  cases l₂ with
  | nil => exact absurd rfl hne
  | cons z t =>
    have hval : IsValidPath G (z :: t) :=
      IsValidPath.of_append_right l₁ (z :: t) hp.valid (List.cons_ne_nil _ _)
    have hl : (z :: t).getLast? = some goal := by
      have h := hp.getLast?
      rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil _ _)] at h
      exact h
    exact ⟨List.cons_ne_nil _ _, rfl, hl, hval⟩

/-- Extending a path `y :: l₁` by `l₂` can only increase its cost. -/
theorem pathCost_cons_le (y : V) (l₁ l₂ : Path V) :
    pathCost G (y :: l₁) ≤ pathCost G (y :: (l₁ ++ l₂)) := by
  cases l₁ with
  | nil =>
    simp only [List.nil_append, pathCost_cons, pathCost_nil, List.head?_nil,
      Option.map_none, Option.getD_none, add_zero]
    exact le_trans (zero_le : (0 : NNReal) ≤ pathCost G l₂)
      (le_add_of_nonneg_left
        (zero_le : (0 : NNReal) ≤ ((l₂.head?.map (G.cost y)).getD 0)))
  | cons z t =>
    rw [List.cons_append, pathCost_cons_cons, pathCost_cons_cons, ← List.cons_append]
    have hle := pathCost_append_le (G := G) (z :: t) l₂
    have h0 : (0 : NNReal) ≤ pathCost G l₂ := zero_le
    linarith

/-- Removing a loop costs nothing: the path `l₁ ++ a :: r₂`, obtained by cutting the
    loop `a :: r₁` out of the path `l₁ ++ a :: r₁ ++ a :: r₂`, costs less. -/
theorem pathCost_remove_loop : ∀ (l₁ r₁ r₂ : Path V) (a : V),
    pathCost G (l₁ ++ a :: r₂) ≤ pathCost G (l₁ ++ a :: r₁ ++ a :: r₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro r₁ r₂ a
    cases r₁ with
    | nil =>
      simp only [List.nil_append, List.singleton_append, pathCost_cons_cons]
      exact le_add_of_nonneg_left zero_le
    | cons y s =>
      obtain ⟨c, hc⟩ : ∃ c : V, ((y :: s : Path V)).getLast? = some c := by
        cases h : ((y :: s : Path V)).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.cons_ne_nil _ _)
        | some c => exact ⟨c, rfl⟩
      have h1 : pathCost G ([a] ++ (y :: s) ++ (a :: r₂)) =
          pathCost G [a] + G.cost a y + pathCost G ((y :: s) ++ (a :: r₂)) :=
        pathCost_append (l₁ := [a]) (l₂ := (y :: s) ++ (a :: r₂)) (a := a) (b := y) rfl rfl
      have h2 : pathCost G ((y :: s) ++ (a :: r₂)) =
          pathCost G (y :: s) + G.cost c a + pathCost G (a :: r₂) :=
        pathCost_append (l₁ := y :: s) (l₂ := a :: r₂) (a := c) (b := a) hc rfl
      show pathCost G ([] ++ a :: r₂) ≤ pathCost G ([a] ++ (y :: s) ++ (a :: r₂))
      rw [h1, h2]
      have h0 : (0 : NNReal) ≤ G.cost c a := zero_le
      have h0' : (0 : NNReal) ≤ G.cost a y := zero_le
      have h0'' : (0 : NNReal) ≤ pathCost G (y :: s) := zero_le
      simp only [List.nil_append, pathCost_singleton]
      linarith
  | cons x t ih =>
    intro r₁ r₂ a
    show pathCost G (x :: (t ++ a :: r₂)) ≤ pathCost G (x :: (t ++ a :: r₁ ++ a :: r₂))
    rw [pathCost_cons (G := G) x (t ++ a :: r₂),
      pathCost_cons (G := G) x (t ++ a :: r₁ ++ a :: r₂)]
    have ht : ((t ++ a :: r₂) : Path V).head? = ((t ++ a :: r₁ ++ a :: r₂) : Path V).head? := by
      cases t with
      | nil => rfl
      | cons z s => rfl
    rw [ht]
    have hih := ih r₁ r₂ a
    have h0 : (0 : NNReal) ≤ (((t ++ a :: r₂) : Path V).head?.map (G.cost x)).getD 0 :=
      zero_le
    linarith

end

end Astar_en
