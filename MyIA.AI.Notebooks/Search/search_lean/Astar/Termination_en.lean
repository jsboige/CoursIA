import Astar.SearchState_en

/-!
# Astar.Termination — termination of no-reopen search

On a finite vertex type, the `graphNoReopen` variant of the relational
search (`Astar.SearchState`) **terminates**: each transition strictly
decreases a lexicographic measure, so no infinite execution exists.

The measure, in order of priority, is:

1. the **stopping indicator**: `1` while the state has no result, `0`
   otherwise. Stopping on the goal goes from `1` to `0` and allows no
   further transition;
2. the **closed deficit**, `Nat.card V - s.closed.ncard`: each expansion
   closes a new vertex (`CanEnqueue` forbids processing an already
   closed vertex), so the deficit strictly decreases;
3. the **frontier length**: rejecting an already closed vertex removes
   exactly one entry without adding any, so the length strictly decreases.

The measure strictly decreases for the three forms of transition
(`finish`, `expand`, `discardClosed`); well-foundedness of `SearchStep`
follows by preimage on the lexicographic order of `ℕ`.

This module proves neither completeness nor optimality of a run.
Termination is not proved for the `tree` variants (the frontier may
grow without bounds) and `graphReopen` (reopening removes vertices from
the closed set, so the deficit may rise).
-/

namespace Astar_en

variable {V : Type*} [Fintype V]

/-- Stopping indicator: `1` if the state has no result yet, `0` otherwise. -/
def ResultPhase (s : SearchState V) : ℕ := if s.result = none then 1 else 0

/-- Closed deficit: number of vertices of the type that are not yet
    closed. -/
noncomputable def ClosedDeficit (s : SearchState V) : ℕ := Nat.card V - s.closed.ncard

/-- Lexicographic measure of a no-reopen search step:
    (stopping indicator, closed deficit, frontier length). -/
noncomputable def NoReopenMeasure (s : SearchState V) : ℕ × (ℕ × ℕ) :=
  (ResultPhase s, (ClosedDeficit s, s.openEntries.length))

omit [Fintype V] in
/-- Without reopening, the closed set after an expansion is the previous
    closed set with the processed vertex added. -/
theorem expansion_noReopen_closed (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children) :
    t.closed = insert e.vertex s.closed := by
  simpa using hexp.2.2.2.2.2.2

/-- Without reopening, each expansion strictly increases the number of
    closed vertices. -/
theorem expansion_noReopen_closed_card (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children)
    (hne : e.vertex ∉ s.closed) :
    t.closed.ncard = s.closed.ncard + 1 := by
  rw [expansion_noReopen_closed G h s t e remaining children hexp,
    Set.ncard_insert_of_notMem hne]

/-- Without reopening, each expansion strictly decreases the closed
    deficit. -/
theorem expansion_noReopen_deficit_lt (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children)
    (hne : e.vertex ∉ s.closed) :
    ClosedDeficit t < ClosedDeficit s := by
  have hcard : t.closed.ncard = s.closed.ncard + 1 :=
    expansion_noReopen_closed_card G h s t e remaining children hexp hne
  have hle : s.closed.ncard + 1 ≤ Nat.card V := by
    have h := Set.ncard_le_card (insert e.vertex s.closed)
    rw [Set.ncard_insert_of_notMem hne] at h
    exact h
  unfold ClosedDeficit
  rw [hcard]
  omega

omit [Fintype V] in
/-- Rejecting a closed vertex removes exactly one entry from the frontier. -/
theorem discardClosed_frontier_length_lt (e : SearchEntry V)
    (remaining : List (SearchEntry V)) (s t : SearchState V)
    (remove : s.openEntries.Perm (e :: remaining)) (openEq : t.openEntries = remaining) :
    t.openEntries.length < s.openEntries.length := by
  have hlen := remove.length_eq
  rw [openEq]
  simp at hlen
  omega

/-- Each transition of no-reopen search strictly decreases the
    lexicographic measure. -/
theorem noReopen_step_measure_decreases (G : WeightedGraph V) (goal : V) (h : V → NNReal)
    (s t : SearchState V) (hs : SearchStep .graphNoReopen G goal h s t) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (NoReopenMeasure t) (NoReopenMeasure s) := by
  cases hs with
  | finish e hf allowed =>
    have hs : ResultPhase s = 1 := by simp [ResultPhase, hf.1]
    have ht : ResultPhase t = 0 := by simp [ResultPhase, hf.2.2.2.2.2]
    unfold NoReopenMeasure
    rw [hs, ht]
    exact Prod.Lex.left _ _ (by norm_num)
  | expand e remaining children notGoal allowed hexp treeComplete noReopenComplete reopenComplete =>
    have hne : e.vertex ∉ s.closed := by simpa [CanEnqueue] using allowed
    have hdef : ClosedDeficit t < ClosedDeficit s :=
      expansion_noReopen_deficit_lt G h s t e remaining children hexp hne
    have hs : ResultPhase s = 1 := by simp [ResultPhase, hexp.2.1]
    have ht : ResultPhase t = 1 := by simp [ResultPhase, hexp.2.2.2.2.2.1]
    unfold NoReopenMeasure
    rw [hs, ht]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hdef)
  | discardClosed e remaining noReopen closed pending remove openEq closedEq resultEq =>
    have hs : ResultPhase s = 1 := by simp [ResultPhase, pending]
    have ht : ResultPhase t = 1 := by simp [ResultPhase, resultEq]
    have hdef : ClosedDeficit t = ClosedDeficit s := by simp [ClosedDeficit, closedEq]
    have hlen : t.openEntries.length < s.openEntries.length :=
      discardClosed_frontier_length_lt e remaining s t remove openEq
    unfold NoReopenMeasure
    rw [hs, ht, hdef]
    exact Prod.Lex.right _ (Prod.Lex.right _ hlen)

/-- The transition relation of no-reopen search, taken in the reverse
    direction (successor, predecessor), is well-founded: no infinite
    execution exists, since the measure decreases at every step. -/
theorem wellFounded_noReopen_searchStep (G : WeightedGraph V) (goal : V) (h : V → NNReal) :
    WellFounded (fun t s => SearchStep .graphNoReopen G goal h s t) := by
  refine WellFounded.intro fun s => ?_
  have step : ∀ x : ℕ × (ℕ × ℕ),
      (∀ y, Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) y x →
        ∀ s, NoReopenMeasure s = y → Acc (fun t s => SearchStep .graphNoReopen G goal h s t) s) →
      ∀ s, NoReopenMeasure s = x → Acc (fun t s => SearchStep .graphNoReopen G goal h s t) s := by
    intro x ih s hs
    subst hs
    apply Acc.intro
    intro t ht
    exact ih (NoReopenMeasure t) (noReopen_step_measure_decreases G goal h s t ht) t rfl
  exact WellFounded.induction IsWellFounded.wf (NoReopenMeasure s) step s rfl

/-- Every state of no-reopen search is accessible: there is no infinite
    chain of transitions starting from this state. -/
theorem accessible_noReopen_searchStep (G : WeightedGraph V) (goal : V) (h : V → NNReal)
    (s : SearchState V) :
    Acc (fun t s => SearchStep .graphNoReopen G goal h s t) s := by
  cases wellFounded_noReopen_searchStep G goal h with
  | intro hacc => exact hacc s

/-- Witness: on an arc-free graph, a no-reopen expansion of a unique
    frontier state closes the processed vertex. -/
example : SearchStep .graphNoReopen ⟨fun _ _ => none⟩ true (fun _ => 0)
    ⟨[⟨false, [false], 0⟩], ∅, none⟩ ⟨[], {false}, none⟩ := by
  refine SearchStep.expand ⟨false, [false], 0⟩ [] [] ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · simp [CanEnqueue]
  · simp [Expansion, Selected]
  · intro _ v hv
    obtain ⟨w, hw⟩ := hv
    dsimp only at hw
    cases hw
  · intro _ v hv _ _
    obtain ⟨w, hw⟩ := hv
    dsimp only at hw
    cases hw
  · intro hpol
    cases hpol

/-- Witness: the measure goes from `(1, (2, 1))` to `(1, (1, 0))` between
    the initial state on `Bool` and the state obtained by closing `false`. -/
example : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (NoReopenMeasure (⟨[], {false}, none⟩ : SearchState Bool))
    (NoReopenMeasure (⟨[⟨false, [false], 0⟩], ∅, none⟩ : SearchState Bool)) := by
  simp [NoReopenMeasure, ResultPhase, ClosedDeficit]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (by norm_num))

end Astar_en
