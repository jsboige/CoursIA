import Mathlib
import Sudoku.Basic_en

/-!
# Sudoku.State — partial states, candidates and compatible solutions

T2 of #29197 (part 4 of EPIC #26242), child issue #30515.

The lake had no type for a partially filled grid: the only notion of compatibility
was `AgreesWith` (`Sudoku/Basic.lean`), relating a complete solution to a partial
assignment, with no notion of state, candidate or set of compatible solutions
(gap 1 of #29197). This module introduces those definitions. They carry the
statement of part 4 — "every elimination or placement preserves all compatible
solutions" — which will be written in T3.

The definitions only involve `Sudoku.Basic`: the concrete 9×9 geometry
(`Sudoku.Certificate`, delivered by T1) plays no part here, and they hold for any
scope structure.

## Contents
- `State`: a partial assignment, a value or `none` per cell.
- `State.empty`: the state with no fixed value.
- `State.Compatible`, `State.CompatibleSolutions`: the solutions that respect all
  fixed values, and their set.
- `State.HasUniqueSolution`: the uniqueness statement `∃! σ`.
- `State.Candidate`: a possible value in a free cell, excluded by no fixed peer.
- `State.Extends`: an extension that removes no fixed value.

`candidate_of_compatible` links the two notions: in a compatible solution, the value
of a free cell is a candidate. Its proof uses `AllDistinctOn` on the scope shared by
two peers.
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- A grid **state**: a fixed value (`some v`) or no value (`none`) per cell. -/
abbrev State (ι V : Type*) := ι → Option V

namespace State

/-- The **empty** state: no fixed value. -/
def empty : State ι V := fun _ => none

/-- The solution `σ` is **compatible** with the state `st` if it is a solution and
    agrees with every fixed value of `st`. -/
def Compatible (scopes : Scopes ι) (st : State ι V) (σ : Solution ι V) : Prop :=
  IsSolution scopes σ ∧ AgreesWith σ st

/-- The set of **compatible solutions** of the state `st`. -/
def CompatibleSolutions (scopes : Scopes ι) (st : State ι V) : Set (Solution ι V) :=
  {σ | Compatible scopes st σ}

/-- The state `st` has a **unique** compatible solution: the uniqueness statement
    `∃! σ, Compatible scopes st σ`. -/
def HasUniqueSolution (scopes : Scopes ι) (st : State ι V) : Prop :=
  ∃! σ, Compatible scopes st σ

/-- `v` is a **candidate** for the cell `c` in the state `st`: `c` is not fixed and
    none of its fixed peers carries `v`. -/
def Candidate (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V) : Prop :=
  st c = none ∧ ∀ c', IsPeer scopes c c' → st c' ≠ some v

/-- `st₂` **extends** `st₁` if every value fixed in `st₁` is identically fixed in
    `st₂`. A sequence of eliminations and placements produces such an extension. -/
def Extends (st₁ st₂ : State ι V) : Prop :=
  ∀ c v, st₁ c = some v → st₂ c = some v

/-- On the empty state, compatibility reduces to being a solution. -/
@[simp] theorem compatible_empty {scopes : Scopes ι} {σ : Solution ι V} :
    Compatible scopes (empty : State ι V) σ ↔ IsSolution scopes σ := by
  simp [Compatible, AgreesWith, empty]

/-- An extension preserves agreement: if `σ` agrees with `st₂`, it agrees with
    `st₁` as soon as `st₂` extends `st₁`. -/
theorem agreesWith_of_extends {st₁ st₂ : State ι V} {σ : Solution ι V}
    (hext : Extends st₁ st₂) (hag : AgreesWith σ st₂) : AgreesWith σ st₁ := by
  intro c v hv
  exact hag c v (hext c v hv)

/-- An extension can only **remove** compatible solutions: every solution compatible
    with the extended state was already compatible with the initial state. -/
theorem compatible_of_extends {scopes : Scopes ι} {st₁ st₂ : State ι V}
    {σ : Solution ι V} (hext : Extends st₁ st₂) (hc : Compatible scopes st₂ σ) :
    Compatible scopes st₁ σ :=
  ⟨hc.1, agreesWith_of_extends hext hc.2⟩

/-- **The value of a free cell in a compatible solution is a candidate.** This is
    the bridge between the state and the candidates: if `σ` is compatible with `st`
    and `c` is not fixed, then `σ c` is excluded by no fixed peer. -/
theorem candidate_of_compatible {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} (hc : Compatible scopes st σ) {c : ι} (hc_free : st c = none) :
    Candidate scopes st c (σ c) := by
  refine ⟨hc_free, ?_⟩
  intro c' hpeer hsome
  obtain ⟨hne, s, hs, hc_mem, hc'_mem⟩ := hpeer
  have hagree : σ c = σ c' := (hc.2 c' (σ c) hsome).symm
  have had : AllDistinctOn σ s := hc.1 s hs
  exact hne (had hc_mem hc'_mem hagree)

/-- Uniqueness can also be written as the existence of a compatible solution, equal
    to every other compatible solution. -/
theorem hasUniqueSolution_iff {scopes : Scopes ι} {st : State ι V} :
    HasUniqueSolution scopes st ↔
      ∃ σ, Compatible scopes st σ ∧ ∀ τ, Compatible scopes st τ → τ = σ := by
  constructor
  · rintro ⟨σ, hσ, huniq⟩
    exact ⟨σ, hσ, huniq⟩
  · rintro ⟨σ, hσ, huniq⟩
    exact ⟨σ, hσ, huniq⟩

/-- **Non-vacuity witness.** On a one-cell, one-value grid, the empty state has a
    unique compatible solution: `HasUniqueSolution` is not empty. This is a
    consistency witness, not a Sudoku result. -/
theorem hasUniqueSolution_one :
    HasUniqueSolution ({(Finset.univ : Finset (Fin 1))} : Scopes (Fin 1))
      (empty : State (Fin 1) (Fin 1)) := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · intro s _ c c' _ _ _
    exact Subsingleton.elim c c'
  · intro c v hv
    cases hv
  · intro τ _
    funext i
    exact Subsingleton.elim (τ i) 0

end State

end Sudoku_en
