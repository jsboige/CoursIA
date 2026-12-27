import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Propagation_en

/-!
# Sudoku.Wings — soundness of the wing rules: XY-Wing and XYZ-Wing

T5e tranche of EPIC #26242 (issue #29197), in the `sudoku_lean` lake of the `Sudoku`
series. The Python solver (`inference_trace.py`, rules `_xy_wing` and `_xyz_wing`)
detects two wing-based elimination patterns:

- **XY-Wing**: a **pivot** with two candidates `{x, y}`, and **two wings**, peers of
  the pivot, with two candidates `{x, z}` and `{y, z}`. A cell that sees **both
  wings** cannot carry `z`.
- **XYZ-Wing**: a **pivot** with **three** candidates `{x, y, z}`, and two wings,
  peers of the pivot, with two candidates `{x, z}` and `{y, z}`. A cell that sees
  **the pivot and both wings** cannot carry `z`.

This module proves the **soundness** of these two rules in the abstract `Sudoku.Basic`
framework: removing `z` from a cell **removes no compatible solution**. The keystone is
the same as for propagation (`Sudoku.Propagation`): `peer_excludes_value` — a cell
carrying a value excludes it from all its peers.

**Honest framing (G.3/G.9).** The value premises are stated **at the solution level**
(`∀ σ, State.Compatible → …`): the Lean `candidateBoard` is the **initial** board, it
cannot express the solver's working grid (candidates pruned as it goes). The two
statements are therefore **weaker** than the Python rules — which suffices for
soundness: a weaker rule eliminates less, so it cannot be false.

**Witnesses.** The module provides, for each rule, a **concrete witness** (the pattern
does fire the elimination) and a **counterexample** (the target's geometry is
essential: if it sees only one wing, or the pivot alone, the elimination is no longer
justified).
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- `IsPeer` is decidable once `ι` is finite with a decidable equality. This is
    what the `by decide` calls on the concrete geometries (witness and
    counterexamples) rest on: `∃ s ∈ scopes, c ∈ s ∧ c' ∈ s` is decidable because
    `scopes` is a `Finset`. -/
instance isPeerDecidable [Fintype ι] [DecidableEq ι]
    (scopes : Scopes ι) (c c' : ι) : Decidable (IsPeer scopes c c') := by
  unfold IsPeer
  -- `c ≠ c'` and `∃ s ∈ scopes, c ∈ s ∧ c' ∈ s` are decidable by the usual
  -- instances (decidable equality + `Fintype ι`): so is the conjunction.
  infer_instance

/-! ## XY-Wing -/

/-- The **XY-Wing** pattern: a pivot with two values `{x, y}`, two wings that are
    peers of the pivot, with two values `{x, z}` and `{y, z}`. The premises are stated
    at the compatible-solution level, not at the initial-board level (G.3/G.9
    framing). -/
structure XYWing (scopes : Scopes ι) (st : State ι V)
    (pivot wing₁ wing₂ : ι) (x y z : V) where
/-- The first wing is a peer of the pivot. -/
  pivot_peer_wing₁ : IsPeer scopes pivot wing₁
/-- The second wing is a peer of the pivot. -/
  pivot_peer_wing₂ : IsPeer scopes pivot wing₂
/-- The three values are distinct. -/
  values_distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z
  /-- In any compatible solution the pivot carries `x` or `y`. -/
  pivot_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ pivot = x ∨ σ pivot = y
  /-- In any compatible solution the first wing carries `x` or `z`. -/
  wing₁_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₁ = x ∨ σ wing₁ = z
  /-- In any compatible solution the second wing carries `y` or `z`. -/
  wing₂_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₂ = y ∨ σ wing₂ = z

/-- **Soundness of the XY-Wing.** If `t` is a peer of both wings, then **no**
    compatible solution carries `z` at `t`: removing `z` from `t`'s candidates removes
    no solution.

    **Proof.** In a compatible solution the pivot carries `x` or `y`. If it carries
    `x`, the first wing (a peer of the pivot) cannot carry `x`, so it carries `z`, and
    `t` (a peer of that wing) cannot carry `z`. If it carries `y`, we argue symmetrically
    on the second wing. (The two wings need **not** be peers of each other — the
    Python rule is sound as written.) -/
theorem xy_wing_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) := by
  apply Justified.elim
  intro σ hσ
  have hcompat : State.Compatible scopes st σ :=
    (compatible_candidateBoard_iff scopes st σ).mp hσ
  rcases W.pivot_vals σ hcompat with hpx | hpy
  · have hne : σ wing₁ ≠ x :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₁ x W.pivot_peer_wing₁ hpx
    rcases W.wing₁_vals σ hcompat with h1x | h1z
    · exact absurd h1x hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₁ t z ht₁ h1z
  · have hne : σ wing₂ ≠ y :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₂ y W.pivot_peer_wing₂ hpy
    rcases W.wing₂_vals σ hcompat with h2y | h2z
    · exact absurd h2y hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₂ t z ht₂ h2z

/-- An XY-Wing elimination **exactly** preserves the set of compatible solutions. -/
theorem xy_wing_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t z))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (xy_wing_elim_justified W t ht₁ ht₂)

/-! ## XYZ-Wing -/

/-- The **XYZ-Wing** pattern: a pivot with **three** values `{x, y, z}`, two wings
    that are peers of the pivot with two values `{x, z}` and `{y, z}`. -/
structure XYZWing (scopes : Scopes ι) (st : State ι V)
    (pivot wing₁ wing₂ : ι) (x y z : V) where
/-- The first wing is a peer of the pivot. -/
  pivot_peer_wing₁ : IsPeer scopes pivot wing₁
/-- The second wing is a peer of the pivot. -/
  pivot_peer_wing₂ : IsPeer scopes pivot wing₂
  /-- Les trois valeurs sont distinctes. -/
  values_distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z
/-- In any compatible solution the pivot carries `x`, `y` or `z`. -/
  pivot_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ pivot = x ∨ σ pivot = y ∨ σ pivot = z
  /-- In any compatible solution the first wing carries `x` or `z`. -/
  wing₁_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₁ = x ∨ σ wing₁ = z
  /-- In any compatible solution the second wing carries `y` or `z`. -/
  wing₂_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₂ = y ∨ σ wing₂ = z

/-- **Soundness of the XYZ-Wing.** If `t` is a peer **of the pivot and of both
    wings**, then no compatible solution carries `z` at `t`.

    **Proof.** In a compatible solution the pivot carries `x`, `y` or `z`. If it
    carries `z`, `t` (a peer of the pivot) cannot carry `z`. If it carries `x`, the
    first wing cannot carry `x`, so it carries `z`, and `t` cannot carry `z`. If it
    carries `y`, symmetric on the second wing. -/
theorem xyz_wing_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYZWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht_p : IsPeer scopes pivot t)
    (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) := by
  apply Justified.elim
  intro σ hσ
  have hcompat : State.Compatible scopes st σ :=
    (compatible_candidateBoard_iff scopes st σ).mp hσ
  rcases W.pivot_vals σ hcompat with hpx | hpy | hpz
  · have hne : σ wing₁ ≠ x :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₁ x W.pivot_peer_wing₁ hpx
    rcases W.wing₁_vals σ hcompat with h1x | h1z
    · exact absurd h1x hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₁ t z ht₁ h1z
  · have hne : σ wing₂ ≠ y :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₂ y W.pivot_peer_wing₂ hpy
    rcases W.wing₂_vals σ hcompat with h2y | h2z
    · exact absurd h2y hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₂ t z ht₂ h2z
  · exact peer_excludes_value scopes σ hcompat.1 pivot t z ht_p hpz

/-- An XYZ-Wing elimination **exactly** preserves the set of compatible solutions. -/
theorem xyz_wing_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYZWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht_p : IsPeer scopes pivot t)
    (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t z))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (xyz_wing_elim_justified W t ht_p ht₁ ht₂)

/-! ## XY-Wing witness -/

/-- The scopes of the XY-Wing witness (cells `0` to `6`, values `0` to `2`). The
    scope `{0, 1, 2}` carries the pivot `0` and the two wings `1` and `2`; the scopes
    `{0, 4}`, `{1, 5}`, `{2, 6}` pin a reference value (the "clues") via a pair of
    cells; the scopes `{1, 3}` and `{2, 3}` make the target `3` a peer of both wings. -/
def xyWingScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {0, 4}, {1, 5}, {2, 6}, {1, 3}, {2, 3}}

/-- The state of the XY-Wing witness: cell `4` carries `2`, cell `5` carries `1`,
    cell `6` carries `0`; cells `0`, `1`, `2`, `3` are free. -/
def xyWingState : State (Fin 7) (Fin 3) := fun c =>
  if c = 4 then some 2 else if c = 5 then some 1 else if c = 6 then some 0 else none

/-- The pivot `0` of the XY-Wing witness cannot carry `2`: cell `4` (a peer of the
    pivot) carries `2`. -/
private theorem xyWing_pivot_not_two (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 0 ≠ 2 := by
  have h4 : σ 4 = 2 := hσ.2 4 2 (by simp [xyWingState])
  exact peer_excludes_value xyWingScopes σ hσ.1 4 0 2 (by decide) h4

/-- The pivot of the XY-Wing witness carries `0` or `1`. -/
private theorem xyWing_pivot_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 0 = 0 ∨ σ 0 = 1 := by
  have hne : σ 0 ≠ 2 := xyWing_pivot_not_two σ hσ
  have hN : (σ 0 : ℕ) < 3 := (σ 0).isLt
  have hneN : (σ 0 : ℕ) ≠ 2 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h1 => exact Or.inr (Fin.ext h1)

/-- The first wing `1` of the XY-Wing witness carries `0` or `2` (cell `5` carries
    `1` and is a peer of `1`). -/
private theorem xyWing_wing₁_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 1 = 0 ∨ σ 1 = 2 := by
  have h5 : σ 5 = 1 := hσ.2 5 1 (by simp [xyWingState])
  have hne : σ 1 ≠ 1 := peer_excludes_value xyWingScopes σ hσ.1 5 1 1 (by decide) h5
  have hN : (σ 1 : ℕ) < 3 := (σ 1).isLt
  have hneN : (σ 1 : ℕ) ≠ 1 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- The second wing `2` of the XY-Wing witness carries `1` or `2` (cell `6` carries
    `0` and is a peer of `2`). -/
private theorem xyWing_wing₂_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 2 = 1 ∨ σ 2 = 2 := by
  have h6 : σ 6 = 0 := hσ.2 6 0 (by simp [xyWingState])
  have hne : σ 2 ≠ 0 := peer_excludes_value xyWingScopes σ hσ.1 6 2 0 (by decide) h6
  have hN : (σ 2 : ℕ) < 3 := (σ 2).isLt
  have hneN : (σ 2 : ℕ) ≠ 0 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 2 : ℕ) = 1 ∨ (σ 2 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h1 => exact Or.inl (Fin.ext h1)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- The target `3` of the XY-Wing witness is free and `2` is still a candidate
    there: its only peers are the free cells `1` and `2`. -/
private theorem xyWing_target_candidate :
    State.Candidate xyWingScopes xyWingState 3 2 := by
  refine ⟨by simp [xyWingState], ?_⟩
  intro c' hpeer
  -- The only peers of cell `3` are the cells `1` and `2`.
  have hc' : c' = 1 ∨ c' = 2 := by
    fin_cases c'
    · exfalso; exact absurd hpeer (by decide)   -- c' = 0
    · exact Or.inl rfl                            -- c' = 1
    · exact Or.inr rfl                            -- c' = 2
    · exfalso; exact absurd hpeer (by decide)     -- c' = 3
    · exfalso; exact absurd hpeer (by decide)     -- c' = 4
    · exfalso; exact absurd hpeer (by decide)     -- c' = 5
    · exfalso; exact absurd hpeer (by decide)     -- c' = 6
  rcases hc' with rfl | rfl <;> simp [xyWingState]

/-- The XY-Wing pattern of the witness, with `x = 0`, `y = 1`, `z = 2`. -/
theorem xyWingWing : XYWing xyWingScopes xyWingState 0 1 2 0 1 2 where
  pivot_peer_wing₁ := by decide
  pivot_peer_wing₂ := by decide
  values_distinct := ⟨by decide, by decide, by decide⟩
  pivot_vals := xyWing_pivot_vals
  wing₁_vals := xyWing_wing₁_vals
  wing₂_vals := xyWing_wing₂_vals

/-- The XY-Wing pattern of the witness justifies removing `2` from cell `3`, where
    `2` is still a candidate. -/
theorem witness_xy_wing_fires :
    (candidateBoard xyWingScopes xyWingState).cands 3 2 ∧
      Justified xyWingScopes (candidateBoard xyWingScopes xyWingState) (Effect.elim 3 2) := by
  refine ⟨Or.inr xyWing_target_candidate, ?_⟩
  apply xy_wing_elim_justified xyWingWing 3 (by decide) (by decide)

/-- **XY counterexample.** If the target sees **only one** wing (here we drop the
    scope `{2, 3}`), the elimination of `z` is no longer justified: there is a
    compatible solution that carries `z` at `t`. -/
def xyWingCounterScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {0, 4}, {1, 5}, {2, 6}, {1, 3}}

/-- A solution compatible with the witness state but **not** with the dropped scope
    `{2, 3}`: `σ = (1, 0, 2, 2, 2, 1, 0)` — it carries `2` (the value `z`) at
    `t = 3`. -/
def xyWingCounterSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 then 0 else if c = 2 ∨ c = 3 ∨ c = 4 then 2 else
    if c = 5 then 1 else 0

/-- The counterexample solution is compatible with the state on the reduced scopes. -/
private theorem xyWingCounterSolution_compatible :
    State.Compatible xyWingCounterScopes xyWingState xyWingCounterSolution := by
  constructor
  · intro s hs
    simp only [xyWingCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [xyWingCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [xyWingState, xyWingCounterSolution]

/-- On the reduced scopes, the elimination of `2` at `3` is **not** justified (the
    counterexample solution violates it). -/
theorem counterexample_xy_wing_target_blind_to_wing₂ :
    ¬ Justified xyWingCounterScopes
        (candidateBoard xyWingCounterScopes xyWingState) (Effect.elim 3 2) := by
  intro h
  have hcompat : State.Compatible xyWingCounterScopes xyWingState xyWingCounterSolution :=
    xyWingCounterSolution_compatible
  have hboard : Board.Compatible xyWingCounterScopes
      (candidateBoard xyWingCounterScopes xyWingState) xyWingCounterSolution :=
    (compatible_candidateBoard_iff xyWingCounterScopes xyWingState
      xyWingCounterSolution).mpr hcompat
  have hz : xyWingCounterSolution 3 = 2 := by simp [xyWingCounterSolution]
  cases h with
  | elim helim =>
      -- `elim` branch: `helim : ∀ σ, Compatible → σ 3 ≠ 2`, violated by the
      -- counterexample (which carries `2` at `3`). The `place` branch is closed
      -- automatically (`Effect.place _ _ = Effect.elim 3 2` is impossible).
      exact helim xyWingCounterSolution hboard hz

/-! ## XYZ-Wing witness -/

/-- The scopes of the XYZ-Wing witness (cells `0` to `6`, values `0` to `3`). The
    scope `{0, 1, 2}` carries the pivot `0` and the two wings `1` and `2`; cell `4`
    carries `1`, cell `5` carries `3`, cell `6` carries `0`; the scopes `{0, 3}`,
    `{1, 3}`, `{2, 3}` make the target `3` a peer of the pivot **and** of both wings. -/
def xyzWingScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {0, 3}, {1, 3}, {2, 3}, {0, 5}, {1, 5}, {2, 5},
    {1, 4}, {2, 6}}

/-- The state of the XYZ-Wing witness: `4` carries `1`, `5` carries `3`, `6` carries
    `0`; cells `0`, `1`, `2`, `3` are free. (Value type `Fin 4`: cell `5` carries the
    value `3`, outside the pivot's candidate interval `{0, 1, 2}`.) -/
def xyzWingState : State (Fin 7) (Fin 4) := fun c =>
  if c = 4 then some 1 else if c = 5 then some 3 else if c = 6 then some 0 else none

/-- The pivot `0` of the XYZ-Wing witness cannot carry `3`: cell `5` (a peer of the
    pivot) carries `3`. -/
private theorem xyzWing_pivot_not_three (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) : σ 0 ≠ 3 := by
  have h5 : σ 5 = 3 := hσ.2 5 3 (by simp [xyzWingState])
  exact peer_excludes_value xyzWingScopes σ hσ.1 5 0 3 (by decide) h5

/-- The pivot of the XYZ-Wing witness carries `0`, `1` or `2`. -/
private theorem xyzWing_pivot_vals (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) :
    σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
  have hne : σ 0 ≠ 3 := xyzWing_pivot_not_three σ hσ
  have hN : (σ 0 : ℕ) < 4 := (σ 0).isLt
  have hneN : (σ 0 : ℕ) ≠ 3 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1 ∨ (σ 0 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h => cases h with
    | inl h1 => exact Or.inr (Or.inl (Fin.ext h1))
    | inr h2 => exact Or.inr (Or.inr (Fin.ext h2))

/-- The first wing `1` of the XYZ-Wing witness carries `0` or `2`: cell `5` carries
    `3` and cell `4` carries `1`, both peers of `1`. -/
private theorem xyzWing_wing₁_vals (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) : σ 1 = 0 ∨ σ 1 = 2 := by
  have h5 : σ 5 = 3 := hσ.2 5 3 (by simp [xyzWingState])
  have hne3 : σ 1 ≠ 3 := peer_excludes_value xyzWingScopes σ hσ.1 5 1 3 (by decide) h5
  have h4 : σ 4 = 1 := hσ.2 4 1 (by simp [xyzWingState])
  have hne1 : σ 1 ≠ 1 := peer_excludes_value xyzWingScopes σ hσ.1 4 1 1 (by decide) h4
  have hN : (σ 1 : ℕ) < 4 := (σ 1).isLt
  have hne1N : (σ 1 : ℕ) ≠ 1 := by
    intro h
    apply hne1
    exact Fin.ext h
  have hne3N : (σ 1 : ℕ) ≠ 3 := by
    intro h
    apply hne3
    exact Fin.ext h
  have hgoalN : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- The second wing `2` of the XYZ-Wing witness carries `1` or `2`: cell `5` carries
    `3` and cell `6` carries `0`, both peers of `2`. -/
private theorem xyzWing_wing₂_vals (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) : σ 2 = 1 ∨ σ 2 = 2 := by
  have h5 : σ 5 = 3 := hσ.2 5 3 (by simp [xyzWingState])
  have hne3 : σ 2 ≠ 3 := peer_excludes_value xyzWingScopes σ hσ.1 5 2 3 (by decide) h5
  have h6 : σ 6 = 0 := hσ.2 6 0 (by simp [xyzWingState])
  have hne0 : σ 2 ≠ 0 := peer_excludes_value xyzWingScopes σ hσ.1 6 2 0 (by decide) h6
  have hN : (σ 2 : ℕ) < 4 := (σ 2).isLt
  have hne0N : (σ 2 : ℕ) ≠ 0 := by
    intro h
    apply hne0
    exact Fin.ext h
  have hne3N : (σ 2 : ℕ) ≠ 3 := by
    intro h
    apply hne3
    exact Fin.ext h
  have hgoalN : (σ 2 : ℕ) = 1 ∨ (σ 2 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h1 => exact Or.inl (Fin.ext h1)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- The target `3` of the XYZ-Wing witness is free and `2` is still a candidate
    there: its only peers are the free cells `0`, `1` and `2`. -/
private theorem xyzWing_target_candidate :
    State.Candidate xyzWingScopes xyzWingState 3 2 := by
  refine ⟨by simp [xyzWingState], ?_⟩
  intro c' hpeer
  have hc' : c' = 0 ∨ c' = 1 ∨ c' = 2 := by
    fin_cases c'
    · exact Or.inl rfl                              -- c' = 0
    · exact Or.inr (Or.inl rfl)                     -- c' = 1
    · exact Or.inr (Or.inr rfl)                     -- c' = 2
    · exfalso; exact absurd hpeer (by decide)       -- c' = 3
    · exfalso; exact absurd hpeer (by decide)       -- c' = 4
    · exfalso; exact absurd hpeer (by decide)       -- c' = 5
    · exfalso; exact absurd hpeer (by decide)       -- c' = 6
  rcases hc' with rfl | rfl | rfl <;> simp [xyzWingState]

/-- The XYZ-Wing pattern of the witness, with `x = 0`, `y = 1`, `z = 2`. -/
theorem xyzWingWing : XYZWing xyzWingScopes xyzWingState 0 1 2 0 1 2 where
  pivot_peer_wing₁ := by decide
  pivot_peer_wing₂ := by decide
  values_distinct := ⟨by decide, by decide, by decide⟩
  pivot_vals := xyzWing_pivot_vals
  wing₁_vals := xyzWing_wing₁_vals
  wing₂_vals := xyzWing_wing₂_vals

/-- The XYZ-Wing pattern of the witness justifies removing `2` from cell `3`, where
    `2` is still a candidate. -/
theorem witness_xyz_wing_fires :
    (candidateBoard xyzWingScopes xyzWingState).cands 3 2 ∧
      Justified xyzWingScopes (candidateBoard xyzWingScopes xyzWingState) (Effect.elim 3 2) := by
  refine ⟨Or.inr xyzWing_target_candidate, ?_⟩
  apply xyz_wing_elim_justified xyzWingWing 3 (by decide) (by decide) (by decide)

/-- **XYZ counterexample.** If the target does **not** see the pivot (here we drop
    the scope `{0, 3}`), the elimination of `z` is no longer justified: there is a
    compatible solution that carries `z` at `t`. -/
def xyzWingCounterScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {1, 3}, {2, 3}, {0, 5}, {1, 5}, {2, 5}, {1, 4},
    {2, 6}}

/-- A solution compatible with the witness state (scopes without `{0, 3}`) that
    carries `z = 2` at `t = 3`. -/
def xyzWingCounterSolution : Solution (Fin 7) (Fin 4) := fun c =>
  if c = 0 then 2 else if c = 1 then 0 else if c = 2 then 1 else
    if c = 3 then 2 else if c = 4 then 1 else if c = 5 then 3 else 0

/-- The XYZ counterexample solution is compatible on the reduced scopes. -/
private theorem xyzWingCounterSolution_compatible :
    State.Compatible xyzWingCounterScopes xyzWingState xyzWingCounterSolution := by
  constructor
  · intro s hs
    simp only [xyzWingCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [xyzWingCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [xyzWingState, xyzWingCounterSolution]

/-- On the reduced scopes, the elimination of `2` at `3` is **not** justified (the
    counterexample solution violates it). -/
theorem counterexample_xyz_wing_target_blind_to_pivot :
    ¬ Justified xyzWingCounterScopes
        (candidateBoard xyzWingCounterScopes xyzWingState) (Effect.elim 3 2) := by
  intro h
  have hcompat : State.Compatible xyzWingCounterScopes xyzWingState xyzWingCounterSolution :=
    xyzWingCounterSolution_compatible
  have hboard : Board.Compatible xyzWingCounterScopes
      (candidateBoard xyzWingCounterScopes xyzWingState) xyzWingCounterSolution :=
    (compatible_candidateBoard_iff xyzWingCounterScopes xyzWingState
      xyzWingCounterSolution).mpr hcompat
  have hz : xyzWingCounterSolution 3 = 2 := by simp [xyzWingCounterSolution]
  cases h with
  | elim helim =>
      -- `elim` branch: `helim : ∀ σ, Compatible → σ 3 ≠ 2`, violated by the
      -- counterexample (which carries `2` at `3`). The `place` branch is closed
      -- automatically (`Effect.place _ _ = Effect.elim 3 2` is impossible).
      exact helim xyzWingCounterSolution hboard hz
