import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.NakedSets_en
import Sudoku.HiddenSets_en
import Sudoku.LockedCandidates_en
import Sudoku.Fish_en
import Sudoku.Wings_en

/-!
# Sudoku.Stalled — a state where the rule system stops

T7 of #29197 (part 4 of EPIC #26242), step 2.

T3 (`Sudoku.Step`) proved that a justified step preserves exactly the compatible
solutions, T4/T5 proved the soundness of the inference rules, T6
(`Sudoku.TraceCheck`) gave the computable checker. What remained was to show that
**the rule system does not solve everything**: a state that keeps a compatible
solution while no rule can reduce it.

## The witness

`stalledScopes`: a single scope, the one of the two cells; `stalledState`: the empty
state (`Fin 2` cells, `Fin 2` values). Two compatible solutions populate it — the
identity `stalledId` and the swap `stalledSwap` — which take, at every cell, all
possible values.

## What is proved

- `stalled_system_stops`: the state admits a compatible solution, and **no effect
  is justified** — neither a placement (`stalled_no_place`) nor an elimination
  (`stalled_no_elim`). A rule whose conclusion is a `Justified` effect on the
  `candidateBoard` board therefore cannot have its premises here. The eight
  `stalled_no_*` wrappers record it for the families carrying the fifteen rules
  counted by `rule_class_coverage.py`: naked single, hidden single, naked sets,
  hidden sets, locked candidates, fish, XY-Wing, XYZ-Wing.
- `stalled_two_solutions`: the two compatible solutions are distinct.
  `stalled_not_unique` deduces that the witness state is not uniquely solvable:
  the extra hypothesis of the rectangle rules (`Sudoku.Rectangles`, which also
  conclude a `Justified` effect) fails there as well.

## What is not proved — the open question

The witness has **two** compatible solutions: swapping the values solves it at a
glance, so the stopping says nothing about the completeness of the system. The open
question, acknowledged by the inventory (#29197) and by the lake README, is whether
the rule system also stops on a state with a **unique** solution — and more
generally whether it solves every uniquely solvable state. The Python measurement of
T7 step 1 (`rule_class_coverage.py`) found 82 out of 186 pilot grids (all with a
unique solution, the simplest with 23 empty cells); formalizing them in Lean requires
computing the premises over arbitrary combinations of cells, which this module does
not do. Nothing here settles that question. The follow-up is the module
`Sudoku.StalledUnique`: it formalises the simplest of those stalled states — a 9×9
state with a unique solution — and refutes, by `decide`, the premises of the naked
single and of the hidden single.
-/

namespace Sudoku_en

/-- The scopes of the witness: a single scope, the one of the two cells. -/
def stalledScopes : Scopes (Fin 2) := {Finset.univ}

/-- The state of the witness: no value fixed. -/
def stalledState : State (Fin 2) (Fin 2) := State.empty

/-- First compatible solution: each cell carries its own value. -/
def stalledId : Solution (Fin 2) (Fin 2) := fun c => c

/-- Second compatible solution: the swap of the two values. -/
def stalledSwap : Solution (Fin 2) (Fin 2) := fun c => c + 1

theorem stalledId_solution : IsSolution stalledScopes stalledId := by
  intro s hs c c' _ _ heq
  simp [stalledScopes] at hs
  subst hs
  exact heq

theorem stalledSwap_solution : IsSolution stalledScopes stalledSwap := by
  intro s hs c c' _ _ heq
  simp [stalledScopes] at hs
  subst hs
  fin_cases c <;> fin_cases c' <;> simp_all [stalledSwap]

/-- Every state is compatible with any solution: `stalledState` fixes no value. -/
theorem stalledState_agrees (σ : Solution (Fin 2) (Fin 2)) :
    AgreesWith σ stalledState := by
  intro i v hv
  simp [stalledState, State.empty] at hv

theorem stalledId_compatible :
    Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) stalledId :=
  (compatible_candidateBoard_iff stalledScopes stalledState stalledId).mpr
    ⟨stalledId_solution, stalledState_agrees stalledId⟩

theorem stalledSwap_compatible :
    Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) stalledSwap :=
  (compatible_candidateBoard_iff stalledScopes stalledState stalledSwap).mpr
    ⟨stalledSwap_solution, stalledState_agrees stalledSwap⟩

/-- The two compatible solutions differ: the witness is not uniquely solvable. -/
theorem stalled_two_solutions :
    ∃ σ τ : Solution (Fin 2) (Fin 2),
      σ ≠ τ ∧
        Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) σ ∧
        Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) τ := by
  refine ⟨stalledId, stalledSwap, ?_, stalledId_compatible, stalledSwap_compatible⟩
  intro h
  have h0 := congrFun h 0
  simp [stalledId, stalledSwap] at h0

/-- The witness state is not uniquely solvable: the rules that require uniqueness
    (`Sudoku.Rectangles`) lose their hypothesis. -/
theorem stalled_not_unique : ¬ State.HasUniqueSolution stalledScopes stalledState := by
  intro h
  have h' : ∃! σ : Solution (Fin 2) (Fin 2), State.Compatible stalledScopes stalledState σ := h
  have h1 : State.Compatible stalledScopes stalledState stalledId :=
    (compatible_candidateBoard_iff stalledScopes stalledState stalledId).mp stalledId_compatible
  have h2 : State.Compatible stalledScopes stalledState stalledSwap :=
    (compatible_candidateBoard_iff stalledScopes stalledState stalledSwap).mp
      stalledSwap_compatible
  have hne : stalledId ≠ stalledSwap := by
    intro he
    have h0 := congrFun he 0
    simp [stalledId, stalledSwap] at h0
  exact hne (h'.unique h1 h2)

/-- No placement is justified: the identity and the swap are compatible and give two
    different values at every cell. -/
theorem stalled_no_place (c : Fin 2) (v : Fin 2) :
    ¬ Justified stalledScopes (candidateBoard stalledScopes stalledState) (Effect.place c v) := by
  intro h
  cases h with
  | place _ hf =>
      have h1 := hf stalledId stalledId_compatible
      have h2 := hf stalledSwap stalledSwap_compatible
      have hne : stalledId c ≠ stalledSwap c := by fin_cases c <;> decide
      exact hne (h1.trans h2.symm)

/-- No elimination is justified: for every cell and every value, one of the two
    compatible solutions carries that value in that cell. -/
theorem stalled_no_elim (c : Fin 2) (v : Fin 2) :
    ¬ Justified stalledScopes (candidateBoard stalledScopes stalledState) (Effect.elim c v) := by
  intro h
  cases h with
  | elim hf =>
      fin_cases c <;> fin_cases v
      · exact hf stalledId stalledId_compatible (by decide)
      · exact hf stalledSwap stalledSwap_compatible (by decide)
      · exact hf stalledSwap stalledSwap_compatible (by decide)
      · exact hf stalledId stalledId_compatible (by decide)

/-- **The conclusion of T7**: the witness state keeps a compatible solution and no
    effect is justified there. -/
theorem stalled_system_stops :
    (∃ σ, Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) σ) ∧
      ∀ e, ¬ Justified stalledScopes
        (candidateBoard stalledScopes stalledState) e := by
  refine ⟨⟨stalledId, stalledId_compatible⟩, ?_⟩
  intro e
  cases e with
  | place c v => exact stalled_no_place c v
  | elim c v => exact stalled_no_elim c v

/-! ## The fifteen rules cannot have their premises

Each rule of the lake concludes a `Justified` effect on the `candidateBoard` board
(T4/T5). Since no effect is justified there, the premises of each are unrealizable on
the witness: these wrappers record it, family by family. -/

theorem stalled_no_naked_single (c : Fin 2) (v : Fin 2)
    (hfree : stalledState c = none)
    (hsing : ∀ w, State.Candidate stalledScopes stalledState c w ↔ w = v) : False :=
  stalled_no_place c v (naked_single_justified stalledScopes stalledState c v hfree hsing)

theorem stalled_no_hidden_single (c : Fin 2) (v : Fin 2) (s : Finset (Fin 2))
    (hfree : stalledState c = none) (hcand : State.Candidate stalledScopes stalledState c v)
    (hs : s ∈ stalledScopes) (hcard : s.card = Fintype.card (Fin 2)) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate stalledScopes stalledState c' v) : False :=
  stalled_no_place c v
    (hidden_single_justified stalledScopes stalledState c v s hfree hcand hs hcard hcmem huniq)

theorem stalled_no_naked_combo (s : Finset (Fin 2)) (n : ℕ)
    (K : NakedCombo stalledScopes stalledState s n) (hs : s ∈ stalledScopes)
    (c' : Fin 2) (v : Fin 2) (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    False :=
  stalled_no_elim c' v (naked_combo_elim_justified K hs c' v hc's hc'not hv)

theorem stalled_no_hidden_combo (s : Finset (Fin 2)) (n : ℕ)
    (K : HiddenCombo stalledScopes stalledState s n) (hs : s ∈ stalledScopes)
    (c : Fin 2) (w : Fin 2) (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution (Fin 2) (Fin 2),
      State.Compatible stalledScopes stalledState σ → ∃ c ∈ s, σ c = v) : False :=
  stalled_no_elim c w (hidden_combo_elim_justified K hs c w hc hw hpresent)

theorem stalled_no_locked (a u : Finset (Fin 2)) (v : Fin 2)
    (L : Locked stalledScopes stalledState a u v) (c' : Fin 2) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution (Fin 2) (Fin 2),
      State.Compatible stalledScopes stalledState σ → ∃ c ∈ a, σ c = v) : False :=
  stalled_no_elim c' v (locked_elim_justified L c' hc'u hc'not hpresent)

theorem stalled_no_fish (bases covers : Finset (Finset (Fin 2))) (v : Fin 2)
    (F : Fish stalledScopes stalledState bases covers v) (c' : Fin 2) {u : Finset (Fin 2)}
    (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot stalledScopes stalledState bases v c')
    (hpresent : ∀ σ : Solution (Fin 2) (Fin 2),
      State.Compatible stalledScopes stalledState σ →
        ∀ a ∈ bases, ∃ c ∈ a, σ c = v) : False :=
  stalled_no_elim c' v (fish_elim_justified F c' hu hc'u hc'not hpresent)

theorem stalled_no_xy_wing {pivot wing₁ wing₂ : Fin 2} {x y z : Fin 2}
    (W : XYWing stalledScopes stalledState pivot wing₁ wing₂ x y z)
    (t : Fin 2) (ht₁ : IsPeer stalledScopes wing₁ t) (ht₂ : IsPeer stalledScopes wing₂ t) :
    False :=
  stalled_no_elim t z (xy_wing_elim_justified W t ht₁ ht₂)

theorem stalled_no_xyz_wing {pivot wing₁ wing₂ : Fin 2} {x y z : Fin 2}
    (W : XYZWing stalledScopes stalledState pivot wing₁ wing₂ x y z)
    (t : Fin 2) (ht_p : IsPeer stalledScopes pivot t)
    (ht₁ : IsPeer stalledScopes wing₁ t) (ht₂ : IsPeer stalledScopes wing₂ t) : False :=
  stalled_no_elim t z (xyz_wing_elim_justified W t ht_p ht₁ ht₂)

end Sudoku_en
