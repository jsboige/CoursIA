import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Certificate_en
import Sudoku.HiddenSets_en

/-!
# Sudoku.LockedCandidates — the locked candidates

T5c of #29197 (part 4 of EPIC #26242), sub-issue #30624.

`Sudoku.HiddenSets` (T5b) closed the second batch of T5. This module handles the third
one: the **locked candidates**, which the Python solver calls `pointing_pair` and
`locked_claiming` (`inference_trace.py`, lines 369-398 and 535-570).

## The rule

Two intersecting scopes — on the 9×9, a block and a row or a column. The value `v` must
appear in the first one: a full-house scope, where every solution is injective, takes
each value exactly once. If all its candidate positions in that scope — the free cells
where `v` survives the clues — fall into the second one, then `v` is placed there, and no
other cell of the second scope can carry it.

- `pointing_pair`: the value is **aligned** in the block — its positions there lie on one
  row or column — and it is removed from the rest of that row or column;
- `locked_claiming`: the value is **claimed** by a block — its positions on a row or
  column all lie in one block — and it is removed from the rest of that block.

## The two rules are one

The solver writes the rule twice because it enumerates the units in two orders: the block
then the value (`_pointing_pair`), the row or column then the value (`_locked_claiming`).
The proof, however, is **one**. `Locked` takes two scopes — `a`, where the value must
appear; `u`, where its positions are confined — and `locked_elim_justified` asks for
nothing more. The two named instances swap the roles: it is the same theorem, read in
both directions.

## The proof

- `Locked.cell_of`: in every compatible solution, the cell of `a` carrying `v` is
  **free** — a cell fixed to `v` exhausts the candidate positions and contradicts
  non-emptiness — hence a candidate, hence in the positions;
- `locked_elim_justified`: the positions are in `u` and `σ` is injective on `u`, so no
  other cell of `u` carries `v`. The elimination is `Justified` in the sense of T3, on
  the candidate board of T4;
- the **presence** premise — the value must appear in `a` in every compatible solution —
  is the one of the hidden set (T5b): `hidden_present_of_full_house` discharges it as
  soon as `a` is a full house, and `counterexample_locked_without_presence` shows that
  without it the rule is false.

## What this batch checks

- `witness_pointing_fires`, `witness_claiming_fires`: each rule justifies a **real**
  elimination — the value was still a candidate of its target;
- `witness_pointing_spot_not_justified`: the rule says nothing about a **position** —
  eliminating the value there is not justified;
- `counterexample_locked_without_presence`: without presence, a genuine `Locked`
  justifies a false elimination;
- `counterexample_locked_without_confined`: without confinement, the variant is false —
  all the other premises hold and the elimination does not;
- `counterexample_locked_without_spot`: without non-emptiness, the variant is false —
  the already fixed value exhausts the positions and the elimination does not hold.
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- **The premise.** A lock of the value `v` between two scopes: in the scope `a`, the
    candidate positions of `v` — the free cells where `v` survives the clues — all lie in
    the scope `u`, and there is at least one of them.

    This is the common translation of `_pointing_pair` and `_locked_claiming` (Python):
    the block and the row (or column) that intersect, the value and its positions.
    `spots_iff` carries the exactness of the survey — in `a`, being a candidate position
    of `v` means being in `spots` —, `confined` the confinement, `nonempty` the
    non-emptiness. The **presence** of `v` in `a` is not a field: it is a hypothesis of
    the statements, discharged by the geometry on a full-house scope. -/
structure Locked (scopes : Scopes ι) (st : State ι V) (a u : Finset ι) (v : V) where
  /-- The scope where the value must appear. -/
  a_mem : a ∈ scopes
  /-- The scope where the positions are confined. -/
  u_mem : u ∈ scopes
  /-- The candidate positions of the value in `a`. -/
  spots : Finset ι
  /-- The positions lie in the scope `a`. -/
  spots_mem : ∀ c ∈ spots, c ∈ a
  /-- In `a`, being a candidate position of the value means being in the positions. -/
  spots_iff : ∀ c ∈ a, c ∈ spots ↔ State.Candidate scopes st c v
  /-- **The confinement**: all the positions lie in `u`. -/
  confined : ∀ c ∈ spots, c ∈ u
  /-- There is at least one position. -/
  nonempty : spots.Nonempty

/-- **The heart of the proof.** In every compatible solution, the cell of `a` carrying
    `v` is a **position** of the lock.

    A cell fixed to `v` cannot be the cell we are looking for: it forbids `v` to all its
    neighbours in `a` (`Candidate`), so every cell of `a` carrying `v` — free or not — is
    not a position, and `spots_iff` empties `spots`, contradicting non-emptiness. The
    cell we are looking for is therefore free, hence a candidate (`σ` is compatible with
    the state), hence in the positions. -/
theorem Locked.cell_of {scopes : Scopes ι} {st : State ι V} {a u : Finset ι} {v : V}
    (L : Locked scopes st a u v) (σ : Solution ι V) (hσ : State.Compatible scopes st σ)
    (hpresent : ∃ c ∈ a, σ c = v) : ∃ c ∈ L.spots, σ c = v := by
  obtain ⟨c, hca, hcv⟩ := hpresent
  have hfree : st c = none := by
    cases hst : st c with
    | none => rfl
    | some w =>
        exfalso
        have hw : w = v := (hσ.2 c w hst).symm.trans hcv
        have hstv : st c = some v := by rw [hst, hw]
        have hnone : ∀ c' ∈ a, c' ≠ c → ¬ State.Candidate scopes st c' v := by
          intro c' hca' hne hcand
          exact hcand.2 c ⟨hne, a, L.a_mem, hca', hca⟩ hstv
        have hnoSpot : ¬ L.spots.Nonempty := by
          rintro ⟨c', hc'⟩
          have hcand : State.Candidate scopes st c' v :=
            (L.spots_iff c' (L.spots_mem c' hc')).mp hc'
          by_cases hcc : c' = c
          · rw [hcc] at hcand
            have hnone_c : st c = none := hcand.1
            rw [hstv] at hnone_c
            exact absurd hnone_c (by simp)
          · exact hnone c' (L.spots_mem c' hc') hcc hcand
        exact hnoSpot L.nonempty
  refine ⟨c, (L.spots_iff c hca).mpr ?_, hcv⟩
  rw [← hcv]
  exact State.candidate_of_compatible hσ hfree

/-- **The rule.** A cell of `u` that is not a position of the lock cannot carry `v`: the
    elimination there is `Justified`, on the candidate board. -/
theorem locked_elim_justified {scopes : Scopes ι} {st : State ι V} {a u : Finset ι} {v : V}
    (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u) (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  apply Justified.elim
  intro σ hσ
  obtain ⟨c, hc, hcv⟩ := L.cell_of σ hσ.1 (hpresent σ hσ.1)
  have hne : c ≠ c' := fun h => hc'not (h ▸ hc)
  intro hval
  exact hne (hσ.1.1 u L.u_mem (L.confined c hc) hc'u (hcv.trans hval.symm))

/-- **Corollary of part 4.** An elimination by locked candidates preserves exactly the
    compatible solutions of the board. -/
theorem locked_preserves [DecidableEq ι] {scopes : Scopes ι} {st : State ι V}
    {a u : Finset ι} {v : V} (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (locked_elim_justified L c' hc'u hc'not hpresent)

/-- **Instance `pointing_pair`** (lines 369-398 of `inference_trace.py`). The scope `a`
    is the **block**, the scope `u` the **row or column** that crosses it: the value,
    aligned in the block, is removed from the rest of the row or column. This is the
    generic heart, with the roles named. -/
theorem pointing_elim_justified {scopes : Scopes ι} {st : State ι V} {a u : Finset ι}
    {v : V} (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  locked_elim_justified L c' hc'u hc'not hpresent

/-- **Instance `locked_claiming`** (lines 535-570 of `inference_trace.py`). The scope
    `a` is the **row or column**, the scope `u` the **block** that crosses it: the
    value, confined to the block from the row or column, is removed from the rest of the
    block. Same statement, same proof — the two rules of the solver are this single
    proof, read in both directions. -/
theorem claiming_elim_justified {scopes : Scopes ι} {st : State ι V} {a u : Finset ι}
    {v : V} (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  locked_elim_justified L c' hc'u hc'not hpresent

/-- **On the concrete 9×9.** The 27 scopes are full houses
    (`sudokuScopes_full_house`, T4): the presence premise is discharged there by the
    geometry, and the rule applies as it stands. -/
theorem locked_elim_justified_nine (st : State (Fin 81) (Fin 9)) {a u : Finset (Fin 81)}
    {v : Fin 9} (L : Locked Certificate.sudokuScopes st a u v) (c' : Fin 81)
    (hc'u : c' ∈ u) (hc'not : c' ∉ L.spots) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c' v) :=
  locked_elim_justified L c' hc'u hc'not
    (fun σ hσ => hidden_present_of_full_house a L.a_mem (sudokuScopes_full_house a L.a_mem) v σ hσ)

/-! ## Witnesses

### The non-emptiness witness

Six cells, three values. A block `{0, 1, 2}` and a row `{1, 2, 3}` — two full-house
scopes intersecting in `{1, 2}` — and two two-cell scopes `{0, 4}` and `{3, 5}`. Cell `4`
carries `0`, cell `5` carries `1`. Then:

- in the block, the value `0` has candidate positions only in `{1, 2}` — cell `0` is
  excluded by its pair `4` — and these positions lie in the row: **pointing**, the value
  `0` is removed from cell `3` of the row;
- in the row, the value `1` has candidate positions only in `{1, 2}` — cell `3` is
  excluded by its pair `5` — and these positions lie in the block: **claiming**, the
  value `1` is removed from cell `0` of the block.

The same grid feeds both rules with two values — each value has its fixed pair that
excludes the appropriate cell. Both eliminations bite (`witness_pointing_mords`,
`witness_claiming_mords`), and a compatible solution (`lock_compatible`) bounds the
statement: the rule says nothing about a position
(`witness_pointing_spot_not_justified`). A single value would not have done: the
exclusion that serves pointing ruins claiming and conversely. -/

/-- The scopes of the witness: a three-cell block, a three-cell row, two pairs. -/
def lockScopes : Scopes (Fin 6) :=
  {({0, 1, 2} : Finset (Fin 6)), ({1, 2, 3} : Finset (Fin 6)), ({0, 4} : Finset (Fin 6)),
    ({3, 5} : Finset (Fin 6))}

/-- The state of the witness: `0` in cell `4`, `1` in cell `5`. -/
def lockState : State (Fin 6) (Fin 3) :=
  fun c => if c = 4 then some 0 else if c = 5 then some 1 else none

/-- A solution of the witness: `2, 0, 1, 2, 0, 1`. -/
def lockSolution : Solution (Fin 6) (Fin 3) :=
  fun c => if c = 0 then 2 else if c = 1 then 0 else if c = 2 then 1
    else if c = 3 then 2 else if c = 4 then 0 else 1

/-- Cell `1` of the witness is a candidate for every value: all its neighbours are
    free. -/
theorem lock_candidate_one (v : Fin 3) : State.Candidate lockScopes lockState 1 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h1s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- Cell `2` of the witness is a candidate for every value: all its neighbours are
    free. -/
theorem lock_candidate_two (v : Fin 3) : State.Candidate lockScopes lockState 2 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h2s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- Cell `0` of the witness is a candidate for every value other than `0`: its
    neighbour `4` carries `0`. -/
theorem lock_candidate_zero {v : Fin 3} (hv : v ≠ 0) :
    State.Candidate lockScopes lockState 0 v := by
  have hv' : (0 : Fin 3) ≠ v := fun h => hv h.symm
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h0s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- Cell `3` of the witness is a candidate for every value other than `1`: its
    neighbour `5` carries `1`. -/
theorem lock_candidate_three {v : Fin 3} (hv : v ≠ 1) :
    State.Candidate lockScopes lockState 3 v := by
  have hv' : (1 : Fin 3) ≠ v := fun h => hv h.symm
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h3s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- Cell `0` of the witness is **not** a candidate for `0`: its neighbour `4`, of the
    pair `{0, 4}`, carries `0`. -/
theorem lock_not_candidate_zero_zero :
    ¬ State.Candidate lockScopes lockState 0 0 := by
  intro h
  have hpeer : IsPeer lockScopes 0 4 :=
    ⟨by decide, ⟨({0, 4} : Finset (Fin 6)), by simp [lockScopes], by simp, by simp⟩⟩
  exact h.2 4 hpeer (by simp [lockState])

/-- Cell `3` of the witness is **not** a candidate for `1`: its neighbour `5`, of the
    pair `{3, 5}`, carries `1`. -/
theorem lock_not_candidate_three_one :
    ¬ State.Candidate lockScopes lockState 3 1 := by
  intro h
  have hpeer : IsPeer lockScopes 3 5 :=
    ⟨by decide, ⟨({3, 5} : Finset (Fin 6)), by simp [lockScopes], by simp, by simp⟩⟩
  exact h.2 5 hpeer (by simp [lockState])

/-- The solution of the witness is compatible with its state. -/
theorem lock_compatible : State.Compatible lockScopes lockState lockSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
        s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
      simpa [lockScopes] using hs
    rcases hmem with rfl | rfl | rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [lockSolution]
  · intro c v hv
    fin_cases c <;> simp_all [lockState, lockSolution]

/-- The **pointing** lock of the witness: in the block `{0, 1, 2}`, the value `0` has
    candidate positions only in `{1, 2}`, all lying in the row `{1, 2, 3}`. -/
def lockPointing : Locked lockScopes lockState ({0, 1, 2} : Finset (Fin 6))
    ({1, 2, 3} : Finset (Fin 6)) 0 where
  a_mem := by simp [lockScopes]
  u_mem := by simp [lockScopes]
  spots := ({1, 2} : Finset (Fin 6))
  spots_mem := by
    intro c hc
    fin_cases c <;> simp_all
  spots_iff := by
    intro c hc
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by simpa using hc
    rcases hc' with rfl | rfl | rfl
    · simp [lock_not_candidate_zero_zero]
    · simp [lock_candidate_one]
    · simp [lock_candidate_two]
  confined := by
    intro c hc
    fin_cases c <;> simp_all
  nonempty := ⟨1, by simp⟩

/-- The **claiming** lock of the witness: in the row `{1, 2, 3}`, the value `1` has
    candidate positions only in `{1, 2}`, all lying in the block `{0, 1, 2}`. -/
def lockClaiming : Locked lockScopes lockState ({1, 2, 3} : Finset (Fin 6))
    ({0, 1, 2} : Finset (Fin 6)) 1 where
  a_mem := by simp [lockScopes]
  u_mem := by simp [lockScopes]
  spots := ({1, 2} : Finset (Fin 6))
  spots_mem := by
    intro c hc
    fin_cases c <;> simp_all
  spots_iff := by
    intro c hc
    have hc' : c = 1 ∨ c = 2 ∨ c = 3 := by simpa using hc
    rcases hc' with rfl | rfl | rfl
    · simp [lock_candidate_one]
    · simp [lock_candidate_two]
    · simp [lock_not_candidate_three_one]
  confined := by
    intro c hc
    fin_cases c <;> simp_all
  nonempty := ⟨1, by simp⟩

/-- The block of the witness is a full house: every compatible solution carries each
    value there. -/
theorem lock_present_block (v : Fin 3) (σ : Solution (Fin 6) (Fin 3))
    (hσ : State.Compatible lockScopes lockState σ) :
    ∃ c ∈ ({0, 1, 2} : Finset (Fin 6)), σ c = v :=
  hidden_present_of_full_house ({0, 1, 2} : Finset (Fin 6)) (by simp [lockScopes])
    (by simp) v σ hσ

/-- The row of the witness is a full house: every compatible solution carries each
    value there. -/
theorem lock_present_line (v : Fin 3) (σ : Solution (Fin 6) (Fin 3))
    (hσ : State.Compatible lockScopes lockState σ) :
    ∃ c ∈ ({1, 2, 3} : Finset (Fin 6)), σ c = v :=
  hidden_present_of_full_house ({1, 2, 3} : Finset (Fin 6)) (by simp [lockScopes])
    (by simp) v σ hσ

/-- **The pointing of the witness justifies a real elimination.** In the block
    `{0, 1, 2}`, the value `0` is confined to cells `{1, 2}`, in the row: it is removed
    from cell `3`.

    The case is not degenerate: cell `3` is **free** and `0` is still a candidate there
    — see `witness_pointing_mords`. -/
theorem witness_pointing_fires :
    Justified lockScopes (candidateBoard lockScopes lockState) (Effect.elim 3 0) :=
  locked_elim_justified lockPointing 3 (by simp) (by simp [lockPointing])
    (lock_present_block 0)

/-- **The elimination of pointing bites.** The value `0` is a candidate of cell `3`
    before the elimination, and no longer is after: the rule restricts the candidate
    board. -/
theorem witness_pointing_mords :
    (candidateBoard lockScopes lockState).cands 3 0
    ∧ ¬ (Effect.apply (candidateBoard lockScopes lockState)
        (Effect.elim 3 0)).cands 3 0 := by
  constructor
  · exact Or.inr (lock_candidate_three (by decide))
  · simp [Effect.apply_elim]

/-- **The claiming of the witness justifies a real elimination.** In the row
    `{1, 2, 3}`, the value `1` is confined to cells `{1, 2}`, in the block: it is
    removed from cell `0`.

    The case is not degenerate: cell `0` is **free** and `1` is still a candidate there
    — see `witness_claiming_mords`. -/
theorem witness_claiming_fires :
    Justified lockScopes (candidateBoard lockScopes lockState) (Effect.elim 0 1) :=
  locked_elim_justified lockClaiming 0 (by simp) (by simp [lockClaiming])
    (lock_present_line 1)

/-- **The elimination of claiming bites.** The value `1` is a candidate of cell `0`
    before the elimination, and no longer is after: the rule restricts the candidate
    board. -/
theorem witness_claiming_mords :
    (candidateBoard lockScopes lockState).cands 0 1
    ∧ ¬ (Effect.apply (candidateBoard lockScopes lockState)
        (Effect.elim 0 1)).cands 0 1 := by
  constructor
  · exact Or.inr (lock_candidate_zero (by decide))
  · simp [Effect.apply_elim]

/-- **The rule says nothing about a position.** Cell `1` is a position of the pointing
    lock: the compatible solution of the witness carries `0` there, and removing `0`
    from that cell would lose that solution. -/
theorem witness_pointing_spot_not_justified :
    ¬ Justified lockScopes (candidateBoard lockScopes lockState) (Effect.elim 1 0) := by
  intro h
  have hcompat : Board.Compatible lockScopes (candidateBoard lockScopes lockState)
      lockSolution :=
    (compatible_candidateBoard_iff lockScopes lockState lockSolution).mpr lock_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-! ### The counterexamples of the false variants

Three premises structure `Locked` beyond presence: the confinement, the non-emptiness,
the exactness of the survey. Each one carries its false variant — one counterexample
per premise, all built on minimal grids where the other premises hold. -/

/-- **Without presence.** Three cells, three values, two scopes: `{0, 1}` — which is
    not a full house — and `{0, 1, 2}`. The state is empty. In `{0, 1}`, the value `2`
    has candidate positions only in `{0, 1}`: the `Locked` holds, without the presence
    of `2`, which nothing forces in an incomplete scope. The solution `0, 1, 2` — which
    carries `2` outside `{0, 1}` — is compatible, and removing `2` from cell `2` would
    lose it. -/
def noPresentScopes : Scopes (Fin 3) :=
  {({0, 1} : Finset (Fin 3)), ({0, 1, 2} : Finset (Fin 3))}

/-- The state of the counterexample: empty. -/
def noPresentState : State (Fin 3) (Fin 3) := fun _ => none

/-- A compatible solution that carries `2` outside the scope `{0, 1}`: the scope not
    being a full house, nothing forces it there. -/
def noPresentSolution : Solution (Fin 3) (Fin 3) :=
  fun c => if c = 0 then 0 else if c = 1 then 1 else 2

/-- On the empty state of the counterexample, every value is a candidate everywhere. -/
theorem noPresent_candidate (c : Fin 3) (v : Fin 3) :
    State.Candidate noPresentScopes noPresentState c v := by
  refine ⟨rfl, ?_⟩
  intro c' _
  simp [noPresentState]

/-- The lock of the counterexample: `{0, 1}` confined in `{0, 1, 2}`, without
    presence. -/
def noPresentLock : Locked noPresentScopes noPresentState ({0, 1} : Finset (Fin 3))
    ({0, 1, 2} : Finset (Fin 3)) 2 where
  a_mem := by simp [noPresentScopes]
  u_mem := by simp [noPresentScopes]
  spots := ({0, 1} : Finset (Fin 3))
  spots_mem := by
    intro c hc
    fin_cases c <;> simp_all
  spots_iff := by
    intro c hc
    have hc' : c = 0 ∨ c = 1 := by simpa using hc
    rcases hc' with rfl | rfl <;> simp [noPresent_candidate]
  confined := by
    intro c hc
    fin_cases c <;> simp_all
  nonempty := ⟨0, by simp⟩

/-- The solution of the counterexample is compatible with its state. -/
theorem noPresent_compatible :
    State.Compatible noPresentScopes noPresentState noPresentSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1} : Finset (Fin 3)) ∨ s = ({0, 1, 2} : Finset (Fin 3)) := by
      simpa [noPresentScopes] using hs
    rcases hmem with rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [noPresentSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noPresentState]

/-- The value `2` is **not** present in the scope `{0, 1}` of that solution: the
    presence premise of `locked_elim_justified` is indeed false here. -/
theorem noPresent_present_fails :
    ¬ ∀ σ : Solution (Fin 3) (Fin 3), State.Compatible noPresentScopes noPresentState σ →
      ∃ c ∈ ({0, 1} : Finset (Fin 3)), σ c = 2 := by
  intro h
  obtain ⟨c, hcmem, hcv⟩ := h noPresentSolution noPresent_compatible
  fin_cases c <;> simp_all [noPresentSolution]

/-- **The counterexample.** Without the full house, a genuine `Locked` justifies a
    false elimination: removing `2` from cell `2` loses the compatible solution
    `0, 1, 2`. The presence premise is therefore not decorative. -/
theorem counterexample_locked_without_presence :
    ¬ Justified noPresentScopes (candidateBoard noPresentScopes noPresentState)
      (Effect.elim 2 2) := by
  intro h
  have hcompat : Board.Compatible noPresentScopes
      (candidateBoard noPresentScopes noPresentState) noPresentSolution :=
    (compatible_candidateBoard_iff noPresentScopes noPresentState noPresentSolution).mpr
      noPresent_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-- **Without confinement.** Four cells, three values, two scopes: `{0, 1, 2}` — a full
    house — and `{0, 1, 3}`. The state is empty: in `{0, 1, 2}`, the value `0` has for
    candidate positions `{0, 1, 2}` as a whole, which is not contained in `{0, 1, 3}` —
    the position `2` escapes. Presence holds (full house), non-emptiness holds, and the
    elimination of `0` in cell `3` is nevertheless not justified: the compatible
    solution `1, 2, 0, 0` carries `0` there, outside `{0, 1, 2}`. -/
def noConfineScopes : Scopes (Fin 4) :=
  {({0, 1, 2} : Finset (Fin 4)), ({0, 1, 3} : Finset (Fin 4))}

/-- The state of the counterexample: empty. -/
def noConfineState : State (Fin 4) (Fin 3) := fun _ => none

/-- A compatible solution that carries `0` outside the scope `{0, 1, 2}`. -/
def noConfineSolution : Solution (Fin 4) (Fin 3) :=
  fun c => if c = 0 then 1 else if c = 1 then 2 else 0

/-- On the empty state of the counterexample, every value is a candidate everywhere. -/
theorem noConfine_candidate (c : Fin 4) (v : Fin 3) :
    State.Candidate noConfineScopes noConfineState c v := by
  refine ⟨rfl, ?_⟩
  intro c' _
  simp [noConfineState]

/-- The solution of the counterexample is compatible with its state. -/
theorem noConfine_compatible :
    State.Compatible noConfineScopes noConfineState noConfineSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1, 2} : Finset (Fin 4)) ∨ s = ({0, 1, 3} : Finset (Fin 4)) := by
      simpa [noConfineScopes] using hs
    rcases hmem with rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [noConfineSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noConfineState]

/-- The premises of the counterexample, except confinement: the full house on
    `{0, 1, 2}` — hence presence —, the exactness of the survey (the whole state being
    empty, every cell of the scope is a position), non-emptiness, and the membership of
    both scopes. Confinement, on the other hand, fails: position `2` is not in
    `{0, 1, 3}`. -/
theorem noConfine_premises :
    ({0, 1, 2} : Finset (Fin 4)).card = Fintype.card (Fin 3)
    ∧ (∀ c ∈ ({0, 1, 2} : Finset (Fin 4)), State.Candidate noConfineScopes noConfineState c 0)
    ∧ (∀ σ : Solution (Fin 4) (Fin 3), State.Compatible noConfineScopes noConfineState σ →
        ∃ c ∈ ({0, 1, 2} : Finset (Fin 4)), σ c = 0)
    ∧ ¬ (∀ c ∈ ({0, 1, 2} : Finset (Fin 4)), c ∈ ({0, 1, 3} : Finset (Fin 4))) := by
  refine ⟨by simp, fun c _ => noConfine_candidate c 0,
    fun σ hσ => hidden_present_of_full_house ({0, 1, 2} : Finset (Fin 4))
      (by simp [noConfineScopes]) (by simp) 0 σ hσ, ?_⟩
  intro h
  have h2 := h 2 (by simp)
  simp at h2

/-- **The counterexample.** All the premises of the lock hold except confinement, and
    the elimination is not justified: removing `0` from cell `3` loses the compatible
    solution `1, 2, 0, 0`. Confinement is therefore not decorative. -/
theorem counterexample_locked_without_confined :
    ¬ Justified noConfineScopes (candidateBoard noConfineScopes noConfineState)
      (Effect.elim 3 0) := by
  intro h
  have hcompat : Board.Compatible noConfineScopes
      (candidateBoard noConfineScopes noConfineState) noConfineSolution :=
    (compatible_candidateBoard_iff noConfineScopes noConfineState noConfineSolution).mpr
      noConfine_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-- **Without non-emptiness.** Four cells, two values, two scopes: `{0, 1}` — a full
    house — and `{2, 3}`. The value `0` is already fixed in cell `0`: in `{0, 1}`, it
    has **no** candidate position — cell `0` is filled, cell `1` is excluded by its
    neighbour. The positions are empty, the confinement is empty, presence holds (full
    house) — and the elimination of `0` in cell `2` is nevertheless not justified: the
    compatible solution `0, 1, 0, 1` carries it there. Without non-emptiness, the rule
    would eliminate on the sole authority of an exhausted constraint. -/
def noSpotScopes : Scopes (Fin 4) := {({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))}

/-- The state of the counterexample: `0` in cell `0`. -/
def noSpotState : State (Fin 4) (Fin 2) := fun c => if c = 0 then some 0 else none

/-- A compatible solution that carries `0` in cell `2`. -/
def noSpotSolution : Solution (Fin 4) (Fin 2) :=
  fun c => if c = 0 then 0 else if c = 2 then 0 else 1

/-- Cell `0` of the counterexample is not a candidate for `0`: it is filled. -/
theorem noSpot_not_candidate_zero : ¬ State.Candidate noSpotScopes noSpotState 0 0 := by
  intro h
  exact absurd h.1 (by simp [noSpotState])

/-- Cell `1` of the counterexample is not a candidate for `0`: its neighbour `0`, of
    the scope `{0, 1}`, carries `0`. -/
theorem noSpot_not_candidate_one : ¬ State.Candidate noSpotScopes noSpotState 1 0 := by
  intro h
  have hpeer : IsPeer noSpotScopes 1 0 :=
    ⟨by decide, ⟨({0, 1} : Finset (Fin 4)), by simp [noSpotScopes], by simp, by simp⟩⟩
  exact h.2 0 hpeer (by simp [noSpotState])

/-- The solution of the counterexample is compatible with its state. -/
theorem noSpot_compatible :
    State.Compatible noSpotScopes noSpotState noSpotSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1} : Finset (Fin 4)) ∨ s = ({2, 3} : Finset (Fin 4)) := by
      simpa [noSpotScopes] using hs
    rcases hmem with rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [noSpotSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noSpotState, noSpotSolution]

/-- The premises of the counterexample, except non-emptiness: the full house on
    `{0, 1}` — hence presence —, the exactness of the survey (empty positions, no
    candidate cell), the empty confinement, and the membership of both scopes.
    Non-emptiness, on the other hand, fails: there is no position. -/
theorem noSpot_premises :
    ({0, 1} : Finset (Fin 4)).card = Fintype.card (Fin 2)
    ∧ (∀ c ∈ ({0, 1} : Finset (Fin 4)),
        (c ∈ (∅ : Finset (Fin 4)) ↔ State.Candidate noSpotScopes noSpotState c 0))
    ∧ (∀ σ : Solution (Fin 4) (Fin 2), State.Compatible noSpotScopes noSpotState σ →
        ∃ c ∈ ({0, 1} : Finset (Fin 4)), σ c = 0) := by
  refine ⟨by simp, ?_,
    fun σ hσ => hidden_present_of_full_house ({0, 1} : Finset (Fin 4))
      (by simp [noSpotScopes]) (by simp) 0 σ hσ⟩
  intro c hc
  have hc' : c = 0 ∨ c = 1 := by simpa using hc
  rcases hc' with rfl | rfl
  · constructor
    · intro h
      exact absurd h (by simp)
    · intro h
      exact (noSpot_not_candidate_zero h).elim
  · constructor
    · intro h
      exact absurd h (by simp)
    · intro h
      exact (noSpot_not_candidate_one h).elim

/-- **The counterexample.** All the premises of the lock hold except non-emptiness —
    the positions are empty because the value is already fixed — and the elimination is
    not justified: removing `0` from cell `2` loses the compatible solution `0, 1, 0, 1`.
    Non-emptiness is therefore not decorative. -/
theorem counterexample_locked_without_spot :
    ¬ Justified noSpotScopes (candidateBoard noSpotScopes noSpotState)
      (Effect.elim 2 0) := by
  intro h
  have hcompat : Board.Compatible noSpotScopes
      (candidateBoard noSpotScopes noSpotState) noSpotSolution :=
    (compatible_candidateBoard_iff noSpotScopes noSpotState noSpotSolution).mpr
      noSpot_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

end Sudoku_en
