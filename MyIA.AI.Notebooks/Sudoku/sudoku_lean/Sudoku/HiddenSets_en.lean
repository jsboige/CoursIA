import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en

/-!
# Sudoku.HiddenSets — the hidden sets

T5b of #29197 (part 4 of EPIC #26242), sub-issue #30561.

`Sudoku.NakedSets` (T5a) connected the naked sets to the framework of `Sudoku.Step`. The
dual rule was missing, the one the Python solver calls `_hidden_tuple`
(`inference_trace.py`, lines 488-524): the **hidden** pair, triple and quadruple.

## The rule

`n` values of one scope whose candidate positions (free cells) are confined to exactly `n`
cells — those `n` values occupy those `n` cells, so every **other** candidate of those
cells is eliminated.

A hidden set reads the constraint on the **values** where the naked set reads it on the
**cells**: `n` cells carry exactly `n` values, and the argument is reversed — the cells no
longer exhaust their candidates, the values exhaust their positions.

## The extra premise

The duality is not free. A naked set is proved on any scope; a hidden set requires every
value of the set to be **present** in the scope in every compatible solution.
`HiddenCombo.values_eq_image` makes this the heart of the proof: the cells of the combo
carry exactly the values of the set. `hidden_present_of_full_house` supplies that presence
as soon as the scope is a full house, and `counterexample_hidden_combo_without_presence`
shows that without it the elimination is not justified.

## The proof

- `hidden_present_of_full_house`: in a full-house scope, every compatible solution carries
  each value somewhere in the scope;
- `HiddenCombo.values_eq_image`: the image of the cells of the combo is exactly the set of
  values — each value is carried by a free cell, hence a candidate, hence confined, and
  two cells of the combo do not carry the same value;
- `hidden_combo_elim_justified`: a value outside the set is therefore not the value of a
  cell of the combo; `justified_preserves` (T3) concludes.

## What this batch checks

- `witness_hidden_pair_fires`: a hidden pair justifies a **real** elimination — the cell
  `0` had four candidates, it loses `2`;
- `witness_hidden_pair_outside_not_justified`: the rule says nothing about cells
  **outside** the combo — eliminating an outside-set value there is not justified;
- `witness_hidden_pair_inside_not_justified`: the rule does not say which cell of the combo
  carries which value — eliminating a value **of** the set there is not justified;
- `counterexample_hidden_combo_without_presence`: without the full house, a genuine
  `HiddenCombo` justifies a false elimination.
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- **The extra premise.** In a **full-house** scope — as many cells as values — every
    compatible solution carries each value somewhere in the scope.

    This is the pigeonhole argument `Sudoku.Basic` already provides
    (`full_house_present`); this module lifts it to the level of the compatible state,
    which is the level the inference rules have at hand. -/
theorem hidden_present_of_full_house [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] {scopes : Scopes ι} {st : State ι V} (s : Finset ι) (hs : s ∈ scopes)
    (hcard : s.card = Fintype.card V) :
    ∀ v : V, ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ s, σ c = v := by
  intro v σ hσ
  exact full_house_present σ s v hcard (hσ.1 s hs)

/-- A **hidden set** of order `n` in the scope `s`: `n` values whose candidate positions
    in `s` are confined to `n` free cells.

    This is the translation of `_hidden_tuple` (Python): the values `vals` have candidate
    positions (free cells) only in the cells `cells`, which are as many. `confined` is the
    confinement, `vals_cover` the existence of at least one position per value — without
    it, a value already fixed elsewhere in the scope would count as a "hidden" value that
    is not one, and the elimination would become false. -/
structure HiddenCombo (scopes : Scopes ι) (st : State ι V) (s : Finset ι) (n : ℕ) where
  /-- The cells of the combo, `n` of them. -/
  cells : Finset ι
  /-- The values of the combo, `n` of them. -/
  vals : Finset V
  /-- The cells of the combo belong to the scope. -/
  cells_mem : ∀ c ∈ cells, c ∈ s
  /-- The cells of the combo are free. -/
  cells_free : ∀ c ∈ cells, st c = none
  /-- **The confinement**: in the scope, a value of the combo is a candidate only in a
      cell of the combo. -/
  confined : ∀ v ∈ vals, ∀ c ∈ s, State.Candidate scopes st c v → c ∈ cells
  /-- Every value of the combo has at least one candidate position. -/
  vals_cover : ∀ v ∈ vals, ∃ c ∈ cells, State.Candidate scopes st c v
  /-- As many cells as the order of the combo. -/
  cells_card : cells.card = n
  /-- As many values as the order of the combo. -/
  vals_card : vals.card = n

/-- **The heart of the proof.** The cells of a hidden set carry exactly the values of the
    combo, in every compatible solution: the image of `cells` under `σ` is `vals`.

    The argument is a reversed pigeonhole. Every value of the set is carried by a cell of
    the scope (presence), and that cell is **free**: were it fixed to that value,
    `vals_cover` would offer a candidate position in a cell of the combo, which that fixed
    peer forbids. The value is therefore a candidate there, hence confined to the combo.
    The set is thus included in the image, and the image has `n` distinct values because
    `σ` is injective on a scope. -/
theorem HiddenCombo.values_eq_image [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : HiddenCombo scopes st s n) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) (hs : s ∈ scopes)
    (hpresent : ∀ v ∈ K.vals, ∃ c ∈ s, σ c = v) : K.cells.image σ = K.vals := by
  have hinj : Set.InjOn σ K.cells := by
    intro c hc c' hc' heq
    exact hσ.1 s hs (K.cells_mem c hc) (K.cells_mem c' hc') heq
  have hsub : K.vals ⊆ K.cells.image σ := by
    intro v hv
    obtain ⟨c, hcs, hcv⟩ := hpresent v hv
    have hfree : st c = none := by
      cases hst : st c with
      | none => rfl
      | some w =>
          exfalso
          obtain ⟨c', hc'K, hcand⟩ := K.vals_cover v hv
          have hw : w = v := (hσ.2 c w hst).symm.trans hcv
          have hstv : st c = some v := by rw [hst, hw]
          have hcc : c ≠ c' := by
            intro h
            rw [h] at hstv
            rw [K.cells_free c' hc'K] at hstv
            simp at hstv
          exact hcand.2 c ⟨hcc.symm, s, hs, K.cells_mem c' hc'K, hcs⟩ hstv
    have hcand : State.Candidate scopes st c v := by
      rw [← hcv]
      exact State.candidate_of_compatible hσ hfree
    exact Finset.mem_image.mpr ⟨c, K.confined v hv c hcs hcand, hcv⟩
  have hcard : (K.cells.image σ).card = K.vals.card := by
    rw [Finset.card_image_of_injOn hinj, K.cells_card, K.vals_card]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm

/-- **The rule.** In a hidden set, every value **outside the set** may be removed from the
    candidates of any cell **of the combo**: no compatible solution carries it in that
    cell. -/
theorem hidden_combo_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : HiddenCombo scopes st s n) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) := by
  apply Justified.elim
  intro σ hσ
  have hstate : State.Compatible scopes st σ := hσ.1
  have himage : K.cells.image σ = K.vals :=
    K.values_eq_image σ hstate hs (fun v hv => hpresent v hv σ hstate)
  intro hval
  have hmem : σ c ∈ K.cells.image σ := Finset.mem_image.mpr ⟨c, hc, rfl⟩
  rw [himage] at hmem
  exact hw (hval ▸ hmem)

/-- **Corollary of part 4.** An elimination by hidden set preserves exactly the compatible
    solutions of the board. -/
theorem hidden_combo_preserves [DecidableEq ι] [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : HiddenCombo scopes st s n) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c w))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (hidden_combo_elim_justified K hs c w hc hw hpresent)

/-- **Instance, `n = 2` — the hidden pair.** -/
theorem hidden_pair_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} (K : HiddenCombo scopes st s 2) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw hpresent

/-- **Instance, `n = 3` — the hidden triple.** -/
theorem hidden_triple_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} (K : HiddenCombo scopes st s 3) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw hpresent

/-- **Instance, `n = 4` — the hidden quadruple.** -/
theorem hidden_quad_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} (K : HiddenCombo scopes st s 4) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw hpresent

/-- **On the concrete 9x9.** The 27 scopes are full houses (`sudokuScopes_full_house`, T4):
    the presence premise is dispensed with by the geometry there, and the rule applies as
    it stands. -/
theorem hidden_combo_elim_justified_nine (st : State (Fin 81) (Fin 9))
    {s : Finset (Fin 81)} {n : ℕ} (K : HiddenCombo Certificate.sudokuScopes st s n)
    (hs : s ∈ Certificate.sudokuScopes) (c : Fin 81) (w : Fin 9) (hc : c ∈ K.cells)
    (hw : w ∉ K.vals) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw
    (fun v _ σ hσ => hidden_present_of_full_house s hs (sudokuScopes_full_house s hs) v σ hσ)

/-! ## Witnesses -/

/-! ### The non-vacuity witness

Eight cells, four values. One scope of four cells `{0, 1, 2, 3}` and four scopes of two
cells: `{2, 4}`, `{2, 5}`, `{3, 6}`, `{3, 7}`. The cells `4` and `6` carry `0`, the cells
`5` and `7` carry `1`. Then:

- the cells `0` and `1` have all four values as candidates;
- the cells `2` and `3` have only `2` and `3` as candidates.

In the full-house scope `{0, 1, 2, 3}`, the values `0` and `1` have candidate positions
only in the cells `0` and `1`: the hidden pair `{0, 1}` sits in the cells `{0, 1}`, and the
cell `0` loses `2` and `3`.

The geometry does not claim to isolate the rule. The scope cells outside a hidden set have
only the values outside the set as candidates (`confined`): they are its mirror, a naked
set — here the cells `2` and `3`, with candidates `{2, 3}`. What the witness establishes is
read on its statements: the elimination of `2` in the cell `0` is `Justified` from the
hidden set alone (`witness_hidden_pair_fires`), and the case is not degenerate — the cell is
free and `2` was a candidate there (`witness_hidden_pair_mords`). A scope of three cells
would not have made a witness: the cell outside the pair would be a naked single there. And
`0` and `1` had to be removed from the candidates of each of the cells `2` and `3`, hence
the four scopes of two cells, one per value. -/

/-- The scopes of the witness: one of four cells, four of two cells. -/
def hiddenWitnessScopes : Scopes (Fin 8) :=
  {({0, 1, 2, 3} : Finset (Fin 8)), ({2, 4} : Finset (Fin 8)), ({2, 5} : Finset (Fin 8)),
    ({3, 6} : Finset (Fin 8)), ({3, 7} : Finset (Fin 8))}

/-- The state of the witness: `0` in the cells `4` and `6`, `1` in the cells `5` and `7`. -/
def hiddenWitnessState : State (Fin 8) (Fin 4) :=
  fun c => if c = 4 then some 0 else if c = 5 then some 1
    else if c = 6 then some 0 else if c = 7 then some 1 else none

/-- A solution of the witness: the cells `0` to `3` carry `0`, `1` and the two values `2`,
    `3` — in one order or the other according to `b`. -/
def hiddenWitnessSolution (b : Bool) : Solution (Fin 8) (Fin 4) :=
  fun c => if c = 1 then 1 else if c = 2 then (if b then 3 else 2)
    else if c = 3 then (if b then 2 else 3)
    else if c = 5 then 1 else if c = 7 then 1 else 0

/-- The cells `0` and `1` of the witness have all four values as candidates: all their
    peers are free. -/
theorem hidden_witness_candidate_zero (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 0 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h0s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2, 3} : Finset (Fin 8)) ∨ s = ({2, 4} : Finset (Fin 8)) ∨
      s = ({2, 5} : Finset (Fin 8)) ∨ s = ({3, 6} : Finset (Fin 8)) ∨
      s = ({3, 7} : Finset (Fin 8)) := by
    simpa [hiddenWitnessScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [hiddenWitnessState]

theorem hidden_witness_candidate_one (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 1 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h1s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2, 3} : Finset (Fin 8)) ∨ s = ({2, 4} : Finset (Fin 8)) ∨
      s = ({2, 5} : Finset (Fin 8)) ∨ s = ({3, 6} : Finset (Fin 8)) ∨
      s = ({3, 7} : Finset (Fin 8)) := by
    simpa [hiddenWitnessScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [hiddenWitnessState]

/-- The candidates of the cell `2` of the witness are `2` and `3`: its peers `4` and `5`
    carry `0` and `1`. -/
theorem hidden_witness_candidate_two (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 2 v ↔ v = 2 ∨ v = 3 := by
  have hpeer4 : IsPeer hiddenWitnessScopes 2 4 :=
    ⟨by decide, ⟨({2, 4} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  have hpeer5 : IsPeer hiddenWitnessScopes 2 5 :=
    ⟨by decide, ⟨({2, 5} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 4 hpeer4
    have h1 := h.2 5 hpeer5
    fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]

/-- The candidates of the cell `3` of the witness are `2` and `3`: its peers `6` and `7`
    carry `0` and `1`. -/
theorem hidden_witness_candidate_three (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 3 v ↔ v = 2 ∨ v = 3 := by
  have hpeer6 : IsPeer hiddenWitnessScopes 3 6 :=
    ⟨by decide, ⟨({3, 6} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  have hpeer7 : IsPeer hiddenWitnessScopes 3 7 :=
    ⟨by decide, ⟨({3, 7} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 6 hpeer6
    have h1 := h.2 7 hpeer7
    fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]

/-- In the witness, neither `0` nor `1` is a candidate of the cells `2` and `3`. -/
theorem hidden_witness_not_candidate {c : Fin 8} (hcs : c = 2 ∨ c = 3) {v : Fin 4}
    (hv : v = 0 ∨ v = 1) : ¬ State.Candidate hiddenWitnessScopes hiddenWitnessState c v := by
  rcases hcs with rfl | rfl
  · rcases hv with rfl | rfl <;> intro h
    · exact absurd ((hidden_witness_candidate_two 0).mp h) (by decide)
    · exact absurd ((hidden_witness_candidate_two 1).mp h) (by decide)
  · rcases hv with rfl | rfl <;> intro h
    · exact absurd ((hidden_witness_candidate_three 0).mp h) (by decide)
    · exact absurd ((hidden_witness_candidate_three 1).mp h) (by decide)

/-- The solutions of the witness are compatible with its state. -/
theorem hidden_witness_compatible (b : Bool) :
    State.Compatible hiddenWitnessScopes hiddenWitnessState (hiddenWitnessSolution b) := by
  cases b
  all_goals
    refine ⟨?_, ?_⟩
    · intro s hs
      have hmem : s = ({0, 1, 2, 3} : Finset (Fin 8))
          ∨ s = ({2, 4} : Finset (Fin 8)) ∨ s = ({2, 5} : Finset (Fin 8))
          ∨ s = ({3, 6} : Finset (Fin 8)) ∨ s = ({3, 7} : Finset (Fin 8)) := by
        simpa [hiddenWitnessScopes] using hs
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      all_goals
        intro c c' hc hc' heq
        fin_cases c <;> fin_cases c' <;> simp_all [hiddenWitnessSolution]
    · intro c v hv
      fin_cases c <;> simp_all [hiddenWitnessState, hiddenWitnessSolution]

/-- The hidden pair of the witness: in the scope `{0, 1, 2, 3}`, the values `{0, 1}` have
    candidate positions only in the cells `{0, 1}`. -/
def hiddenWitnessCombo :
    HiddenCombo hiddenWitnessScopes hiddenWitnessState ({0, 1, 2, 3} : Finset (Fin 8)) 2 where
  cells := ({0, 1} : Finset (Fin 8))
  vals := ({0, 1} : Finset (Fin 4))
  cells_mem := by
    intro c hc
    fin_cases c <;> simp_all
  cells_free := by
    intro c hc
    fin_cases c <;> simp_all [hiddenWitnessState]
  confined := by
    intro v hv c hcs hcand
    have hcs' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by simpa using hcs
    have hv01 : v = 0 ∨ v = 1 := by simpa using hv
    rcases hcs' with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hcand (hidden_witness_not_candidate (Or.inl rfl) hv01)
    · exact absurd hcand (hidden_witness_not_candidate (Or.inr rfl) hv01)
  vals_cover := by
    intro v _
    exact ⟨0, by simp, hidden_witness_candidate_zero v⟩
  cells_card := by simp
  vals_card := by simp

/-- **The hidden pair justifies a real elimination.** In the witness, the hidden pair
    `{0, 1}` of the scope `{0, 1, 2, 3}` forbids the value `2` in the cell `0`.

    The case is not degenerate: the cell `0` is **free** and `2` is still a candidate
    there — see `witness_hidden_pair_mords`. -/
theorem witness_hidden_pair_fires :
    Justified hiddenWitnessScopes (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (Effect.elim 0 2) := by
  refine hidden_combo_elim_justified hiddenWitnessCombo (by simp [hiddenWitnessScopes]) 0 2
    (by simp [hiddenWitnessCombo]) (by simp [hiddenWitnessCombo])
    (fun v _ σ hσ =>
      hidden_present_of_full_house ({0, 1, 2, 3} : Finset (Fin 8))
        (by simp [hiddenWitnessScopes]) (by simp) v σ hσ)

/-- **The elimination bites.** The value `2` is a candidate of the cell `0` before the
    elimination, and is not one any more after it: the rule restricts the candidate board. -/
theorem witness_hidden_pair_mords :
    (candidateBoard hiddenWitnessScopes hiddenWitnessState).cands 0 2
    ∧ ¬ (Effect.apply (candidateBoard hiddenWitnessScopes hiddenWitnessState)
        (Effect.elim 0 2)).cands 0 2 := by
  constructor
  · exact Or.inr (hidden_witness_candidate_zero 2)
  · simp [Effect.apply_elim]

/-! ### The counterexamples of false variants -/

/-- **The rule says nothing about cells outside the combo.** The value `2` is outside the
    set `{0, 1}`, but removing it from the candidates of the cell `3` — which is not a cell
    of the combo — is not justified: the flipped solution is compatible and carries it
    precisely in that cell. -/
theorem witness_hidden_pair_outside_not_justified :
    ¬ Justified hiddenWitnessScopes (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (Effect.elim 3 2) := by
  intro h
  have hcompat : Board.Compatible hiddenWitnessScopes
      (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (hiddenWitnessSolution true) :=
    (compatible_candidateBoard_iff hiddenWitnessScopes hiddenWitnessState _).mpr
      (hidden_witness_compatible true)
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-- **The rule does not say which cell of the combo carries which value.** Removing a value
    **of** the set in a cell of the combo is not justified: the solution carrying `0` in
    the cell `0` is compatible, and the hidden pair does not say which of `0` and `1` goes
    there. -/
theorem witness_hidden_pair_inside_not_justified :
    ¬ Justified hiddenWitnessScopes (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (Effect.elim 0 0) := by
  intro h
  have hcompat : Board.Compatible hiddenWitnessScopes
      (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (hiddenWitnessSolution false) :=
    (compatible_candidateBoard_iff hiddenWitnessScopes hiddenWitnessState _).mpr
      (hidden_witness_compatible false)
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-! ### The counterexample of a false variant

Without the presence premise, a genuine `HiddenCombo` justifies a false elimination.

Three cells, four values, a single scope `{0, 1, 2}` — which is not a full house. The state
fixes `2` in the cell `2`. In the scope, the values `0` and `1` have candidate positions
only in the cells `0` and `1`: the `HiddenCombo` holds, without the presence of `1`, which
nothing forces in an incomplete scope. The solution `3, 0, 2` — which never carries `1` —
is compatible, and removing `3` from the cell `0` would lose it. -/

def noHouseScopes : Scopes (Fin 3) := {({0, 1, 2} : Finset (Fin 3))}

/-- The state of the counterexample: `2` in the cell `2`. -/
def noHouseState : State (Fin 3) (Fin 4) :=
  fun c => if c = 2 then some 2 else none

/-- A compatible solution that does not carry the value `1`: the scope is not a full house,
    so nothing forces it. -/
def noHouseSolution : Solution (Fin 3) (Fin 4) :=
  fun c => if c = 0 then 3 else if c = 1 then 0 else 2

/-- The combo of the counterexample: `{0, 1}` in the cells `{0, 1}`, without presence. -/
def noHouseCombo : HiddenCombo noHouseScopes noHouseState ({0, 1, 2} : Finset (Fin 3)) 2 where
  cells := ({0, 1} : Finset (Fin 3))
  vals := ({0, 1} : Finset (Fin 4))
  cells_mem := by
    intro c hc
    fin_cases c <;> simp_all
  cells_free := by
    intro c hc
    fin_cases c <;> simp_all [noHouseState]
  confined := by
    intro v hv c hcs hcand
    have hcs' : c = 0 ∨ c = 1 ∨ c = 2 := by simpa using hcs
    rcases hcs' with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hcand.1 (by simp [noHouseState])
  vals_cover := by
    intro v hv
    have hv01 : v = 0 ∨ v = 1 := by simpa using hv
    refine ⟨0, by simp, ?_⟩
    rcases hv01 with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [noHouseState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [noHouseState]
  cells_card := by simp
  vals_card := by simp

/-- The solution of the counterexample is compatible with its state. -/
theorem noHouse_compatible : State.Compatible noHouseScopes noHouseState noHouseSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain rfl : s = ({0, 1, 2} : Finset (Fin 3)) := by
      simpa [noHouseScopes] using hs
    intro c c' hc hc' heq
    fin_cases c <;> fin_cases c' <;> simp_all [noHouseSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noHouseState, noHouseSolution]

/-- The value `1` of the set is **not** present in the scope of this solution: the premise
    of `hidden_combo_elim_justified` is indeed false here. -/
theorem noHouse_present_fails :
    ¬ ∀ v ∈ noHouseCombo.vals, ∃ c ∈ ({0, 1, 2} : Finset (Fin 3)), noHouseSolution c = v := by
  intro h
  obtain ⟨c, _, hcv⟩ := h 1 (by simp [noHouseCombo])
  fin_cases c <;> simp_all [noHouseSolution]

/-- **The counterexample.** Without the full house, a genuine `HiddenCombo` justifies a
    false elimination: removing `3` from the cell `0` loses the compatible solution
    `3, 0, 2`. The presence premise is therefore not decorative. -/
theorem counterexample_hidden_combo_without_presence :
    ¬ Justified noHouseScopes (candidateBoard noHouseScopes noHouseState) (Effect.elim 0 3) := by
  intro h
  have hcompat : Board.Compatible noHouseScopes
      (candidateBoard noHouseScopes noHouseState) noHouseSolution :=
    (compatible_candidateBoard_iff noHouseScopes noHouseState noHouseSolution).mpr
      noHouse_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne rfl

end Sudoku_en
