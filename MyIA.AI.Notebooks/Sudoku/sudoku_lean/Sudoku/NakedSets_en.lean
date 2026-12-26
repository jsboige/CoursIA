import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en

/-!
# Sudoku.NakedSets — the naked sets

T5a of #29197 (part 4 of EPIC #26242), sub-issue #30555.

`Sudoku.Singles` (T4) instantiated the two rules with a single candidate inside the
framework of `Sudoku.Step` (T3): a board, an effect, a `Justified` premise, and the
lemma `justified_preserves` — a justified step preserves exactly the set of compatible
solutions. This module handles the first of the five batches of T5, the **naked sets**:
`naked_pair`, `naked_triple` and `naked_quad` of `inference_trace.py` (`_naked_pair`,
lines 337-367; `_naked_tuple(n, rule)`, lines 440-486).

## The rule

`n` **free cells of one scope** (a row, a column, a block) whose union of candidate
sets has exactly `n` values: those `n` cells then carry exactly those `n` values, and
no other cell of the scope may carry one of them. The Python code removes those values
from the other free cells of the unit.

## The proof

It is a pigeonhole argument, and it fits in one lemma: `NakedCombo.values_eq_image`.
A solution is injective on the scope — it is a solution — so its image on the `n` cells
of the combo has `n` elements; every value of that image is a candidate of its cell, so
it belongs to the set of values; a subset of `n` elements of a set of `n` elements is
the whole set. The statement of the rule, `naked_combo_elim_justified`, follows: a cell
of the scope outside the combo cannot carry any value of the set, which is exactly a
`Justified` elimination in the sense of T3.

## What this batch checks

- the three instances frozen in `RULE_ORDER` (`naked_pair`, `naked_triple`,
  `naked_quad`) are the cases `n = 2`, `3`, `4`;
- the corollary of part 4 (`naked_combo_preserves`): the elimination preserves exactly
  the compatible solutions of the board;
- `witness_naked_pair_fires`: the non-vacuity witness — the naked pair removes a value
  that is **still a candidate** in a free cell of the scope;
- `counterexample_naked_combo_unbalanced`: the counterexample of a false variant, the
  one that lets the set of values off the hook of having as many elements as the combo
  has cells;
- `witness_naked_combo_not_justified`: the negative witness — without any constraint,
  no elimination is justified.
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- A **naked set** (a *naked combo*): `n` free cells of one scope `s`, whose union of
    candidate sets is a set of `n` values.

    This is the premise of `_naked_tuple(n, rule)` (`inference_trace.py`), written in
    Lean: the cells of the combo belong to the scope and are free, every candidate of a
    cell of the combo belongs to the set of values, every value of the set is a
    candidate of at least one cell of the combo (the set is indeed the union), and the
    two collections have `n` elements. -/
structure NakedCombo (scopes : Scopes ι) (st : State ι V) (s : Finset ι) (n : ℕ) where
  /-- The cells of the combo. -/
  cells : Finset ι
  /-- The set of values the combo occupies. -/
  vals : Finset V
  /-- The cells of the combo belong to the scope. -/
  cells_mem : ∀ c ∈ cells, c ∈ s
  /-- The cells of the combo are free. -/
  cells_free : ∀ c ∈ cells, st c = none
  /-- Every candidate of a cell of the combo belongs to the set of values. -/
  vals_sub : ∀ c ∈ cells, ∀ v, State.Candidate scopes st c v → v ∈ vals
  /-- Every value of the set is a candidate of at least one cell of the combo: the set
      of values is exactly the union of the candidate sets of the combo. -/
  vals_cover : ∀ v ∈ vals, ∃ c ∈ cells, State.Candidate scopes st c v
  /-- The combo has `n` cells. -/
  cells_card : cells.card = n
  /-- The set of values has `n` elements. -/
  vals_card : vals.card = n

/-- **The pigeonhole principle.** In every compatible solution, the `n` cells of the
    naked set carry **exactly** the `n` values of its set.

    A solution is injective on the scope (a solution is pairwise distinct on every
    scope), so its image on the cells of the combo has as many elements as the combo
    has cells; every value of that image is a candidate of its cell, so it belongs to
    the set of values; a subset of `n` elements of a set of `n` elements is the whole
    set. -/
theorem NakedCombo.values_eq_image [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : NakedCombo scopes st s n) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) (hs : s ∈ scopes) :
    K.cells.image σ = K.vals := by
  -- Injectivity of `σ` on the scope.
  have hinj : Set.InjOn σ K.cells := by
    intro c hc c' hc' heq
    exact hσ.1 s hs (K.cells_mem c hc) (K.cells_mem c' hc') heq
  -- The image is contained in the set of values.
  have hsub : K.cells.image σ ⊆ K.vals := by
    intro v hv
    obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp hv
    have hcand : State.Candidate scopes st c (σ c) :=
      State.candidate_of_compatible hσ (K.cells_free c hc)
    have hmem : σ c ∈ K.vals := K.vals_sub c hc (σ c) hcand
    rw [← hcv]
    exact hmem
  -- The image has as many elements as the set of values.
  have hcard : (K.cells.image σ).card = K.vals.card := by
    rw [Finset.card_image_of_injOn hinj, K.cells_card, K.vals_card]
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- **The statement of the naked-set rule.** No other cell of the scope may carry a
    value of the set: the elimination of that value is justified in the sense of T3, on
    the candidate board of T4.

    This is the exact counterpart of what `_naked_tuple` does in Python: the value `v`
    of the set is removed from the candidates of the other free cells of the unit. -/
theorem naked_combo_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι} {n : ℕ}
    (K : NakedCombo scopes st s n) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  apply Justified.elim
  intro σ hσ
  have hstate : State.Compatible scopes st σ := hσ.1
  have himage : K.cells.image σ = K.vals := K.values_eq_image σ hstate hs
  have hmem : v ∈ K.cells.image σ := by rw [himage]; exact hv
  obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp hmem
  intro hval
  -- `c` and `c'` are two distinct cells of the scope: the solution is injective on it,
  -- so they do not carry the same value.
  have hcc : c ≠ c' := by
    intro h
    exact hc'not (h ▸ hc)
  have hneq : σ c ≠ σ c' := by
    intro heq
    exact hcc (hstate.1 s hs (K.cells_mem c hc) hc's heq)
  exact hneq (hcv.trans hval.symm)

/-- **Corollary of part 4.** A justified naked set preserves exactly the compatible
    solutions of the board. -/
theorem naked_combo_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι} {n : ℕ}
    (K : NakedCombo scopes st s n) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (naked_combo_elim_justified K hs c' v hc's hc'not hv)

/-- **The `naked_pair` rule, with the premise of the code.** Two free cells of a scope,
    with the **same** candidate set.

    This is `_naked_pair` of `inference_trace.py`: the two cells have exactly two
    candidates, and those two sets are equal. -/
structure NakedPair (scopes : Scopes ι) (st : State ι V) (s : Finset ι) where
  /-- The two cells of the pair. -/
  cells : Finset ι
  /-- The candidate set shared by the two cells. -/
  vals : Finset V
  /-- The cells belong to the scope. -/
  cells_mem : ∀ c ∈ cells, c ∈ s
  /-- The cells are free. -/
  cells_free : ∀ c ∈ cells, st c = none
  /-- The cells have the same candidate set. -/
  same_cands : ∀ c ∈ cells, ∀ v, State.Candidate scopes st c v ↔ v ∈ vals
  /-- The pair has two cells. -/
  cells_card : cells.card = 2
  /-- The candidate set has two values. -/
  vals_card : vals.card = 2

/-- A naked pair is a naked set of order two: the general case applies. -/
def NakedPair.toCombo {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedPair scopes st s) : NakedCombo scopes st s 2 where
  cells := K.cells
  vals := K.vals
  cells_mem := K.cells_mem
  cells_free := K.cells_free
  vals_sub := fun c hc v hv => (K.same_cands c hc v).mp hv
  vals_cover := by
    intro v hv
    have hne : K.cells.Nonempty := by
      have hne' : K.cells ≠ ∅ := by
        intro h
        have hz := Finset.card_eq_zero.mpr h
        rw [K.cells_card] at hz
        exact absurd hz (by decide)
      exact Finset.nonempty_iff_ne_empty.mpr hne'
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, hc, (K.same_cands c hc v).mpr hv⟩
  cells_card := K.cells_card
  vals_card := K.vals_card

/-- **The `naked_pair` rule.** Two free cells of a scope, with the same candidate set:
    the values of that set are eliminated from the other cells of the scope.

    The code further requires that this set have exactly two elements; the statement is
    written as in the code, and the proof goes through the general case. -/
theorem naked_pair_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedPair scopes st s) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  naked_combo_elim_justified K.toCombo hs c' v hc's hc'not hv

/-- **The `naked_triple` rule.** Three free cells of a scope whose union of candidate
    sets has exactly three values: those values are eliminated from the other cells of
    the scope.

    This is `_naked_tuple(3, "naked_triple")` of `inference_trace.py`. -/
theorem naked_triple_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedCombo scopes st s 3) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  naked_combo_elim_justified K hs c' v hc's hc'not hv

/-- **The `naked_quad` rule.** Four free cells of a scope whose union of candidate
    sets has exactly four values: those values are eliminated from the other cells of
    the scope.

    This is `_naked_tuple(4, "naked_quad")` of `inference_trace.py`. -/
theorem naked_quad_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedCombo scopes st s 4) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  naked_combo_elim_justified K hs c' v hc's hc'not hv

/-! ## Witnesses -/

/-- **The negative witness.** On the empty state of a grid without any constraint, no
    elimination is justified: without a scope, the targeted cell may carry the
    eliminated value. -/
theorem witness_naked_combo_not_justified :
    ¬ Justified (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (Effect.elim 0 0) := by
  intro h
  have hcompat : Board.Compatible (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (fun _ => (0 : Fin 2)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      exact absurd hs (by simp)
    · intro c v hv
      change State.empty c = some v at hv
      exact absurd hv (by simp [State.empty])
    · intro c
      refine Or.inr ⟨rfl, ?_⟩
      intro c' _
      simp [State.empty]
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne rfl

/-! ### The non-vacuity witness

A scope of four cells and two scopes of two cells, over six cells and four values: the
cell `0` carries `0`, the cells `4` and `5` carry `3`. The cells `1` and `2` then have
`{1, 2}` as their only candidates — the naked pair `{1, 2}` in the scope `{0, 1, 2, 3}` —
and the cell `3`, still free, keeps `{1, 2, 3}` as its candidates. The rule takes `1`
away from it: it bites. -/

/-- The scopes of the witness: one scope of four cells, and two scopes of two cells. -/
def witnessScopes : Scopes (Fin 6) :=
  {({0, 1, 2, 3} : Finset (Fin 6)), ({1, 4} : Finset (Fin 6)), ({2, 5} : Finset (Fin 6))}

/-- The state of the witness: the cell `0` carries `0`, the cells `4` and `5` carry `3`. -/
def witnessState : State (Fin 6) (Fin 4) :=
  fun c => if c = 0 then some 0 else if c = 4 then some 3 else if c = 5 then some 3 else none

/-- The candidates of the cell `1` of the witness are `1` and `2`: the cell `0` is fixed
    to `0`, the cell `4` to `3`, and both are its peers. -/
theorem witness_candidate_one (v : Fin 4) :
    State.Candidate witnessScopes witnessState 1 v ↔ v = 1 ∨ v = 2 := by
  have hpeer0 : IsPeer witnessScopes 1 0 :=
    ⟨by decide, ⟨({0, 1, 2, 3} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  have hpeer4 : IsPeer witnessScopes 1 4 :=
    ⟨by decide, ⟨({1, 4} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 0 hpeer0
    have h3 := h.2 4 hpeer4
    fin_cases v
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl h3
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]

/-- The candidates of the cell `2` of the witness are `1` and `2`: the cell `0` is fixed
    to `0`, the cell `5` to `3`, and both are its peers. -/
theorem witness_candidate_two (v : Fin 4) :
    State.Candidate witnessScopes witnessState 2 v ↔ v = 1 ∨ v = 2 := by
  have hpeer0 : IsPeer witnessScopes 2 0 :=
    ⟨by decide, ⟨({0, 1, 2, 3} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  have hpeer5 : IsPeer witnessScopes 2 5 :=
    ⟨by decide, ⟨({2, 5} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 0 hpeer0
    have h3 := h.2 5 hpeer5
    fin_cases v
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl h3
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]

/-- The naked pair of the witness: `{1, 2}` in the scope `{0, 1, 2, 3}`, the two cells
    with the same candidate set `{1, 2}`. -/
def witnessPair : NakedPair witnessScopes witnessState ({0, 1, 2, 3} : Finset (Fin 6)) where
  cells := ({1, 2} : Finset (Fin 6))
  vals := ({1, 2} : Finset (Fin 4))
  cells_mem := by
    intro c hc
    fin_cases c <;> simp_all
  cells_free := by
    intro c hc
    fin_cases c <;> simp_all [witnessState]
  same_cands := by
    intro c hc v
    have hmem : c = 1 ∨ c = 2 := by simpa using hc
    rcases hmem with rfl | rfl
    · exact (witness_candidate_one v).trans (by simp)
    · exact (witness_candidate_two v).trans (by simp)
  cells_card := by simp
  vals_card := by simp

/-- **The non-vacuity witness.** In the witness, the naked pair `{1, 2}` of the scope
    `{0, 1, 2, 3}` forbids the value `1` in the cell `3`: the elimination is
    justified.

    The case is not degenerate: the cell `3` is **free** and `1` is still a candidate
    there — see `witness_naked_pair_mords`. -/
theorem witness_naked_pair_fires :
    Justified witnessScopes (candidateBoard witnessScopes witnessState) (Effect.elim 3 1) := by
  refine naked_pair_elim_justified witnessPair (by simp [witnessScopes]) 3 1
    (by simp) (by simp [witnessPair]) (by simp [witnessPair])

/-- **The elimination bites.** The value `1` is a candidate of the cell `3` before the
    elimination, and is not one any more after it: the rule restricts the candidate
    board. -/
theorem witness_naked_pair_mords :
    (candidateBoard witnessScopes witnessState).cands 3 1
    ∧ ¬ (Effect.apply (candidateBoard witnessScopes witnessState) (Effect.elim 3 1)).cands 3 1 := by
  constructor
  · refine Or.inr ?_
    refine ⟨rfl, ?_⟩
    intro c' _
    fin_cases c' <;> simp_all [witnessState]
  · simp [Effect.apply_elim]

/-! ### The counterexample of a false variant

The false variant lets the set of values off the hook of having as many elements as the
combo has cells. -/

/-- The scopes of the counterexample: a single scope of three cells. -/
def unbalancedScopes : Scopes (Fin 3) := {({0, 1, 2} : Finset (Fin 3))}

/-- The state of the counterexample: the grid is empty. -/
def unbalancedState : State (Fin 3) (Fin 3) := State.empty

/-- The solution of the counterexample: the identity permutation. -/
def unbalancedSolution : Solution (Fin 3) (Fin 3) := fun c => c

/-- **The premises of the false variant are satisfied.** Two free cells, whose
    candidates all lie in a set of **three** values, and every value of the set a
    candidate of one of the cells: every premise of the rule is met, except the
    equality of the cardinalities — two cells for three values. -/
theorem unbalanced_premises :
    (∀ c ∈ ({0, 1} : Finset (Fin 3)), unbalancedState c = none)
    ∧ (∀ c ∈ ({0, 1} : Finset (Fin 3)), ∀ v,
          State.Candidate unbalancedScopes unbalancedState c v
            → v ∈ ({0, 1, 2} : Finset (Fin 3)))
    ∧ (∀ v ∈ ({0, 1, 2} : Finset (Fin 3)), ∃ c ∈ ({0, 1} : Finset (Fin 3)),
          State.Candidate unbalancedScopes unbalancedState c v)
    ∧ ({0, 1} : Finset (Fin 3)).card ≠ ({0, 1, 2} : Finset (Fin 3)).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c _
    rfl
  · intro c _ v _
    fin_cases v <;> simp
  · intro v hv
    have hmem : v = 0 ∨ v = 1 ∨ v = 2 := by simpa using hv
    rcases hmem with rfl | rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · simp
      · refine ⟨rfl, ?_⟩
        intro c' _
        simp [unbalancedState, State.empty]
    · refine ⟨0, ?_, ?_⟩
      · simp
      · refine ⟨rfl, ?_⟩
        intro c' _
        simp [unbalancedState, State.empty]
    · refine ⟨0, ?_, ?_⟩
      · simp
      · refine ⟨rfl, ?_⟩
        intro c' _
        simp [unbalancedState, State.empty]
  · simp

/-- **The counterexample of a false variant.** The variant "some cells, and a set of
    values, without counting" is false: under its premises — satisfied by
    `unbalanced_premises` — the elimination of the value `2` in the cell `2` is not
    justified.

    Indeed, two cells for three values: the pigeonhole principle no longer applies, the
    third value may stay in the unit, and the identity solution puts it precisely in
    `2`. -/
theorem counterexample_naked_combo_unbalanced :
    ¬ Justified unbalancedScopes (candidateBoard unbalancedScopes unbalancedState)
      (Effect.elim 2 2) := by
  intro h
  have hcompat : Board.Compatible unbalancedScopes
      (candidateBoard unbalancedScopes unbalancedState) unbalancedSolution := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl : s = ({0, 1, 2} : Finset (Fin 3)) := by
        simpa [unbalancedScopes] using hs
      intro c c' _ _ heq
      exact heq
    · intro c v hv
      change unbalancedState c = some v at hv
      have hn : unbalancedState c = none := rfl
      rw [hn] at hv
      exact absurd hv (by simp)
    · intro c
      refine Or.inr ⟨rfl, ?_⟩
      intro c' _
      simp [unbalancedState, State.empty]
  cases h with
  | elim hf =>
      have hne := hf unbalancedSolution hcompat
      exact absurd hne (by simp [unbalancedSolution])

end Sudoku_en
