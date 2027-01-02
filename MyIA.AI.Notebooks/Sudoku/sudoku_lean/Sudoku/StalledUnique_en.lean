import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Certificate_en
import Sudoku.TraceCheck_en
import Sudoku.NakedSets_en

/-!
# Sudoku.StalledUnique — a non-degenerate 9×9 stalled state, with a unique solution

T7 of #29197 (part 4 of EPIC #26242), step 2 — the non-degenerate instance that
`Sudoku.Stalled` leaves open.

`Sudoku.Stalled` proved that a state with two solutions stops every rule; its
witness is a `Fin 2` toy and the question of a stop on a state with a **unique**
solution stayed open. `rule_class_coverage.py` (measurement over 186 pilot
grids, 15 rule families) finds 82 stalled states, all with a unique solution;
the simplest one, formalised here, has 23 empty cells and 48 candidates. The
witness is therefore a real 9×9 grid, not a toy.

## The witness

- `stalledUniqueGrid` / `stalledUniqueState`: the stalled state, read by linear
  index `r * 9 + c`; `some` of a `Fin 9` digit (digit 1–9 minus 1), or `none`
  for the 23 free cells.
- `stalledUniqueSolutionGrid` / `stalledUniqueSolution`: the unique solution
  of this state.
- Provenance: the source grid (`807090004430870009000000830000000000060002001920308000000006090200700103308010400`) comes from
  `Sudoku_gen_moyen.txt`; the stalled state (`807693004432870009609020837583107902764952381921308005105036098206780153308010406`) and its solution
  (`857693214432871569619425837583167942764952381921348675145236798296784153378519426`) are extracted by `rule_class_coverage.py` and certified by
  `scripts/stalled_unique_witness.py` (solution count bounded at 2, so
  uniqueness is certified by the Python organ, not proved here — see
  "Frontier").

## What is proved

- `stalledUnique_empty_cells`, `stalledUnique_candidate_total`: 23 free cells,
  48 candidates in total.
- `stalledUnique_solution_is_solution`, `stalledUnique_solution_agrees`: the
  witness solution is a solution of the 27 scopes and agrees with the state.
  `stalledUnique_solution_compatible` and `stalledUnique_board_compatible`
  derive its compatibility.
- `stalledUnique_free_cells_two_candidates`: every free cell has at least two
  candidates.
- `stalledUnique_no_naked_single`, `stalledUnique_no_hidden_single`: the
  premises of the two singles of the lake (`Sudoku.Singles`) hold nowhere on
  this state — the rules cannot apply there.
  `stalledUnique_singles_stop` gathers these results: the state keeps a
  compatible solution, and the two singles cannot reduce it.
- `stalledUnique_no_elim`: no elimination of the value carried by the witness
  solution is justified.
- `stalledUnique_no_productive_naked_combo`: every `NakedCombo` (naked set of
  `Sudoku.NakedSets`) satisfied on this state is non-productive — no value of
  the set is a candidate of a free cell of the scope outside the subset. Naked
  sets can therefore exist on this state, but they remove no candidate there.

The computational facts go through `candB` (`Sudoku.TraceCheck`), proved
equivalent to `State.Candidate` (`candB_iff`); the exported statements are
written with `State.Candidate`, as are the rules' premises.

## Frontier — assumed, not disguised

1. **Uniqueness is not proved in Lean.** The witness solution is verified
   compatible; that every compatible solution equals it requires counting
   solutions over 23 free cells, which needs a formal search engine (named
   follow-up). The Python organ `scripts/stalled_unique_witness.py` certifies
   it by a count bounded at 2.
2. **The other families** (hidden sets, locked candidates, fish and wings)
   are not analysed here. For naked sets,
   `stalledUnique_no_productive_naked_combo` shows that they remove no
   candidate, without claiming their premises are always false.
3. **The transcription** of grid strings into Lean literals is checked by the
   Python organ, not proved — the same frontier as `Sudoku.TraceCheck`.

The sibling `StalledUnique_en.lean` carries the same code, documented in English.
-/

namespace Sudoku_en
/-- The stalled state's grid: 81 cells, `some` of a `Fin 9` digit (digit
    1–9 minus 1) or `none` for the free cells. -/
def stalledUniqueGrid : List (Option (Fin 9)) :=
  [
  some 7, none, some 6, some 5, some 8, some 2, none, none, some 3,
  some 3, some 2, some 1, some 7, some 6, none, none, none, some 8,
  some 5, none, some 8, none, some 1, none, some 7, some 2, some 6,
  some 4, some 7, some 2, some 0, none, some 6, some 8, none, some 1,
  some 6, some 5, some 3, some 8, some 4, some 1, some 2, some 7, some 0,
  some 8, some 1, some 0, some 2, none, some 7, none, none, some 4,
  some 0, none, some 4, none, some 2, some 5, none, some 8, some 7,
  some 1, none, some 5, some 6, some 7, none, some 0, some 4, some 2,
  some 2, none, some 7, none, some 0, none, some 3, none, some 5,
  ]

/-- The witness stalled state: the grid read by linear index `r * 9 + c`. -/
def stalledUniqueState : State (Fin 81) (Fin 9) :=
  fun i => stalledUniqueGrid.getD i.val none

/-- The grid of the unique solution of the stalled state: 81 `Fin 9` digits. -/
def stalledUniqueSolutionGrid : List (Fin 9) :=
  [
  7, 4, 6, 5, 8, 2, 1, 0, 3,
  3, 2, 1, 7, 6, 0, 4, 5, 8,
  5, 0, 8, 3, 1, 4, 7, 2, 6,
  4, 7, 2, 0, 5, 6, 8, 3, 1,
  6, 5, 3, 8, 4, 1, 2, 7, 0,
  8, 1, 0, 2, 3, 7, 5, 6, 4,
  0, 3, 4, 1, 2, 5, 6, 8, 7,
  1, 8, 5, 6, 7, 3, 0, 4, 2,
  2, 6, 7, 4, 0, 8, 3, 1, 5,
  ]

/-- The unique solution of the stalled state, read by linear index. -/
def stalledUniqueSolution : Solution (Fin 81) (Fin 9) :=
  fun i => stalledUniqueSolutionGrid.getD i.val 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The stalled state has 23 free cells. -/
theorem stalledUnique_empty_cells :
    (Finset.univ.filter (fun c : Fin 81 => stalledUniqueState c = none)).card = 23 := by
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- The candidate board of the stalled state has 48 candidates in total. -/
theorem stalledUnique_candidate_total :
    (∑ c : Fin 81,
      (Finset.univ.filter (fun v : Fin 9 => candB stalledUniqueState c v)).card) = 48 := by
  decide

/-- Boolean check: the image of the solution on scope `u` preserves
    the cardinality of the scope. -/
def stalledUniqueScopeDistinctB (u : Scope9) : Bool :=
  ((u.cells.image stalledUniqueSolution).card == u.cells.card)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
/-- The 27 scopes have an image of equal cardinality. -/
theorem stalledUnique_scope_distinct : ∀ u : Scope9, stalledUniqueScopeDistinctB u = true := by
  decide +revert

theorem stalledUnique_allDistinctOn_cells (u : Scope9) :
    AllDistinctOn stalledUniqueSolution u.cells := by
  have h := stalledUnique_scope_distinct u
  unfold stalledUniqueScopeDistinctB at h
  rw [beq_iff_eq] at h
  intro c c' hc hc' heq
  exact (Finset.card_image_iff.mp h) hc hc' heq

/-- The witness solution is a solution of the 27 concrete scopes of the 9×9. -/
theorem stalledUnique_solution_is_solution :
    IsSolution Certificate.sudokuScopes stalledUniqueSolution := by
  intro s hs
  rw [Scope9.mem_sudokuScopes_iff] at hs
  rcases hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
  · exact stalledUnique_allDistinctOn_cells (.row r)
  · exact stalledUnique_allDistinctOn_cells (.col k)
  · exact stalledUnique_allDistinctOn_cells (.blk b)

instance : Decidable (AgreesWith stalledUniqueSolution stalledUniqueState) := by
  unfold AgreesWith
  exact inferInstance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- The witness solution agrees with the stalled state. -/
theorem stalledUnique_solution_agrees :
    AgreesWith stalledUniqueSolution stalledUniqueState := by
  decide

/-- The witness solution is compatible with the stalled state. -/
theorem stalledUnique_solution_compatible :
    State.Compatible Certificate.sudokuScopes stalledUniqueState stalledUniqueSolution :=
  ⟨stalledUnique_solution_is_solution, stalledUnique_solution_agrees⟩

/-- The witness solution is compatible with the candidate board of the
    stalled state. -/
theorem stalledUnique_board_compatible :
    Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes stalledUniqueState) stalledUniqueSolution :=
  (compatible_candidateBoard_iff _ _ _).mpr stalledUnique_solution_compatible

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- Every free cell has at least two candidates. -/
theorem stalledUnique_free_cells_two_candidates :
    ∀ c : Fin 81, stalledUniqueState c = none →
      ∃ v w : Fin 9, v ≠ w ∧ candB stalledUniqueState c v = true ∧
        candB stalledUniqueState c w = true := by
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- **Computational kernel.** No free cell has a unique candidate: the
    premise of the naked single (`∀ w, Candidate c w ↔ w = v`) is false everywhere. -/
theorem stalledUnique_no_naked_single_cand :
    ∀ c : Fin 81, ∀ v : Fin 9, stalledUniqueState c = none →
      ¬ (∀ w : Fin 9, candB stalledUniqueState c w = true ↔ w = v) := by
  decide

/-- **The naked single cannot apply**: the premise of
    `naked_single_justified` is unsatisfiable on the stalled state. -/
theorem stalledUnique_no_naked_single (c : Fin 81) (v : Fin 9)
    (hfree : stalledUniqueState c = none)
    (hsing : ∀ w : Fin 9,
      State.Candidate Certificate.sudokuScopes stalledUniqueState c w ↔ w = v) : False := by
  refine stalledUnique_no_naked_single_cand c v hfree ?_
  intro w
  rw [candB_iff]
  exact hsing w

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
/-- **Computational kernel.** In each scope, every candidate value of a
    free cell has a second candidate place in the same scope: the uniqueness
    premise of the hidden single is false everywhere. -/
theorem stalledUnique_no_hidden_single_cand :
    ∀ u : Scope9, ∀ c ∈ u.cells, ∀ v : Fin 9,
      stalledUniqueState c = none → candB stalledUniqueState c v = true →
      ∃ c' ∈ u.cells, c' ≠ c ∧ candB stalledUniqueState c' v = true := by
  decide +revert

/-- **The hidden single cannot apply**: the premises of
    `hidden_single_justified` are unsatisfiable on the stalled state. -/
theorem stalledUnique_no_hidden_single (s : Finset (Fin 81)) (c : Fin 81) (v : Fin 9)
    (hs : s ∈ Certificate.sudokuScopes) (hfree : stalledUniqueState c = none)
    (hcand : State.Candidate Certificate.sudokuScopes stalledUniqueState c v)
    (hcard : s.card = Fintype.card (Fin 9)) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c →
      ¬ State.Candidate Certificate.sudokuScopes stalledUniqueState c' v) : False := by
  rw [Scope9.mem_sudokuScopes_iff] at hs
  rcases hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
      stalledUnique_no_hidden_single_cand (.row r) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
    exact huniq c' hc's hc'ne ((candB_iff _ _ _).mp hcand')
  · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
      stalledUnique_no_hidden_single_cand (.col k) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
    exact huniq c' hc's hc'ne ((candB_iff _ _ _).mp hcand')
  · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
      stalledUnique_no_hidden_single_cand (.blk b) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
    exact huniq c' hc's hc'ne ((candB_iff _ _ _).mp hcand')

/-- No elimination of the value carried by the witness solution is
    justified: the witness solution carries it. -/
theorem stalledUnique_no_elim (c : Fin 81) (v : Fin 9)
    (h : stalledUniqueSolution c = v) :
    ¬ Justified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes stalledUniqueState) (Effect.elim c v) := by
  intro hjust
  cases hjust with
  | elim hf => exact hf stalledUniqueSolution stalledUnique_board_compatible h

/-- **The conclusion of T7 step 2.** The stalled state keeps a
    compatible solution, and the two singles of the lake cannot reduce it:
    neither the naked-single premise nor the hidden-single premise holds
    anywhere. -/
theorem stalledUnique_singles_stop :
    (∃ σ, Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes stalledUniqueState) σ) ∧
    (∀ c v, stalledUniqueState c = none →
      ¬ (∀ w : Fin 9,
        State.Candidate Certificate.sudokuScopes stalledUniqueState c w ↔ w = v)) ∧
    (∀ s ∈ Certificate.sudokuScopes, ∀ c ∈ s, ∀ v : Fin 9,
      stalledUniqueState c = none →
      State.Candidate Certificate.sudokuScopes stalledUniqueState c v →
      ∃ c' ∈ s, c' ≠ c ∧
        State.Candidate Certificate.sudokuScopes stalledUniqueState c' v) := by
  refine ⟨⟨stalledUniqueSolution, stalledUnique_board_compatible⟩, ?_, ?_⟩
  · intro c v hfree hsing
    exact stalledUnique_no_naked_single c v hfree hsing
  · intro s hs c hcmem v hfree hcand
    rw [Scope9.mem_sudokuScopes_iff] at hs
    rcases hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
        stalledUnique_no_hidden_single_cand (.row r) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
      exact ⟨c', hc's, hc'ne, (candB_iff _ _ _).mp hcand'⟩
    · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
        stalledUnique_no_hidden_single_cand (.col k) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
      exact ⟨c', hc's, hc'ne, (candB_iff _ _ _).mp hcand'⟩
    · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
        stalledUnique_no_hidden_single_cand (.blk b) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
      exact ⟨c', hc's, hc'ne, (candB_iff _ _ _).mp hcand'⟩

/-- Subsets (as lists) of a list. -/
def subsetsList {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: t =>
      let r := subsetsList t
      r ++ r.map (a :: ·)

/-- Cells of a `Scope9` scope, as a computable list. -/
def scopeCellsL : Scope9 → List (Fin 81)
  | .row r => (List.finRange 9).map fun k => ⟨r.val * 9 + k.val, by
      have hr := r.isLt; have hk := k.isLt; omega⟩
  | .col k => (List.finRange 9).map fun r => ⟨r.val * 9 + k.val, by
      have hr := r.isLt; have hk := k.isLt; omega⟩
  | .blk b => ((List.finRange 3).flatMap fun i => (List.finRange 3).map fun j =>
      ⟨(b.val / 3 * 3 + i.val) * 9 + (b.val % 3 * 3 + j.val), by
        have hb := b.isLt; have hi := i.isLt; have hj := j.isLt; omega⟩)

def freeCellsL (u : Scope9) : List (Fin 81) :=
  (scopeCellsL u).filter fun c => stalledUniqueState c == none

/-- Computable premises of a `NakedCombo` on lists, cardinality first
    to short-circuit the enumeration. -/
def nakedComboL (cells : List (Fin 81)) (vals : List (Fin 9)) : Bool :=
  (cells.length == vals.length)
  && (cells.all fun c => (List.finRange 9).all fun v =>
        !(candB stalledUniqueState c v) || vals.contains v)
  && (vals.all fun v => cells.any fun c => candB stalledUniqueState c v)

/-- No value of the set is a candidate of a scope cell outside the
    subset. -/
def nakedNonproductiveL (u : Scope9) (cells : List (Fin 81)) (vals : List (Fin 9)) : Bool :=
  (scopeCellsL u).all fun c' =>
    cells.contains c' || (vals.all fun v => !(candB stalledUniqueState c' v))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- **Computational kernel (`List` version).** Over the 27 scopes, every
    subset of free cells whose computable `NakedCombo` premises hold is
    non-productive. -/
theorem stalledUnique_naked_combo_nonproductive_kernel_list :
    ∀ u : Scope9,
      (subsetsList (freeCellsL u)).all fun cells =>
        (subsetsList (List.finRange 9)).all fun vals =>
          !nakedComboL cells vals || nakedNonproductiveL u cells vals := by
  decide +revert

/-- `scopeCellsL` enumerates exactly `Scope9.cells`. -/
theorem mem_scopeCellsL (u : Scope9) (c : Fin 81) :
    c ∈ scopeCellsL u ↔ c ∈ u.cells := by
  cases u with
  | row r =>
      rw [Scope9.cells, mem_rowCells_iff]
      constructor
      · intro hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange] at hc
        obtain ⟨k, _, rfl⟩ := hc
        apply Fin.ext
        simp only [rowOf]
        omega
      · intro hc
        have h : rowOf c = r := hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange]
        refine ⟨⟨c.val % 9, by omega⟩, by simp, ?_⟩
        apply Fin.ext
        simp only [rowOf] at h
        have hdiv : c.val / 9 = r.val := by
          have := congrArg Fin.val h
          simpa using this
        show r.val * 9 + c.val % 9 = c.val
        omega
  | col k =>
      rw [Scope9.cells, mem_colCells_iff]
      constructor
      · intro hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange] at hc
        obtain ⟨r, _, rfl⟩ := hc
        apply Fin.ext
        simp only [colOf]
        omega
      · intro hc
        have h : colOf c = k := hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange]
        refine ⟨⟨c.val / 9, by omega⟩, by simp, ?_⟩
        apply Fin.ext
        simp only [colOf] at h
        have hmod : c.val % 9 = k.val := by
          have := congrArg Fin.val h
          simpa using this
        show c.val / 9 * 9 + k.val = c.val
        omega
  | blk b =>
      rw [Scope9.cells, mem_blocCells_iff]
      constructor
      · intro hc
        simp only [scopeCellsL, List.mem_flatMap, List.mem_map, List.mem_finRange] at hc
        obtain ⟨i, _, j, _, rfl⟩ := hc
        apply Fin.ext
        simp only [blockOf]
        have hb := b.isLt; have hi := i.isLt; have hj := j.isLt
        omega
      · intro hc
        have h : blockOf c = b := hc
        simp only [scopeCellsL, List.mem_flatMap, List.mem_map, List.mem_finRange]
        refine ⟨⟨(c.val / 9) % 3, by omega⟩, by simp, ⟨c.val % 9 % 3, by omega⟩, by simp, ?_⟩
        apply Fin.ext
        simp only [blockOf] at h
        have hdiv : c.val / 9 / 3 * 3 + c.val % 9 / 3 = b.val := by
          have := congrArg Fin.val h
          simpa using this
        show (b.val / 3 * 3 + (c.val / 9) % 3) * 9 + (b.val % 3 * 3 + c.val % 9 % 3) = c.val
        have hb := b.isLt
        omega

/-- Every sublist appears in the enumeration of sublists. -/
theorem mem_subsetsList {α : Type*} {xs l : List α} (h : l.Sublist xs) :
    l ∈ subsetsList xs := by
  induction h with
  | slnil => simp [subsetsList]
  | cons a _ ih => simp only [subsetsList, List.mem_append]; exact Or.inl ih
  | cons_cons a _ ih =>
      simp only [subsetsList, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem scopeCellsL_nodup (u : Scope9) : (scopeCellsL u).Nodup := by
  decide +revert

/-- On this state, a naked set removes no candidate outside its cells.
    The bridge represents its cells and values by filtered sublists. -/
theorem stalledUnique_no_productive_naked_combo (u : Scope9) {n : ℕ}
    (K : NakedCombo Certificate.sudokuScopes stalledUniqueState u.cells n)
    (c' : Fin 81) (v : Fin 9) (hc' : c' ∈ u.cells) (hnot : c' ∉ K.cells)
    (hv : v ∈ K.vals) :
    ¬ State.Candidate Certificate.sudokuScopes stalledUniqueState c' v := by
  let cs := (freeCellsL u).filter fun c => c ∈ K.cells
  let vs := (List.finRange 9).filter fun v => v ∈ K.vals
  have hcs (c : Fin 81) : c ∈ cs ↔ c ∈ K.cells := by
    simp only [cs, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hc
      refine ⟨?_, hc⟩
      simp only [freeCellsL, List.mem_filter, beq_iff_eq]
      exact ⟨(mem_scopeCellsL u c).mpr (K.cells_mem c hc), K.cells_free c hc⟩
  have hvs (v : Fin 9) : v ∈ vs ↔ v ∈ K.vals := by
    simp [vs]
  have hcs_set : cs.toFinset = K.cells := by
    ext c
    simp [hcs]
  have hvs_set : vs.toFinset = K.vals := by
    ext v
    simp [hvs]
  have hcs_nd : cs.Nodup := by
    exact (List.filter_sublist.trans List.filter_sublist).nodup (scopeCellsL_nodup u)
  have hvs_nd : vs.Nodup := (List.filter_sublist).nodup (List.nodup_finRange 9)
  have hlen : cs.length = vs.length := by
    rw [← List.toFinset_card_of_nodup hcs_nd, ← List.toFinset_card_of_nodup hvs_nd,
      hcs_set, hvs_set, K.cells_card, K.vals_card]
  have hk : nakedComboL cs vs = true := by
    simp only [nakedComboL, Bool.and_eq_true, beq_iff_eq, hlen, true_and]
    constructor
    · apply List.all_eq_true.mpr
      intro c hc
      apply List.all_eq_true.mpr
      intro w hw
      by_cases hwc : candB stalledUniqueState c w = true
      · have hm := K.vals_sub c ((hcs c).mp hc) w ((candB_iff _ _ _).mp hwc)
        simp [hwc, (hvs w).mpr hm]
      · cases hb : candB stalledUniqueState c w <;> simp_all
    · apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨c, hc, hcan⟩ := K.vals_cover w ((hvs w).mp hw)
      exact List.any_eq_true.mpr ⟨c, (hcs c).mpr hc, (candB_iff _ _ _).mpr hcan⟩
  have hcsmem : cs ∈ subsetsList (freeCellsL u) := mem_subsetsList List.filter_sublist
  have hvsmem : vs ∈ subsetsList (List.finRange 9) := mem_subsetsList List.filter_sublist
  have hkernel := stalledUnique_naked_combo_nonproductive_kernel_list u
  have hkernel := (List.all_eq_true.mp hkernel) cs hcsmem
  have hkernel := (List.all_eq_true.mp hkernel) vs hvsmem
  have hn : nakedNonproductiveL u cs vs = true := by simpa [hk] using hkernel
  have hn := (List.all_eq_true.mp hn) c' ((mem_scopeCellsL u c').mpr hc')
  have hnotcs : c' ∉ cs := fun h => hnot ((hcs c').mp h)
  have hvals : (vs.all fun w => !(candB stalledUniqueState c' w)) = true := by
    simpa [nakedNonproductiveL, List.contains_iff_mem, hnotcs] using hn
  have hfalse := (List.all_eq_true.mp hvals) v ((hvs v).mpr hv)
  intro hcand
  have ht := (candB_iff _ _ _).mpr hcand
  simp [ht] at hfalse

end Sudoku_en
