import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Certificate_en
import Sudoku.TraceCheck_en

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

The computational facts go through `candB` (`Sudoku.TraceCheck`), proved
equivalent to `State.Candidate` (`candB_iff`); the exported statements are
written with `State.Candidate`, as are the rules' premises.

## Frontier — assumed, not disguised

1. **Uniqueness is not proved in Lean.** The witness solution is verified
   compatible; that every compatible solution equals it requires counting
   solutions over 23 free cells, which needs a formal search engine (named
   follow-up). The Python organ `scripts/stalled_unique_witness.py` certifies
   it by a count bounded at 2.
2. **The six other families** (naked and hidden sets, locked candidates,
   fish, wings) are not refuted here: their premises enumerate subsets of
   scopes. The named follow-up is to decide them by scope, as above.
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

end Sudoku_en
