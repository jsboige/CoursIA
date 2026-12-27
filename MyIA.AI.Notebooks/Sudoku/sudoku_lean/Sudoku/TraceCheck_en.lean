import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Certificate_en
import Sudoku.Singles_en
import Sudoku.NakedSets_en
import Sudoku.HiddenSets_en
import Sudoku.LockedCandidates_en
import Sudoku.Fish_en
import Sudoku.Wings_en

/-!
# Sudoku.TraceCheck — computable checker of a step's premises, replay of a trace

T6 of #29197 (part 4 of EPIC #26242). The bridge from the trace to the proof: the
Python solver (`inference_trace.py`) produces a trace of named steps, T3
(`Sudoku.Step`) stated the `Justified`/`TraceJustified` framework, T4
(`Sudoku.Singles`) and T5 (`Sudoku.NakedSets`, `Sudoku.HiddenSets`,
`Sudoku.LockedCandidates`, `Sudoku.Fish`, `Sudoku.Wings`) proved the rules. What
was missing was the **computation**: a boolean predicate, executable by the kernel,
that accepts or rejects a step, then a whole trace.

## What the module provides

- `rowOf`, `colOf`, `Scope9`: the geometry of the 9×9 as indexed families (27 scopes:
  row, column, block); `Scope9.cells` goes back to `Certificate.rowCells` and its
  counterparts; `mem_rowCells_iff`, `mem_colCells_iff`, `mem_blocCells_iff` relate
  membership of the row, the column, the block — `blockOf` is connected for the first
  time (gap 6); `Scope9.mem_scopes`, `mem_sudokuScopes_iff`, `Scope9.cells_injective`:
  these scopes are exactly the 27 concrete scopes of `Certificate`, without duplicate;
- `isPeer9` / `isPeer9_iff` and `candB` / `candB_iff`: the computation of the pair and
  of the candidate **derived from the state** (`State.Candidate`), proved equal to the
  abstract predicate;
- `StepCert`: the certificate of a step for the fifteen rules proved in the lake — each
  constructor carries the computable premises of its rule; `StepCert.effect` (the
  effect on the board) and `StepCert.next` (the state after the step);
- `checkStep`: the boolean predicate of the premises of a step; `checkStep_sound`: its
  acceptance **proves** `Justified` on the `candidateBoard` board;
- `checkTrace` / `runTrace`: the replay of a list of certificates from a state;
  `checkTrace_traceJustified`, `checkTrace_equiv_applyAll`, `checkTrace_preserves`: an
  accepted trace is `TraceJustified` and preserves exactly the compatible solutions;
- witnesses **decided by the kernel** (`by decide`, never `#eval` — gap 5): the real
  trace `trace_corpus_acceptee` (52 steps on line 19 of `Puzzles/Sudoku_Easy51.txt`,
  35 naked singles and 17 hidden singles on row, column and block), the completeness of
  the replayed grid `trace_corpus_complete`, and two rejections: `trace_faussee_valeur`
  (last placement at a wrong value) and `trace_faussee_portee` (hidden single with the
  wrong cell in the block).

## Trust boundary

Verified by the kernel (`decide`, no `native_decide`): the premises of the **fifteen**
rules that the lake proves — `naked_single`, `hidden_single`, `naked_pair`/`triple`/`quad`
(`StepCert.nakedCombo`), `hidden_pair`/`triple`/`quad` (`StepCert.hiddenCombo`),
`pointing_pair`/`locked_claiming` (`StepCert.locked`), `x_wing`/`swordfish`/`jellyfish`
(`StepCert.fish`), `xy_wing`, `xyz_wing` — read on the candidates derived from the state
(`candB`), step by step.

Not verified, named:

1. **The working grid of the Python solver.** `inference_trace.py` shrinks a set of
   candidates along the eliminations; the checker recomputes the candidates from the
   state alone. Measure (corpus sweep, generator outside the repository): the 51 grids
   of Easy51 are solved by the fifteen rules, 10 of their traces mix singles and
   elimination rules, and their 557 `naked_single`/`hidden_single` steps count 39 steps
   (31 and 8) that depend on earlier eliminations and are rejected by `candB`. The
   replay therefore accepts the traces **without elimination**; the replay of mixed
   traces requires premises stated on an arbitrary board (`Board.cands`), a
   generalization named as a follow-up of #29197.
2. **The rules outside the fifteen proved in the lake**: `unique_rectangle` /
   `hidden_rectangle` (uniqueness premise, not computable), the five chain rules
   (`skyscraper`, `two_string_kite`, `x_chain`, `remote_pairs`, `simple_coloring`,
   inductive premises), and the eight rules without a Lean proof (`finned_x_wing`,
   `finned_swordfish`, `empty_rectangle`, `avoidable_rectangle`, `bug_plus_one`,
   `xor_coloring`, `xy_chain`, `w_wing`).
3. **The transcription**: the grid and the trace of the witness are literals of the
   module; that the grid is line 19 of `Sudoku_Easy51.txt` and the trace the solver's
   is established by the generator (outside the repository), not proved.
4. **The count of the measure** of point 1 is a Python observation, not a theorem.

The twin `TraceCheck_en.lean` carries the same code, documented in English.
-/

namespace Sudoku_en

/-! ## Computable geometry of the 9×9 -/

/-- The row of a cell `c`: for `c.val = r * 9 + k`, returns `r`. -/
def rowOf (c : Fin 81) : Fin 9 := ⟨c.val / 9, by have := c.isLt; omega⟩

/-- The column of a cell `c`: for `c.val = r * 9 + k`, returns `k`. -/
def colOf (c : Fin 81) : Fin 9 := ⟨c.val % 9, by have := c.isLt; omega⟩

/-- The 27 scopes of the 9×9, indexed by family (row, column, block) and rank. -/
inductive Scope9 where
  /-- The row of rank `r`. -/
  | row (r : Fin 9)
  /-- The column of rank `k`. -/
  | col (k : Fin 9)
  /-- The 3×3 block of rank `b`. -/
  | blk (b : Fin 9)
  deriving DecidableEq, Fintype

namespace Scope9

/-- The cells of a scope: `Certificate.rowCells`, `colCells`, `blocCells`. -/
def cells : Scope9 → Finset (Fin 81)
  | .row r => Certificate.rowCells r
  | .col k => Certificate.colCells k
  | .blk b => Certificate.blocCells b

/-- Each indexed scope is a concrete scope: `Scope9.cells` lands in the
    27 scopes of `Certificate.sudokuScopes`. -/
theorem mem_scopes (u : Scope9) : u.cells ∈ Certificate.sudokuScopes := by
  cases u with
  | row r =>
      change Certificate.rowCells r ∈ Certificate.sudokuScopes
      rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))))
  | col k =>
      change Certificate.colCells k ∈ Certificate.sudokuScopes
      rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
  | blk b =>
      change Certificate.blocCells b ∈ Certificate.sudokuScopes
      rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))

/-- The concrete scopes are exactly the cells of the 27 indexed scopes. -/
theorem mem_sudokuScopes_iff (s : Finset (Fin 81)) :
    s ∈ Certificate.sudokuScopes ↔
      (∃ r, s = Certificate.rowCells r) ∨ (∃ k, s = Certificate.colCells k) ∨
        ∃ b, s = Certificate.blocCells b := by
  rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
  constructor
  · intro h
    -- The scope list is `(rows ++ columns) ++ blocks`: two nested splits.
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨r, -, hrfl⟩ := List.mem_map.mp h
        exact Or.inl ⟨r, hrfl.symm⟩
      · obtain ⟨k, -, hfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inl ⟨k, hfl.symm⟩)
    · obtain ⟨b, -, hfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inr ⟨b, hfl.symm⟩)
  · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩)
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))

set_option maxHeartbeats 1000000 in
/-- Two distinct indexed scopes have distinct sets of cells: `cells`
    is injective on `Scope9`. The 27 × 27 pairs are decided by the kernel. -/
theorem cells_injective (a b : Scope9) (h : a.cells = b.cells) : a = b := by
  decide +revert

end Scope9

set_option maxHeartbeats 1000000 in
/-- Membership of row `r`: exactly "the row of `c` is `r`". The 9 × 81
    pairs are decided by the kernel. -/
theorem mem_rowCells_iff (r : Fin 9) (c : Fin 81) :
    c ∈ Certificate.rowCells r ↔ rowOf c = r := by
  decide +revert

set_option maxHeartbeats 1000000 in
/-- Membership of column `k`: exactly "the column of `c` is `k`". -/
theorem mem_colCells_iff (k : Fin 9) (c : Fin 81) :
    c ∈ Certificate.colCells k ↔ colOf c = k := by
  decide +revert

set_option maxHeartbeats 1000000 in
/-- Membership of block `b`: exactly "`blockOf c = b`". This is the missing link
    between the block geometry of `Certificate` (`blockOf`) and the scopes it uses
    (gap 6 of #29197). -/
theorem mem_blocCells_iff (b : Fin 9) (c : Fin 81) :
    c ∈ Certificate.blocCells b ↔ blockOf c = b := by
  decide +revert

/-! ## Computable pair and candidate, derived from the state -/

/-- `isPeer9 c c'`: two distinct cells of the same row, of the same column or
    of the same block. Computable on `Fin 81`, without going through the scopes. -/
def isPeer9 (c c' : Fin 81) : Bool :=
  (c != c') && ((rowOf c == rowOf c') || (colOf c == colOf c') || (blockOf c == blockOf c'))

/-- `isPeer9` is exactly `IsPeer` on the 27 concrete scopes. -/
theorem isPeer9_iff (c c' : Fin 81) :
    isPeer9 c c' = true ↔ IsPeer Certificate.sudokuScopes c c' := by
  simp only [isPeer9, IsPeer, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    or_assoc]
  constructor
  · rintro ⟨hne, hrow | hcol | hblk⟩
    · exact ⟨hne, Certificate.rowCells (rowOf c'), Scope9.mem_scopes (.row _),
        (mem_rowCells_iff _ _).mpr hrow, (mem_rowCells_iff _ _).mpr rfl⟩
    · exact ⟨hne, Certificate.colCells (colOf c'), Scope9.mem_scopes (.col _),
        (mem_colCells_iff _ _).mpr hcol, (mem_colCells_iff _ _).mpr rfl⟩
    · exact ⟨hne, Certificate.blocCells (blockOf c'), Scope9.mem_scopes (.blk _),
        (mem_blocCells_iff _ _).mpr hblk, (mem_blocCells_iff _ _).mpr rfl⟩
  · rintro ⟨hne, ⟨s, hs, hcs, hc's⟩⟩
    refine ⟨hne, ?_⟩
    rcases Scope9.mem_sudokuScopes_iff s |>.mp hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (((mem_rowCells_iff r c).mp hcs).trans ((mem_rowCells_iff r c').mp hc's).symm)
    · exact Or.inr (Or.inl (((mem_colCells_iff k c).mp hcs).trans
        ((mem_colCells_iff k c').mp hc's).symm))
    · exact Or.inr (Or.inr (((mem_blocCells_iff b c).mp hcs).trans
        ((mem_blocCells_iff b c').mp hc's).symm))

/-- `candB st c v`: the value `v` is a candidate of the cell `c` **derived from the
    state** — the cell is empty and none of its 20 peers is fixed to `v`. This is the
    computation of `State.Candidate`, enumerating `List.finRange 81` (computable). -/
def candB (st : State (Fin 81) (Fin 9)) (c : Fin 81) (v : Fin 9) : Bool :=
  (st c == none) && (List.finRange 81).all fun c' => !isPeer9 c c' || (st c' != some v)

/-- `candB` is exactly `State.Candidate` on the 27 concrete scopes. -/
theorem candB_iff (st : State (Fin 81) (Fin 9)) (c : Fin 81) (v : Fin 9) :
    candB st c v = true ↔ State.Candidate Certificate.sudokuScopes st c v := by
  unfold candB State.Candidate
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hfree, hall⟩
    refine ⟨hfree, ?_⟩
    intro c' hpeer
    have h := hall c' (List.mem_finRange c')
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h
    rcases h with h | h
    · rw [(isPeer9_iff c c').mpr hpeer] at h
      exact Bool.noConfusion h
    · exact h
  · rintro ⟨hfree, hpeer⟩
    refine ⟨hfree, ?_⟩
    intro c' _
    by_cases hp : IsPeer Certificate.sudokuScopes c c'
    · simp only [(isPeer9_iff c c').mpr hp, Bool.not_true, Bool.false_or, bne_iff_ne]
      exact hpeer c' hp
    · have hb : isPeer9 c c' = false := by
        cases h : isPeer9 c c' with
        | true => exact absurd ((isPeer9_iff c c').mp h) hp
        | false => rfl
      simp only [hb, Bool.not_false, Bool.true_or]

/-! ## The certificate of a step -/

/-- The computable certificate of a step, for the fifteen rules that the lake proves.
    Each constructor carries the computable premises of its rule:

    - `nakedSingle c v`: `c` is empty and its only candidate is `v`;
    - `hiddenSingle u c v`: in scope `u`, `v` is a candidate only in `c`, which is free;
    - `nakedCombo u cells vals c' v`: `cells` (free, in `u`) has `vals` as union of
      candidates (same cardinal); `c'`, another cell of `u`, eliminates `v ∈ vals`;
    - `hiddenCombo u cells vals c w`: the candidates of `vals` in `u` are confined to
      `cells` (same cardinal, free), each present; `c ∈ cells` eliminates `w ∉ vals`;
    - `locked a u v c'`: in `a`, the candidate positions of `v` are nonempty and all
      in `u`; `c' ∈ u` outside these positions eliminates `v`;
    - `fish bases covers v u c'`: `bases` disjoint, as many `covers`, positions
      confined to `covers`, one per base; `c' ∈ u ∈ covers`, outside a position,
      eliminates `v`;
    - `xyWing pivot wing₁ wing₂ t x y z` / `xyzWing …`: the wing pattern (pivot peer of
      the wings, `t` peer of the wings — and of the pivot for XYZ) eliminates `z` in `t`. -/
inductive StepCert where
  | nakedSingle (c : Fin 81) (v : Fin 9)
  | hiddenSingle (u : Scope9) (c : Fin 81) (v : Fin 9)
  | nakedCombo (u : Scope9) (cells : Finset (Fin 81)) (vals : Finset (Fin 9))
      (c' : Fin 81) (v : Fin 9)
  | hiddenCombo (u : Scope9) (cells : Finset (Fin 81)) (vals : Finset (Fin 9))
      (c : Fin 81) (w : Fin 9)
  | locked (a u : Scope9) (v : Fin 9) (c' : Fin 81)
  | fish (bases covers : Finset Scope9) (v : Fin 9) (u : Scope9) (c' : Fin 81)
  | xyWing (pivot wing₁ wing₂ t : Fin 81) (x y z : Fin 9)
  | xyzWing (pivot wing₁ wing₂ t : Fin 81) (x y z : Fin 9)

/-- The effect of the step on the board: a placement for the singles, an elimination
    for all the other rules. -/
def StepCert.effect : StepCert → Effect (Fin 81) (Fin 9)
  | .nakedSingle c v => .place c v
  | .hiddenSingle _ c v => .place c v
  | .nakedCombo _ _ _ c' v => .elim c' v
  | .hiddenCombo _ _ _ c w => .elim c w
  | .locked _ _ v c' => .elim c' v
  | .fish _ _ v _ c' => .elim c' v
  | .xyWing _ _ _ t _ _ z => .elim t z
  | .xyzWing _ _ _ t _ _ z => .elim t z

/-- The state after the step: `setCell` for a placement, the state unchanged for an
    elimination (the candidates are recomputed from the state by `candB`). -/
def StepCert.next : StepCert → State (Fin 81) (Fin 9) → State (Fin 81) (Fin 9)
  | .nakedSingle c v, st => setCell st c v
  | .hiddenSingle _ c v, st => setCell st c v
  | _, st => st

/-- For a placement, the next state is `setCell`. -/
theorem StepCert.next_of_place (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81}
    {v : Fin 9} (he : s.effect = Effect.place c v) : s.next st = setCell st c v := by
  cases s with
  | nakedSingle c' v' =>
      cases he
      rfl
  | hiddenSingle u c' v' =>
      cases he
      rfl
  | _ => simp [StepCert.effect] at he

/-- For an elimination, the next state is the state itself. -/
theorem StepCert.next_of_elim (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81}
    {v : Fin 9} (he : s.effect = Effect.elim c v) : s.next st = st := by
  cases s <;> simp [StepCert.effect] at he <;> rfl

/-! ## The checker of a step -/

/-- Naked single: `c` is empty and its only candidate is `v`. -/
def checkNakedSingle (st : State (Fin 81) (Fin 9)) (c : Fin 81) (v : Fin 9) : Bool :=
  decide (st c = none ∧ ∀ w : Fin 9, candB st c w = true ↔ w = v)

/-- Hidden single: in scope `u`, `v` is a candidate only in `c`, which is free. -/
def checkHiddenSingle (st : State (Fin 81) (Fin 9)) (u : Scope9) (c : Fin 81) (v : Fin 9) : Bool :=
  decide (st c = none ∧ c ∈ u.cells ∧ candB st c v = true ∧
    ∀ c' ∈ u.cells, c' ≠ c → candB st c' v = false)

/-- Naked set: `cells` (free, in `u`) has `vals` as union of candidates, same
    cardinal; `c'`, another cell of `u`, eliminates `v ∈ vals`. -/
def checkNakedCombo (st : State (Fin 81) (Fin 9)) (u : Scope9) (cells : Finset (Fin 81))
    (vals : Finset (Fin 9)) (c' : Fin 81) (v : Fin 9) : Bool :=
  decide ((∀ c ∈ cells, c ∈ u.cells) ∧ (∀ c ∈ cells, st c = none) ∧
    (∀ c ∈ cells, ∀ w : Fin 9, candB st c w = true → w ∈ vals) ∧
    (∀ w ∈ vals, ∃ c ∈ cells, candB st c w = true) ∧ cells.card = vals.card ∧
    c' ∈ u.cells ∧ c' ∉ cells ∧ v ∈ vals ∧ candB st c' v = true)

/-- Hidden set: the candidates of `vals` in `u` are confined to `cells` (free, same
    cardinal), each value is a candidate there; `c ∈ cells` eliminates `w ∉ vals`. -/
def checkHiddenCombo (st : State (Fin 81) (Fin 9)) (u : Scope9) (cells : Finset (Fin 81))
    (vals : Finset (Fin 9)) (c : Fin 81) (w : Fin 9) : Bool :=
  decide ((∀ x ∈ cells, x ∈ u.cells ∧ st x = none) ∧
    (∀ v ∈ vals, ∀ x ∈ u.cells, candB st x v = true → x ∈ cells) ∧
    (∀ v ∈ vals, ∃ x ∈ cells, candB st x v = true) ∧ cells.card = vals.card ∧
    c ∈ cells ∧ w ∉ vals ∧ candB st c w = true)

/-- The candidate positions of `v` in scope `a`, derived from the state. -/
def lockedSpots (st : State (Fin 81) (Fin 9)) (a : Scope9) (v : Fin 9) : Finset (Fin 81) :=
  a.cells.filter fun c => candB st c v = true

/-- Locked candidates: the positions of `v` in `a` are nonempty and all in `u`;
    `c' ∈ u` outside these positions eliminates `v`. -/
def checkLocked (st : State (Fin 81) (Fin 9)) (a u : Scope9) (v : Fin 9) (c' : Fin 81) : Bool :=
  decide ((∀ c ∈ lockedSpots st a v, c ∈ u.cells) ∧
    (∃ c ∈ a.cells, candB st c v = true) ∧ c' ∈ u.cells ∧ c' ∉ lockedSpots st a v ∧
    candB st c' v = true)

/-- Fish: `bases` disjoint, as many `covers`, candidate positions of `v` confined to
    `covers` and one per base; `c' ∈ u ∈ covers`, outside a position, eliminates `v`.

    One `decide` per premise: instance synthesis of the conjunction "disjoint bases
    and confined positions" fails, each premise taken apart is decided. -/
def checkFish (st : State (Fin 81) (Fin 9)) (bases covers : Finset Scope9) (v : Fin 9)
    (u : Scope9) (c' : Fin 81) : Bool :=
  decide (∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → ∀ c ∈ a.cells, c ∉ b.cells) &&
    decide (bases.card = covers.card) &&
    decide (∀ a ∈ bases, ∀ c ∈ a.cells, candB st c v = true → ∃ w ∈ covers, c ∈ w.cells) &&
    decide (∀ a ∈ bases, ∃ c ∈ a.cells, candB st c v = true) &&
    decide (u ∈ covers) && decide (c' ∈ u.cells) &&
    decide (¬ (∃ a ∈ bases, c' ∈ a.cells ∧ candB st c' v = true)) && candB st c' v

/-- XY-Wing: pivot peer of both wings, `t` peer of both wings; the pivot carries `x`
    or `y`, the first wing `x` or `z`, the second wing `y` or `z`; `t` eliminates `z`. -/
def checkXYWing (st : State (Fin 81) (Fin 9)) (pivot wing₁ wing₂ t : Fin 81)
    (x y z : Fin 9) : Bool :=
  decide (isPeer9 pivot wing₁ = true ∧ isPeer9 pivot wing₂ = true ∧
    isPeer9 wing₁ t = true ∧ isPeer9 wing₂ t = true ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    candB st pivot x = true ∧ (∀ w : Fin 9, candB st pivot w = true → w = x ∨ w = y) ∧
    candB st wing₁ x = true ∧ (∀ w : Fin 9, candB st wing₁ w = true → w = x ∨ w = z) ∧
    candB st wing₂ y = true ∧ (∀ w : Fin 9, candB st wing₂ w = true → w = y ∨ w = z) ∧
    candB st t z = true)

/-- XYZ-Wing: pivot with three values `{x, y, z}`, `t` peer of the pivot and of both
    wings; `t` eliminates `z`. -/
def checkXYZWing (st : State (Fin 81) (Fin 9)) (pivot wing₁ wing₂ t : Fin 81)
    (x y z : Fin 9) : Bool :=
  decide (isPeer9 pivot wing₁ = true ∧ isPeer9 pivot wing₂ = true ∧
    isPeer9 wing₁ t = true ∧ isPeer9 wing₂ t = true ∧ isPeer9 pivot t = true ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    candB st pivot x = true ∧
      (∀ w : Fin 9, candB st pivot w = true → w = x ∨ w = y ∨ w = z) ∧
    candB st wing₁ x = true ∧ (∀ w : Fin 9, candB st wing₁ w = true → w = x ∨ w = z) ∧
    candB st wing₂ y = true ∧ (∀ w : Fin 9, candB st wing₂ w = true → w = y ∨ w = z) ∧
    candB st t z = true)

/-- The boolean predicate of the premises of a step: one constructor, one check. -/
def checkStep (st : State (Fin 81) (Fin 9)) : StepCert → Bool
  | .nakedSingle c v => checkNakedSingle st c v
  | .hiddenSingle u c v => checkHiddenSingle st u c v
  | .nakedCombo u cells vals c' v => checkNakedCombo st u cells vals c' v
  | .hiddenCombo u cells vals c w => checkHiddenCombo st u cells vals c w
  | .locked a u v c' => checkLocked st a u v c'
  | .fish bases covers v u c' => checkFish st bases covers v u c'
  | .xyWing pivot wing₁ wing₂ t x y z => checkXYWing st pivot wing₁ wing₂ t x y z
  | .xyzWing pivot wing₁ wing₂ t x y z => checkXYZWing st pivot wing₁ wing₂ t x y z

/-! ## Soundness of the step checker -/

/-- **Soundness of each check.** If the boolean predicate accepts the step on state
    `st`, then the step is `Justified` (T3) on the board of the candidates derived from
    the state (`candidateBoard`), by the theorems of T4 and T5. -/
theorem checkStep_sound (st : State (Fin 81) (Fin 9)) (s : StepCert)
    (h : checkStep st s = true) :
    Justified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes st) s.effect := by
  cases s with
  | nakedSingle c v =>
      simp only [checkStep, checkNakedSingle, decide_eq_true_eq] at h
      obtain ⟨hfree, hsing⟩ := h
      refine naked_single_justified Certificate.sudokuScopes st c v hfree ?_
      intro w
      exact (candB_iff st c w).symm.trans (hsing w)
  | hiddenSingle u c v =>
      simp only [checkStep, checkHiddenSingle, decide_eq_true_eq] at h
      obtain ⟨hfree, hmem, hcand, huniq⟩ := h
      refine hidden_single_justified_nine st c v u.cells hfree ((candB_iff st c v).mp hcand)
        (Scope9.mem_scopes u) hmem ?_
      intro c' hc' hne hcand'
      have hfalse := huniq c' hc' hne
      rw [(candB_iff st c' v).mpr hcand'] at hfalse
      exact Bool.noConfusion hfalse
  | nakedCombo u cells vals c' v =>
      simp only [checkStep, checkNakedCombo, decide_eq_true_eq] at h
      obtain ⟨hmem, hfree, hsub, hcover, hcard, hc'u, hc'not, hv, -⟩ := h
      -- The combo is passed as a literal: its projections reduce, and the hypothesis
      -- "`c'` outside the cells" applies as is.
      refine naked_combo_elim_justified (s := u.cells) (n := cells.card)
        { cells := cells
          vals := vals
          cells_mem := hmem
          cells_free := hfree
          vals_sub := fun c hc w hw => hsub c hc w ((candB_iff st c w).mpr hw)
          vals_cover := fun w hw => by
            obtain ⟨c, hc, hcb⟩ := hcover w hw
            exact ⟨c, hc, (candB_iff st c w).mp hcb⟩
          cells_card := rfl
          vals_card := hcard.symm }
        (Scope9.mem_scopes u) c' v hc'u hc'not hv
  | hiddenCombo u cells vals c w =>
      simp only [checkStep, checkHiddenCombo, decide_eq_true_eq] at h
      obtain ⟨hcell, hconf, hcover, hcard, hc, hw, -⟩ := h
      refine hidden_combo_elim_justified_nine st (s := u.cells) (n := cells.card)
        { cells := cells
          vals := vals
          cells_mem := fun x hx => (hcell x hx).1
          cells_free := fun x hx => (hcell x hx).2
          confined := fun v hv x hx hcand => hconf v hv x hx ((candB_iff st x v).mpr hcand)
          vals_cover := fun v hv => by
            obtain ⟨x, hx, hxb⟩ := hcover v hv
            exact ⟨x, hx, (candB_iff st x v).mp hxb⟩
          cells_card := rfl
          vals_card := hcard.symm }
        (Scope9.mem_scopes u) c w hc hw
  | locked a u v c' =>
      simp only [checkStep, checkLocked, decide_eq_true_eq] at h
      obtain ⟨hconf, hne, hc'u, hc'not, -⟩ := h
      refine locked_elim_justified_nine st (a := a.cells) (u := u.cells) (v := v)
        { a_mem := Scope9.mem_scopes a
          u_mem := Scope9.mem_scopes u
          spots := lockedSpots st a v
          spots_mem := fun c hc => (Finset.mem_filter.mp hc).1
          spots_iff := fun c hc => by
            rw [lockedSpots, Finset.mem_filter]
            constructor
            · intro hcand
              exact (candB_iff st c v).mp hcand.2
            · intro hcand
              exact ⟨hc, (candB_iff st c v).mpr hcand⟩
          confined := hconf
          nonempty := by
            obtain ⟨c, hc, hcb⟩ := hne
            exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcb⟩⟩ }
        c' hc'u hc'not
  | fish bases covers v u c' =>
      simp only [checkStep, checkFish, decide_eq_true_eq, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hdisj, hcard⟩, hconf⟩, hne⟩, hu⟩, hc'u⟩, hnot⟩, -⟩ := h
      have hF : Fish Certificate.sudokuScopes st (bases.image Scope9.cells)
          (covers.image Scope9.cells) v :=
        { bases_mem := fun a ha => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            exact Scope9.mem_scopes a₀
          covers_mem := fun w hw => by
            obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
            exact Scope9.mem_scopes w₀
          bases_disjoint := fun a ha b hb hne' => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
            have hab : a₀ ≠ b₀ := fun hab => hne' (by rw [hab])
            exact Finset.disjoint_left.mpr (fun x hx hy => hdisj a₀ ha₀ b₀ hb₀ hab x hx hy)
          card_eq := by
            rw [Finset.card_image_of_injective _ (fun a b hab => Scope9.cells_injective a b hab),
              Finset.card_image_of_injective _ (fun a b hab => Scope9.cells_injective a b hab)]
            exact hcard
          confined := fun a ha c hc hcand => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨w, hw, hcw⟩ := hconf a₀ ha₀ c hc ((candB_iff st c v).mpr hcand)
            exact ⟨w.cells, Finset.mem_image.mpr ⟨w, hw, rfl⟩, hcw⟩
          nonempty := fun a ha => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨c, hc, hcb⟩ := hne a₀ ha₀
            exact ⟨c, hc, (candB_iff st c v).mp hcb⟩ }
      have hspot : ¬ Fish.IsSpot Certificate.sudokuScopes st (bases.image Scope9.cells) v c' := by
        rintro ⟨a, ha, hc'a, hcand⟩
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
        exact hnot ⟨a₀, ha₀, hc'a, (candB_iff st c' v).mpr hcand⟩
      exact fish_elim_justified_nine st hF c' (Finset.mem_image.mpr ⟨u, hu, rfl⟩) hc'u hspot
  | xyWing pivot wing₁ wing₂ t x y z =>
      simp only [checkStep, checkXYWing, decide_eq_true_eq] at h
      obtain ⟨h₁, h₂, h₃, h₄, hxy, hxz, hyz, hpx, hpiv, hw1x, hw1, hw2y, hw2, -⟩ := h
      have hW : XYWing Certificate.sudokuScopes st pivot wing₁ wing₂ x y z :=
        { pivot_peer_wing₁ := (isPeer9_iff _ _).mp h₁
          pivot_peer_wing₂ := (isPeer9_iff _ _).mp h₂
          values_distinct := ⟨hxy, hxz, hyz⟩
          pivot_vals := by
            intro σ hσ
            have hfree : st pivot = none := ((candB_iff st pivot x).mp hpx).1
            exact hpiv (σ pivot) ((candB_iff st pivot (σ pivot)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₁_vals := by
            intro σ hσ
            have hfree : st wing₁ = none := ((candB_iff st wing₁ x).mp hw1x).1
            exact hw1 (σ wing₁) ((candB_iff st wing₁ (σ wing₁)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₂_vals := by
            intro σ hσ
            have hfree : st wing₂ = none := ((candB_iff st wing₂ y).mp hw2y).1
            exact hw2 (σ wing₂) ((candB_iff st wing₂ (σ wing₂)).mpr
              (State.candidate_of_compatible hσ hfree)) }
      exact xy_wing_elim_justified hW t ((isPeer9_iff _ _).mp h₃) ((isPeer9_iff _ _).mp h₄)
  | xyzWing pivot wing₁ wing₂ t x y z =>
      simp only [checkStep, checkXYZWing, decide_eq_true_eq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, hxy, hxz, hyz, hpx, hpiv, hw1x, hw1, hw2y, hw2, -⟩ := h
      have hW : XYZWing Certificate.sudokuScopes st pivot wing₁ wing₂ x y z :=
        { pivot_peer_wing₁ := (isPeer9_iff _ _).mp h₁
          pivot_peer_wing₂ := (isPeer9_iff _ _).mp h₂
          values_distinct := ⟨hxy, hxz, hyz⟩
          pivot_vals := by
            intro σ hσ
            have hfree : st pivot = none := ((candB_iff st pivot x).mp hpx).1
            exact hpiv (σ pivot) ((candB_iff st pivot (σ pivot)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₁_vals := by
            intro σ hσ
            have hfree : st wing₁ = none := ((candB_iff st wing₁ x).mp hw1x).1
            exact hw1 (σ wing₁) ((candB_iff st wing₁ (σ wing₁)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₂_vals := by
            intro σ hσ
            have hfree : st wing₂ = none := ((candB_iff st wing₂ y).mp hw2y).1
            exact hw2 (σ wing₂) ((candB_iff st wing₂ (σ wing₂)).mpr
              (State.candidate_of_compatible hσ hfree)) }
      exact xyz_wing_elim_justified hW t ((isPeer9_iff _ _).mp h₅) ((isPeer9_iff _ _).mp h₃)
        ((isPeer9_iff _ _).mp h₄)

/-! ## Board equivalence: the bridge between `Effect.apply` and the replayed state -/

namespace Board

/-- Two boards are **equivalent** when they carry the same state and the same
    compatible solutions. The relation connects the board obtained by applying the
    effect of a step on `candidateBoard st` (which keeps its candidates and narrows them
    by `Effect.apply`) to the board recomputed from the state (`candidateBoard (s.next st)`). -/
structure Equiv {ι V : Type*} (scopes : Scopes ι) (b₁ b₂ : Board ι V) : Prop where
  /-- Same state. -/
  state_eq : b₁.state = b₂.state
  /-- Same compatible solutions. -/
  compat_iff : ∀ σ : Solution ι V, Compatible scopes b₁ σ ↔ Compatible scopes b₂ σ

/-- Equivalence is reflexive. -/
theorem equiv_refl {ι V : Type*} (scopes : Scopes ι) (b : Board ι V) : Equiv scopes b b :=
  ⟨rfl, fun _ => Iff.rfl⟩

/-- Equivalence is symmetric. -/
theorem equiv_symm {ι V : Type*} {scopes : Scopes ι} {b₁ b₂ : Board ι V}
    (h : Equiv scopes b₁ b₂) : Equiv scopes b₂ b₁ :=
  ⟨h.state_eq.symm, fun σ => (h.compat_iff σ).symm⟩

/-- Equivalence is transitive. -/
theorem equiv_trans {ι V : Type*} {scopes : Scopes ι} {b₁ b₂ b₃ : Board ι V}
    (h₁ : Equiv scopes b₁ b₂) (h₂ : Equiv scopes b₂ b₃) : Equiv scopes b₁ b₃ :=
  ⟨h₁.state_eq.trans h₂.state_eq, fun σ => (h₁.compat_iff σ).trans (h₂.compat_iff σ)⟩

end Board

/-- A step justified on `b₁` is justified on `b₂` when the boards are equivalent. -/
theorem justified_of_equiv {ι V : Type*} {scopes : Scopes ι} {b₁ b₂ : Board ι V}
    (h : Board.Equiv scopes b₁ b₂) {e : Effect ι V} (hj : Justified scopes b₁ e) :
    Justified scopes b₂ e := by
  cases hj with
  | place hfree hforced =>
      exact Justified.place (by rw [← h.state_eq]; exact hfree)
        (fun σ hσ => hforced σ ((h.compat_iff σ).mpr hσ))
  | elim helim =>
      exact Justified.elim (fun σ hσ => helim σ ((h.compat_iff σ).mpr hσ))

/-- Applying a justified step to two equivalent boards gives two equivalent boards
    again. -/
theorem equiv_apply_of_justified {ι V : Type*} [DecidableEq ι] {scopes : Scopes ι}
    {b₁ b₂ : Board ι V} (h : Board.Equiv scopes b₁ b₂) {e : Effect ι V}
    (hj : Justified scopes b₁ e) :
    Board.Equiv scopes (Effect.apply b₁ e) (Effect.apply b₂ e) := by
  cases hj with
  | place hfree hforced =>
      refine ⟨?_, fun σ => ?_⟩
      · show setCell b₁.state _ _ = setCell b₂.state _ _
        rw [h.state_eq]
      · rw [Board.compatible_place_iff _ _ _ _ hfree,
          Board.compatible_place_iff _ _ _ _ (by rw [← h.state_eq]; exact hfree),
          h.compat_iff σ]
  | elim helim =>
      refine ⟨h.state_eq, fun σ => ?_⟩
      rw [Board.compatible_elim_iff, Board.compatible_elim_iff, h.compat_iff σ]

/-- A trace justified on `b₂` is justified on `b₁` when the boards are equivalent.
    The induction is on the list of effects, the two boards generalized: the first
    effect is transported by `justified_of_equiv`, the rest by the induction hypothesis
    applied to the two boards after the effect. -/
theorem traceJustified_of_equiv {ι V : Type*} [DecidableEq ι] {scopes : Scopes ι}
    {b₁ b₂ : Board ι V} (h : Board.Equiv scopes b₁ b₂) {es : List (Effect ι V)}
    (ht : TraceJustified scopes b₂ es) : TraceJustified scopes b₁ es := by
  have main : ∀ (es : List (Effect ι V)) (b₁ b₂ : Board ι V), Board.Equiv scopes b₁ b₂ →
      TraceJustified scopes b₂ es → TraceJustified scopes b₁ es := by
    intro es
    induction es with
    | nil => intro b₁ b₂ _ _; exact TraceJustified.nil b₁
    | cons e es ih =>
        intro b₁ b₂ h ht
        cases ht with
        | cons he ht' =>
            have h₁ := justified_of_equiv (Board.equiv_symm h) he
            exact TraceJustified.cons h₁ (ih _ _ (equiv_apply_of_justified h h₁) ht')
  exact main es b₁ b₂ h ht

/-- Replaying a justified trace from two equivalent boards gives two equivalent
    boards. -/
theorem equiv_applyAll {ι V : Type*} [DecidableEq ι] {scopes : Scopes ι} {b₁ b₂ : Board ι V}
    (h : Board.Equiv scopes b₁ b₂) {es : List (Effect ι V)} (ht : TraceJustified scopes b₁ es) :
    Board.Equiv scopes (applyAll b₁ es) (applyAll b₂ es) := by
  have main : ∀ (es : List (Effect ι V)) (b₁ b₂ : Board ι V), Board.Equiv scopes b₁ b₂ →
      TraceJustified scopes b₁ es →
      Board.Equiv scopes (applyAll b₁ es) (applyAll b₂ es) := by
    intro es
    induction es with
    | nil => intro b₁ b₂ h _; simpa only [applyAll_nil] using h
    | cons e es ih =>
        intro b₁ b₂ h ht
        cases ht with
        | cons he ht' =>
            rw [applyAll_cons, applyAll_cons]
            exact ih _ _ (equiv_apply_of_justified h he) ht'
  exact main es b₁ b₂ h ht

/-- For a placement, the board `Effect.apply (candidateBoard st)` and the recomputed
    board `candidateBoard (setCell st c v)` are equivalent: same compatible solutions. -/
theorem step_equiv_place (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81} {v : Fin 9}
    (he : s.effect = Effect.place c v) (h : checkStep st s = true) :
    Board.Equiv Certificate.sudokuScopes
      (Effect.apply (candidateBoard Certificate.sudokuScopes st) s.effect)
      (candidateBoard Certificate.sudokuScopes (s.next st)) := by
  have hj := checkStep_sound st s h
  rw [he] at hj ⊢
  cases hj with
  | place hfree _ =>
      constructor
      · show setCell st c v = s.next st
        rw [StepCert.next_of_place st he]
      · intro σ
        simp only [Board.compatible_place_iff _ _ _ _ hfree, compatible_candidateBoard_iff,
          StepCert.next_of_place st he, state_compatible_place_iff st c v σ hfree]

/-- For an elimination, the board `Effect.apply (candidateBoard st)` and the recomputed
    board `candidateBoard (s.next st)` (the state unchanged) are equivalent. -/
theorem step_equiv_elim (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81} {v : Fin 9}
    (he : s.effect = Effect.elim c v) (h : checkStep st s = true) :
    Board.Equiv Certificate.sudokuScopes
      (Effect.apply (candidateBoard Certificate.sudokuScopes st) s.effect)
      (candidateBoard Certificate.sudokuScopes (s.next st)) := by
  have hj := checkStep_sound st s h
  rw [he] at hj ⊢
  cases hj with
  | elim hnot =>
      constructor
      · show st = s.next st
        rw [StepCert.next_of_elim st he]
      · intro σ
        simp only [Board.compatible_elim_iff, compatible_candidateBoard_iff,
          StepCert.next_of_elim st he]
        exact ⟨fun hp => hp.1,
          fun hs => ⟨hs, hnot σ ((compatible_candidateBoard_iff Certificate.sudokuScopes st σ).mpr hs)⟩⟩

/-- **The step of the bridge.** For every step accepted by `checkStep`, the board
    `candidateBoard st` augmented with the effect and the board recomputed from the
    next state (`candidateBoard (s.next st)`) are equivalent. -/
theorem step_equiv (st : State (Fin 81) (Fin 9)) (s : StepCert) (h : checkStep st s = true) :
    Board.Equiv Certificate.sudokuScopes
      (Effect.apply (candidateBoard Certificate.sudokuScopes st) s.effect)
      (candidateBoard Certificate.sudokuScopes (s.next st)) := by
  cases s with
  | nakedSingle c v => exact step_equiv_place st rfl h
  | hiddenSingle u c v => exact step_equiv_place st rfl h
  | nakedCombo u cells vals c' v => exact step_equiv_elim st rfl h
  | hiddenCombo u cells vals c w => exact step_equiv_elim st rfl h
  | locked a u v c' => exact step_equiv_elim st rfl h
  | fish bases covers v u c' => exact step_equiv_elim st rfl h
  | xyWing pivot wing₁ wing₂ t x y z => exact step_equiv_elim st rfl h
  | xyzWing pivot wing₁ wing₂ t x y z => exact step_equiv_elim st rfl h

/-! ## The replay of a trace -/

/-- The computable replay: the state after a list of certificates, `foldl` of
    `StepCert.next`. -/
def runTrace (st : State (Fin 81) (Fin 9)) (tr : List StepCert) : State (Fin 81) (Fin 9) :=
  tr.foldl (fun st s => s.next st) st

/-- The checker of a trace: each step accepted on the state produced by the previous
    ones. -/
def checkTrace (st : State (Fin 81) (Fin 9)) : List StepCert → Bool
  | [] => true
  | s :: rest => checkStep st s && checkTrace (s.next st) rest

/-- **Soundness of the replay.** A trace accepted by `checkTrace` from `st` is
    `TraceJustified` (T3) on the board `candidateBoard st`. -/
theorem checkTrace_traceJustified (st : State (Fin 81) (Fin 9)) (tr : List StepCert)
    (h : checkTrace st tr = true) :
    TraceJustified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes st) (tr.map StepCert.effect) := by
  induction tr generalizing st with
  | nil => exact TraceJustified.nil _
  | cons s rest ih =>
      simp only [checkTrace, Bool.and_eq_true] at h
      obtain ⟨hstep, hrest⟩ := h
      rw [List.map_cons]
      exact TraceJustified.cons (checkStep_sound st s hstep)
        (traceJustified_of_equiv (step_equiv st s hstep) (ih (s.next st) hrest))

/-- **Equivalence of the computable replay and of the board of effects.** After an
    accepted trace, the replayed state (`runTrace`) and the board obtained by applying
    the effects to `candidateBoard st` (`applyAll`) are equivalent: same compatible
    solutions. -/
theorem checkTrace_equiv_applyAll (st : State (Fin 81) (Fin 9)) (tr : List StepCert)
    (h : checkTrace st tr = true) :
    Board.Equiv Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes (runTrace st tr))
      (applyAll (candidateBoard Certificate.sudokuScopes st) (tr.map StepCert.effect)) := by
  induction tr generalizing st with
  | nil => exact Board.equiv_refl _ _
  | cons s rest ih =>
      simp only [checkTrace, Bool.and_eq_true] at h
      obtain ⟨hstep, hrest⟩ := h
      have hb := step_equiv st s hstep
      have htr := checkTrace_traceJustified (s.next st) rest hrest
      -- The rest is justified on the board of the candidates of the next state, hence
      -- on the board where the effect of the step has just been applied (`hb`).
      have htb := traceJustified_of_equiv hb htr
      have h1 := equiv_applyAll hb htb
      have h2 := ih (s.next st) hrest
      rw [List.map_cons, applyAll_cons]
      simp only [runTrace, List.foldl_cons]
      exact Board.equiv_trans h2 (Board.equiv_symm h1)

/-- **Corollary: an accepted trace preserves exactly the compatible solutions.** -/
theorem checkTrace_preserves (st : State (Fin 81) (Fin 9)) (tr : List StepCert)
    (h : checkTrace st tr = true) :
    Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes (runTrace st tr))
      = Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes st) := by
  have hE := checkTrace_equiv_applyAll st tr h
  have hP := traceJustified_preserves (checkTrace_traceJustified st tr h)
  ext σ
  change Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes (runTrace st tr)) σ ↔
    Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes st) σ
  rw [hE.compat_iff σ]
  exact Set.ext_iff.mp hP σ

/-! ## Concrete witnesses, decided by the kernel

The grid is **line 19** of `MyIA.AI.Notebooks/Sudoku/Puzzles/Sudoku_Easy51.txt`
(`080005000000003457000070809060400903007010500408007020901020000842300000000100080`,
29 clues), in the convention of `Certificate`: cell `r * 9 + c`, value `v - 1`, `none`
for an empty cell. The trace is the one that `inference_trace.InferenceSolver` produces
on this grid restricted to the rules `naked_single` and `hidden_single`, translated by
a generator outside the repository: 52 steps, 35 naked singles and 17 hidden singles
(10 blocks, 6 rows, 1 column). The decision is taken by the kernel (`decide`), never
by the evaluator (`#eval`). -/

/-- The witness grid: 81 entries, `none` for an empty cell, `some v` for the value
    coded `v - 1`. -/
def easy51Grid : List (Option (Fin 9)) :=
  [none, some 7, none, none, none, some 4, none, none, none, none, none, none, none, none,
   some 2, some 3, some 4, some 6, none, none, none, none, some 6, none, some 7, none,
   some 8, none, some 5, none, some 3, none, none, some 8, none, some 2, none, none,
   some 6, none, some 0, none, some 4, none, none, some 3, none, some 7, none, none,
   some 6, none, some 1, none, some 8, none, some 0, none, some 1, none, none, none, none,
   some 7, some 3, some 1, some 2, none, none, none, none, none, none, none, none,
   some 0, none, none, none, some 7, none]

/-- The initial state of the witness: the grid read by linear index. -/
def easy51State (c : Fin 81) : Option (Fin 9) := easy51Grid.getD c.val none

/-- The witness trace: 52 real steps of the corpus (35 `nakedSingle`, 17 `hiddenSingle`). -/
def easy51Trace : List StepCert :=
  [
  StepCert.nakedSingle 29 4,
  StepCert.nakedSingle 31 7,
  StepCert.nakedSingle 32 1,
  StepCert.nakedSingle 27 0,
  StepCert.nakedSingle 34 6,
  StepCert.hiddenSingle (Scope9.blk 0) 0 6,
  StepCert.hiddenSingle (Scope9.row 1) 10 0,
  StepCert.hiddenSingle (Scope9.blk 1) 12 7,
  StepCert.hiddenSingle (Scope9.row 1) 9 1,
  StepCert.nakedSingle 36 2,
  StepCert.nakedSingle 46 8,
  StepCert.nakedSingle 37 1,
  StepCert.hiddenSingle (Scope9.row 2) 21 1,
  StepCert.hiddenSingle (Scope9.col 8) 44 7,
  StepCert.hiddenSingle (Scope9.blk 5) 43 3,
  StepCert.hiddenSingle (Scope9.blk 4) 49 2,
  StepCert.hiddenSingle (Scope9.blk 4) 48 4,
  StepCert.hiddenSingle (Scope9.blk 7) 59 7,
  StepCert.hiddenSingle (Scope9.row 6) 62 3,
  StepCert.hiddenSingle (Scope9.row 6) 55 4,
  StepCert.nakedSingle 19 2,
  StepCert.nakedSingle 72 5,
  StepCert.nakedSingle 18 4,
  StepCert.nakedSingle 73 6,
  StepCert.nakedSingle 74 2,
  StepCert.nakedSingle 78 1,
  StepCert.nakedSingle 80 4,
  StepCert.hiddenSingle (Scope9.blk 2) 8 1,
  StepCert.hiddenSingle (Scope9.blk 7) 67 4,
  StepCert.hiddenSingle (Scope9.row 7) 69 6,
  StepCert.hiddenSingle (Scope9.blk 7) 57 6,
  StepCert.hiddenSingle (Scope9.blk 1) 23 0,
  StepCert.nakedSingle 25 5,
  StepCert.nakedSingle 20 3,
  StepCert.nakedSingle 61 2,
  StepCert.nakedSingle 7 0,
  StepCert.nakedSingle 6 2,
  StepCert.nakedSingle 60 5,
  StepCert.nakedSingle 51 0,
  StepCert.nakedSingle 53 5,
  StepCert.nakedSingle 70 8,
  StepCert.nakedSingle 68 5,
  StepCert.nakedSingle 41 8,
  StepCert.nakedSingle 39 5,
  StepCert.nakedSingle 3 8,
  StepCert.nakedSingle 2 5,
  StepCert.nakedSingle 4 3,
  StepCert.nakedSingle 11 8,
  StepCert.nakedSingle 13 5,
  StepCert.nakedSingle 71 0,
  StepCert.nakedSingle 76 8,
  StepCert.nakedSingle 77 3
  ]

/-- The witness trace with a **last placement at a wrong value**: cell 77 receives
    the coded value 4 instead of 3. -/
def easy51TraceFausseValeur : List StepCert :=
  [
  StepCert.nakedSingle 29 4,
  StepCert.nakedSingle 31 7,
  StepCert.nakedSingle 32 1,
  StepCert.nakedSingle 27 0,
  StepCert.nakedSingle 34 6,
  StepCert.hiddenSingle (Scope9.blk 0) 0 6,
  StepCert.hiddenSingle (Scope9.row 1) 10 0,
  StepCert.hiddenSingle (Scope9.blk 1) 12 7,
  StepCert.hiddenSingle (Scope9.row 1) 9 1,
  StepCert.nakedSingle 36 2,
  StepCert.nakedSingle 46 8,
  StepCert.nakedSingle 37 1,
  StepCert.hiddenSingle (Scope9.row 2) 21 1,
  StepCert.hiddenSingle (Scope9.col 8) 44 7,
  StepCert.hiddenSingle (Scope9.blk 5) 43 3,
  StepCert.hiddenSingle (Scope9.blk 4) 49 2,
  StepCert.hiddenSingle (Scope9.blk 4) 48 4,
  StepCert.hiddenSingle (Scope9.blk 7) 59 7,
  StepCert.hiddenSingle (Scope9.row 6) 62 3,
  StepCert.hiddenSingle (Scope9.row 6) 55 4,
  StepCert.nakedSingle 19 2,
  StepCert.nakedSingle 72 5,
  StepCert.nakedSingle 18 4,
  StepCert.nakedSingle 73 6,
  StepCert.nakedSingle 74 2,
  StepCert.nakedSingle 78 1,
  StepCert.nakedSingle 80 4,
  StepCert.hiddenSingle (Scope9.blk 2) 8 1,
  StepCert.hiddenSingle (Scope9.blk 7) 67 4,
  StepCert.hiddenSingle (Scope9.row 7) 69 6,
  StepCert.hiddenSingle (Scope9.blk 7) 57 6,
  StepCert.hiddenSingle (Scope9.blk 1) 23 0,
  StepCert.nakedSingle 25 5,
  StepCert.nakedSingle 20 3,
  StepCert.nakedSingle 61 2,
  StepCert.nakedSingle 7 0,
  StepCert.nakedSingle 6 2,
  StepCert.nakedSingle 60 5,
  StepCert.nakedSingle 51 0,
  StepCert.nakedSingle 53 5,
  StepCert.nakedSingle 70 8,
  StepCert.nakedSingle 68 5,
  StepCert.nakedSingle 41 8,
  StepCert.nakedSingle 39 5,
  StepCert.nakedSingle 3 8,
  StepCert.nakedSingle 2 5,
  StepCert.nakedSingle 4 3,
  StepCert.nakedSingle 11 8,
  StepCert.nakedSingle 13 5,
  StepCert.nakedSingle 71 0,
  StepCert.nakedSingle 76 8,
  StepCert.nakedSingle 77 4
  ]

/-- The witness trace with a **hidden single at the wrong cell**: at the sixth step,
    block 0 places the coded value 6 in cell 2 instead of cell 0. -/
def easy51TraceFaussePortee : List StepCert :=
  [
  StepCert.nakedSingle 29 4,
  StepCert.nakedSingle 31 7,
  StepCert.nakedSingle 32 1,
  StepCert.nakedSingle 27 0,
  StepCert.nakedSingle 34 6,
  StepCert.hiddenSingle (Scope9.blk 0) 2 6,
  StepCert.hiddenSingle (Scope9.row 1) 10 0,
  StepCert.hiddenSingle (Scope9.blk 1) 12 7,
  StepCert.hiddenSingle (Scope9.row 1) 9 1,
  StepCert.nakedSingle 36 2,
  StepCert.nakedSingle 46 8,
  StepCert.nakedSingle 37 1,
  StepCert.hiddenSingle (Scope9.row 2) 21 1,
  StepCert.hiddenSingle (Scope9.col 8) 44 7,
  StepCert.hiddenSingle (Scope9.blk 5) 43 3,
  StepCert.hiddenSingle (Scope9.blk 4) 49 2,
  StepCert.hiddenSingle (Scope9.blk 4) 48 4,
  StepCert.hiddenSingle (Scope9.blk 7) 59 7,
  StepCert.hiddenSingle (Scope9.row 6) 62 3,
  StepCert.hiddenSingle (Scope9.row 6) 55 4,
  StepCert.nakedSingle 19 2,
  StepCert.nakedSingle 72 5,
  StepCert.nakedSingle 18 4,
  StepCert.nakedSingle 73 6,
  StepCert.nakedSingle 74 2,
  StepCert.nakedSingle 78 1,
  StepCert.nakedSingle 80 4,
  StepCert.hiddenSingle (Scope9.blk 2) 8 1,
  StepCert.hiddenSingle (Scope9.blk 7) 67 4,
  StepCert.hiddenSingle (Scope9.row 7) 69 6,
  StepCert.hiddenSingle (Scope9.blk 7) 57 6,
  StepCert.hiddenSingle (Scope9.blk 1) 23 0,
  StepCert.nakedSingle 25 5,
  StepCert.nakedSingle 20 3,
  StepCert.nakedSingle 61 2,
  StepCert.nakedSingle 7 0,
  StepCert.nakedSingle 6 2,
  StepCert.nakedSingle 60 5,
  StepCert.nakedSingle 51 0,
  StepCert.nakedSingle 53 5,
  StepCert.nakedSingle 70 8,
  StepCert.nakedSingle 68 5,
  StepCert.nakedSingle 41 8,
  StepCert.nakedSingle 39 5,
  StepCert.nakedSingle 3 8,
  StepCert.nakedSingle 2 5,
  StepCert.nakedSingle 4 3,
  StepCert.nakedSingle 11 8,
  StepCert.nakedSingle 13 5,
  StepCert.nakedSingle 71 0,
  StepCert.nakedSingle 76 8,
  StepCert.nakedSingle 77 3
  ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
/-- **Witness, acceptance.** The real trace of the corpus is accepted by the checker:
    decision of the kernel. -/
theorem trace_corpus_acceptee : checkTrace easy51State easy51Trace = true := by
  decide

set_option maxHeartbeats 4000000 in
/-- **The replay of the witness trace ends on a complete grid**: no cell is empty
    after the 52 placements. Decided by the kernel. -/
theorem trace_corpus_complete : ∀ c : Fin 81, runTrace easy51State easy51Trace c ≠ none := by
  decide

/-- The accepted witness trace is `TraceJustified` on the board of the candidates of
    the initial state: this is `checkTrace_traceJustified` applied to the witness. -/
theorem trace_corpus_traceJustified :
    TraceJustified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes easy51State)
      (easy51Trace.map StepCert.effect) :=
  checkTrace_traceJustified easy51State easy51Trace trace_corpus_acceptee

/-- The accepted witness trace preserves exactly the compatible solutions of the grid. -/
theorem trace_corpus_preserves :
    Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes (runTrace easy51State easy51Trace))
      = Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes easy51State) :=
  checkTrace_preserves easy51State easy51Trace trace_corpus_acceptee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
/-- **Witness, rejection by the value.** The trace whose last placement carries a
    wrong value is rejected: decision of the kernel. -/
theorem trace_faussee_valeur : checkTrace easy51State easy51TraceFausseValeur = false := by
  decide

set_option maxHeartbeats 4000000 in
/-- **Witness, rejection by the scope.** The trace where a hidden single targets the
    wrong cell of its block is rejected: decision of the kernel. -/
theorem trace_faussee_portee : checkTrace easy51State easy51TraceFaussePortee = false := by
  decide

end Sudoku_en
