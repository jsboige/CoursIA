import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en

/-!
# Sudoku.Step — justified inference steps and preservation of the solutions

T3 of #29197 (part 4 of EPIC #26242).

`Sudoku.State` (T2) introduced the state, the candidates and compatibility with a state.
The link that part 4 names was missing: "every elimination or placement preserves all
compatible solutions". This module provides it **once** for every rule, instead of
repeating it rule by rule.

## What this module formalises

`inference_trace.Step` (Python) carries a named rule and two lists of effects,
`placements` and `eliminations`, over the `grid`/`cands` pair. Here:

- `Cands` and `Board`: the candidates, and the board that carries them with the state;
- `Board.Compatible`: a compatible solution is an agreeing solution whose every value
  belongs to the candidates of its cell;
- `Effect`: a **placement** (fix a value) or an **elimination** (remove a candidate);
- `Effect.apply`: the effect of a placement, then that of an elimination;
- `Justified`: the premise of a step — a **forced** placement (every compatible solution
  already carries this value) or an **excluded** elimination (no compatible solution
  carries this value).

Candidates are carried as a **predicate** (`ι → V → Prop`) rather than a `Finset`: the
Lean side computes nothing, the extensional form suffices and avoids decidability over
values. The Python side keeps its sets, which it needs to choose a rule.

## Result

- `compatible_place_iff`, `compatible_elim_iff`: exactly what each effect does to
  compatibility;
- `justified_preserves`: **a justified step preserves exactly the set of compatible
  solutions** — an equality of sets, not an inclusion: no solution is lost or created;
- `traceJustified_preserves`: the same by induction over a trace, hence for any finite
  sequence of steps.

## Witnesses

The premise is neither empty nor free:

- `witness_place_fin_one`: on a one-cell grid, placing the unique value is justified;
- `witness_place_fin_two_not_justified`: on a two-cell grid, placing `1` in the first cell
  is **not** justified (the swap of the two values is another compatible solution). The
  justification is therefore a real condition.

The `rule` field names the provenance of a step in a trace (`inference_trace.py`) and
carries no proof: the names of `InferenceSolver.RULE_ORDER` are labels, the justification
is mathematical and does not depend on the name.
-/

namespace Sudoku_en

variable {ι V : Type*}

-- The only decidability required: equality of **indices**, never of values.
variable [DecidableEq ι]

/-- The set of **candidates**, in extensional form: value `v` is possible in cell `c`. -/
abbrev Cands (ι V : Type*) := ι → V → Prop

/-- Write `v` in cell `c` and change nothing elsewhere. Defined here rather than through
    `Function.update` to have both equations without a dependent `if`. -/
def setCell (st : State ι V) (c : ι) (v : V) : State ι V :=
  fun c' => if c' = c then some v else st c'

theorem setCell_self (st : State ι V) (c : ι) (v : V) : setCell st c v c = some v := by
  simp [setCell]

theorem setCell_of_ne (st : State ι V) (c : ι) (v : V) {c' : ι} (h : c' ≠ c) :
    setCell st c v c' = st c' := by
  simp [setCell, h]

/-- A **board**: the fixed values and the candidates of every cell. This is the pair that
    `inference_trace.py` carries (`grid` and `cands`). -/
structure Board (ι V : Type*) where
  /-- The fixed values. -/
  state : State ι V
  /-- The candidates, in extensional form. -/
  cands : Cands ι V

namespace Board

/-- The **empty** board: no fixed value, every value a candidate everywhere. -/
def empty : Board ι V :=
  { state := State.empty, cands := fun _ _ => True }

/-- Solution `σ` is **compatible** with board `b` if it is compatible with its state and
    takes every value inside the candidates of its cell. -/
def Compatible (scopes : Scopes ι) (b : Board ι V) (σ : Solution ι V) : Prop :=
  State.Compatible scopes b.state σ ∧ ∀ c, b.cands c (σ c)

/-- The set of **compatible solutions** of a board. -/
def CompatibleSolutions (scopes : Scopes ι) (b : Board ι V) : Set (Solution ι V) :=
  {σ | Compatible scopes b σ}

end Board

/-- The effect of a step: a **placed** value or an **eliminated** candidate. -/
inductive Effect (ι V : Type*) where
  /-- Fix value `value` in cell `cell`. -/
  | place (cell : ι) (value : V)
  /-- Remove value `value` from the candidates of cell `cell`. -/
  | elim (cell : ι) (value : V)

/-- An **inference step**: the named rule that grounds it and its effect. The name comes
    from `inference_trace.InferenceSolver.RULE_ORDER`; it is provenance, never a proof. -/
structure Step (ι V : Type*) where
  /-- Name of the rule that grounds the step. -/
  rule : String
  /-- What the step changes. -/
  effect : Effect ι V

namespace Effect

/-- Apply an effect to a board. A placement fixes the value in its cell and leaves the
    candidates unchanged; an elimination removes the value from the candidates of its cell
    and leaves the state unchanged. Elimination is written without decidability over
    values: "`v` is no longer a candidate in `c`" becomes "`v` is a candidate in `c'` only
    if `c' ≠ c` or `v ≠ w`". -/
def apply (b : Board ι V) : Effect ι V → Board ι V
  | .place c v => { state := setCell b.state c v, cands := b.cands }
  | .elim c v =>
      { state := b.state, cands := fun c' w => b.cands c' w ∧ (c' = c → w ≠ v) }

@[simp] theorem apply_place (b : Board ι V) (c : ι) (v : V) :
    apply b (.place c v) = { state := setCell b.state c v, cands := b.cands } := rfl

@[simp] theorem apply_elim (b : Board ι V) (c : ι) (v : V) :
    apply b (.elim c v)
      = { state := b.state, cands := fun c' w => b.cands c' w ∧ (c' = c → w ≠ v) } := rfl

end Effect

/-- Agreement after a placement: **if cell `c` is empty**, placing `v` in `c` adds exactly
    the requirement "`σ c = v`" to agreement with the initial state.

    The premise `st c = none` is real, not technical: writing a value into a cell already
    filled by **another** value does not preserve the solutions — none satisfies both
    states, and the equivalence fails. A placement is therefore admissible only on an
    empty cell, which `Justified.place` carries. -/
theorem agree_place_iff (σ : Solution ι V) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) :
    AgreesWith σ (setCell st c v) ↔ AgreesWith σ st ∧ σ c = v := by
  unfold AgreesWith
  constructor
  · intro hag
    refine ⟨?_, ?_⟩
    · intro c' w hw
      by_cases h : c' = c
      · rw [h] at hw
        rw [hfree] at hw
        exact absurd hw (by simp)
      · have hcell : setCell st c v c' = some w := by
          rw [setCell_of_ne st c v h]
          exact hw
        exact hag c' w hcell
    · exact hag c v (by simp [setCell])
  · rintro ⟨hst, hcv⟩ c' w hw
    by_cases h : c' = c
    · have hcell : some v = some w := by simpa [setCell, h] using hw
      have hwv : w = v := (Option.some.inj hcell).symm
      rw [hwv, h]
      exact hcv
    · have hcell : st c' = some w := by
        rw [setCell_of_ne st c v h] at hw
        exact hw
      exact hst c' w hcell

/-- What a **placement** does to the compatibility of a **state**, under the premise that
    the written cell is empty. -/
theorem state_compatible_place_iff {scopes : Scopes ι} (st : State ι V) (c : ι) (v : V)
    (σ : Solution ι V) (hfree : st c = none) :
    State.Compatible scopes (setCell st c v) σ ↔ State.Compatible scopes st σ ∧ σ c = v := by
  simp only [State.Compatible]
  rw [agree_place_iff σ st c v hfree]
  constructor
  · rintro ⟨hsol, hag, hcv⟩
    exact ⟨⟨hsol, hag⟩, hcv⟩
  · rintro ⟨⟨hsol, hag⟩, hcv⟩
    exact ⟨hsol, hag, hcv⟩

namespace Board

/-- What a **placement** does to compatibility, under the premise that the written cell is
    empty: the solution remains compatible with the initial board and takes the placed
    value. -/
theorem compatible_place_iff {scopes : Scopes ι} (b : Board ι V) (c : ι) (v : V)
    (σ : Solution ι V) (hfree : b.state c = none) :
    Compatible scopes (Effect.apply b (.place c v)) σ ↔ Compatible scopes b σ ∧ σ c = v := by
  simp only [Effect.apply_place, Compatible]
  rw [state_compatible_place_iff b.state c v σ hfree]
  tauto

/-- What an **elimination** does to compatibility: the solution remains compatible with the
    initial board and avoids the eliminated value. -/
theorem compatible_elim_iff {scopes : Scopes ι} (b : Board ι V) (c : ι) (v : V)
    (σ : Solution ι V) :
    Compatible scopes (Effect.apply b (.elim c v)) σ ↔ Compatible scopes b σ ∧ σ c ≠ v := by
  simp only [Effect.apply_elim, Compatible]
  constructor
  · rintro ⟨hstate, hcand⟩
    exact ⟨⟨hstate, fun c' => (hcand c').1⟩, (hcand c).2 rfl⟩
  · rintro ⟨⟨hstate, hcand⟩, hnot⟩
    refine ⟨hstate, fun c' => ⟨hcand c', ?_⟩⟩
    intro h
    rw [h]
    exact hnot

end Board

/-- A step is **justified** by the current board when its effect preserves the truth of the
    board: a **forced** placement (every compatible solution already carries this value) or
    an **excluded** elimination (no compatible solution carries this value). -/
inductive Justified (scopes : Scopes ι) (b : Board ι V) : Effect ι V → Prop where
  /-- Forced placement: the cell is empty and every compatible solution already carries
      `v` in `c`. Writing into an already filled cell is not an admissible placement. -/
  | place {c : ι} {v : V} (hfree : b.state c = none)
      (h : ∀ σ, Board.Compatible scopes b σ → σ c = v) :
      Justified scopes b (.place c v)
  /-- Excluded elimination: no compatible solution carries `v` in `c`. -/
  | elim {c : ι} {v : V} (h : ∀ σ, Board.Compatible scopes b σ → σ c ≠ v) :
      Justified scopes b (.elim c v)

/-- **The result of part 4.** A justified step preserves **exactly** the set of compatible
    solutions: this is not an inclusion, no solution is lost or created. The lemma is
    proved once, for every rule at the same time. -/
theorem justified_preserves {scopes : Scopes ι} {b : Board ι V} {e : Effect ι V}
    (h : Justified scopes b e) :
    Board.CompatibleSolutions scopes (Effect.apply b e) = Board.CompatibleSolutions scopes b := by
  cases h with
  | place hfree h =>
      apply Set.ext
      intro σ
      change Board.Compatible scopes (Effect.apply b (Effect.place _ _)) σ ↔
        Board.Compatible scopes b σ
      rw [Board.compatible_place_iff _ _ _ _ hfree]
      exact ⟨fun hp => hp.1, fun hb => ⟨hb, h σ hb⟩⟩
  | elim h =>
      apply Set.ext
      intro σ
      change Board.Compatible scopes (Effect.apply b (Effect.elim _ _)) σ ↔
        Board.Compatible scopes b σ
      rw [Board.compatible_elim_iff]
      exact ⟨fun hp => hp.1, fun hb => ⟨hb, h σ hb⟩⟩

/-- Apply a sequence of effects, left to right: the state after the trace. -/
def applyAll (b : Board ι V) (es : List (Effect ι V)) : Board ι V :=
  es.foldl (fun b e => Effect.apply b e) b

@[simp] theorem applyAll_nil (b : Board ι V) : applyAll b [] = b := rfl

theorem applyAll_cons (b : Board ι V) (e : Effect ι V) (es : List (Effect ι V)) :
    applyAll b (e :: es) = applyAll (Effect.apply b e) es := rfl

/-- A **trace** is justified when every step is justified by the board produced by the
    previous steps. -/
inductive TraceJustified (scopes : Scopes ι) : Board ι V → List (Effect ι V) → Prop where
  /-- The empty trace is justified. -/
  | nil (b : Board ι V) : TraceJustified scopes b []
  /-- A justified step followed by a trace justified from the board it produces. -/
  | cons {b : Board ι V} {e : Effect ι V} {es : List (Effect ι V)}
      (he : Justified scopes b e) (ht : TraceJustified scopes (Effect.apply b e) es) :
      TraceJustified scopes b (e :: es)

/-- **Corollary by induction.** A justified trace preserves exactly the set of compatible
    solutions of the initial board: every solution compatible before the trace still is
    after it, and conversely. -/
theorem traceJustified_preserves {scopes : Scopes ι} {b : Board ι V} {es : List (Effect ι V)}
    (h : TraceJustified scopes b es) :
    Board.CompatibleSolutions scopes (applyAll b es) = Board.CompatibleSolutions scopes b := by
  induction h with
  | nil b => rw [applyAll_nil]
  | cons he _ ih => rw [applyAll_cons, ih, justified_preserves he]

/-- **Non-vacuity witness.** On a one-cell, one-value grid, placing the unique value is
    justified: the premise of `Justified` is satisfiable. -/
theorem witness_place_fin_one :
    Justified ({(Finset.univ : Finset (Fin 1))} : Scopes (Fin 1))
      (Board.empty : Board (Fin 1) (Fin 1)) (Effect.place 0 0) :=
  Justified.place (by simp [Board.empty, State.empty])
    (fun σ _ => Subsingleton.elim (σ 0) 0)

/-- **Negative witness.** On a two-cell, two-value grid, placing `1` in the first cell is
    **not** justified: the swap `0 ↦ 1, 1 ↦ 0` is another compatible solution of the empty
    board. The justification is therefore a real condition, not an always-true hypothesis. -/
theorem witness_place_fin_two_not_justified :
    ¬ Justified ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (Board.empty : Board (Fin 2) (Fin 2)) (Effect.place 0 1) := by
  intro h
  have hcompat : Board.Compatible ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (Board.empty : Board (Fin 2) (Fin 2)) (fun x => x) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl : s = Finset.univ := by simpa using hs
      -- The two `univ` memberships are not used here: for the identity, `heq` is already
      -- the expected equality `c = c'`.
      intro c c' _ _ heq
      exact heq
    · intro c v hv
      simp [Board.empty, State.empty] at hv
    · intro c
      exact trivial
  cases h with
  | place hfree hf =>
      have h1 : (0 : Fin 2) = 1 := hf (fun x => x) hcompat
      exact absurd h1 (by decide)

end Sudoku_en
