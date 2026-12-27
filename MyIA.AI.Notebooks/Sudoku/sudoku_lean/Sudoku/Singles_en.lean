import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Certificate_en

/-!
# Sudoku.Singles — the two singles linked to the state

T4 of #29197 (part 4 of EPIC #26242), sub-issue #30536.

`Sudoku.Step` (T3) provided the framework: a board, an effect, a `Justified` premise,
and the lemma `justified_preserves` — a justified step preserves exactly the set of
compatible solutions. `Sudoku.Propagation` (T1) had proved, before it, the soundness
of the two singles **at the level of a solution** (`naked_single_sound`,
`hidden_single_sound`): their premises are read on the values of a solution, not on a
set of candidates. Between the two, an instance of the two singles **within T3's
framework** was missing — that is what this module provides.

## The missing hypothesis

The Python solver (`inference_trace.py`) reasons about the solutions of the **puzzle**:
those that respect the placed values. T3's theorem reasons about the **board's**
solutions: those that respect the state *and* whose every value is among the candidates
of its cell (`Board.Compatible`). The two sets coincide only if the candidate set
loses no solution.

That condition was written nowhere. It is named here `CandidatesComplete`, and it is
not decorative: without it, the soundness of a single would be stated over a
**restricted** set of solutions, and a step that is justifiable in Lean could be false
on the real solution of the puzzle. `candidateBoard_complete` proves it for the
candidate set that the Python code computes, and `compatible_candidateBoard_iff`
deduces the equality of the two sets from it.

## The two instances

- `naked_single_justified`: a free cell whose candidate set is the singleton `{v}`
  necessarily carries `v`;
- `hidden_single_justified`: a value `v` that is a candidate in only one free cell of a
  full-house scope necessarily goes into that cell.

The premises are written **as in Python**: the state (`State.Candidate`), the scope,
the full house. The corollaries `naked_single_preserves` and
`hidden_single_preserves` instantiate part 4's statement on these two rules.

On the concrete 9×9, the full-house hypothesis is a property of the scopes:
`sudokuScopes_full_house` establishes it for each of the 27 scopes, and
`hidden_single_justified_nine` deduces from it the instance of the hidden single on
the standard Sudoku.

## Witnesses

`witness_naked_single_not_justified` and `witness_hidden_single_not_justified` show
that the premises are not free: on the empty state, neither of the two rules fires,
and the corresponding placement is **not** justified.
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- The **candidate board** of a state: the translation of
    `inference_trace.init_candidates` (Python) and of the candidate update by `_place`
    (Python, which removes the placed value from the candidates of the peers).

    A nuance: Python empties the candidate set of a **filled** cell, whereas Lean
    keeps the fixed value there. The reason is the framework: `Board.Compatible`
    requires that the value of a solution be among the candidates of its cell, including
    for a filled cell; without the fixed value, no solution would be compatible with a
    state holding a clue. For a **free** cell, both formulations coincide:
    `candidateBoard_cands_free`. -/
def candidateBoard (scopes : Scopes ι) (st : State ι V) : Board ι V :=
  { state := st
    cands := fun c v => st c = some v ∨ State.Candidate scopes st c v }

/-- On a free cell, the candidate set of the board is exactly the set of the state's
    candidates. -/
theorem candidateBoard_cands_free (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) :
    (candidateBoard scopes st).cands c v ↔ State.Candidate scopes st c v := by
  simp [candidateBoard, hfree]

/-- On a filled cell, the candidate set contains only the fixed value. -/
theorem candidateBoard_cands_fixed (scopes : Scopes ι) (st : State ι V) (c : ι) (v w : V)
    (hfix : st c = some w) : (candidateBoard scopes st).cands c v ↔ v = w := by
  simp only [candidateBoard]
  constructor
  · intro h
    rcases h with h | h
    · rw [hfix] at h
      exact Option.some.inj h.symm
    · exact absurd h.1 (by rw [hfix]; simp)
  · intro h
    rw [h]
    exact Or.inl hfix

/-- **The missing hypothesis.** The candidate set of the board **loses** no solution:
    every solution compatible with the state takes, in every cell, a value that is a
    candidate.

    This is the condition that links the premise of the Python code — the solver
    reasons about the puzzle's solutions — to that of the theorem — `Justified` reasons
    about the board's solutions. Without it, the two sets may differ, and the soundness
    of a single would bear on a restricted set of solutions. -/
def CandidatesComplete (scopes : Scopes ι) (b : Board ι V) : Prop :=
  ∀ σ, State.Compatible scopes b.state σ → ∀ c, b.cands c (σ c)

/-- The missing hypothesis **discharges** the board's compatibility premise: if the
    candidate set loses no solution, every solution compatible with the state is
    compatible with the board. -/
theorem compatible_of_candidatesComplete {scopes : Scopes ι} {b : Board ι V}
    {σ : Solution ι V} (hcomplete : CandidatesComplete scopes b)
    (hσ : State.Compatible scopes b.state σ) : Board.Compatible scopes b σ :=
  ⟨hσ, hcomplete σ hσ⟩

/-- **The candidate set computed by the Python code loses no solution.** This is the
    proof of the missing hypothesis for the computation of `init_candidates`: the value
    of a free cell in a compatible solution is excluded by no fixed peer, hence it is
    a candidate; on a filled cell, the solution takes the fixed value. -/
theorem candidateBoard_complete (scopes : Scopes ι) (st : State ι V) :
    CandidatesComplete scopes (candidateBoard scopes st) := by
  intro σ hσ c
  simp only [candidateBoard]
  by_cases hfix : st c = none
  · exact Or.inr (State.candidate_of_compatible hσ hfix)
  · cases hc : st c with
    | none => exact absurd hc hfix
    | some w =>
      have hval : σ c = w := hσ.2 c w hc
      exact Or.inl (by rw [hval])

/-- **The bridge.** For the candidate board, the board's compatible solutions and the
    state's compatible solutions are **the same solutions**: this is where the premise
    of the Python code meets that of the theorem. -/
theorem compatible_candidateBoard_iff (scopes : Scopes ι) (st : State ι V)
    (σ : Solution ι V) :
    Board.Compatible scopes (candidateBoard scopes st) σ ↔ State.Compatible scopes st σ :=
  ⟨fun h => h.1,
    fun h => compatible_of_candidatesComplete (candidateBoard_complete scopes st) h⟩

/-- **Instance 1 — the naked single.** A free cell whose candidate set is the singleton
    `{v}` necessarily carries `v`: every compatible solution places it there.

    The premise is that of the Python code (`_naked_single`: the cell is empty and its
    candidate set has a single element), written as "`w` is a candidate if and only if
    `w` is the placed value". -/
theorem naked_single_justified (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) (hsing : ∀ w, State.Candidate scopes st c w ↔ w = v) :
    Justified scopes (candidateBoard scopes st) (Effect.place c v) := by
  apply Justified.place hfree
  intro σ hσ
  exact (hsing (σ c)).mp (State.candidate_of_compatible hσ.1 hfree)

/-- **Instance 2 — the hidden single.** A value `v` that is a candidate only in one
    free cell of a **full-house** scope necessarily goes into that cell.

    The premises are those of the Python code (`_hidden_single`: in the unit, `v` is a
    candidate only in one empty cell), plus the full house — the unit carries as many
    cells as values — which makes the pigeonhole argument applicable.

    The proof is the pigeonhole argument: in a full scope, every solution carries `v`
    somewhere. If it is in `c`, the conclusion is gained. Otherwise, the cell `c'` that
    carries `v` contradicts one of the two hypotheses: free, `v` is a candidate there,
    which violates the uniqueness; fixed to `v`, it is a peer of `c`, which then cannot
    carry `v` as a candidate. -/
theorem hidden_single_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V) (s : Finset ι)
    (hfree : st c = none) (hcand : State.Candidate scopes st c v)
    (hs : s ∈ scopes) (hcard : s.card = Fintype.card V) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate scopes st c' v) :
    Justified scopes (candidateBoard scopes st) (Effect.place c v) := by
  apply Justified.place hfree
  intro σ hσ
  have hstate : State.Compatible scopes st σ := hσ.1
  -- Full house: `v` is carried by a cell of the scope.
  obtain ⟨c', hc's, hc'v⟩ := full_house_present σ s v hcard (hstate.1 s hs)
  by_cases hc'c : c' = c
  · rw [hc'c] at hc'v
    exact hc'v
  · exfalso
    by_cases hfree' : st c' = none
    · -- `c'` is free: `v` is a candidate there, the uniqueness is violated.
      have hcand' : State.Candidate scopes st c' v := by
        rw [← hc'v]
        exact State.candidate_of_compatible hstate hfree'
      exact huniq c' hc's hc'c hcand'
    · -- `c'` carries `v`: `c` and `c'` are peers, which contradicts `hcand`.
      have hfix' : st c' = some v := by
        cases hzz : st c' with
        | none => exact absurd hzz hfree'
        | some w => exact congrArg some ((hstate.2 c' w hzz).symm.trans hc'v)
      have hcc : c ≠ c' := fun h => hc'c h.symm
      have hpeer : IsPeer scopes c c' := ⟨hcc, ⟨s, hs, hcmem, hc's⟩⟩
      exact absurd hfix' (hcand.2 c' hpeer)

/-- **Corollary of part 4, first instance.** A justified naked single preserves exactly
    the compatible solutions of the board. -/
theorem naked_single_preserves [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) (hsing : ∀ w, State.Candidate scopes st c w ↔ w = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.place c v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (naked_single_justified scopes st c v hfree hsing)

/-- **Corollary of part 4, second instance.** A justified hidden single preserves exactly
    the compatible solutions of the board. -/
theorem hidden_single_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V) (s : Finset ι)
    (hfree : st c = none) (hcand : State.Candidate scopes st c v)
    (hs : s ∈ scopes) (hcard : s.card = Fintype.card V) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate scopes st c' v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.place c v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (hidden_single_justified scopes st c v s hfree hcand hs hcard hcmem huniq)

/-- On the concrete 9×9, the full-house hypothesis is a property of the scopes: each
    of the 27 scopes counts 9 cells for 9 values. -/
theorem sudokuScopes_full_house (s : Finset (Fin 81))
    (hs : s ∈ Certificate.sudokuScopes) : s.card = Fintype.card (Fin 9) := by
  rw [Certificate.sudokuScopes, List.mem_toFinset] at hs
  simpa using Certificate.sudokuScopeList_full_house s hs

/-- **Instance 2 on the 9×9.** On the 27 concrete scopes, the full-house hypothesis
    is discharged by the geometry: the hidden single applies to any scope of the
    standard Sudoku. -/
theorem hidden_single_justified_nine (st : State (Fin 81) (Fin 9)) (c : Fin 81)
    (v : Fin 9) (s : Finset (Fin 81)) (hfree : st c = none)
    (hcand : State.Candidate Certificate.sudokuScopes st c v)
    (hs : s ∈ Certificate.sudokuScopes) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate Certificate.sudokuScopes st c' v) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.place c v) :=
  hidden_single_justified Certificate.sudokuScopes st c v s hfree hcand hs
    (sudokuScopes_full_house s hs) hcmem huniq

/-- **Negative witness, first single.** Without the premise "a single candidate", the
    placement is not justified: on the empty state of a grid without constraint, every
    value is a candidate everywhere, and a solution placing the other value is
    compatible. -/
theorem witness_naked_single_not_justified :
    ¬ Justified (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (Effect.place 0 0) := by
  intro h
  have hcompat : Board.Compatible (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (fun _ => (1 : Fin 2)) := by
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
  | place _hfree hf =>
      have hval : (1 : Fin 2) = 0 := hf _ hcompat
      exact absurd hval (by decide)

/-- **Negative witness, second single.** Without the uniqueness "`v` is a candidate only
    in `c`", the placement is not justified: on the empty state of a full-house scope,
    `v` is a candidate in **every** cell of the scope, and the other permutation is a
    compatible solution. -/
theorem witness_hidden_single_not_justified :
    ¬ Justified ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (candidateBoard ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
        (State.empty : State (Fin 2) (Fin 2)))
      (Effect.place 0 0) := by
  intro h
  have hcompat : Board.Compatible ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (candidateBoard ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
        (State.empty : State (Fin 2) (Fin 2)))
      (fun x => if x = 0 then (1 : Fin 2) else 0) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl : s = Finset.univ := by simpa using hs
      intro c c' _ _ heq
      fin_cases c <;> fin_cases c' <;> simp_all
    · intro c v hv
      change State.empty c = some v at hv
      exact absurd hv (by simp [State.empty])
    · intro c
      refine Or.inr ⟨rfl, ?_⟩
      intro c' _
      simp [State.empty]
  cases h with
  | place _hfree hf =>
      have hval : (1 : Fin 2) = 0 := hf _ hcompat
      exact absurd hval (by decide)

end Sudoku_en
