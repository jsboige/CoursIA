import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en

/-!
# Sudoku.Rectangles — the unique rectangle

Tranche T5h de #31021, issue fille #31896 — first step: canonical type 1 of
`unique_rectangle`; types 2–6, `hidden_rectangle` and `avoidable_rectangle`
(which requires uniqueness of the **initial** state, not the current state)
will follow in this module.

Three vacant corners have only two shared candidates. If the fourth took one
of them, swapping the values at all four corners would give a second compatible
solution. The pattern spans exactly two blocks: each affected house contains an
edge, not an isolated corner. The two-solution example shows why
`State.HasUniqueSolution` is necessary.
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- The four corners, in order `A, B, C, D`, with `A, B` in the first column. -/
def rectangleCorners [DecidableEq ι] (corner : Fin 4 → ι) : Finset ι :=
  {corner 0, corner 1, corner 2, corner 3}

/-- The horizontal edge in row `i`. -/
def rectangleRowEdge [DecidableEq ι] (corner : Fin 4 → ι) (i : Fin 2) : Finset ι :=
  if i = 0 then {corner 0, corner 2} else {corner 1, corner 3}

/-- The vertical edge in column `i`. -/
def rectangleColEdge [DecidableEq ι] (corner : Fin 4 → ι) (i : Fin 2) : Finset ι :=
  if i = 0 then {corner 0, corner 1} else {corner 2, corner 3}

/-- Two-block geometry expressed by intersections with scopes. Abstract scopes
    do not carry row, column, or block labels: we name the six houses and check
    any additional scope as well. -/
structure RectangleGeometry [DecidableEq ι] (scopes : Scopes ι) where
  /-- The four ordered corners. -/
  corner : Fin 4 → ι
  /-- The four corners are distinct. -/
  corner_inj : Function.Injective corner
  /-- The two rows. -/
  rows : Fin 2 → Finset ι
  /-- The two columns. -/
  cols : Fin 2 → Finset ι
  /-- The two blocks meeting the rectangle. -/
  blocks : Fin 2 → Finset ι
  /-- All six houses are grid scopes. -/
  houses_mem : ∀ i, rows i ∈ scopes ∧ cols i ∈ scopes ∧ blocks i ∈ scopes
  /-- A row meets the rectangle in its horizontal edge. -/
  row_cut : ∀ i, rows i ∩ rectangleCorners corner = rectangleRowEdge corner i
  /-- A column meets the rectangle in its vertical edge. -/
  col_cut : ∀ i, cols i ∩ rectangleCorners corner = rectangleColEdge corner i
  /-- The blocks partition the corners along either rows or columns. -/
  block_cut : (∀ i, blocks i ∩ rectangleCorners corner = rectangleRowEdge corner i) ∨
    (∀ i, blocks i ∩ rectangleCorners corner = rectangleColEdge corner i)
  /-- No scope meets the rectangle in a lone corner, a diagonal, or all four corners. -/
  scope_cut : ∀ s ∈ scopes, s ∩ rectangleCorners corner = ∅ ∨
    (∃ i, s ∩ rectangleCorners corner = rectangleRowEdge corner i) ∨
    (∃ i, s ∩ rectangleCorners corner = rectangleColEdge corner i)

/-- The type 1 unique rectangle premise: three tight corners and a fourth vacant
    corner targeted for elimination of both shared values. -/
structure UniqueRectangle [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) where
  /-- The two-block rectangle. -/
  geometry : RectangleGeometry scopes
  /-- The first shared value. -/
  a : V
  /-- The second shared value. -/
  b : V
  /-- The two values are distinct. -/
  values_ne : a ≠ b
  /-- No corner holds a fixed value. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- The three corners other than `D` have only the two shared values. -/
  tight : ∀ i : Fin 4, i ≠ 3 → ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b
  /-- Corner `D` has both candidates to be eliminated. -/
  target_cands : State.Candidate scopes st (geometry.corner 3) a ∧
    State.Candidate scopes st (geometry.corner 3) b

/-- In an affected scope, each corner has a different corner as its partner. -/
theorem RectangleGeometry.partner [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) {s : Finset ι} (hs : s ∈ scopes)
    {x : ι} (hx : x ∈ s) (hxc : x ∈ rectangleCorners G.corner) :
    ∃ z ∈ s, z ∈ rectangleCorners G.corner ∧ x ≠ z := by
  have hxcut := Finset.mem_inter.mpr ⟨hx, hxc⟩
  have fromEdge (i j : Fin 4) (hij : i ≠ j)
      (he : s ∩ rectangleCorners G.corner = {G.corner i, G.corner j}) :
      ∃ z ∈ s, z ∈ rectangleCorners G.corner ∧ x ≠ z := by
    have hne : G.corner i ≠ G.corner j := fun h => hij (G.corner_inj h)
    have hp : G.corner i ∈ s ∩ rectangleCorners G.corner := by rw [he]; simp
    have hq : G.corner j ∈ s ∩ rectangleCorners G.corner := by rw [he]; simp
    have hmem : x = G.corner i ∨ x = G.corner j := by simpa [he] using hxcut
    rcases hmem with h | h
    · exact ⟨G.corner j, (Finset.mem_inter.mp hq).1, (Finset.mem_inter.mp hq).2,
        fun e => hne (h.symm.trans e)⟩
    · exact ⟨G.corner i, (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2,
        fun e => hne.symm (h.symm.trans e)⟩
  rcases G.scope_cut s hs with he | ⟨i, he⟩ | ⟨i, he⟩
  · rw [he] at hxcut
    simp at hxcut
  · by_cases hi : i = 0
    · exact fromEdge 0 2 (by decide) (by simpa [rectangleRowEdge, hi] using he)
    · exact fromEdge 1 3 (by decide) (by simpa [rectangleRowEdge, hi] using he)
  · by_cases hi : i = 0
    · exact fromEdge 0 1 (by decide) (by simpa [rectangleColEdge, hi] using he)
    · exact fromEdge 2 3 (by decide) (by simpa [rectangleColEdge, hi] using he)

/-- The transposition of the two values, acting as the identity elsewhere. -/
private def rectangleSwap [DecidableEq V] (a b v : V) : V :=
  if v = a then b else if v = b then a else v

/-- Applying the transposition twice restores the original value. -/
private theorem rectangleSwap_involutive [DecidableEq V] {a b : V} (hab : a ≠ b) (v : V) :
    rectangleSwap a b (rectangleSwap a b v) = v := by
  by_cases ha : v = a
  · simp [rectangleSwap, ha, hab.symm]
  · by_cases hb : v = b <;> simp [rectangleSwap, ha, hb, hab.symm]

/-- The completed pattern is deadly: swapping the two values on the four corners
    yields a distinct compatible solution. Nothing changes outside the corners. -/
theorem UniqueRectangle.exists_swapped [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (σ : Solution ι V) (hσ : State.Compatible scopes st σ)
    (hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b) :
    ∃ τ, State.Compatible scopes st τ ∧ τ ≠ σ := by
  let corners := rectangleCorners R.geometry.corner
  let τ : Solution ι V := fun x =>
    if x ∈ corners then rectangleSwap R.a R.b (σ x) else σ x
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro s hs x y hx hy heq
    have had := hσ.1 s hs
    -- A swapped value was already carried by the partner in the same house.
    have mixed (p q : ι) (hp : p ∈ s) (hq : q ∈ s)
        (hpc : p ∈ corners) (hqc : q ∉ corners) (h : τ p = τ q) : False := by
      obtain ⟨z, hzs, hzc, hpz⟩ := R.geometry.partner hs hp hpc
      have hd : σ p ≠ σ z := fun e => hpz (had hp hzs e)
      have hswap : rectangleSwap R.a R.b (σ p) = σ z := by
        rcases hvals p hpc with hpa | hpb <;> rcases hvals z hzc with hza | hzb
        · exact (hd (hpa.trans hza.symm)).elim
        · simp [rectangleSwap, hpa, hzb]
        · simp [rectangleSwap, hpb, hza, R.values_ne.symm]
        · exact (hd (hpb.trans hzb.symm)).elim
      have hzq : σ z = σ q := by
        simpa only [τ, if_pos hpc, if_neg hqc, hswap] using h
      exact hqc ((had hzs hq hzq) ▸ hzc)
    by_cases hxc : x ∈ corners <;> by_cases hyc : y ∈ corners
    · apply had hx hy
      have h : rectangleSwap R.a R.b (σ x) = rectangleSwap R.a R.b (σ y) := by
        simpa only [τ, if_pos hxc, if_pos hyc] using heq
      simpa only [rectangleSwap_involutive R.values_ne] using
        congrArg (rectangleSwap R.a R.b) h
    · exact (mixed x y hx hy hxc hyc heq).elim
    · exact (mixed y x hy hx hyc hxc heq.symm).elim
    · exact had hx hy (by simpa only [τ, if_neg hxc, if_neg hyc] using heq)
  · intro x v hv
    by_cases hx : x ∈ corners
    · rw [R.free x hx] at hv
      cases hv
    · simpa only [τ, if_neg hx] using hσ.2 x v hv
  · intro heq
    have hmem : R.geometry.corner 3 ∈ corners := by simp [corners, rectangleCorners]
    have h := congrArg (fun f : Solution ι V => f (R.geometry.corner 3)) heq
    change τ (R.geometry.corner 3) = σ (R.geometry.corner 3) at h
    rcases hvals _ hmem with hv | hv
    · apply R.values_ne.symm
      simpa [τ, hmem, hv, rectangleSwap] using h
    · apply R.values_ne
      simpa [τ, hmem, hv, rectangleSwap, R.values_ne.symm] using h

/-- **Type 1.** With uniqueness, the fourth corner takes neither shared value.
    Apply the theorem once per value. -/
theorem unique_rectangle_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.a ∨ v = R.b) (htarget : c' = R.geometry.corner 3) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  subst c'
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have htight (i : Fin 4) (hi : i ≠ 3) : σ (R.geometry.corner i) = R.a ∨
      σ (R.geometry.corner i) = R.b := by
    have hm : R.geometry.corner i ∈ rectangleCorners R.geometry.corner := by
      fin_cases i <;> simp [rectangleCorners]
    exact (R.tight i hi _).mp (State.candidate_of_compatible hstate (R.free _ hm))
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact htight 0 (by decide)
    · exact htight 1 (by decide)
    · exact htight 2 (by decide)
    · rw [hval]
      exact hv
  obtain ⟨τ, hτ, hne⟩ := R.exists_swapped σ hstate hvals
  obtain ⟨σ₀, _, hunique⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((hunique τ hτ).trans (hunique σ hstate).symm)

/-- A type 1 elimination preserves exactly the compatible solutions. -/
theorem unique_rectangle_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.a ∨ v = R.b) (htarget : c' = R.geometry.corner 3) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_elim_justified R hUniq c' v hv htarget)

/-! ## Witnesses

Cell `5` shares the second block with two of the corners. It sees clues `6`
and `7`, but target `3` does not. Clue `4 = 2` makes the first three corners
tight without affecting the target. Changing clue `7` from `2` to `0` preserves
the candidate pattern but allows both swapped solutions.
-/

/-- Two rows, two columns, two blocks, and two auxiliary scopes. -/
def rectangleExampleScopes : Scopes (Fin 8) :=
  {({0, 2, 4} : Finset (Fin 8)), {1, 3}, {0, 1}, {2, 3}, {0, 1, 4}, {2, 3, 5}, {5, 6}, {5, 7}}

/-- The example clues, with a parameter for the value at `7`. -/
def rectangleExampleState (clue : Fin 3) : State (Fin 8) (Fin 3) :=
  fun x => if x = 4 then some 2 else if x = 6 then some 1 else if x = 7 then some clue else none

/-- The four corners are numbered `0` through `3`. -/
private def rectangleExampleCorner (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩

/-- The example blocks follow the columns of the rectangle. -/
def rectangleExampleGeometry : RectangleGeometry rectangleExampleScopes where
  corner := rectangleExampleCorner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 8 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3}
  cols := fun i => if i = 0 then {0, 1} else {2, 3}
  blocks := fun i => if i = 0 then {0, 1, 4} else {2, 3, 5}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inr (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleExampleScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Decide peer relations by searching the finite type of example scopes. -/
local instance rectangleExamplePeerDecidable (x y : Fin 8) :
    Decidable (IsPeer rectangleExampleScopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleExampleScopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Decide candidates by checking all eight cells of the example. -/
local instance rectangleExampleCandidateDecidable (clue : Fin 3) (x : Fin 8) (v : Fin 3) :
    Decidable (State.Candidate rectangleExampleScopes (rectangleExampleState clue) x v) := by
  unfold State.Candidate
  infer_instance

/-- Decide compatibility of a given assignment without enumerating solutions. -/
local instance rectangleExampleCompatibleDecidable (clue : Fin 3) (σ : Solution (Fin 8) (Fin 3)) :
    Decidable (State.Compatible rectangleExampleScopes (rectangleExampleState clue) σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleExampleScopes, ∀ x y : Fin 8,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleExampleState clue x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Three tight corners and both target candidates, for any clue at `7`. -/
def rectangleExamplePremises (clue : Fin 3) :
    UniqueRectangle rectangleExampleScopes (rectangleExampleState clue) where
  geometry := rectangleExampleGeometry
  a := 0
  b := 1
  values_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleExampleCorner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  tight := by
    intro i hi v
    fin_cases i <;> first
      | exact (hi rfl).elim
      | fin_cases clue <;> fin_cases v <;> decide
  target_cands := by fin_cases clue <;> decide

/-- An example assignment: cells `1` and `2` have the same value. -/
private def rectangleExampleSolution (clue a b d y : Fin 3) : Solution (Fin 8) (Fin 3) :=
  fun x => if x = 0 then a else if x = 1 ∨ x = 2 then b else if x = 3 then d
    else if x = 4 then 2 else if x = 5 then y else if x = 6 then 1 else clue

/-- Two peers in the example carry different values in any solution. -/
private theorem rectangleExample_ne {clue : Fin 3} {σ : Solution (Fin 8) (Fin 3)}
    (hσ : State.Compatible rectangleExampleScopes (rectangleExampleState clue) σ)
    {x y : Fin 8} (hpeer : IsPeer rectangleExampleScopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- The local equalities and exclusions used to count compatible solutions. -/
private theorem rectangleExample_constraints {clue : Fin 3} {σ : Solution (Fin 8) (Fin 3)}
    (hσ : State.Compatible rectangleExampleScopes (rectangleExampleState clue) σ) :
    σ 4 = 2 ∧ σ 6 = 1 ∧ σ 7 = clue ∧
    σ 0 ≠ 2 ∧ σ 1 ≠ 2 ∧ σ 2 ≠ 2 ∧ σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧
    σ 2 ≠ σ 3 ∧ σ 2 ≠ σ 5 ∧ σ 3 ≠ σ 5 ∧ σ 5 ≠ 1 ∧ σ 5 ≠ clue := by
  have h4 : σ 4 = 2 := hσ.2 4 2 rfl
  have h6 : σ 6 = 1 := hσ.2 6 1 rfl
  have h7 : σ 7 = clue := hσ.2 7 clue rfl
  refine ⟨h4, h6, h7, ?_, ?_, ?_, rectangleExample_ne hσ (by decide),
    rectangleExample_ne hσ (by decide), rectangleExample_ne hσ (by decide),
    rectangleExample_ne hσ (by decide), rectangleExample_ne hσ (by decide),
    rectangleExample_ne hσ (by decide), ?_, ?_⟩
  · rw [← h4]; exact rectangleExample_ne hσ (by decide)
  · rw [← h4]; exact rectangleExample_ne hσ (by decide)
  · rw [← h4]; exact rectangleExample_ne hσ (by decide)
  · rw [← h6]; exact rectangleExample_ne hσ (by decide)
  · rw [← h7]; exact rectangleExample_ne hσ (by decide)

/-- The unique witness assignment: the corners carry `0, 1, 1, 2`. -/
def rectangleWitnessSolution : Solution (Fin 8) (Fin 3) := rectangleExampleSolution 2 0 1 2 0

/-- The witness with clue `7 = 2` has exactly one compatible solution. -/
theorem rectangleWitness_unique :
    State.HasUniqueSolution rectangleExampleScopes (rectangleExampleState 2) := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleWitnessSolution, by decide, ?_⟩
  intro σ hσ
  obtain ⟨h4, h6, h7, _, _, h2, h01, h02, _, h23, h25, h35, h5a, h5b⟩ :=
    rectangleExample_constraints hσ
  have h5 : σ 5 = 0 :=
    (by decide : ∀ y : Fin 3, y ≠ 1 → y ≠ 2 → y = 0) _ h5a h5b
  have h25' : σ 2 ≠ 0 := h5 ▸ h25
  have h35' : σ 3 ≠ 0 := h5 ▸ h35
  have hc : σ 2 = 1 :=
    (by decide : ∀ c : Fin 3, c ≠ 2 → c ≠ 0 → c = 1) _ h2 h25'
  have hd : σ 3 = 2 :=
    (by decide : ∀ d : Fin 3, d ≠ 0 → (1 : Fin 3) ≠ d → d = 2) _ h35' (hc ▸ h23)
  have ha : σ 0 = 0 := by
    have h0 := (rectangleExample_constraints hσ).2.2.2.1
    exact (by decide : ∀ a : Fin 3, a ≠ 2 → a ≠ 1 → a = 0) _ h0 (hc ▸ h02)
  have hb : σ 1 = 1 := by
    have h1 := (rectangleExample_constraints hσ).2.2.2.2.1
    exact (by decide : ∀ b : Fin 3, b ≠ 2 → (0 : Fin 3) ≠ b → b = 1) _ h1 (ha ▸ h01)
  funext i
  fin_cases i <;> simp [rectangleWitnessSolution, rectangleExampleSolution, *]

/-- The target corner has exactly three candidates before the step. -/
theorem rectangleWitness_target (v : Fin 3) :
    State.Candidate rectangleExampleScopes (rectangleExampleState 2) 3 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> decide

/-- Type 1 justifies each elimination in the witness. -/
theorem witness_unique_rectangle_fires (v : Fin 3) (hv : v = 0 ∨ v = 1) :
    Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes (rectangleExampleState 2))
      (Effect.elim 3 v) :=
  unique_rectangle_elim_justified (rectangleExamplePremises 2) rectangleWitness_unique 3 v hv rfl

/-- Each eliminated value is a candidate before the step and not afterward. -/
theorem witness_unique_rectangle_mords (v : Fin 3) (hv : v = 0 ∨ v = 1) :
    (candidateBoard rectangleExampleScopes (rectangleExampleState 2)).cands 3 v ∧
    ¬ (Effect.apply (candidateBoard rectangleExampleScopes (rectangleExampleState 2))
      (Effect.elim 3 v)).cands 3 v := by
  refine ⟨Or.inr ((rectangleWitness_target v).mpr ?_), ?_⟩
  · rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp [Effect.apply_elim]

/-! ## Counterexample: dropping the uniqueness hypothesis -/

/-- The counterexample retains the same pattern: only the clue at `7` changes. -/
def twoSolutionRectangle : UniqueRectangle rectangleExampleScopes (rectangleExampleState 0) :=
  rectangleExamplePremises 0

/-- First counterexample solution: the target has value `0`. -/
def rectangleSolutionZero : Solution (Fin 8) (Fin 3) := rectangleExampleSolution 0 0 1 0 2

/-- Second counterexample solution: the target has value `1`. -/
def rectangleSolutionOne : Solution (Fin 8) (Fin 3) := rectangleExampleSolution 0 1 0 1 2

/-- The counterexample has these two distinct compatible solutions and no others. -/
theorem rectangle_exactly_two_solutions :
    rectangleSolutionZero ≠ rectangleSolutionOne ∧
    ∀ σ, State.Compatible rectangleExampleScopes (rectangleExampleState 0) σ ↔
      σ = rectangleSolutionZero ∨ σ = rectangleSolutionOne := by
  refine ⟨?_, ?_⟩
  · intro h
    have he : (0 : Fin 3) = 1 := congrArg (fun σ : Solution (Fin 8) (Fin 3) => σ 3) h
    exact absurd he (by decide)
  · intro σ
    constructor
    · intro hσ
      obtain ⟨h4, h6, h7, h0, h1, h2, h01, h02, h13, _, _, h35, h5a, h5b⟩ :=
        rectangleExample_constraints hσ
      have h5 : σ 5 = 2 :=
        (by decide : ∀ y : Fin 3, y ≠ 1 → y ≠ 0 → y = 2) _ h5a h5b
      have h3 : σ 3 ≠ 2 := h5 ▸ h35
      have hpattern : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨
          (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0 ∧ σ 3 = 1) :=
        (by decide : ∀ a b c d : Fin 3,
          a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → a ≠ b → a ≠ c → b ≠ d →
          (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1))
          _ _ _ _ h0 h1 h2 h3 h01 h02 h13
      rcases hpattern with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · left
        funext i
        fin_cases i <;> simp [rectangleSolutionZero, rectangleExampleSolution, *]
      · right
        funext i
        fin_cases i <;> simp [rectangleSolutionOne, rectangleExampleSolution, *]
    · rintro (rfl | rfl) <;> decide

/-- Without uniqueness, the solution carrying the target value refutes elimination. -/
theorem counterexample_unique_rectangle_without_uniqueness (v : Fin 3) (hv : v = 0 ∨ v = 1) :
    ¬ Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes (rectangleExampleState 0))
      (Effect.elim 3 v) := by
  intro h
  cases h with
  | elim hf =>
    rcases hv with rfl | rfl
    · have hσ := (rectangle_exactly_two_solutions.2 rectangleSolutionZero).mpr (Or.inl rfl)
      exact hf rectangleSolutionZero ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl
    · have hσ := (rectangle_exactly_two_solutions.2 rectangleSolutionOne).mpr (Or.inr rfl)
      exact hf rectangleSolutionOne ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

end Sudoku_en
