import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en

/-!
# Sudoku.Rectangles — the unique rectangle

Tranche T5h de #31021, issue fille #31896 — canonical type 1 of `unique_rectangle`,
the hidden unique rectangle (`hidden_rectangle`), and type 1 of the avoidable
rectangle (`avoidable_rectangle`, which requires uniqueness of the **initial**
state, not of the current state) are formalized here. Types 2–6 will follow.

Three vacant corners have only two shared candidates. If the fourth took one
of them, swapping the values at all four corners would give a second compatible
solution. The pattern spans exactly two blocks: each affected house contains an
edge, not an isolated corner. The two-solution example shows why
`State.HasUniqueSolution` is necessary.

The hidden unique rectangle has different premises: the diagonal corner is
**tight**, the target `D` may only carry `a` or `b`, and `a` has no place in the
row or the column of `D` outside the corners. The witness grid shows the rule
firing; the counterexample grid shows the uniqueness hypothesis to be necessary.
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
    yields a distinct compatible solution. Nothing changes outside the corners.

    The lemma is stated at the level of the **geometry**: it depends only on the
    shape of the rectangle and on the two swapped values. Every uniqueness rule
    uses it — type 1, but also the hidden unique rectangle, whose premises differ
    while the swapping argument does not. -/
theorem RectangleGeometry.exists_swapped [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {initial current : State ι V} (G : RectangleGeometry scopes)
    (a b : V) (hab : a ≠ b) (σ : Solution ι V)
    (hσ : State.Compatible scopes current σ) (hext : State.Extends initial current)
    (hfree : ∀ x ∈ rectangleCorners G.corner, initial x = none)
    (hvals : ∀ x ∈ rectangleCorners G.corner, σ x = a ∨ σ x = b) :
    ∃ τ, State.Compatible scopes initial τ ∧ τ ≠ σ := by
  let corners := rectangleCorners G.corner
  let τ : Solution ι V := fun x =>
    if x ∈ corners then rectangleSwap a b (σ x) else σ x
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro s hs x y hx hy heq
    have had := hσ.1 s hs
    -- A swapped value was already carried by the partner in the same house.
    have mixed (p q : ι) (hp : p ∈ s) (hq : q ∈ s)
        (hpc : p ∈ corners) (hqc : q ∉ corners) (h : τ p = τ q) : False := by
      obtain ⟨z, hzs, hzc, hpz⟩ := G.partner hs hp hpc
      have hd : σ p ≠ σ z := fun e => hpz (had hp hzs e)
      have hswap : rectangleSwap a b (σ p) = σ z := by
        rcases hvals p hpc with hpa | hpb <;> rcases hvals z hzc with hza | hzb
        · exact (hd (hpa.trans hza.symm)).elim
        · simp [rectangleSwap, hpa, hzb]
        · simp [rectangleSwap, hpb, hza, hab.symm]
        · exact (hd (hpb.trans hzb.symm)).elim
      have hzq : σ z = σ q := by
        simpa only [τ, if_pos hpc, if_neg hqc, hswap] using h
      exact hqc ((had hzs hq hzq) ▸ hzc)
    by_cases hxc : x ∈ corners <;> by_cases hyc : y ∈ corners
    · apply had hx hy
      have h : rectangleSwap a b (σ x) = rectangleSwap a b (σ y) := by
        simpa only [τ, if_pos hxc, if_pos hyc] using heq
      simpa only [rectangleSwap_involutive hab] using
        congrArg (rectangleSwap a b) h
    · exact (mixed x y hx hy hxc hyc heq).elim
    · exact (mixed y x hy hx hyc hxc heq.symm).elim
    · exact had hx hy (by simpa only [τ, if_neg hxc, if_neg hyc] using heq)
  · intro x v hv
    by_cases hx : x ∈ corners
    · rw [hfree x hx] at hv
      cases hv
    · simpa only [τ, if_neg hx] using hσ.2 x v (hext x v hv)
  · intro heq
    have hmem : G.corner 3 ∈ corners := by simp [corners, rectangleCorners]
    have h := congrArg (fun f : Solution ι V => f (G.corner 3)) heq
    change τ (G.corner 3) = σ (G.corner 3) at h
    rcases hvals _ hmem with hv | hv
    · apply hab.symm
      simpa [τ, hmem, hv, rectangleSwap] using h
    · apply hab
      simpa [τ, hmem, hv, rectangleSwap, hab.symm] using h

/-- The completed pattern is deadly, for the unique rectangle: swapping the two
    values on the four corners yields a distinct compatible solution. -/
theorem UniqueRectangle.exists_swapped [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (σ : Solution ι V) (hσ : State.Compatible scopes st σ)
    (hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b) :
    ∃ τ, State.Compatible scopes st τ ∧ τ ≠ σ :=
  RectangleGeometry.exists_swapped R.geometry R.a R.b R.values_ne σ hσ
    (fun _ _ h => h) R.free hvals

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

/-- The counterexample admits these two solutions, distinct, and no other. -/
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

/-- Without uniqueness, the solution carrying the targeted value refutes the elimination. -/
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

/-! ## The type 2 unique rectangle

Type 2 of the unique rectangle (`unique_rectangle` rule of `inference_trace.py`,
`_ur_step`): **two loose corners** carry the same three candidates
`{a, b, c}`, the **two tight corners** carry only `{a, b}`.

The conclusion of the Python code is the elimination of `c` from the **vacant
cells that see both loose corners**. Under the uniqueness hypothesis it is
proved like the type 1 one: a cell that sees both loose corners cannot carry
`c` — it sees that corner, so it carries another value; the two tight corners
carry only `a` and `b`; the four corners therefore carry only `a` and `b`, and
swapping the two values on the four corners would give a second compatible
solution. Uniqueness is contradicted.

The model below eliminates `2` from cell `6`, which sees the loose corners `0`
and `1` through the scope `{0, 1, 6}`.
-/

/-- The premises of the type 2 unique rectangle: two loose corners carrying the
    same three candidates `{a, b, c}`, two tight corners carrying `{a, b}`. -/
structure UniqueRectangleType2 [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) where
  /-- The rectangle across two blocks. -/
  geometry : RectangleGeometry scopes
  /-- The first shared value. -/
  a : V
  /-- The second shared value. -/
  b : V
  /-- The third value, the one the loose corners carry. -/
  c : V
  /-- The two shared values are distinct. -/
  ab_ne : a ≠ b
  /-- `a` and `c` are distinct. -/
  ac_ne : a ≠ c
  /-- `b` and `c` are distinct. -/
  bc_ne : b ≠ c
  /-- No corner carries a fixed value. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- The two loose corners. -/
  loose : Finset (Fin 4)
  /-- The two tight corners. -/
  tight : Finset (Fin 4)
  /-- There are two loose corners. -/
  loose_card : loose.card = 2
  /-- There are two tight corners. -/
  tight_card : tight.card = 2
  /-- The loose and tight corners cover the four corners. -/
  cover : loose ∪ tight = Finset.univ
  /-- No corner is both loose and tight. -/
  disjoint : loose ∩ tight = ∅
  /-- A loose corner carries exactly `{a, b, c}`. -/
  loose_cands : ∀ i ∈ loose, ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b ∨ v = c
  /-- A tight corner carries exactly `{a, b}`. -/
  tight_cands : ∀ i ∈ tight, ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b

/-- **Type 2.** Under the uniqueness hypothesis, a cell that sees the two loose
    corners cannot carry the value `c`: the value `c` is eliminated from the
    vacant cells that see both of them. -/
theorem unique_rectangle_type2_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType2 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v = R.c)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim x v) := by
  subst v
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have hmem (i : Fin 4) : R.geometry.corner i ∈ rectangleCorners R.geometry.corner := by
    fin_cases i <;> simp [rectangleCorners]
  have hsplit (i : Fin 4) : i ∈ R.loose ∨ i ∈ R.tight := by
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    rw [← R.cover] at hi
    exact Finset.mem_union.mp hi
  -- A loose corner does not carry `c`: the target cell carries it, and two cells
  -- that see each other carry distinct values.
  have hnotc (i : Fin 4) (hi : i ∈ R.loose) : σ (R.geometry.corner i) ≠ R.c := by
    intro heq
    obtain ⟨hne', s, hs, hxs, hci⟩ := hxpeer i hi
    exact hne' (hstate.1 s hs hxs hci (hval.trans heq.symm))
  -- The four corners carry only `a` and `b`.
  have hcorner (i : Fin 4) :
      σ (R.geometry.corner i) = R.a ∨ σ (R.geometry.corner i) = R.b := by
    rcases hsplit i with hl | ht
    · rcases (R.loose_cands i hl _).mp (State.candidate_of_compatible hstate (R.free _ (hmem i)))
        with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · exact absurd hc (hnotc i hl)
    · exact (R.tight_cands i ht _).mp (State.candidate_of_compatible hstate (R.free _ (hmem i)))
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner 1
    · exact hcorner 2
    · exact hcorner 3
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)

/-- A type 2 elimination preserves exactly the compatible solutions. -/
theorem unique_rectangle_type2_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType2 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v = R.c)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i)) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim x v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type2_elim_justified R hUniq x v hv hxpeer)

/-! ### The type 2 witness

The model is a lattice of twelve cells: two rows of three (`{0, 2, 4}` and
`{1, 3, 5}`), two columns of three (`{0, 1, 6}` and `{2, 3, 7}`), two blocks of
three (`{0, 1, 8}` and `{2, 3, 9}`) and two auxiliary scopes (`{4, 10}` and
`{4, 11}`). The corners are `0, 1, 2, 3`: `0` and `1` form the left vertical
edge, `2` and `3` the right vertical edge; the blocks therefore cut the
rectangle along its columns.

The corners `0` and `1` are the **loose** ones (candidates `{0, 1, 2}`), the
corners `2` and `3` are the **tight** ones (candidates `{0, 1}`): the clue
`9 = 2` tightens them, since they lie in the scope `{2, 3, 9}`. The clues
`10 = 1` and `11 = 2` tighten cell `4`, which is not a corner. Cell `6` sees
both loose corners `0` and `1` through the scope `{0, 1, 6}`: it is the target
of the elimination.
-/

/-- The scopes of the type 2 model. -/
def rectangleType2Scopes : Scopes (Fin 12) :=
  {({0, 2, 4} : Finset (Fin 12)), {1, 3, 5}, {0, 1, 6}, {2, 3, 7},
    {0, 1, 8}, {2, 3, 9}, {4, 10}, {4, 11}}

/-- The state of the witness: cell `9` carries `2`, cell `10` carries `1`, cell
    `11` carries `2`. -/
def rectangleType2State : State (Fin 12) (Fin 3) :=
  fun x => if x = 9 then some 2 else if x = 10 then some 1 else if x = 11 then some 2 else none

/-- The state of the counterexample: cell `11` is vacant. -/
def rectangleType2CounterState : State (Fin 12) (Fin 3) :=
  fun x => if x = 9 then some 2 else if x = 10 then some 1 else none

/-- The four corners of the model: `0`, `1`, `2`, `3`. -/
private def rectangleType2Corner (i : Fin 4) : Fin 12 := ⟨i.val, by omega⟩

/-- The geometry of the model: the blocks follow the columns of the rectangle. -/
def rectangleType2Geometry : RectangleGeometry rectangleType2Scopes where
  corner := rectangleType2Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 12 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 6} else {2, 3, 7}
  blocks := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inr (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType2Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Deciding pairs by search in the finite type of the scopes of the model. -/
local instance rectangleType2PeerDecidable (x y : Fin 12) :
    Decidable (IsPeer rectangleType2Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType2Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Deciding candidates by traversal of the twelve cells of the model. -/
local instance rectangleType2CandidateDecidable (x : Fin 12) (v : Fin 3) :
    Decidable (State.Candidate rectangleType2Scopes rectangleType2State x v) := by
  unfold State.Candidate
  infer_instance

/-- Deciding the compatibility of a given assignment, without enumerating the solutions. -/
local instance rectangleType2CompatibleDecidable (σ : Solution (Fin 12) (Fin 3)) :
    Decidable (State.Compatible rectangleType2Scopes rectangleType2State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType2Scopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType2State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The premises of type 2 on the witness: the corners `0` and `1` are loose, the
    corners `2` and `3` are tight, and the targeted value is `2`. -/
def rectangleType2Premises : UniqueRectangleType2 rectangleType2Scopes rectangleType2State where
  geometry := rectangleType2Geometry
  a := 0
  b := 1
  c := 2
  ab_ne := by decide
  ac_ne := by decide
  bc_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType2Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 1}
  tight := {2, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide

/-- The unique assignment of the witness: the corners carry `2, 1, 1, 0`. -/
def rectangleType2WitnessSolution : Solution (Fin 12) (Fin 3) :=
  fun x => if x = 0 then 2 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 0 else if x = 5 then 2 else if x = 6 then 0 else if x = 7 then 2
    else if x = 8 then 0 else if x = 9 then 2 else if x = 10 then 1 else 2

/-- Two peers of the model carry different values in a solution. -/
private theorem rectangleType2_ne {σ : Solution (Fin 12) (Fin 3)}
    (hσ : State.Compatible rectangleType2Scopes rectangleType2State σ)
    {x y : Fin 12} (hpeer : IsPeer rectangleType2Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- The witness admits exactly one compatible solution. -/
theorem rectangleType2Witness_unique :
    State.HasUniqueSolution rectangleType2Scopes rectangleType2State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType2WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h9 : σ 9 = 2 := hσ.2 9 2 rfl
  have h10 : σ 10 = 1 := hσ.2 10 1 rfl
  have h11 : σ 11 = 2 := hσ.2 11 2 rfl
  have h4 : σ 4 = 0 := by
    have h4a : σ 4 ≠ 1 := by rw [← h10]; exact rectangleType2_ne hσ (by decide)
    have h4b : σ 4 ≠ 2 := by rw [← h11]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h4a h4b
  have h2 : σ 2 = 1 := by
    have h2a : σ 2 ≠ 0 := by rw [← h4]; exact rectangleType2_ne hσ (by decide)
    have h2b : σ 2 ≠ 2 := by rw [← h9]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 2 → z = 1) _ h2a h2b
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 1 := by rw [← h2]; exact rectangleType2_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h9]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h3a h3b
  have h0 : σ 0 = 2 := by
    have h0a : σ 0 ≠ 0 := by rw [← h4]; exact rectangleType2_ne hσ (by decide)
    have h0b : σ 0 ≠ 1 := by rw [← h2]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2) _ h0a h0b
  have h1 : σ 1 = 1 := by
    have h1a : σ 1 ≠ 0 := by rw [← h3]; exact rectangleType2_ne hσ (by decide)
    have h1b : σ 1 ≠ 2 := by rw [← h0]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 2 → z = 1) _ h1a h1b
  have h5 : σ 5 = 2 := by
    have h5a : σ 5 ≠ 0 := by rw [← h3]; exact rectangleType2_ne hσ (by decide)
    have h5b : σ 5 ≠ 1 := by rw [← h1]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2) _ h5a h5b
  have h6 : σ 6 = 0 := by
    have h6a : σ 6 ≠ 1 := by rw [← h1]; exact rectangleType2_ne hσ (by decide)
    have h6b : σ 6 ≠ 2 := by rw [← h0]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h6a h6b
  have h7 : σ 7 = 2 := by
    have h7a : σ 7 ≠ 0 := by rw [← h3]; exact rectangleType2_ne hσ (by decide)
    have h7b : σ 7 ≠ 1 := by rw [← h2]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2) _ h7a h7b
  have h8 : σ 8 = 0 := by
    have h8a : σ 8 ≠ 1 := by rw [← h1]; exact rectangleType2_ne hσ (by decide)
    have h8b : σ 8 ≠ 2 := by rw [← h0]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h8a h8b
  funext i
  fin_cases i <;> simp [rectangleType2WitnessSolution, *]

/-- Cell `6` carries exactly the three candidates before the step. -/
theorem rectangleType2Witness_target (v : Fin 3) :
    State.Candidate rectangleType2Scopes rectangleType2State 6 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> decide

/-- Cell `6` sees the two loose corners. -/
theorem rectangleType2Witness_peer (i : Fin 4) (hi : i ∈ ({0, 1} : Finset (Fin 4))) :
    IsPeer rectangleType2Scopes 6 (rectangleType2Corner i) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> decide

/-- Type 2 justifies the elimination of `2` at `6` on the witness. -/
theorem rectangleType2Witness_fires :
    Justified rectangleType2Scopes (candidateBoard rectangleType2Scopes rectangleType2State)
      (Effect.elim 6 2) :=
  unique_rectangle_type2_elim_justified rectangleType2Premises rectangleType2Witness_unique 6 2 rfl
    rectangleType2Witness_peer

/-- The value `2` is a candidate at `6` before the step and is not after it. -/
theorem rectangleType2Witness_mords :
    (candidateBoard rectangleType2Scopes rectangleType2State).cands 6 2 ∧
    ¬ (Effect.apply (candidateBoard rectangleType2Scopes rectangleType2State)
      (Effect.elim 6 2)).cands 6 2 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType2State 6 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ## Counterexample: dropping the uniqueness hypothesis

Cell `11` becomes vacant: the pattern is unchanged — the corners `0` and `1`
still carry `{0, 1, 2}`, the corners `2` and `3` still `{0, 1}` — but the grid
admits two solutions, one of which carries the targeted value `2` at `6`. The
elimination is then no longer justified.
-/

/-- Deciding candidates on the state of the counterexample. -/
local instance rectangleType2CounterCandidateDecidable (x : Fin 12) (v : Fin 3) :
    Decidable (State.Candidate rectangleType2Scopes rectangleType2CounterState x v) := by
  unfold State.Candidate
  infer_instance

/-- Deciding compatibility on the state of the counterexample. -/
local instance rectangleType2CounterCompatibleDecidable (σ : Solution (Fin 12) (Fin 3)) :
    Decidable (State.Compatible rectangleType2Scopes rectangleType2CounterState σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType2Scopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType2CounterState x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The premises of type 2 on the state of the counterexample: the pattern is the
    same, cell `11` is simply vacant. -/
def rectangleType2CounterPremises :
    UniqueRectangleType2 rectangleType2Scopes rectangleType2CounterState where
  geometry := rectangleType2Geometry
  a := 0
  b := 1
  c := 2
  ab_ne := by decide
  ac_ne := by decide
  bc_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType2Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 1}
  tight := {2, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide

/-- First solution of the counterexample: cell `6` carries the targeted value `2`. -/
def rectangleType2DeadlySolution : Solution (Fin 12) (Fin 3) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 1
    else if x = 4 then 2 else if x = 5 then 2 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 2 else if x = 10 then 1 else 0

/-- Second solution of the counterexample: cell `6` carries `0`. -/
def rectangleType2OtherSolution : Solution (Fin 12) (Fin 3) :=
  fun x => if x = 0 then 2 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 0 else if x = 5 then 2 else if x = 6 then 0 else if x = 7 then 2
    else if x = 8 then 0 else if x = 9 then 2 else if x = 10 then 1 else 1

/-- The two solutions of the counterexample are distinct. -/
theorem rectangleType2_two_solutions :
    rectangleType2DeadlySolution ≠ rectangleType2OtherSolution := by
  intro h
  have he : (2 : Fin 3) = 0 := congrArg (fun σ : Solution (Fin 12) (Fin 3) => σ 6) h
  exact absurd he (by decide)

/-- Without uniqueness, the solution that carries the targeted value refutes the
    elimination. -/
theorem rectangleType2Counter_not_justified :
    ¬ Justified rectangleType2Scopes
        (candidateBoard rectangleType2Scopes rectangleType2CounterState)
      (Effect.elim 6 2) := by
  intro h
  cases h with
  | elim hf =>
    have hσ : State.Compatible rectangleType2Scopes rectangleType2CounterState
        rectangleType2DeadlySolution := by decide
    exact hf rectangleType2DeadlySolution
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-! ## The type 3 unique rectangle

Type 3 of the unique rectangle (the `unique_rectangle` rule of
`inference_trace.py`, function `_ur_step`): **two loose corners on one line**, a
set `E` of extra values (the candidates of the two loose corners minus the two
shared values `a` and `b`), and `|E| - 1` cells of that line whose candidates
are included in `E`.

The conclusion of the Python code is the elimination of `E` from the cells that
see both loose corners **and** those `|E| - 1` cells. Under the uniqueness
hypothesis, it is proved like the one of type 1: if a targeted cell carried a
value `v` of `E`, the `|E| - 1` cells of the line would occupy exactly the
`|E| - 1` other values of `E` — they are pairwise distinct, all in the same
line —; the two loose corners, which see them, would therefore carry no value
of `E` any more, and the value `v` itself is forbidden to them (they see the
targeted cell); the loose corners would carry only `a` and `b`. The tight
corners carry `a` and `b` by premise: the four corners would therefore carry
only `a` and `b`, and swapping the two values over the four corners would give
a second compatible solution. Uniqueness would be contradicted.

The model below eliminates `2` from cell `6`, which sees the loose corners `0`
and `2` and the cell `4` of their line.
-/

/-- The premise of the type 3 unique rectangle: two loose corners on one line,
    two tight corners, a set of extra values `E`, and `|E| - 1` cells of the
    line whose candidates are included in `E`. -/
structure UniqueRectangleType3 [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) where
  /-- The rectangle over two blocks. -/
  geometry : RectangleGeometry scopes
  /-- The first shared value. -/
  a : V
  /-- The second shared value. -/
  b : V
  /-- The two shared values are distinct. -/
  ab_ne : a ≠ b
  /-- No corner carries a fixed value. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- The two loose corners. -/
  loose : Finset (Fin 4)
  /-- The two tight corners. -/
  tight : Finset (Fin 4)
  /-- There are two loose corners. -/
  loose_card : loose.card = 2
  /-- There are two tight corners. -/
  tight_card : tight.card = 2
  /-- The loose and tight corners cover the four corners. -/
  cover : loose ∪ tight = Finset.univ
  /-- No corner is both loose and tight. -/
  disjoint : loose ∩ tight = ∅
  /-- The line that carries the two loose corners. -/
  line : Finset ι
  /-- The line is a scope of the grid. -/
  line_mem : line ∈ scopes
  /-- The loose corners are on the line. -/
  loose_mem : ∀ i ∈ loose, geometry.corner i ∈ line
  /-- The extra values, apart from `a` and `b`. -/
  extras : Finset V
  /-- No extra value is `a` nor `b`. -/
  extras_ne : ∀ v ∈ extras, v ≠ a ∧ v ≠ b
  /-- There are at least two extra values. -/
  extras_two : 2 ≤ extras.card
  /-- A loose corner carries only `a`, `b` or an extra value. -/
  loose_cands : ∀ i ∈ loose, ∀ v,
    State.Candidate scopes st (geometry.corner i) v → v = a ∨ v = b ∨ v ∈ extras
  /-- A tight corner carries exactly `{a, b}`. -/
  tight_cands : ∀ i ∈ tight, ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b
  /-- The `|E| - 1` cells of the line. -/
  extraCells : Finset ι
  /-- Those cells are on the line. -/
  extraCells_mem : extraCells ⊆ line
  /-- None of those cells is a corner. -/
  extraCells_corners : extraCells ∩ rectangleCorners geometry.corner = ∅
  /-- None of those cells carries a fixed value. -/
  extraCells_free : ∀ x ∈ extraCells, st x = none
  /-- The candidates of those cells are extra values. -/
  extraCells_cands : ∀ x ∈ extraCells, ∀ v,
    State.Candidate scopes st x v → v ∈ extras
  /-- There are `|E| - 1` of those cells. -/
  extraCells_card : extraCells.card = extras.card - 1

/-- **Type 3.** Under the uniqueness hypothesis, a value `v` of the extra values
    cannot be carried by a cell that sees the two loose corners and the
    `|E| - 1` cells of the line: the value `v` is eliminated from those cells. -/
theorem unique_rectangle_type3_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType3 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v ∈ R.extras)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i))
    (hxcell : ∀ y ∈ R.extraCells, IsPeer scopes x y) :
    Justified scopes (candidateBoard scopes st) (Effect.elim x v) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have hmem (i : Fin 4) : R.geometry.corner i ∈ rectangleCorners R.geometry.corner := by
    fin_cases i <;> simp [rectangleCorners]
  have hsplit (i :Fin 4) : i ∈ R.loose ∨ i ∈ R.tight := by
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    rw [← R.cover] at hi
    exact Finset.mem_union.mp hi
  -- The line is a scope: two distinct cells of the line carry distinct values.
  have hline : ∀ u v, u ∈ R.line → v ∈ R.line → σ u = σ v → u = v := by
    intro u v hu hv hEq
    exact hstate.1 R.line R.line_mem hu hv hEq
  -- A cell of the line carries a value of `E`, and never the targeted value.
  have hextras (y : ι) (hy : y ∈ R.extraCells) : σ y ∈ R.extras.erase v := by
    have hcand : State.Candidate scopes st y (σ y) :=
      State.candidate_of_compatible hstate (R.extraCells_free y hy)
    have hinE : σ y ∈ R.extras := R.extraCells_cands y hy _ hcand
    refine Finset.mem_erase.mpr ⟨?_, hinE⟩
    intro hEq
    obtain ⟨hne, s, hs, hxy, hyy⟩ := hxcell y hy
    exact hne (hstate.1 s hs hxy hyy (hval.trans hEq.symm))
  -- The image of the cells of the line is exactly `E` deprived of the targeted
  -- value.
  have hinj : Set.InjOn σ R.extraCells := by
    intro y1 hy1 y2 hy2 hEq
    exact hline y1 y2 (R.extraCells_mem hy1) (R.extraCells_mem hy2) hEq
  have hcardimg : (R.extraCells.image σ).card = R.extraCells.card :=
    Finset.card_image_of_injOn hinj
  have hcarderase : (R.extras.erase v).card = R.extras.card - 1 :=
    Finset.card_erase_of_mem hv
  have himg : R.extraCells.image σ = R.extras.erase v := by
    refine Finset.eq_of_subset_of_card_le (by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact hextras y hy) ?_
    rw [hcardimg, hcarderase, R.extraCells_card]
  -- A loose corner is not one of the cells of the line.
  have hcorner_ne (i : Fin 4) (hi : i ∈ R.loose) (y : ι) (hy : y ∈ R.extraCells) :
      R.geometry.corner i ≠ y := by
    intro hEq
    have hnot : R.geometry.corner i ∉ R.extraCells := by
      intro hmem2
      have hmem3 : R.geometry.corner i ∈ R.extraCells ∩ rectangleCorners R.geometry.corner :=
        Finset.mem_inter.mpr ⟨hmem2, hmem i⟩
      rw [R.extraCells_corners] at hmem3
      simp at hmem3
    exact hnot (hEq ▸ hy)
  -- A loose corner carries only `a` or `b`: it sees neither the targeted value,
  -- nor the values carried by the cells of the line.
  have hloose (i : Fin 4) (hi : i ∈ R.loose) :
      σ (R.geometry.corner i) = R.a ∨ σ (R.geometry.corner i) = R.b := by
    have hcand : State.Candidate scopes st (R.geometry.corner i) (σ (R.geometry.corner i)) :=
      State.candidate_of_compatible hstate (R.free _ (hmem i))
    rcases R.loose_cands i hi _ hcand with ha | hb | hE
    · exact Or.inl ha
    · exact Or.inr hb
    have hnotv : σ (R.geometry.corner i) ≠ v := by
      obtain ⟨hne, s, hs, hxy, hci⟩ := hxpeer i hi
      intro hEq
      exact hne (hstate.1 s hs hxy hci (hval.trans hEq.symm))
    have hnotE : σ (R.geometry.corner i) ∉ R.extras.erase v := by
      intro hmem2
      have himgmem : σ (R.geometry.corner i) ∈ R.extraCells.image σ := by
        rw [himg]
        exact hmem2
      rcases Finset.mem_image.mp himgmem with ⟨y, hy, hEq⟩
      have hEq' : R.geometry.corner i = y :=
        hline _ _ (R.loose_mem i hi) (R.extraCells_mem hy) hEq.symm
      exact hcorner_ne i hi y hy hEq'
    have hsplitE : σ (R.geometry.corner i) = v ∨
        σ (R.geometry.corner i) ∈ R.extras.erase v := by
      by_cases hv' : σ (R.geometry.corner i) = v
      · exact Or.inl hv'
      · exact Or.inr (Finset.mem_erase.mpr ⟨hv', hE⟩)
    exact hsplitE.elim (fun hEq => (hnotv hEq).elim)
      (fun hmem => (hnotE hmem).elim)
  -- The four corners carry only `a` and `b`.
  have hcorner (i : Fin 4) :
      σ (R.geometry.corner i) = R.a ∨ σ (R.geometry.corner i) = R.b := by
    rcases hsplit i with hl | ht
    · exact hloose i hl
    · have hcand : State.Candidate scopes st (R.geometry.corner i) (σ (R.geometry.corner i)) :=
        State.candidate_of_compatible hstate (R.free _ (hmem i))
      exact (R.tight_cands i ht _).mp hcand
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner 1
    · exact hcorner 2
    · exact hcorner 3
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)

/-- An elimination of type 3 preserves exactly the compatible solutions. -/
theorem unique_rectangle_type3_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType3 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v ∈ R.extras)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i))
    (hxcell : ∀ y ∈ R.extraCells, IsPeer scopes x y) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim x v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type3_elim_justified R hUniq x v hv hxpeer hxcell)

/-! ### The type 3 witness

The model is a lattice of twelve cells: two rows of three (`{0, 2, 4}` and
`{1, 3, 5}`), two columns of three (`{0, 1, 8}` and `{2, 3, 9}`), two blocks of
three (`{0, 2, 6}` and `{1, 3, 7}`) and auxiliary scopes (`{4, 6, 8}`, `{4, 10}`,
`{4, 11}`, `{4, 5, 9}`, `{4, 6, 10}`, `{9, 10}`, `{9, 7}`). The corners are
`0, 1, 2, 3`: `0` and `2` form the upper horizontal edge, `1` and `3` the lower
horizontal edge; the blocks therefore cut the rectangle along its rows.

The corners `0` and `2` are the **loose** ones (candidates `{0, 1, 2, 3}`), the
corners `1` and `3` are the **tight** ones (candidates `{0, 1}`): the clues
`5 = 3` and `7 = 2` tighten them. Cell `4` is the only cell of the line
`{0, 2, 4}` that is not a corner: its candidates reduce to `{2}` thanks to the
clues `10 = 0` and `11 = 1`, and `{4, 5, 9}` tightens it as well. The extra
values are therefore `E = {2, 3}`, and `|E| - 1 = 1` cell of the line.
Cell `6` sees the two loose corners `0` and `2` through the scope `{0, 2, 6}`
and the cell `4` through `{4, 6, 8}`: it is the target of the elimination.
-/

/-- The scopes of the type 3 model. -/
def rectangleType3Scopes : Scopes (Fin 12) :=
  {({0, 2, 4} : Finset (Fin 12)), {1, 3, 5}, {0, 1, 8}, {2, 3, 9}, {0, 2, 6},
    {1, 3, 7}, {4, 6, 8}, {4, 10}, {4, 11}, {4, 5, 9}, {4, 6, 10}, {9, 10}, {9, 7}}

/-- The state of the witness: cell `5` carries `3`, cell `7` carries `2`, cell
    `10` carries `0`, cell `11` carries `1`. -/
def rectangleType3State : State (Fin 12) (Fin 4) :=
  fun x => if x = 5 then some 3 else if x = 7 then some 2 else if x = 10 then some 0
    else if x = 11 then some 1 else none

/-- The four corners of the model: `0`, `1`, `2`, `3`. -/
private def rectangleType3Corner (i : Fin 4) : Fin 12 := ⟨i.val, by omega⟩

/-- The geometry of the model: the blocks follow the rows of the rectangle. -/
def rectangleType3Geometry : RectangleGeometry rectangleType3Scopes where
  corner := rectangleType3Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 12 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType3Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Deciding pairs by search in the finite type of the scopes of the model. -/
local instance rectangleType3PeerDecidable (x y : Fin 12) :
    Decidable (IsPeer rectangleType3Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType3Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Deciding candidates by traversal of the twelve cells of the model. -/
local instance rectangleType3CandidateDecidable (x : Fin 12) (v : Fin 4) :
    Decidable (State.Candidate rectangleType3Scopes rectangleType3State x v) := by
  unfold State.Candidate
  infer_instance

/-- Deciding the compatibility of a given assignment, without enumerating the solutions. -/
local instance rectangleType3CompatibleDecidable (σ : Solution (Fin 12) (Fin 4)) :
    Decidable (State.Compatible rectangleType3Scopes rectangleType3State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType3Scopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType3State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The premises of type 3 on the witness: the corners `0` and `2` are loose, the
    corners `1` and `3` are tight, the line is `{0, 2, 4}`, the extra values are
    `{2, 3}` and the cell of the line is `4`. -/
def rectangleType3Premises : UniqueRectangleType3 rectangleType3Scopes rectangleType3State where
  geometry := rectangleType3Geometry
  a := 0
  b := 1
  ab_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType3Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 2}
  tight := {1, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  line := {0, 2, 4}
  line_mem := by decide
  loose_mem := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  extras := {2, 3}
  extras_ne := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  extras_two := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  extraCells := {4}
  extraCells_mem := by decide
  extraCells_corners := by decide
  extraCells_free := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    rfl
  extraCells_cands := by
    intro x hx v
    simp only [Finset.mem_singleton] at hx
    subst x
    fin_cases v <;> decide
  extraCells_card := by decide

/-- The unique assignment of the witness: the corners carry `0, 1, 3, 0`. -/
def rectangleType3WitnessSolution : Solution (Fin 12) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 1 else if x = 7 then 2
    else if x = 8 then 3 else if x = 9 then 1 else if x = 10 then 0 else 1

/-- Two pairs of the model carry different values in a solution. -/
private theorem rectangleType3_ne {σ : Solution (Fin 12) (Fin 4)}
    (hσ : State.Compatible rectangleType3Scopes rectangleType3State σ)
    {x y : Fin 12} (hpeer : IsPeer rectangleType3Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- The witness admits exactly one compatible solution. -/
theorem rectangleType3Witness_unique :
    State.HasUniqueSolution rectangleType3Scopes rectangleType3State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType3WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h5 : σ 5 = 3 := hσ.2 5 3 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h10 : σ 10 = 0 := hσ.2 10 0 rfl
  have h11 : σ 11 = 1 := hσ.2 11 1 rfl
  have h4 : σ 4 = 2 := by
    have h4a : σ 4 ≠ 0 := by rw [← h10]; exact rectangleType3_ne hσ (by decide)
    have h4b : σ 4 ≠ 1 := by rw [← h11]; exact rectangleType3_ne hσ (by decide)
    have h4c : σ 4 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 3 → z = 2) _ h4a h4b h4c
  have h9 : σ 9 = 1 := by
    have h9a : σ 9 ≠ 0 := by rw [← h10]; exact rectangleType3_ne hσ (by decide)
    have h9b : σ 9 ≠ 2 := by rw [← h7]; exact rectangleType3_ne hσ (by decide)
    have h9c : σ 9 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h9a h9b h9c
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 1 := by rw [← h9]; exact rectangleType3_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h7]; exact rectangleType3_ne hσ (by decide)
    have h3c : σ 3 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h3a h3b h3c
  have h1 : σ 1 = 1 := by
    have h1a : σ 1 ≠ 0 := by rw [← h3]; exact rectangleType3_ne hσ (by decide)
    have h1b : σ 1 ≠ 2 := by rw [← h7]; exact rectangleType3_ne hσ (by decide)
    have h1c : σ 1 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h1a h1b h1c
  have h2 : σ 2 = 3 := by
    have h2a : σ 2 ≠ 0 := by rw [← h3]; exact rectangleType3_ne hσ (by decide)
    have h2b : σ 2 ≠ 1 := by rw [← h9]; exact rectangleType3_ne hσ (by decide)
    have h2c : σ 2 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h2a h2b h2c
  have h0 : σ 0 = 0 := by
    have h0a : σ 0 ≠ 1 := by rw [← h1]; exact rectangleType3_ne hσ (by decide)
    have h0b : σ 0 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    have h0c : σ 0 ≠ 3 := by rw [← h2]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h0a h0b h0c
  have h8 : σ 8 = 3 := by
    have h8a : σ 8 ≠ 0 := by rw [← h0]; exact rectangleType3_ne hσ (by decide)
    have h8b : σ 8 ≠ 1 := by rw [← h1]; exact rectangleType3_ne hσ (by decide)
    have h8c : σ 8 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h8a h8b h8c
  have h6 : σ 6 = 1 := by
    have h6a : σ 6 ≠ 0 := by rw [← h0]; exact rectangleType3_ne hσ (by decide)
    have h6b : σ 6 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    have h6c : σ 6 ≠ 3 := by rw [← h2]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h6a h6b h6c
  funext i
  fin_cases i <;> simp [rectangleType3WitnessSolution, *]

/-- Cell `6` carries exactly the three candidates before the step. -/
theorem rectangleType3Witness_target (v : Fin 4) :
    State.Candidate rectangleType3Scopes rectangleType3State 6 v ↔
      v = 1 ∨ v = 2 ∨ v = 3 := by
  fin_cases v <;> decide

/-- Cell `6` sees the two loose corners. -/
theorem rectangleType3Witness_peer (i : Fin 4) (hi : i ∈ ({0, 2} : Finset (Fin 4))) :
    IsPeer rectangleType3Scopes 6 (rectangleType3Corner i) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> decide

/-- Cell `6` sees the cell of the line. -/
theorem rectangleType3Witness_cell_peer (y : Fin 12) (hy : y ∈ ({4} : Finset (Fin 12))) :
    IsPeer rectangleType3Scopes 6 y := by
  simp only [Finset.mem_singleton] at hy
  subst y
  decide

/-- Type 3 justifies the elimination of `2` at `6` on the witness. -/
theorem rectangleType3Witness_fires :
    Justified rectangleType3Scopes (candidateBoard rectangleType3Scopes rectangleType3State)
      (Effect.elim 6 2) :=
  unique_rectangle_type3_elim_justified rectangleType3Premises rectangleType3Witness_unique 6 2
    (by decide) rectangleType3Witness_peer rectangleType3Witness_cell_peer

/-- The value `2` is a candidate at `6` before the step and is not after it. -/
theorem rectangleType3Witness_mords :
    (candidateBoard rectangleType3Scopes rectangleType3State).cands 6 2 ∧
    ¬ (Effect.apply (candidateBoard rectangleType3Scopes rectangleType3State)
      (Effect.elim 6 2)).cands 6 2 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType3State 6 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ## Counterexample: dropping the uniqueness hypothesis

The model loses the scopes `{4, 6, 8}`, `{4, 5, 9}`, `{9, 10}` and `{9, 7}`: the
pattern is the same — the corners `0` and `2` still carry `{0, 1, 2, 3}`, the
corners `1` and `3` still carry `{0, 1}`, the cell `4` carries `{2, 3}` — but
the grid admits two solutions, one of which carries the value `3` at `6`. The
elimination is then no longer justified.
-/

/-- The scopes of the counterexample: four scopes fewer, which frees `9`. -/
def rectangleType3CounterScopes : Scopes (Fin 12) :=
  {({0, 2, 4} : Finset (Fin 12)), {1, 3, 5}, {0, 1, 8}, {2, 3, 9}, {0, 2, 6},
    {1, 3, 7}, {4, 6, 10}, {4, 10}, {4, 11}}

/-- The geometry of the counterexample: same houses, fewer scopes. -/
def rectangleType3CounterGeometry : RectangleGeometry rectangleType3CounterScopes where
  corner := rectangleType3Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 12 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType3CounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Deciding peers on the scopes of the counterexample. -/
local instance rectangleType3CounterPeerDecidable (x y : Fin 12) :
    Decidable (IsPeer rectangleType3CounterScopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType3CounterScopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Deciding candidates on the scopes of the counterexample. -/
local instance rectangleType3CounterCandidateDecidable (x : Fin 12) (v : Fin 4) :
    Decidable (State.Candidate rectangleType3CounterScopes rectangleType3State x v) := by
  unfold State.Candidate
  infer_instance

/-- Deciding compatibility on the scopes of the counterexample. -/
local instance rectangleType3CounterCompatibleDecidable (σ : Solution (Fin 12) (Fin 4)) :
    Decidable (State.Compatible rectangleType3CounterScopes rectangleType3State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType3CounterScopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType3State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The premises of type 3 on the counterexample: the pattern is the same, the
    scope `{4, 5, 9}` has disappeared. -/
def rectangleType3CounterPremises :
    UniqueRectangleType3 rectangleType3CounterScopes rectangleType3State where
  geometry := rectangleType3CounterGeometry
  a := 0
  b := 1
  ab_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType3Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 2}
  tight := {1, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  line := {0, 2, 4}
  line_mem := by decide
  loose_mem := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  extras := {2, 3}
  extras_ne := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  extras_two := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  extraCells := {4}
  extraCells_mem := by decide
  extraCells_corners := by decide
  extraCells_free := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    rfl
  extraCells_cands := by
    intro x hx v
    simp only [Finset.mem_singleton] at hx
    subst x
    fin_cases v <;> decide
  extraCells_card := by decide

/-- First solution of the counterexample: cell `6` carries the targeted value `3`. -/
def rectangleType3DeadlySolution : Solution (Fin 12) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 3 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 2 else if x = 10 then 0 else 1

/-- Second solution of the counterexample: cell `6` carries `1`. -/
def rectangleType3OtherSolution : Solution (Fin 12) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else if x = 3 then 0
    else if x = 4 then 3 else if x = 5 then 3 else if x = 6 then 1 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 1 else if x = 10 then 0 else 1

/-- The two solutions of the counterexample are distinct. -/
theorem rectangleType3_two_solutions :
    rectangleType3DeadlySolution ≠ rectangleType3OtherSolution := by
  intro h
  have he : (3 : Fin 4) = 1 := congrArg (fun σ : Solution (Fin 12) (Fin 4) => σ 6) h
  exact absurd he (by decide)

/-- Without uniqueness, the solution that carries the targeted value refutes the
    elimination. -/
theorem rectangleType3Counter_not_justified :
    ¬ Justified rectangleType3CounterScopes
        (candidateBoard rectangleType3CounterScopes rectangleType3State)
      (Effect.elim 6 3) := by
  intro h
  cases h with
  | elim hf =>
    have hσ : State.Compatible rectangleType3CounterScopes rectangleType3State
        rectangleType3DeadlySolution := by decide
    exact hf rectangleType3DeadlySolution
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-! ## The type 4 unique rectangle

The type 4 of the unique rectangle (rule `unique_rectangle` of
`inference_trace.py`, function `_ur_step`): **two aligned loose corners** in a
house that contains both of them, and a value `v` (one of `a`, `b`) whose
**only possible place** in that house is one of the two loose corners.

The conclusion of the Python code is the elimination of the other value `w`
from the two loose corners. Under the uniqueness hypothesis it is proved like
the type 1: the house is a **full house** — as many cells as values — so the
value `v` is placed in it, and its only possible place is one of the two loose
corners; if one of the loose corners carried `w`, the four corners would carry
only `a` and `b`, and swapping the two values over the four corners would give
a second compatible solution. Uniqueness would be contradicted.

Two conditions are necessary, and the Python code now checks them:

- the house **carries** the value `v`: at least one empty cell of the house can
  take it. Without this condition, the filter that keeps the empty cells
  carrying `v` is empty and the rule fires vacuously;
- **no fixed cell** of the house carries `v`: the value would already be placed
  there, the swap argument would no longer hold, and the elimination of `w`
  would be wrong.

The witness below is a lattice of thirteen cells; the house of the loose
corners `{0, 2, 4, 12}` is a full house (four cells for four values), the
corners `0` and `2` are the loose ones, the corners `1` and `3` the tight
ones, and the value `0` has no other place in the house than the two loose
corners.
-/

/-- The premise of the type 4 unique rectangle: two aligned loose corners
    in a "full house" house, and a value `v` whose only place in that house is
    one of the two loose corners. -/
structure UniqueRectangleType4 [DecidableEq ι] [Fintype ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) where
  /-- The rectangle over two blocks. -/
  geometry : RectangleGeometry scopes
  /-- The first shared value. -/
  a : V
  /-- The second shared value. -/
  b : V
  /-- The two shared values are distinct. -/
  ab_ne : a ≠ b
  /-- The value confined to the house. -/
  v : V
  /-- The value eliminated from the loose corners. -/
  w : V
  /-- The two values are distinct. -/
  vw_ne : v ≠ w
  /-- The two values are the two shared values. -/
  vw_pair : (v = a ∧ w = b) ∨ (v = b ∧ w = a)
  /-- No corner carries a fixed value. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- The two loose corners. -/
  loose : Finset (Fin 4)
  /-- The two tight corners. -/
  tight : Finset (Fin 4)
  /-- There are two loose corners. -/
  loose_card : loose.card = 2
  /-- There are two tight corners. -/
  tight_card : tight.card = 2
  /-- The loose and tight corners cover the four corners. -/
  cover : loose ∪ tight = Finset.univ
  /-- No corner is both loose and tight. -/
  disjoint : loose ∩ tight = ∅
  /-- The row that carries the two loose corners. -/
  rowIdx : Fin 2
  /-- The loose corners are aligned: they are the edge of the row `rowIdx`. -/
  loose_row : ∀ i ∈ loose, geometry.corner i ∈ rectangleRowEdge geometry.corner rowIdx
  /-- The house that contains the two loose corners. -/
  unit : Finset ι
  /-- The house is a house of the grid. -/
  unit_mem : unit ∈ scopes
  /-- The house is a full house: as many cells as values. -/
  unit_card : unit.card = Fintype.card V
  /-- The loose corners are in the house. -/
  loose_mem : ∀ i ∈ loose, geometry.corner i ∈ unit
  /-- A tight corner carries exactly `{a, b}`. -/
  tight_cands : ∀ i ∈ tight, ∀ val,
    State.Candidate scopes st (geometry.corner i) val ↔ val = a ∨ val = b
  /-- A loose corner carries the two shared values. -/
  loose_cands : ∀ i ∈ loose,
    State.Candidate scopes st (geometry.corner i) a ∧
      State.Candidate scopes st (geometry.corner i) b
  /-- The value `v` has no other place in the house than the two loose corners. -/
  confined : ∀ x ∈ unit, st x = none → State.Candidate scopes st x v →
    ∃ i ∈ loose, geometry.corner i = x
  /-- No fixed cell of the house carries `v`. -/
  no_fixed : ∀ x ∈ unit, st x ≠ some v
  /-- The house carries the value `v`: at least one empty cell can take it. -/
  nonvacuous : ∃ x ∈ unit, st x = none ∧ State.Candidate scopes st x v

/-- **Type 4.** Under the uniqueness hypothesis, the value `w` cannot be
    carried by one of the two loose corners: it is eliminated there. -/
theorem unique_rectangle_type4_elim_justified [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType4 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i ∈ R.loose)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Justified scopes (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  -- The house is a full house: the value `v` is placed in it.
  have hpres : PresentIn σ R.unit R.v :=
    full_house_present σ R.unit R.v R.unit_card (hstate.1 R.unit R.unit_mem)
  rcases hpres with ⟨x, hxunit, hxv⟩
  -- The cell carrying `v` is empty: no fixed cell of the house carries `v`.
  have hxfree : st x = none := by
    by_cases hx : st x = none
    · exact hx
    · exfalso
      have hsome : st x = some R.v := by
        cases hx' : st x with
        | none => exact absurd hx' hx
        | some w' =>
            have hw' : w' = R.v := (hstate.2 x w' hx').symm.trans hxv
            exact congrArg some hw'
      exact R.no_fixed x hxunit hsome
  -- So `v` is a candidate of `x`, and `x` is a loose corner.
  have hcand : State.Candidate scopes st x R.v := by
    rw [hxv.symm]
    exact State.candidate_of_compatible hstate hxfree
  have hxloose : ∃ j ∈ R.loose, R.geometry.corner j = x :=
    R.confined x hxunit hxfree hcand
  rcases hxloose with ⟨j, hj, hjx⟩
  subst hjx
  have hvj : σ (R.geometry.corner j) = R.v := hxv
  -- `j` is not `i`: otherwise `v` and `w` would be equal.
  have hji : j ≠ i := by
    intro h
    subst h
    have hvw : R.v = R.w := (hxv.symm.trans hval).trans hw
    exact R.vw_ne hvw
  -- The two loose corners are therefore `i` and `j`.
  have hloose : R.loose = {i, j} := by
    have hsub : ({i, j} : Finset (Fin 4)) ⊆ R.loose := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have hine : i ∉ ({j} : Finset (Fin 4)) := by simp [Ne.symm hji]
    have hcard : ({i, j} : Finset (Fin 4)).card = R.loose.card := by
      calc
        ({i, j} : Finset (Fin 4)).card = ({j} : Finset (Fin 4)).card + 1 :=
          Finset.card_insert_of_notMem hine
        _ = 2 := by simp
        _ = R.loose.card := R.loose_card.symm
    exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  -- The two values are among the two shared values.
  have hwab : w = R.a ∨ w = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hw]
      exact Or.inr h2
    · rw [hw]
      exact Or.inl h2
  have hvab : R.v = R.a ∨ R.v = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
  -- The four corners carry only `a` and `b`.
  have hcorner (k : Fin 4) :
      σ (R.geometry.corner k) = R.a ∨ σ (R.geometry.corner k) = R.b := by
    have hmem (k : Fin 4) : R.geometry.corner k ∈ rectangleCorners R.geometry.corner := by
      fin_cases k <;> simp [rectangleCorners]
    have hsplit (k : Fin 4) : k ∈ R.loose ∨ k ∈ R.tight := by
      have hk : k ∈ Finset.univ := Finset.mem_univ k
      rw [← R.cover] at hk
      exact Finset.mem_union.mp hk
    rcases hsplit k with hl | ht
    · rw [hloose] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with h | h
      · have hσi : σ (R.geometry.corner k) = w := by
          rw [h]
          exact hval
        rw [hσi]
        exact hwab
      · rw [h, hvj]
        exact hvab
    · have hcand : State.Candidate scopes st (R.geometry.corner k) (σ (R.geometry.corner k)) :=
        State.candidate_of_compatible hstate (R.free _ (hmem k))
      exact (R.tight_cands k ht _).mp hcand
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner 1
    · exact hcorner 2
    · exact hcorner 3
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)

/-- A type 4 elimination preserves exactly the compatible solutions. -/
theorem unique_rectangle_type4_preserves [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType4 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i ∈ R.loose)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type4_elim_justified R hUniq i hi w hw hwcand)

/-! ### The type 4 witness

The model is a lattice of thirteen cells: two rows (`{0, 2, 4, 12}` and
`{1, 3, 5}`), two columns (`{0, 1, 8}` and `{2, 3, 9}`), two blocks (`{0, 2, 6}`
and `{1, 3, 7}`) and auxiliary houses (`{4, 6, 8}`, `{4, 10}`, `{4, 11}`,
`{4, 5, 9}`, `{4, 6, 10}`, `{9, 10}`, `{9, 7}`, `{12, 10}`). The corners are `0`,
`1`, `2`, `3`: `0` and `2` form the upper horizontal edge, `1` and `3` the lower
horizontal edge; the blocks therefore cut the rectangle along the rows.

The row of the loose corners `{0, 2, 4, 12}` is a **full house**: four cells
for four values. The corners `0` and `2` are the **loose** ones (their
candidates contain `0` and `1`), the corners `1` and `3` are the **tight**
ones (candidates `{0, 1}`): the clues `5 = 3` and `7 = 2` tighten them. The
value `0` has no other place in the row than the corners `0` and `2`: the cell
`4` is tightened to `{2}` (the clues `10 = 0` and `11 = 1` close it) and the
cell `12` is closed by the house `{12, 10}` (the clue `10 = 0`). No fixed cell
of the row carries `0`. The elimination therefore bears on `1` in the corners
`0` and `2`.
-/

/-- The houses of the type 4 model. -/
def rectangleType4Scopes : Scopes (Fin 13) :=
  {({0, 2, 4, 12} : Finset (Fin 13)), {1, 3, 5}, {0, 1, 8}, {2, 3, 9}, {0, 2, 6},
    {1, 3, 7}, {4, 6, 8}, {4, 10}, {4, 11}, {4, 5, 9}, {4, 6, 10}, {9, 10}, {9, 7},
    {12, 10}}

/-- The state of the witness: the cell `5` carries `3`, the cell `7` carries
    `2`, the cell `10` carries `0`, the cell `11` carries `1`. -/
def rectangleType4State : State (Fin 13) (Fin 4) :=
  fun x => if x = 5 then some 3 else if x = 7 then some 2 else if x = 10 then some 0
    else if x = 11 then some 1 else none

/-- The four corners of the model: `0`, `1`, `2`, `3`. -/
private def rectangleType4Corner (i : Fin 4) : Fin 13 := ⟨i.val, by omega⟩

/-- The geometry of the model: the blocks follow the rows of the rectangle. -/
def rectangleType4Geometry : RectangleGeometry rectangleType4Scopes where
  corner := rectangleType4Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 13 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4, 12} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType4Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Deciding peers by search in the finite type of the houses of the model. -/
local instance rectangleType4PeerDecidable (x y : Fin 13) :
    Decidable (IsPeer rectangleType4Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType4Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Deciding candidates by traversal of the thirteen cells of the model. -/
local instance rectangleType4CandidateDecidable (x : Fin 13) (v : Fin 4) :
    Decidable (State.Candidate rectangleType4Scopes rectangleType4State x v) := by
  unfold State.Candidate
  infer_instance

/-- Deciding the compatibility of a given assignment, without enumerating the solutions. -/
local instance rectangleType4CompatibleDecidable (σ : Solution (Fin 13) (Fin 4)) :
    Decidable (State.Compatible rectangleType4Scopes rectangleType4State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType4Scopes, ∀ x y : Fin 13,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType4State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The premises of the type 4 on the witness: the corners `0` and `2` are
    loose, the corners `1` and `3` tight, the house is the row `{0, 2, 4, 12}`,
    the confined value is `0` and the eliminated value is `1`. -/
def rectangleType4Premises : UniqueRectangleType4 rectangleType4Scopes rectangleType4State where
  geometry := rectangleType4Geometry
  a := 0
  b := 1
  ab_ne := by decide
  v := 0
  w := 1
  vw_ne := by decide
  vw_pair := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType4Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 2}
  tight := {1, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  rowIdx := 0
  loose_row := by decide
  unit := {0, 2, 4, 12}
  unit_mem := by decide
  unit_card := by decide
  loose_mem := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  loose_cands := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  confined := by
    intro x hx hfree hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
  no_fixed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  nonvacuous := by decide

/-- The unique assignment of the witness: the corners carry `0, 1, 3, 0`. -/
def rectangleType4WitnessSolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 1 else if x = 7 then 2
    else if x = 8 then 3 else if x = 9 then 1 else if x = 10 then 0 else 1

/-- Two peers of the model carry different values in a solution. -/
private theorem rectangleType4_ne {σ : Solution (Fin 13) (Fin 4)}
    (hσ : State.Compatible rectangleType4Scopes rectangleType4State σ)
    {x y : Fin 13} (hpeer : IsPeer rectangleType4Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- The witness admits exactly one compatible solution. -/
theorem rectangleType4Witness_unique :
    State.HasUniqueSolution rectangleType4Scopes rectangleType4State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType4WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h5 : σ 5 = 3 := hσ.2 5 3 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h10 : σ 10 = 0 := hσ.2 10 0 rfl
  have h11 : σ 11 = 1 := hσ.2 11 1 rfl
  have h4 : σ 4 = 2 := by
    have h4a : σ 4 ≠ 0 := by rw [← h10]; exact rectangleType4_ne hσ (by decide)
    have h4b : σ 4 ≠ 1 := by rw [← h11]; exact rectangleType4_ne hσ (by decide)
    have h4c : σ 4 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 3 → z = 2) _ h4a h4b h4c
  have h9 : σ 9 = 1 := by
    have h9a : σ 9 ≠ 0 := by rw [← h10]; exact rectangleType4_ne hσ (by decide)
    have h9b : σ 9 ≠ 2 := by rw [← h7]; exact rectangleType4_ne hσ (by decide)
    have h9c : σ 9 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h9a h9b h9c
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 1 := by rw [← h9]; exact rectangleType4_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h7]; exact rectangleType4_ne hσ (by decide)
    have h3c : σ 3 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h3a h3b h3c
  have h1 : σ 1 = 1 := by
    have h1a : σ 1 ≠ 0 := by rw [← h3]; exact rectangleType4_ne hσ (by decide)
    have h1b : σ 1 ≠ 2 := by rw [← h7]; exact rectangleType4_ne hσ (by decide)
    have h1c : σ 1 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h1a h1b h1c
  have h2 : σ 2 = 3 := by
    have h2a : σ 2 ≠ 0 := by rw [← h3]; exact rectangleType4_ne hσ (by decide)
    have h2b : σ 2 ≠ 1 := by rw [← h9]; exact rectangleType4_ne hσ (by decide)
    have h2c : σ 2 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h2a h2b h2c
  have h0 : σ 0 = 0 := by
    have h0a : σ 0 ≠ 1 := by rw [← h1]; exact rectangleType4_ne hσ (by decide)
    have h0b : σ 0 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    have h0c : σ 0 ≠ 3 := by rw [← h2]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h0a h0b h0c
  have h8 : σ 8 = 3 := by
    have h8a : σ 8 ≠ 0 := by rw [← h0]; exact rectangleType4_ne hσ (by decide)
    have h8b : σ 8 ≠ 1 := by rw [← h1]; exact rectangleType4_ne hσ (by decide)
    have h8c : σ 8 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h8a h8b h8c
  have h6 : σ 6 = 1 := by
    have h6a : σ 6 ≠ 0 := by rw [← h0]; exact rectangleType4_ne hσ (by decide)
    have h6b : σ 6 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    have h6c : σ 6 ≠ 3 := by rw [← h2]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h6a h6b h6c
  have h12 : σ 12 = 1 := by
    have h12a : σ 12 ≠ 0 := by rw [← h10]; exact rectangleType4_ne hσ (by decide)
    have h12b : σ 12 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    have h12c : σ 12 ≠ 3 := by rw [← h2]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h12a h12b h12c
  funext i
  fin_cases i <;> simp [rectangleType4WitnessSolution, *]

/-- The cell `0` carries the four candidates before the step. -/
theorem rectangleType4Witness_target (v : Fin 4) :
    State.Candidate rectangleType4Scopes rectangleType4State 0 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  fin_cases v <;> decide

/-- The type 4 justifies the elimination of `1` in `0` on the witness. -/
theorem rectangleType4Witness_fires :
    Justified rectangleType4Scopes (candidateBoard rectangleType4Scopes rectangleType4State)
      (Effect.elim (rectangleType4Corner 0) 1) :=
  unique_rectangle_type4_elim_justified rectangleType4Premises rectangleType4Witness_unique 0
    (by decide) 1 rfl (by decide)

/-- The value `1` is a candidate in `0` before the step and is not any more after it. -/
theorem rectangleType4Witness_mords :
    (candidateBoard rectangleType4Scopes rectangleType4State).cands 0 1 ∧
    ¬ (Effect.apply (candidateBoard rectangleType4Scopes rectangleType4State)
      (Effect.elim 0 1)).cands 0 1 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType4State 0 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ## Type 6 uniqueness rectangle (`unique_rectangle` type 6)

The two **tight** corners sit on a **diagonal**: corners `0` and `3`. The two
**loose** corners are corners `1` and `2`: `1` lies in the second row and the
first column, `2` in the first row and the second column.

The value `v` (one of the two shared values `a`, `b`) has **no other place**,
in the two rows and the two columns of the rectangle, than the four corners. The
two rows and the two columns are **full houses**: as many cells as values, so
`v` is placed in each of them.

Under the uniqueness hypothesis, the conclusion of the Python code is the
elimination of the other value `w` from the two tight corners. The proof is the
one of type 1: if a tight corner carried `w`, the value `v` would be placed in
its row and in its column, hence in the two loose corners; the four corners
would then carry only `a` and `b`, and swapping the two values on the four
corners would give a second compatible solution. Uniqueness would be
contradicted.

As for type 4, two conditions are necessary, and they are verified here:

- **no fixed cell** of the two rows and the two columns carries `v`: the value
  would already be placed there, and the swapping argument would not hold;
- the value `v` is **confined to the corners** in the two rows and the two
  columns: without this condition, `v` could be placed elsewhere, and the loose
  corners would not be forced to carry it.

The statement is **weaker** than the Python rule: it does not assume that
corners `1` and `2` are loose in the strict sense of the code (candidates other
than `{a, b}`). The argument does not use it.
-/

/-- The premise of the type 6 uniqueness rectangle: two tight corners **on a
    diagonal** (`0` and `3`), and a value `v` whose only possible place, in the
    two rows and the two columns of the rectangle, is a corner. -/
structure UniqueRectangleType6 [DecidableEq ι] [Fintype ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) where
  /-- The two-block rectangle. -/
  geometry : RectangleGeometry scopes
  /-- The first shared value. -/
  a : V
  /-- The second shared value. -/
  b : V
  /-- The two shared values are distinct. -/
  ab_ne : a ≠ b
  /-- The value confined to the corners. -/
  v : V
  /-- The value eliminated from the tight corners. -/
  w : V
  /-- The two values are distinct. -/
  vw_ne : v ≠ w
  /-- The two values are the two shared values. -/
  vw_pair : (v = a ∧ w = b) ∨ (v = b ∧ w = a)
  /-- No corner carries a fixed value. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- The tight corner `0` carries exactly `{a, b}`. -/
  tight0 : ∀ val, State.Candidate scopes st (geometry.corner 0) val ↔ val = a ∨ val = b
  /-- The tight corner `3` carries exactly `{a, b}`. -/
  tight3 : ∀ val, State.Candidate scopes st (geometry.corner 3) val ↔ val = a ∨ val = b
  /-- The corners of the first row are corners `0` and `2`. -/
  row0_corners :
    geometry.rows 0 ∩ rectangleCorners geometry.corner = {geometry.corner 0, geometry.corner 2}
  /-- The corners of the second row are corners `1` and `3`. -/
  row1_corners :
    geometry.rows 1 ∩ rectangleCorners geometry.corner = {geometry.corner 1, geometry.corner 3}
  /-- The corners of the first column are corners `0` and `1`. -/
  col0_corners :
    geometry.cols 0 ∩ rectangleCorners geometry.corner = {geometry.corner 0, geometry.corner 1}
  /-- The corners of the second column are corners `2` and `3`. -/
  col1_corners :
    geometry.cols 1 ∩ rectangleCorners geometry.corner = {geometry.corner 2, geometry.corner 3}
  /-- The two rows are scopes of the grid. -/
  rows_mem : ∀ i, geometry.rows i ∈ scopes
  /-- The two columns are scopes of the grid. -/
  cols_mem : ∀ i, geometry.cols i ∈ scopes
  /-- The two rows are full houses. -/
  rows_full : ∀ i, (geometry.rows i).card = Fintype.card V
  /-- The two columns are full houses. -/
  cols_full : ∀ i, (geometry.cols i).card = Fintype.card V
  /-- The scope of the two rows and the two columns. -/
  house : Finset ι
  /-- The two rows are inside the scope. -/
  house_rows : ∀ i, geometry.rows i ⊆ house
  /-- The two columns are inside the scope. -/
  house_cols : ∀ i, geometry.cols i ⊆ house
  /-- The value `v` has no other place, in the two rows and the two columns,
      than the four corners. -/
  confined : ∀ x ∈ house, st x = none → State.Candidate scopes st x v →
    x ∈ rectangleCorners geometry.corner
  /-- No fixed cell of the two rows and the two columns carries `v`. -/
  no_fixed : ∀ x ∈ house, st x ≠ some v

/-- **Type 6.** Under the uniqueness hypothesis, the value `w` cannot be carried
    by one of the two tight corners: it is eliminated there. -/
theorem unique_rectangle_type6_elim_justified [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType6 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i = 0 ∨ i = 3)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Justified scopes (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  -- The two values are among the two shared values.
  have hwab : w = R.a ∨ w = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hw]
      exact Or.inr h2
    · rw [hw]
      exact Or.inl h2
  have hvab : R.v = R.a ∨ R.v = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
  -- The value `v` is present in each of the two rows and the two columns.
  have hpres_rows (j : Fin 2) : PresentIn σ (R.geometry.rows j) R.v :=
    full_house_present σ (R.geometry.rows j) R.v (R.rows_full j)
      (hstate.1 (R.geometry.rows j) (R.rows_mem j))
  have hpres_cols (j : Fin 2) : PresentIn σ (R.geometry.cols j) R.v :=
    full_house_present σ (R.geometry.cols j) R.v (R.cols_full j)
      (hstate.1 (R.geometry.cols j) (R.cols_mem j))
  -- The cell carrying `v` in a scope is empty, carries `v` as a candidate, and
  -- is therefore a corner.
  have hcorner_of {s : Finset ι} (hshouse : s ⊆ R.house)
      (x : ι) (hxs : x ∈ s) (hxv : σ x = R.v) :
      x ∈ rectangleCorners R.geometry.corner := by
    have hxhouse : x ∈ R.house := hshouse hxs
    have hxfree : st x = none := by
      by_cases hx : st x = none
      · exact hx
      · exfalso
        have hsome : st x = some R.v := by
          cases hx' : st x with
          | none => exact absurd hx' hx
          | some w' =>
            have hw' : w' = R.v := (hstate.2 x w' hx').symm.trans hxv
            exact congrArg some hw'
        exact R.no_fixed x hxhouse hsome
    have hcand : State.Candidate scopes st x R.v := by
      rw [hxv.symm]
      exact State.candidate_of_compatible hstate hxfree
    exact R.confined x hxhouse hxfree hcand
  -- Every corner belongs to the four corners of the rectangle.
  have hmem (k : Fin 4) : R.geometry.corner k ∈ rectangleCorners R.geometry.corner := by
    fin_cases k <;> simp [rectangleCorners]
  rcases hi with rfl | rfl
  · -- Corner `0` carries `w`: contradiction.
    have h0w : σ (R.geometry.corner 0) = w := hval
    -- `v` is placed in the first row, at a corner: corner `2`.
    rcases hpres_rows 0 with ⟨x, hxs, hxv⟩
    have hxc : x ∈ rectangleCorners R.geometry.corner :=
      hcorner_of (R.house_rows 0) x hxs hxv
    have hxedge : x = R.geometry.corner 0 ∨ x = R.geometry.corner 2 := by
      have hmemx : x ∈ R.geometry.rows 0 ∩ rectangleCorners R.geometry.corner :=
        Finset.mem_inter.mpr ⟨hxs, hxc⟩
      rw [R.row0_corners] at hmemx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemx
      exact hmemx
    rcases hxedge with hx0 | hx2
    · subst hx0
      exact R.vw_ne ((h0w.symm.trans hxv).symm.trans hw)
    · subst hx2
      have h2v : σ (R.geometry.corner 2) = R.v := hxv
      -- `v` is placed in the first column, at a corner: corner `1`.
      rcases hpres_cols 0 with ⟨y, hys, hyv⟩
      have hyc : y ∈ rectangleCorners R.geometry.corner :=
        hcorner_of (R.house_cols 0) y hys hyv
      have hyedge : y = R.geometry.corner 0 ∨ y = R.geometry.corner 1 := by
        have hmemy : y ∈ R.geometry.cols 0 ∩ rectangleCorners R.geometry.corner :=
          Finset.mem_inter.mpr ⟨hys, hyc⟩
        rw [R.col0_corners] at hmemy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemy
        exact hmemy
      rcases hyedge with hy0 | hy1
      · subst hy0
        exact R.vw_ne ((h0w.symm.trans hyv).symm.trans hw)
      · subst hy1
        have h1v : σ (R.geometry.corner 1) = R.v := hyv
        -- The four corners carry only `a` and `b`.
        have hcand3 :
            State.Candidate scopes st (R.geometry.corner 3) (σ (R.geometry.corner 3)) :=
          State.candidate_of_compatible hstate (R.free _ (hmem 3))
        have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
          intro x hx
          simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rw [h0w]
            exact hwab
          · rw [h1v]
            exact hvab
          · rw [h2v]
            exact hvab
          · exact (R.tight3 _).mp hcand3
        obtain ⟨τ, hτ, hne⟩ :=
          R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
        obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
        exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)
  · -- Corner `3` carries `w`: contradiction.
    have h3w : σ (R.geometry.corner 3) = w := hval
    -- `v` is placed in the second row, at a corner: corner `1`.
    rcases hpres_rows 1 with ⟨x, hxs, hxv⟩
    have hxc : x ∈ rectangleCorners R.geometry.corner :=
      hcorner_of (R.house_rows 1) x hxs hxv
    have hxedge : x = R.geometry.corner 1 ∨ x = R.geometry.corner 3 := by
      have hmemx : x ∈ R.geometry.rows 1 ∩ rectangleCorners R.geometry.corner :=
        Finset.mem_inter.mpr ⟨hxs, hxc⟩
      rw [R.row1_corners] at hmemx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemx
      exact hmemx
    rcases hxedge with hx1 | hx3
    · subst hx1
      have h1v : σ (R.geometry.corner 1) = R.v := hxv
      -- `v` is placed in the second column, at a corner: corner `2`.
      rcases hpres_cols 1 with ⟨y, hys, hyv⟩
      have hyc : y ∈ rectangleCorners R.geometry.corner :=
        hcorner_of (R.house_cols 1) y hys hyv
      have hyedge : y = R.geometry.corner 2 ∨ y = R.geometry.corner 3 := by
        have hmemy : y ∈ R.geometry.cols 1 ∩ rectangleCorners R.geometry.corner :=
          Finset.mem_inter.mpr ⟨hys, hyc⟩
        rw [R.col1_corners] at hmemy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemy
        exact hmemy
      rcases hyedge with hy2 | hy3
      · subst hy2
        have h2v : σ (R.geometry.corner 2) = R.v := hyv
        -- The four corners carry only `a` and `b`.
        have hcand0 :
            State.Candidate scopes st (R.geometry.corner 0) (σ (R.geometry.corner 0)) :=
          State.candidate_of_compatible hstate (R.free _ (hmem 0))
        have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
          intro x hx
          simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (R.tight0 _).mp hcand0
          · rw [h1v]
            exact hvab
          · rw [h2v]
            exact hvab
          · rw [h3w]
            exact hwab
        obtain ⟨τ, hτ, hne⟩ :=
          R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
        obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
        exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)
      · subst hy3
        exact R.vw_ne ((h3w.symm.trans hyv).symm.trans hw)
    · subst hx3
      exact R.vw_ne ((h3w.symm.trans hxv).symm.trans hw)

/-- A type 6 elimination preserves exactly the compatible solutions. -/
theorem unique_rectangle_type6_preserves [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType6 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i = 0 ∨ i = 3)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type6_elim_justified R hUniq i hi w hw hwcand)

/-! ### The type 6 witness

The model is a lattice of thirteen cells: two rows (`{0, 2, 4, 5}` and
`{1, 3, 6, 7}`), two columns (`{0, 1, 8, 9}` and `{2, 3, 10, 11}`), two blocks
(`{0, 2, 4, 6}` and `{1, 3, 5, 7}`) and auxiliary scopes (`{12, 5}`,
`{12, 6}`, `{12, 8}`, `{12, 11}`). The corners are `0`, `1`, `2`, `3`: `0` and
`2` form the upper horizontal edge, `1` and `3` the lower horizontal edge; the
blocks therefore cut the rectangle along the rows.

The **tight** corners are `0` and `3` — **on a diagonal**: `0` lies in the first
row and the first column, `3` in the second row and the second column. The
**loose** corners are `1` and `2`: `1` lies in the second row and the first
column, `2` in the first row and the second column.

The two rows and the two columns are **full houses** (four cells for four
values). The state fixes cells `4 = 2`, `7 = 3`, `9 = 3`, `10 = 2` and `12 = 0`;
the four corners are empty. The candidates of corners `0` and `3` are exactly
`{0, 1}`; those of corners `1` and `2` are `{0, 1, 2}` and `{0, 1, 3}` — they
are loose.

The value `0` has no other place, in the two rows and the two columns, than the
corners: cells `5`, `6`, `8` and `11` are empty but do not carry `0` as a
candidate, cell `12` being fixed to `0` and a peer of them. No fixed cell of the
two rows and the two columns carries `0`.

The unique assignment of the witness is `0, 2, 3, 0, 2, 1, 1, 3, 1, 3, 2, 1, 0`:
the two tight corners indeed carry `0`, the confined value.
-/

/-- The scopes of the type 6 model. -/
def rectangleType6Scopes : Scopes (Fin 13) :=
  {({0, 2, 4, 5} : Finset (Fin 13)), {1, 3, 6, 7}, {0, 1, 8, 9}, {2, 3, 10, 11},
    {0, 2, 4, 6}, {1, 3, 5, 7}, {12, 5}, {12, 6}, {12, 8}, {12, 11}}

/-- The state of the witness: cells `4` and `10` carry `2`, cells `7` and `9`
    carry `3`, cell `12` carries `0`. -/
def rectangleType6State : State (Fin 13) (Fin 4) :=
  fun x => if x = 4 then some 2 else if x = 7 then some 3 else if x = 9 then some 3
    else if x = 10 then some 2 else if x = 12 then some 0 else none

/-- The four corners of the model: `0`, `1`, `2`, `3`. -/
private def rectangleType6Corner (i : Fin 4) : Fin 13 := ⟨i.val, by omega⟩

/-- The geometry of the model: the blocks follow the rows of the rectangle. -/
def rectangleType6Geometry : RectangleGeometry rectangleType6Scopes where
  corner := rectangleType6Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 13 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4, 5} else {1, 3, 6, 7}
  cols := fun i => if i = 0 then {0, 1, 8, 9} else {2, 3, 10, 11}
  blocks := fun i => if i = 0 then {0, 2, 4, 6} else {1, 3, 5, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType6Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Decidability of the pairs by search in the finite type of the model scopes. -/
local instance rectangleType6PeerDecidable (x y : Fin 13) :
    Decidable (IsPeer rectangleType6Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType6Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Decidability of the candidates by traversal of the thirteen cells of the model. -/
local instance rectangleType6CandidateDecidable (x : Fin 13) (v : Fin 4) :
    Decidable (State.Candidate rectangleType6Scopes rectangleType6State x v) := by
  unfold State.Candidate
  infer_instance

/-- Decidability of the compatibility of a given assignment, without enumerating the solutions. -/
local instance rectangleType6CompatibleDecidable (σ : Solution (Fin 13) (Fin 4)) :
    Decidable (State.Compatible rectangleType6Scopes rectangleType6State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType6Scopes, ∀ x y : Fin 13,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType6State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The type 6 premises on the witness: corners `0` and `3` are tight and on a
    diagonal, the confined value is `0` and the eliminated value is `1`. -/
def rectangleType6Premises : UniqueRectangleType6 rectangleType6Scopes rectangleType6State where
  geometry := rectangleType6Geometry
  a := 0
  b := 1
  ab_ne := by decide
  v := 0
  w := 1
  vw_ne := by decide
  vw_pair := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType6Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  tight0 := by
    intro val
    fin_cases val <;> decide
  tight3 := by
    intro val
    fin_cases val <;> decide
  row0_corners := by decide
  row1_corners := by decide
  col0_corners := by decide
  col1_corners := by decide
  rows_mem := by intro i; fin_cases i <;> decide
  cols_mem := by intro i; fin_cases i <;> decide
  rows_full := by intro i; fin_cases i <;> decide
  cols_full := by intro i; fin_cases i <;> decide
  house := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
  house_rows := by intro i; fin_cases i <;> decide
  house_cols := by intro i; fin_cases i <;> decide
  confined := by
    intro x hx hfree hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
  no_fixed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- The unique assignment of the witness: the tight corners carry the confined value. -/
def rectangleType6WitnessSolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 1 else if x = 6 then 1 else if x = 7 then 3
    else if x = 8 then 1 else if x = 9 then 3 else if x = 10 then 2 else if x = 11 then 1
    else 0

/-- Two peers of the model carry different values in a solution. -/
private theorem rectangleType6_ne {σ : Solution (Fin 13) (Fin 4)}
    (hσ : State.Compatible rectangleType6Scopes rectangleType6State σ)
    {x y : Fin 13} (hpeer : IsPeer rectangleType6Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- The witness admits exactly one compatible solution. -/
theorem rectangleType6Witness_unique :
    State.HasUniqueSolution rectangleType6Scopes rectangleType6State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType6WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h4 : σ 4 = 2 := hσ.2 4 2 rfl
  have h7 : σ 7 = 3 := hσ.2 7 3 rfl
  have h9 : σ 9 = 3 := hσ.2 9 3 rfl
  have h10 : σ 10 = 2 := hσ.2 10 2 rfl
  have h12 : σ 12 = 0 := hσ.2 12 0 rfl
  have h5 : σ 5 = 1 := by
    have h5a : σ 5 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h5b : σ 5 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h5c : σ 5 ≠ 0 := by rw [← h12]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 0 → z = 1) _ h5a h5b h5c
  have h6 : σ 6 = 1 := by
    have h6a : σ 6 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h6b : σ 6 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h6c : σ 6 ≠ 0 := by rw [← h12]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 0 → z = 1) _ h6a h6b h6c
  have h0 : σ 0 = 0 := by
    have h0a : σ 0 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h0b : σ 0 ≠ 3 := by rw [← h9]; exact rectangleType6_ne hσ (by decide)
    have h0c : σ 0 ≠ 1 := by rw [← h5]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 1 → z = 0) _ h0a h0b h0c
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h10]; exact rectangleType6_ne hσ (by decide)
    have h3c : σ 3 ≠ 1 := by rw [← h6]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 3 → z ≠ 2 → z ≠ 1 → z = 0) _ h3a h3b h3c
  have h2 : σ 2 = 3 := by
    have h2a : σ 2 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h2b : σ 2 ≠ 0 := by rw [← h0]; exact rectangleType6_ne hσ (by decide)
    have h2c : σ 2 ≠ 1 := by rw [← h5]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 0 → z ≠ 1 → z = 3) _ h2a h2b h2c
  have h1 : σ 1 = 2 := by
    have h1a : σ 1 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h1b : σ 1 ≠ 0 := by rw [← h0]; exact rectangleType6_ne hσ (by decide)
    have h1c : σ 1 ≠ 1 := by rw [← h6]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 3 → z ≠ 0 → z ≠ 1 → z = 2) _ h1a h1b h1c
  have h8 : σ 8 = 1 := by
    have h8a : σ 8 ≠ 3 := by rw [← h9]; exact rectangleType6_ne hσ (by decide)
    have h8b : σ 8 ≠ 0 := by rw [← h0]; exact rectangleType6_ne hσ (by decide)
    have h8c : σ 8 ≠ 2 := by rw [← h1]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 3 → z ≠ 0 → z ≠ 2 → z = 1) _ h8a h8b h8c
  have h11 : σ 11 = 1 := by
    have h11a : σ 11 ≠ 2 := by rw [← h10]; exact rectangleType6_ne hσ (by decide)
    have h11b : σ 11 ≠ 3 := by rw [← h2]; exact rectangleType6_ne hσ (by decide)
    have h11c : σ 11 ≠ 0 := by rw [← h3]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 0 → z = 1) _ h11a h11b h11c
  funext i
  fin_cases i <;> simp [rectangleType6WitnessSolution, *]

/-- Cell `0` carries the two candidates `{0, 1}` before the step. -/
theorem rectangleType6Witness_target (v : Fin 4) :
    State.Candidate rectangleType6Scopes rectangleType6State 0 v ↔
      v = 0 ∨ v = 1 := by
  fin_cases v <;> decide

/-- Type 6 justifies the elimination of `1` at `0` on the witness. -/
theorem rectangleType6Witness_fires :
    Justified rectangleType6Scopes (candidateBoard rectangleType6Scopes rectangleType6State)
      (Effect.elim 0 1) :=
  unique_rectangle_type6_elim_justified rectangleType6Premises rectangleType6Witness_unique 0
    (by decide) 1 rfl (by decide)

/-- The value `1` is a candidate at `0` before the step and is not after it. -/
theorem rectangleType6Witness_mords :
    (candidateBoard rectangleType6Scopes rectangleType6State).cands 0 1 ∧
    ¬ (Effect.apply (candidateBoard rectangleType6Scopes rectangleType6State)
      (Effect.elim 0 1)).cands 0 1 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType6State 0 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ### The type 6 counterexample

The same premises, but **without uniqueness**: the state fixes cells `4 = 2`,
`5 = 3`, `6 = 3`, `7 = 2`, `9 = 3`, `10 = 2` and `12 = 0`. The four corners are
empty and carry only `{0, 1}` as candidates; the value `0` remains confined to
the corners in the two rows and the two columns. The type 6 premises therefore
still hold.

But the grid has **several solutions**: the four corners carry only `{0, 1}`, and
swapping the two values on the four corners gives a second compatible solution.
The elimination of `1` at `0` is therefore not `Justified`.

The counterexample is **degenerate**: the loose corners are tight there as well.
That is precisely what makes the swapping argument indispensable — on a faithful
shape (loose corners strictly larger than `{a, b}`), the premises already forbid
the deadly configuration.
-/

/-- The state of the type 6 counterexample. -/
def rectangleType6CounterState : State (Fin 13) (Fin 4) :=
  fun x => if x = 4 then some 2 else if x = 5 then some 3 else if x = 6 then some 3
    else if x = 7 then some 2 else if x = 9 then some 3 else if x = 10 then some 2
    else if x = 12 then some 0 else none

/-- Decidability of the candidates on the state of the counterexample. -/
local instance rectangleType6CounterCandidateDecidable (x : Fin 13) (v : Fin 4) :
    Decidable (State.Candidate rectangleType6Scopes rectangleType6CounterState x v) := by
  unfold State.Candidate
  infer_instance

/-- Decidability of the compatibility on the state of the counterexample. -/
local instance rectangleType6CounterCompatibleDecidable (σ : Solution (Fin 13) (Fin 4)) :
    Decidable (State.Compatible rectangleType6Scopes rectangleType6CounterState σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType6Scopes, ∀ x y : Fin 13,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType6CounterState x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- The type 6 premises on the counterexample: they hold without uniqueness. -/
def rectangleType6CounterPremises :
    UniqueRectangleType6 rectangleType6Scopes rectangleType6CounterState where
  geometry := rectangleType6Geometry
  a := 0
  b := 1
  ab_ne := by decide
  v := 0
  w := 1
  vw_ne := by decide
  vw_pair := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType6Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  tight0 := by
    intro val
    fin_cases val <;> decide
  tight3 := by
    intro val
    fin_cases val <;> decide
  row0_corners := by decide
  row1_corners := by decide
  col0_corners := by decide
  col1_corners := by decide
  rows_mem := by intro i; fin_cases i <;> decide
  cols_mem := by intro i; fin_cases i <;> decide
  rows_full := by intro i; fin_cases i <;> decide
  cols_full := by intro i; fin_cases i <;> decide
  house := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
  house_rows := by intro i; fin_cases i <;> decide
  house_cols := by intro i; fin_cases i <;> decide
  confined := by
    intro x hx hfree hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
  no_fixed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- First solution of the counterexample: corner `0` carries the target value `1`. -/
def rectangleType6DeadlySolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 1
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 3 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 3 else if x = 10 then 2 else if x = 11 then 3
    else 0

/-- Second solution of the counterexample: corner `0` carries `0`. -/
def rectangleType6OtherSolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 3 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 3 else if x = 10 then 2 else if x = 11 then 3
    else 0

/-- The two solutions of the counterexample are distinct. -/
theorem rectangleType6_two_solutions :
    rectangleType6DeadlySolution ≠ rectangleType6OtherSolution := by
  intro h
  have he : (1 : Fin 4) = 0 := congrArg (fun σ : Solution (Fin 13) (Fin 4) => σ 0) h
  exact absurd he (by decide)

/-- Without uniqueness, the solution carrying the target value refutes the elimination. -/
theorem rectangleType6Counter_not_justified :
    ¬ Justified rectangleType6Scopes
        (candidateBoard rectangleType6Scopes rectangleType6CounterState)
      (Effect.elim 0 1) := by
  intro h
  cases h with
  | elim hf =>
    have hσ : State.Compatible rectangleType6Scopes rectangleType6CounterState
        rectangleType6DeadlySolution := by decide
    exact hf rectangleType6DeadlySolution
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-! ## The hidden unique rectangle (`hidden_rectangle`)

Corner `3` is the target `D`; corner `0`, its diagonal, is **tight** (its
candidates are exactly `a` and `b`); corners `1` and `2` are the two corners
adjacent to `D`, one in its row, the other in its column.

The value `a` has no place, in the row of `D` as in its column, outside the
corners. If `D` held `b`, then `a` would have to be carried both by corner `1`
and by corner `2` — the two adjacent corners. The tight corner, which sees both,
could then only carry `b`: the four corners would carry `{a, b}`, the deadly
pattern, and uniqueness would be contradicted.

The argument assumes that the row and the column of `D` are **full houses**:
`full_house_present` (cf `Sudoku.Basic`) places every value in them.
-/

/-- The horizontal edge of the first row is the one of corners `0` and `2`. -/
theorem rectangleRowEdge_zero [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleRowEdge corner 0 = {corner 0, corner 2} := by
  simp [rectangleRowEdge]

/-- The horizontal edge of the second row is the one of corners `1` and `3`. -/
theorem rectangleRowEdge_one [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleRowEdge corner 1 = {corner 1, corner 3} := by
  simp [rectangleRowEdge]

/-- The vertical edge of the first column is the one of corners `0` and `1`. -/
theorem rectangleColEdge_zero [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleColEdge corner 0 = {corner 0, corner 1} := by
  simp [rectangleColEdge]

/-- The vertical edge of the second column is the one of corners `2` and `3`. -/
theorem rectangleColEdge_one [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleColEdge corner 1 = {corner 2, corner 3} := by
  simp [rectangleColEdge]

/-- Corners `0` and `1` share the scope `cols 0`. -/
theorem RectangleGeometry.corner01_scope [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) :
    G.corner 0 ∈ G.cols 0 ∧ G.corner 1 ∈ G.cols 0 := by
  have h0 : G.corner 0 ∈ G.cols 0 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 0]
    simp [rectangleColEdge_zero]
  have h1 : G.corner 1 ∈ G.cols 0 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 0]
    simp [rectangleColEdge_zero]
  exact ⟨(Finset.mem_inter.mp h0).1, (Finset.mem_inter.mp h1).1⟩

/-- Corners `1` and `3` share the scope `rows 1`. -/
theorem RectangleGeometry.corner13_scope [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) :
    G.corner 1 ∈ G.rows 1 ∧ G.corner 3 ∈ G.rows 1 := by
  have h1 : G.corner 1 ∈ G.rows 1 ∩ rectangleCorners G.corner := by
    rw [G.row_cut 1]
    simp [rectangleRowEdge_one]
  have h3 : G.corner 3 ∈ G.rows 1 ∩ rectangleCorners G.corner := by
    rw [G.row_cut 1]
    simp [rectangleRowEdge_one]
  exact ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h3).1⟩

/-- Corners `2` and `3` share the scope `cols 1`. -/
theorem RectangleGeometry.corner23_scope [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) :
    G.corner 2 ∈ G.cols 1 ∧ G.corner 3 ∈ G.cols 1 := by
  have h2 : G.corner 2 ∈ G.cols 1 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 1]
    simp [rectangleColEdge_one]
  have h3 : G.corner 3 ∈ G.cols 1 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 1]
    simp [rectangleColEdge_one]
  exact ⟨(Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h3).1⟩

/-- The value `v` is carried, in the scope `s`, only by the cells of `T`:
    no cell of `s \ T` is fixed to `v`, and `v` is not a candidate there. -/
def OnlyIn [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) (v : V)
    (s T : Finset ι) : Prop :=
  (∀ x ∈ s, x ∉ T → ∀ w, st x = some w → w ≠ v) ∧
  (∀ x ∈ s, x ∉ T → ¬ State.Candidate scopes st x v)

/-- The premises of the hidden unique rectangle.

    Corner `0` is the **tight** corner, the diagonal of the target `D` = corner
    `3`; corners `1` and `2` are the two corners adjacent to `D`. The value `a`
    has no place, in the row of `D` as in its column, outside the corners: `D`
    can therefore not carry `b`. -/
structure HiddenRectangle [DecidableEq ι] [Fintype V] (scopes : Scopes ι) (st : State ι V)
    where
  /-- The two-block rectangle. -/
  geometry : RectangleGeometry scopes
  /-- The captive value. -/
  a : V
  /-- The value to eliminate. -/
  b : V
  /-- The two values are distinct. -/
  values_ne : a ≠ b
  /-- The tight corner has exactly the two candidates `a` and `b`. -/
  tight : ∀ v, State.Candidate scopes st (geometry.corner 0) v ↔ v = a ∨ v = b
  /-- The target `D` carries the two candidates. -/
  target_cands : State.Candidate scopes st (geometry.corner 3) a ∧
    State.Candidate scopes st (geometry.corner 3) b
  /-- No corner is fixed. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- The row of `D` is a full house. -/
  row_full : (geometry.rows 1).card = Fintype.card V
  /-- The column of `D` is a full house. -/
  col_full : (geometry.cols 1).card = Fintype.card V
  /-- `a` has no place, in the row of `D`, outside the corners. -/
  a_row : OnlyIn scopes st a (geometry.rows 1) (rectangleCorners geometry.corner)
  /-- `a` has no place, in the column of `D`, outside the corners. -/
  a_col : OnlyIn scopes st a (geometry.cols 1) (rectangleCorners geometry.corner)

/-- **Hidden unique rectangle.** Under the uniqueness hypothesis, the target `D`
    cannot carry the value `b`: the elimination of `b` at `D` is justified.

    The argument: if `D` held `b`, the value `a` would have to be carried by the
    corner of the row of `D` and by the corner of its column; the tight corner,
    which sees both, could then only carry `b`. The four corners would carry
    `{a, b}` — the deadly pattern — and the swap would give a second compatible
    solution. -/
theorem hidden_rectangle_elim_justified [DecidableEq ι] [DecidableEq V] [Fintype ι]
    [Fintype V] {scopes : Scopes ι} {st : State ι V} (R : HiddenRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.b) (htarget : c' = R.geometry.corner 3) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  subst c'
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have hval' : σ (R.geometry.corner 3) = R.b := hval.trans hv
  -- The row of `D` is a full house: `a` is carried in it.
  have hrow : ∃ x ∈ R.geometry.rows 1, σ x = R.a := by
    obtain ⟨x, hx, hxv⟩ :=
      full_house_present σ (R.geometry.rows 1) R.a R.row_full
        (hstate.1 (R.geometry.rows 1) (R.geometry.houses_mem 1).1)
    exact ⟨x, hx, hxv⟩
  obtain ⟨x, hx, hxv⟩ := hrow
  -- The carrier of `a` in the row of `D` is a corner.
  have hx_corner : x ∈ rectangleCorners R.geometry.corner := by
    by_contra hnc
    have hmem : x ∈ R.geometry.rows 1 ∧ x ∉ rectangleCorners R.geometry.corner :=
      ⟨hx, hnc⟩
    have hfree : st x = none := by
      cases hfx : st x with
      | none => rfl
      | some w =>
          exfalso
          have hw : w = R.a := ((hstate.2 x w hfx).symm).trans hxv
          exact R.a_row.1 x hmem.1 hmem.2 w hfx hw
    have hcand : State.Candidate scopes st x (σ x) :=
      State.candidate_of_compatible hstate hfree
    exact (R.a_row.2 x hmem.1 hmem.2 (hxv ▸ hcand)).elim
  -- This corner is one of the two corners of the row of `D`.
  have hx_row : x = R.geometry.corner 1 ∨ x = R.geometry.corner 3 := by
    have hmem : x ∈ R.geometry.rows 1 ∩ rectangleCorners R.geometry.corner :=
      Finset.mem_inter.mpr ⟨hx, hx_corner⟩
    rw [R.geometry.row_cut 1] at hmem
    simp only [rectangleRowEdge_one, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hx1 : x = R.geometry.corner 1 := by
    rcases hx_row with h | h
    · exact h
    · exfalso
      have hab : R.a = R.b := (h ▸ hxv).symm.trans hval'
      exact R.values_ne hab
  have hσ1 : σ (R.geometry.corner 1) = R.a := by rw [← hx1]; exact hxv
  -- The column of `D` is, too, a full house: `a` is carried in it.
  have hcol : ∃ y ∈ R.geometry.cols 1, σ y = R.a := by
    obtain ⟨y, hy, hyv⟩ :=
      full_house_present σ (R.geometry.cols 1) R.a R.col_full
        (hstate.1 (R.geometry.cols 1) (R.geometry.houses_mem 1).2.1)
    exact ⟨y, hy, hyv⟩
  obtain ⟨y, hy, hyv⟩ := hcol
  have hy_corner : y ∈ rectangleCorners R.geometry.corner := by
    by_contra hnc
    have hmem : y ∈ R.geometry.cols 1 ∧ y ∉ rectangleCorners R.geometry.corner :=
      ⟨hy, hnc⟩
    have hfree : st y = none := by
      cases hfy : st y with
      | none => rfl
      | some w =>
          exfalso
          have hw : w = R.a := ((hstate.2 y w hfy).symm).trans hyv
          exact R.a_col.1 y hmem.1 hmem.2 w hfy hw
    have hcand : State.Candidate scopes st y (σ y) :=
      State.candidate_of_compatible hstate hfree
    exact (R.a_col.2 y hmem.1 hmem.2 (hyv ▸ hcand)).elim
  have hy_col : y = R.geometry.corner 2 ∨ y = R.geometry.corner 3 := by
    have hmem : y ∈ R.geometry.cols 1 ∩ rectangleCorners R.geometry.corner :=
      Finset.mem_inter.mpr ⟨hy, hy_corner⟩
    rw [R.geometry.col_cut 1] at hmem
    simp only [rectangleColEdge_one, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hy2 : y = R.geometry.corner 2 := by
    rcases hy_col with h | h
    · exact h
    · exfalso
      have hab : R.a = R.b := (h ▸ hyv).symm.trans hval'
      exact R.values_ne hab
  have hσ2 : σ (R.geometry.corner 2) = R.a := by rw [← hy2]; exact hyv
  -- The tight corner cannot carry `a`: it sees corner `1`, which carries `a`.
  have hne01 : σ (R.geometry.corner 0) ≠ σ (R.geometry.corner 1) := by
    intro he
    have hAD := hstate.1 (R.geometry.cols 0) (R.geometry.houses_mem 0).2.1
    have hsc := R.geometry.corner01_scope
    exact absurd (R.geometry.corner_inj (hAD hsc.1 hsc.2 he)) (by decide)
  have hcorner0 : σ (R.geometry.corner 0) = R.a ∨ σ (R.geometry.corner 0) = R.b := by
    have hcand := State.candidate_of_compatible hstate
      (R.free (R.geometry.corner 0) (by simp [rectangleCorners]))
    exact (R.tight (σ (R.geometry.corner 0))).mp hcand
  have hσ0 : σ (R.geometry.corner 0) = R.b := by
    rcases hcorner0 with h | h
    · exact absurd h (by rw [← hσ1]; exact hne01)
    · exact h
  -- The four corners carry only `a` and `b`: the pattern is deadly.
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hσ0
    · exact Or.inl hσ1
    · exact Or.inl hσ2
    · exact Or.inr hval'
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.values_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, hunique⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((hunique τ hτ).trans (hunique σ hstate).symm)

/-- A justified elimination of the hidden unique rectangle preserves exactly the
    compatible solutions. -/
theorem hidden_rectangle_preserves [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : HiddenRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.b) (htarget : c' = R.geometry.corner 3) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (hidden_rectangle_elim_justified R hUniq c' v hv htarget)


/-! ## Witness: the hidden unique rectangle bites on a grid

The model holds ten cells and three values. The four corners are the cells
`0`, `1`, `2` and `3`; the target `D` is corner `3`, its tight diagonal is
corner `0`.

- row `0` is `{0, 2, 6}`, row `1` is `{1, 3, 4}` — the row of `D`;
- column `0` is `{0, 1, 7}`, column `1` is `{2, 3, 5}` — the column of `D`;
- the blocks of the model follow the rows.

The four fixed cells are `6 = 2`, `7 = 2`, `8 = 0` and `9 = 2`. Cell `8`, fixed
to `0`, deprives `4` and `5` of the value `0`; cell `9`, fixed to `2`, deprives
`4` and `5` of the value `2`. The pair `{5, 9}` then locks `5` to `1`, and
`{4, 9}` locks `4` to `1`.

The value `a = 0` has no place, in the row `{1, 3, 4}` as in the column
`{2, 3, 5}`, outside the corners: cell `4` is ruled out by `8`, cell `5` by `8`.
-/

/-- The scopes of the witness: two rows, two columns, two blocks and four
    auxiliary scopes. -/
def hiddenRectangleScopes : Scopes (Fin 10) :=
  {({0, 2, 6} : Finset (Fin 10)), {1, 3, 4}, {0, 1, 7}, {2, 3, 5},
   {4, 8}, {4, 9}, {5, 8}, {5, 9}}

/-- The state of the witness: `6` and `7` carry `2`, `8` carries `0`, `9` carries `2`. -/
def hiddenRectangleState : State (Fin 10) (Fin 3) :=
  fun x => if x = 6 then some 2 else if x = 7 then some 2
    else if x = 8 then some 0 else if x = 9 then some 2 else none

/-- The four corners of the model are the cells `0`, `1`, `2` and `3`. -/
private def hiddenRectangleCorner (i : Fin 4) : Fin 10 := ⟨i.val, by omega⟩

/-- The geometry of the witness: row `1` is `{1, 3, 4}`, column `1` is `{2, 3, 5}`. -/
def hiddenRectangleGeometry : RectangleGeometry hiddenRectangleScopes where
  corner := hiddenRectangleCorner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 10 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 6} else {1, 3, 4}
  cols := fun i => if i = 0 then {0, 1, 7} else {2, 3, 5}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 4}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [hiddenRectangleScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Deciding pairs by searching the finite type of the model's scopes. -/
local instance hiddenRectanglePeerDecidable (x y : Fin 10) :
    Decidable (IsPeer hiddenRectangleScopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥hiddenRectangleScopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Deciding candidates by walking the ten cells of the model. -/
local instance hiddenRectangleCandidateDecidable (st : State (Fin 10) (Fin 3))
    (x : Fin 10) (v : Fin 3) :
    Decidable (State.Candidate hiddenRectangleScopes st x v) := by
  unfold State.Candidate
  infer_instance

/-- Deciding the compatibility of a given assignment, without enumerating the solutions. -/
local instance hiddenRectangleCompatibleDecidable (st : State (Fin 10) (Fin 3))
    (σ : Solution (Fin 10) (Fin 3)) :
    Decidable (State.Compatible hiddenRectangleScopes st σ) :=
  decidable_of_iff
    ((∀ s : ↥hiddenRectangleScopes, ∀ x y : Fin 10,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, st x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Deciding that a value has no place outside the corners of a house. -/
local instance hiddenRectangleOnlyInDecidable (st : State (Fin 10) (Fin 3))
    (v : Fin 3) (s T : Finset (Fin 10)) :
    Decidable (OnlyIn hiddenRectangleScopes st v s T) := by
  unfold OnlyIn
  infer_instance

/-- The premises of the hidden unique rectangle on the witness: corner `0` is tight
    on `{0, 1}`, the target `3` carries the two candidates, and `0` has no place in
    the row `{1, 3, 4}` nor in the column `{2, 3, 5}` outside the corners. -/
def hiddenRectanglePremises : HiddenRectangle hiddenRectangleScopes hiddenRectangleState where
  geometry := hiddenRectangleGeometry
  a := 0
  b := 1
  values_ne := by decide
  tight := by
    intro v
    fin_cases v <;> decide
  target_cands := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners hiddenRectangleCorner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  row_full := by decide
  col_full := by decide
  a_row := by decide
  a_col := by decide

/-- Two pairs of the model carry different values in a solution. -/
private theorem hiddenRectangle_ne {st : State (Fin 10) (Fin 3)}
    {σ : Solution (Fin 10) (Fin 3)} (hσ : State.Compatible hiddenRectangleScopes st σ)
    {x y : Fin 10} (hpeer : IsPeer hiddenRectangleScopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- The local equalities and exclusions used to count the solutions of the witness. -/
private theorem hiddenRectangle_constraints {σ : Solution (Fin 10) (Fin 3)}
    (hσ : State.Compatible hiddenRectangleScopes hiddenRectangleState σ) :
    σ 6 = 2 ∧ σ 7 = 2 ∧ σ 8 = 0 ∧ σ 9 = 2 ∧ σ 4 = 1 ∧ σ 5 = 1 ∧
    σ 0 ≠ 2 ∧ σ 1 ≠ 2 ∧ σ 2 ≠ 2 ∧ σ 3 ≠ 1 ∧
    σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧ σ 2 ≠ σ 3 ∧
    σ 1 ≠ σ 4 ∧ σ 3 ≠ σ 4 ∧ σ 2 ≠ σ 5 ∧ σ 3 ≠ σ 5 := by
  have h6 : σ 6 = 2 := hσ.2 6 2 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h8 : σ 8 = 0 := hσ.2 8 0 rfl
  have h9 : σ 9 = 2 := hσ.2 9 2 rfl
  have h4n0 : σ 4 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h4n2 : σ 4 ≠ 2 := by rw [← h9]; exact hiddenRectangle_ne hσ (by decide)
  have h4 : σ 4 = 1 := (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 2 → v = 1) _ h4n0 h4n2
  have h5n0 : σ 5 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h5n2 : σ 5 ≠ 2 := by rw [← h9]; exact hiddenRectangle_ne hσ (by decide)
  have h5 : σ 5 = 1 := (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 2 → v = 1) _ h5n0 h5n2
  refine ⟨h6, h7, h8, h9, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  · rw [← h7]; exact hiddenRectangle_ne hσ (by decide)
  · rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  · rw [← h4]; exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)

/-- The unique assignment of the witness: the corners carry `1, 0, 0, 2`. -/
def hiddenRectangleWitnessSolution : Solution (Fin 10) (Fin 3) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 2
    else if x = 4 then 1 else if x = 5 then 1 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 0 else 2

/-- The witness admits exactly one compatible solution. -/
theorem hiddenRectangleWitness_unique :
    State.HasUniqueSolution hiddenRectangleScopes hiddenRectangleState := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨hiddenRectangleWitnessSolution, by decide, ?_⟩
  intro σ hσ
  obtain ⟨h6, h7, h8, h9, h4, h5, h0n2, h1n2, h2n2, h3n1, h01, h02, h13, h23, h14, h34, h25, h35⟩ :=
    hiddenRectangle_constraints hσ
  have h1 : σ 1 = 0 :=
    (by decide : ∀ v : Fin 3, v ≠ 2 → v ≠ 1 → v = 0) _ h1n2 (h4 ▸ h14)
  have h0 : σ 0 = 1 :=
    (by decide : ∀ v : Fin 3, v ≠ 2 → v ≠ 0 → v = 1) _ h0n2 (h1 ▸ h01)
  have h2 : σ 2 = 0 :=
    (by decide : ∀ v : Fin 3, v ≠ 2 → (1 : Fin 3) ≠ v → v = 0) _ h2n2 (h0 ▸ h02)
  have h3 : σ 3 = 2 :=
    (by decide : ∀ v : Fin 3, v ≠ 1 → (0 : Fin 3) ≠ v → v = 2) _ h3n1 (h1 ▸ h13)
  funext i
  fin_cases i <;> simp [hiddenRectangleWitnessSolution, *]

/-- The target `D` carries the three values before the step. -/
theorem hiddenRectangleWitness_target (v : Fin 3) :
    State.Candidate hiddenRectangleScopes hiddenRectangleState 3 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> decide

/-- The hidden unique rectangle justifies the elimination of `1` at `3` on the witness. -/
theorem witness_hidden_rectangle_fires :
    Justified hiddenRectangleScopes (candidateBoard hiddenRectangleScopes hiddenRectangleState)
      (Effect.elim 3 1) :=
  hidden_rectangle_elim_justified hiddenRectanglePremises hiddenRectangleWitness_unique 3 1 rfl rfl

/-- The targeted value is a candidate before the step and no longer is after it. -/
theorem witness_hidden_rectangle_mords :
    (candidateBoard hiddenRectangleScopes hiddenRectangleState).cands 3 1 ∧
    ¬ (Effect.apply (candidateBoard hiddenRectangleScopes hiddenRectangleState)
      (Effect.elim 3 1)).cands 3 1 := by
  refine ⟨?_, ?_⟩
  · have hfree : hiddenRectangleState 3 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    exact hiddenRectanglePremises.target_cands.2
  · simp [Effect.apply_elim]

/-! ## Counterexample: the uniqueness hypothesis is necessary

The same grid, but clue `9` holds `1` instead of `2`. The premises of the hidden
unique rectangle still hold — corner `0` is tight on `{0, 1}`, the target `3`
carries `1`, and `0` has no place in the row or the column of the target outside
the corners. The grid now has **two solutions**, one of which carries `1` at
`3`: the elimination of `1` at `3` is no longer justified. -/

/-- The state of the counterexample: `9` carries `1` instead of `2`. -/
def hiddenRectangleCounterState : State (Fin 10) (Fin 3) :=
  fun x => if x = 6 then some 2 else if x = 7 then some 2
    else if x = 8 then some 0 else if x = 9 then some 1 else none

/-- The premises of the hidden unique rectangle still hold on the counterexample. -/
def hiddenRectangleCounterPremises :
    HiddenRectangle hiddenRectangleScopes hiddenRectangleCounterState where
  geometry := hiddenRectangleGeometry
  a := 0
  b := 1
  values_ne := by decide
  tight := by
    intro v
    fin_cases v <;> decide
  target_cands := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners hiddenRectangleCorner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  row_full := by decide
  col_full := by decide
  a_row := by decide
  a_col := by decide

/-- The local equalities and exclusions of the counterexample. -/
private theorem hiddenRectangleCounter_constraints {σ : Solution (Fin 10) (Fin 3)}
    (hσ : State.Compatible hiddenRectangleScopes hiddenRectangleCounterState σ) :
    σ 6 = 2 ∧ σ 7 = 2 ∧ σ 8 = 0 ∧ σ 9 = 1 ∧ σ 4 = 2 ∧ σ 5 = 2 ∧
    σ 0 ≠ 2 ∧ σ 1 ≠ 2 ∧ σ 2 ≠ 2 ∧ σ 3 ≠ 2 ∧
    σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧ σ 2 ≠ σ 3 ∧
    σ 2 ≠ σ 5 ∧ σ 3 ≠ σ 5 := by
  have h6 : σ 6 = 2 := hσ.2 6 2 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h8 : σ 8 = 0 := hσ.2 8 0 rfl
  have h9 : σ 9 = 1 := hσ.2 9 1 rfl
  have h4n0 : σ 4 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h4n1 : σ 4 ≠ 1 := by rw [← h9]; exact hiddenRectangle_ne hσ (by decide)
  have h4 : σ 4 = 2 := (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v = 2) _ h4n0 h4n1
  have h0n2 : σ 0 ≠ 2 := by rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  have h1n2 : σ 1 ≠ 2 := by rw [← h7]; exact hiddenRectangle_ne hσ (by decide)
  have h2n2 : σ 2 ≠ 2 := by rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  have h3n2 : σ 3 ≠ 2 := by rw [← h4]; exact hiddenRectangle_ne hσ (by decide)
  have h01 : σ 0 ≠ σ 1 := hiddenRectangle_ne hσ (by decide)
  have h02 : σ 0 ≠ σ 2 := hiddenRectangle_ne hσ (by decide)
  have h13 : σ 1 ≠ σ 3 := hiddenRectangle_ne hσ (by decide)
  have h23 : σ 2 ≠ σ 3 := hiddenRectangle_ne hσ (by decide)
  have hpattern : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0 ∧ σ 3 = 1) :=
    (by decide : ∀ a b c d : Fin 3,
      a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → a ≠ b → a ≠ c → b ≠ d →
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1))
      _ _ _ _ h0n2 h1n2 h2n2 h3n2 h01 h02 h13
  have h5n0 : σ 5 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h25 : σ 2 ≠ σ 5 := hiddenRectangle_ne hσ (by decide)
  have h35 : σ 3 ≠ σ 5 := hiddenRectangle_ne hσ (by decide)
  have h5 : σ 5 = 2 := by
    rcases hpattern with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · exact (by decide : ∀ v : Fin 3, v ≠ 0 → (1 : Fin 3) ≠ v → v = 2) _ h5n0 (hc ▸ h25)
    · exact (by decide : ∀ v : Fin 3, v ≠ 0 → (1 : Fin 3) ≠ v → v = 2) _ h5n0 (hd ▸ h35)
  refine ⟨h6, h7, h8, h9, h4, h5, h0n2, h1n2, h2n2, h3n2, h01, h02, h13, h23, h25, h35⟩

/-- First solution of the counterexample: the target carries `0`. -/
def hiddenRectangleCounterSolutionZero : Solution (Fin 10) (Fin 3) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 2 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 0 else 1

/-- Second solution of the counterexample: the target carries `1`, the targeted value. -/
def hiddenRectangleCounterSolutionOne : Solution (Fin 10) (Fin 3) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 1
    else if x = 4 then 2 else if x = 5 then 2 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 0 else 1

/-- The counterexample admits these two solutions, distinct, and no other. -/
theorem hiddenRectangleCounter_exactly_two_solutions :
    hiddenRectangleCounterSolutionZero ≠ hiddenRectangleCounterSolutionOne ∧
    ∀ σ, State.Compatible hiddenRectangleScopes hiddenRectangleCounterState σ ↔
      σ = hiddenRectangleCounterSolutionZero ∨ σ = hiddenRectangleCounterSolutionOne := by
  refine ⟨?_, ?_⟩
  · intro h
    have he : (0 : Fin 3) = 1 := congrArg (fun σ : Solution (Fin 10) (Fin 3) => σ 3) h
    exact absurd he (by decide)
  · intro σ
    constructor
    · intro hσ
      obtain ⟨h6, h7, h8, h9, h4, h5, h0n2, h1n2, h2n2, h3n2, h01, h02, h13, h23, h25, h35⟩ :=
        hiddenRectangleCounter_constraints hσ
      have hpattern : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨
          (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0 ∧ σ 3 = 1) :=
        (by decide : ∀ a b c d : Fin 3,
          a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → a ≠ b → a ≠ c → b ≠ d →
          (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1))
          _ _ _ _ h0n2 h1n2 h2n2 h3n2 h01 h02 h13
      rcases hpattern with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · left
        funext i
        fin_cases i <;> simp [hiddenRectangleCounterSolutionZero, *]
      · right
        funext i
        fin_cases i <;> simp [hiddenRectangleCounterSolutionOne, *]
    · rintro (rfl | rfl) <;> decide

/-- Without uniqueness, the solution carrying the targeted value refutes the elimination. -/
theorem counterexample_hidden_rectangle_without_uniqueness :
    ¬ Justified hiddenRectangleScopes
        (candidateBoard hiddenRectangleScopes hiddenRectangleCounterState)
        (Effect.elim 3 1) := by
  intro h
  cases h with
  | elim hf =>
    have hσ := (hiddenRectangleCounter_exactly_two_solutions.2
      hiddenRectangleCounterSolutionOne).mpr (Or.inr rfl)
    exact hf hiddenRectangleCounterSolutionOne
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-- Premises for the type 1 avoidable rectangle. All four corners are free in
    the initial state, but three are already resolved in the current state: corner `0`
    carries `b`, corners `1` and `2` carry `a`, and target corner `3` is empty. -/
structure AvoidableRectangle [DecidableEq ι] (scopes : Scopes ι)
    (initial current : State ι V) where
  /-- Two-block rectangle geometry. -/
  geometry : RectangleGeometry scopes
  /-- First pattern value. -/
  a : V
  /-- Second pattern value, to be eliminated at the target. -/
  b : V
  /-- The two values are distinct. -/
  values_ne : a ≠ b
  /-- The current state extends the initial state. -/
  current_extends_initial : State.Extends initial current
  /-- No corner is an initial clue. -/
  initial_free : ∀ x ∈ rectangleCorners geometry.corner, initial x = none
  /-- Corner `0` carries the second value. -/
  corner0 : current (geometry.corner 0) = some b
  /-- Corner `1` carries the first value. -/
  corner1 : current (geometry.corner 1) = some a
  /-- Opposite corner `2` carries the same value. -/
  corner2 : current (geometry.corner 2) = some a
  /-- The second value remains a candidate for the empty target corner `3`. -/
  target_candidate : State.Candidate scopes current (geometry.corner 3) b

/-- **Type 1 avoidable rectangle.** Uniqueness of the initial state forbids `b`
    in the target: if it took that value, the four corners would form the deadly
    pattern, and swapping would produce a second solution of the initial state. -/
theorem avoidable_rectangle_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {initial current : State ι V}
    (R : AvoidableRectangle scopes initial current)
    (hUniq : State.HasUniqueSolution scopes initial) :
    Justified scopes (candidateBoard scopes current)
      (Effect.elim (R.geometry.corner 3) R.b) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes current σ := hσ.1
  have h0 : σ (R.geometry.corner 0) = R.b := hstate.2 _ R.b R.corner0
  have h1 : σ (R.geometry.corner 1) = R.a := hstate.2 _ R.a R.corner1
  have h2 : σ (R.geometry.corner 2) = R.a := hstate.2 _ R.a R.corner2
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner,
      σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr hval
  obtain ⟨τ, hτ, hne⟩ := R.geometry.exists_swapped R.a R.b R.values_ne σ hstate
    R.current_extends_initial R.initial_free hvals
  obtain ⟨σ₀, _, hunique⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((hunique τ hτ).trans (hunique σ (State.compatible_of_extends R.current_extends_initial hstate)).symm)

/-- A justified avoidable elimination preserves exactly the solutions compatible
    with the current state. -/
theorem avoidable_rectangle_preserves [DecidableEq ι] [DecidableEq V]
    [Fintype ι] [Fintype V] {scopes : Scopes ι} {initial current : State ι V}
    (R : AvoidableRectangle scopes initial current)
    (hUniq : State.HasUniqueSolution scopes initial) :
    Board.CompatibleSolutions scopes
      (Effect.apply (candidateBoard scopes current)
        (Effect.elim (R.geometry.corner 3) R.b))
      = Board.CompatibleSolutions scopes (candidateBoard scopes current) :=
  justified_preserves (avoidable_rectangle_elim_justified R hUniq)

/-! ## Avoidable witness and counterexample

The witness reuses the finite unique-rectangle model: the initial state has one
solution, while three corners have been resolved in the current state. The target
is `2` in the unique solution, but `0` remains a candidate and is eliminated.
-/

def avoidableRectangleCurrentState : State (Fin 8) (Fin 3) := fun x =>
  if x = 0 then some 0 else if x = 1 then some 1 else if x = 2 then some 1
    else rectangleExampleState 2 x

local instance avoidableRectangleCandidateDecidable (st : State (Fin 8) (Fin 3))
    (x : Fin 8) (v : Fin 3) :
    Decidable (State.Candidate rectangleExampleScopes st x v) := by
  unfold State.Candidate
  infer_instance

def avoidableRectangleWitness :
    AvoidableRectangle rectangleExampleScopes (rectangleExampleState 2)
      avoidableRectangleCurrentState where
  geometry := rectangleExampleGeometry
  a := 1
  b := 0
  values_ne := by decide
  current_extends_initial := by
    intro x v hx
    by_cases h0 : x = 0
    · subst x
      simp [rectangleExampleState] at hx
    · by_cases h1 : x = 1
      · subst x
        simp [rectangleExampleState] at hx
      · by_cases h2 : x = 2
        · subst x
          simp [rectangleExampleState] at hx
        · simpa [avoidableRectangleCurrentState, h0, h1, h2] using hx
  initial_free := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x <;>
      simp [rectangleExampleState, rectangleExampleGeometry, rectangleExampleCorner]
  corner0 := by rfl
  corner1 := by rfl
  corner2 := by rfl
  target_candidate := by decide

theorem avoidable_rectangle_witness_fires :
    Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes avoidableRectangleCurrentState)
      (Effect.elim 3 0) :=
  avoidable_rectangle_elim_justified avoidableRectangleWitness rectangleWitness_unique

def avoidableRectangleCounterState : State (Fin 8) (Fin 3) := fun x =>
  if x = 0 then some 1 else if x = 1 then some 0 else if x = 2 then some 0
    else rectangleExampleState 0 x

def avoidableRectangleCounterexample :
    AvoidableRectangle rectangleExampleScopes (rectangleExampleState 0)
      avoidableRectangleCounterState where
  geometry := rectangleExampleGeometry
  a := 0
  b := 1
  values_ne := by decide
  current_extends_initial := by
    intro x v hx
    by_cases h0 : x = 0
    · subst x
      simp [rectangleExampleState] at hx
    · by_cases h1 : x = 1
      · subst x
        simp [rectangleExampleState] at hx
      · by_cases h2 : x = 2
        · subst x
          simp [rectangleExampleState] at hx
        · simpa [avoidableRectangleCounterState, h0, h1, h2] using hx
  initial_free := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x <;>
      simp [rectangleExampleState, rectangleExampleGeometry, rectangleExampleCorner]
  corner0 := by rfl
  corner1 := by rfl
  corner2 := by rfl
  target_candidate := by decide

theorem avoidable_rectangle_counterexample_not_justified :
    ¬ Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes avoidableRectangleCounterState)
      (Effect.elim 3 1) := by
  intro h
  cases h with
  | elim hElim =>
      have hstate : State.Compatible rectangleExampleScopes avoidableRectangleCounterState
          rectangleSolutionOne := by
        constructor
        · exact ((rectangle_exactly_two_solutions.2 rectangleSolutionOne).mpr (Or.inr rfl)).1
        · intro x v hx
          fin_cases x <;> simp_all [avoidableRectangleCounterState, rectangleExampleState,
            rectangleSolutionOne, rectangleExampleSolution]
      exact hElim rectangleSolutionOne
        ((compatible_candidateBoard_iff _ _ _).mpr hstate) rfl

end Sudoku_en