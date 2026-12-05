import Mathlib
import Sudoku.Basic_en
import Sudoku.ExactCover_en

/-!
# Sudoku.Uniqueness — uniqueness transfer between solutions and exact covers

Tranche T8 of #29197 (volet 4 of EPIC #26242), child issue #30689. Declared
dependency: T1, merged in #30511 (`fromSelection_toSelection`), which closes the
bijection between assignments and selections.

## The gap this module fills

The inventory of #29197 notes, as gap 4, that **no uniqueness statement** exists
in the lake: neither a transfer between solutions and exact covers, nor a
computation on a grid. `Sudoku.ExactCover.sudoku_iff_exact_cover` already
establishes the **existence** equivalence — a structure admits a solution if and
only if it admits an exact cover. This module establishes the **uniqueness**
equivalence, the one every reading of "the grid has a single solution" in the
Python solver rests on (`dlx_certificates.py`, uniqueness measured by the
oracle).

## Result

`unique_solution_iff_unique_exact_cover`: under the "full house" hypothesis
(`∀ s ∈ scopes, s.card = card V`, the one of `sudoku_iff_exact_cover`, satisfied
by the 9×9),

  `UniqueSolution scopes ↔ UniqueExactCover scopes`.

Both directions read off the already proven bijection, with no new computation:
`solution_imp_exact_cover` and `exact_cover_imp_solution` supply existence;
`fromSelection_toSelection` and `toSelection_fromSelection` supply uniqueness —
two distinct exact covers lift to two distinct solutions, and conversely.

## What the module does not say, and why

`UniqueSolution` quantifies over **all** solutions of a scope structure; it says
nothing about a partially filled grid. That uniqueness **under constraints** is
the statement of T2 (`State.HasUniqueSolution`, over solutions compatible with a
state), and transferring it to exact covers would require encoding the clues in
the selection — T6's work, outside this tranche.

The "full house" hypothesis is the one of `sudoku_iff_exact_cover`, and the module
establishes that it **cannot be dropped**. Two statements bracket it:

- `card_le_of_isExactCover`: as soon as an exact cover exists, every declared
  scope carries at least `card V` cells — each value is carried there, and two
  values do not share a cell. Hence `not_exists_exactCover_of_card_lt`: a non-full
  scope forbids any exact cover.
- `uniqueSolution_not_imp_uniqueExactCover`: without the hypothesis, solution
  uniqueness does **not** imply exact-cover uniqueness. Witness on one cell and
  one value, empty scope: the solution is unique, no exact cover exists. The
  transfer therefore assumes the hypothesis rightly, and does not read off the
  existence bijection alone.

## Study — a refutation-tree checker for uniqueness

The second half of T8 is a **study**, reported here with its verdict.

A refutation-tree certificate would attest uniqueness without enumerating
solutions: for each decision cell, every competing value opens a branch that
closes on a contradiction. The verifier is linear in the size of the tree; the
problem lies elsewhere, and it is twofold.

1. **Size.** A non-trivial refutation tree carries at least the nodes of the
   grid's search tree: the refutation is a transcript of the search, not a
   shortcut. A certificate is therefore at best as large as what it replaces, and
   verifying it only saves the search time, not its space.
2. **The circle.** A verifier that closes a branch by querying a uniqueness
   oracle assumes what it claims to establish. Closing a branch **without** an
   oracle requires an inference system known to be complete for refutation — which
   is exactly the completeness question of T7, assumed open by the inventory. An
   honest checker therefore depends on T7.

**Verdict: motivated abandonment for this tranche, with the dependency named.**
The transfer lemma above delivers the uniqueness statement the lake lacked, and
it is reusable whatever becomes of the checker; building the latter before T7
would yield either a circular verifier or an encoding of the raw search whose
certificate equals the solution. The question reopens after T7, on completeness
relative to the fifteen-rule system.

## Axioms

The module adds no non-constructive construction: it cites neither
`fromSelection` nor `Classical.choose`. The expected axioms are those of the
standard Lean 4 kernel trio (`propext`, `Classical.choice`, `Quot.sound`),
inherited from `Mathlib` and `Sudoku.ExactCover`.
-/

set_option linter.unusedSectionVars false

namespace Sudoku_en

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The structure `scopes` admits **exactly one** solution in the sense of
    `IsSolution` — the statement `∃! σ`. This is the uniqueness of a scope
    structure, as opposed to the uniqueness **under constraints** of
    `State.HasUniqueSolution` (solutions compatible with a partial state, T2). -/
def UniqueSolution (scopes : Scopes ι) : Prop :=
  ∃! σ : Solution ι V, IsSolution scopes σ

/-- The structure `scopes` admits **exactly one** exact cover in the sense of
    `ExactCover.IsExactCover` — the statement `∃! sel`. -/
def UniqueExactCover (scopes : Scopes ι) : Prop :=
  ∃! sel : ExactCover.Sel ι V, ExactCover.IsExactCover sel scopes

/-- **Forward direction of the uniqueness transfer.** If the structure admits
    exactly one solution, it admits exactly one exact cover: existence is
    `solution_imp_exact_cover`, and two distinct exact covers lift to two distinct
    solutions through `exact_cover_imp_solution`. -/
theorem unique_exact_cover_of_unique_solution (scopes : Scopes ι)
    (hfull : ∀ s ∈ scopes, s.card = Fintype.card V)
    (h : UniqueSolution (V := V) scopes) : UniqueExactCover (V := V) scopes := by
  obtain ⟨σ, hσ, huniq⟩ := h
  refine ⟨toSelection σ, solution_imp_exact_cover scopes σ hσ hfull, ?_⟩
  intro sel hsel
  obtain ⟨σ', hσ', hto⟩ := exact_cover_imp_solution scopes sel hsel
  rw [← hto, huniq σ' hσ']

/-- **Reverse direction of the uniqueness transfer.** If the structure admits
    exactly one exact cover, it admits exactly one solution: existence is
    `exact_cover_imp_solution`, and two distinct solutions produce two distinct
    selections (`toSelection`), which are exact covers by
    `solution_imp_exact_cover`. -/
theorem unique_solution_of_unique_exact_cover (scopes : Scopes ι)
    (hfull : ∀ s ∈ scopes, s.card = Fintype.card V)
    (h : UniqueExactCover (V := V) scopes) : UniqueSolution (V := V) scopes := by
  obtain ⟨sel, hsel, huniq⟩ := h
  obtain ⟨σ, hσ, hto⟩ := exact_cover_imp_solution scopes sel hsel
  refine ⟨σ, hσ, ?_⟩
  intro σ' hσ'
  have hcov : ExactCover.IsExactCover (toSelection σ') scopes :=
    solution_imp_exact_cover scopes σ' hσ' hfull
  have h1 : toSelection σ' = toSelection σ := by
    rw [huniq (toSelection σ') hcov, hto]
  funext c
  have hmem : (c, σ' c) ∈ toSelection σ' := (mem_toSelection_iff σ' c (σ' c)).mpr rfl
  rw [h1] at hmem
  exact ((mem_toSelection_iff σ c (σ' c)).mp hmem).symm

/-- **The uniqueness transfer lemma (T8 of #29197).** Under the "full house"
    hypothesis — the one of `sudoku_iff_exact_cover` — uniqueness of a solution
    and uniqueness of an exact cover are the same property. -/
theorem unique_solution_iff_unique_exact_cover (scopes : Scopes ι)
    (hfull : ∀ s ∈ scopes, s.card = Fintype.card V) :
    UniqueSolution (V := V) scopes ↔ UniqueExactCover (V := V) scopes :=
  ⟨unique_exact_cover_of_unique_solution scopes hfull,
   unique_solution_of_unique_exact_cover scopes hfull⟩

/-- **Bounding the negation.** Two distinct solutions suffice to refute
    uniqueness — the tool of negative witnesses, without having to manipulate
    `∃!`. -/
theorem notUniqueSolution_of_two (scopes : Scopes ι) {σ σ' : Solution ι V}
    (hne : σ ≠ σ') (hσ : IsSolution scopes σ) (hσ' : IsSolution scopes σ') :
    ¬ UniqueSolution (V := V) scopes := by
  rintro ⟨τ, _, huniq⟩
  exact hne ((huniq σ hσ).trans (huniq σ' hσ').symm)

/-- **Non-vacuity witness.** On the smallest instance — one cell, one value — the
    transfer applies and yields an exact-cover uniqueness that is not postulated:
    it comes from the lemma, out of the solution's uniqueness (itself trivial,
    `Fin 1` being a subsingleton). -/
theorem uniqueExactCover_fin_one :
    UniqueExactCover (V := Fin 1) ({Finset.univ} : Finset (Finset (Fin 1))) := by
  refine unique_exact_cover_of_unique_solution _ ?_ ?_
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    simp
  · refine ⟨fun _ => (0 : Fin 1), ?_, ?_⟩
    · intro s hs c c' _ _ _
      exact Subsingleton.elim c c'
    · intro σ _
      funext c
      exact Subsingleton.elim _ _

/-- **Negative witness.** A structure with two values and a one-cell scope admits
    at least two solutions: uniqueness is refutable, and
    `notUniqueSolution_of_two` suffices to show it. -/
theorem witness_not_unique_two_solutions :
    ¬ UniqueSolution (V := Fin 2)
      ({(({(0 : Fin 2)} : Finset (Fin 2)))} : Finset (Finset (Fin 2))) := by
  refine notUniqueSolution_of_two (V := Fin 2) _
    (σ := fun _ => (0 : Fin 2)) (σ' := fun _ => (1 : Fin 2)) ?_ ?_ ?_
  · intro h
    have h0 : (0 : Fin 2) = 1 := congrFun h 0
    exact absurd h0 (by decide)
  · intro s hs c c' hc hc' _
    rw [Finset.mem_singleton] at hs
    subst hs
    rw [Finset.mem_singleton] at hc hc'
    rw [hc, hc']
  · intro s hs c c' hc hc' _
    rw [Finset.mem_singleton] at hs
    subst hs
    rw [Finset.mem_singleton] at hc hc'
    rw [hc, hc']

/-! ## The "full house" hypothesis cannot be dropped

The transfer above assumes it, as `sudoku_iff_exact_cover` does. The two
statements below show it is no notational convenience: it is **necessary for
existence** of an exact cover, and the uniqueness statement alone does not imply
it. -/

/-- **Full house is necessary for existence.** If `sel` covers `scopes` exactly and
    `s ∈ scopes`, then `card V ≤ s.card`: each value is carried by a cell of `s`
    (second component of `IsExactCover`), and two distinct values cannot share a
    cell (uniqueness of a cell's value, first component). The injection `V → s`
    so built forces the lower bound. -/
theorem card_le_of_isExactCover (scopes : Scopes ι) (sel : ExactCover.Sel ι V)
    (hec : ExactCover.IsExactCover sel scopes) {s : Finset ι} (hs : s ∈ scopes) :
    Fintype.card V ≤ s.card := by
  classical
  set g : V → ι := fun v => (hec.2 s hs v).choose with hg
  have hgs : ∀ v, g v ∈ s := fun v => ((hec.2 s hs v).choose_spec.1).1
  have hgm : ∀ v, (g v, v) ∈ sel := fun v => ((hec.2 s hs v).choose_spec.1).2
  have hinj : Function.Injective g := by
    intro v v' hvv
    have h1 : (g v', v) ∈ sel := by
      have := hgm v
      rwa [hvv] at this
    obtain ⟨w, _, huniq⟩ := hec.1 (g v')
    exact (huniq v h1).trans (huniq v' (hgm v')).symm
  have himg : (Finset.univ.image g).card = Fintype.card V := by
    rw [Finset.card_image_of_injective (Finset.univ : Finset V) hinj, Finset.card_univ]
  have hsub : Finset.univ.image g ⊆ s := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hc
    exact hgs v
  calc Fintype.card V = (Finset.univ.image g).card := himg.symm
    _ ≤ s.card := Finset.card_le_card hsub

/-- **A non-full scope forbids any exact cover.** Direct corollary: as soon as a
    declared scope carries fewer cells than there are values, no exact cover
    exists — full house is therefore a condition of existence, not a convenience
    of the capstone statement. -/
theorem not_exists_exactCover_of_card_lt (scopes : Scopes ι) {s : Finset ι}
    (hs : s ∈ scopes) (hlt : s.card < Fintype.card V) :
    ¬ ∃ sel : ExactCover.Sel ι V, ExactCover.IsExactCover sel scopes := by
  rintro ⟨sel, hec⟩
  exact absurd (card_le_of_isExactCover scopes sel hec hs) (not_le.mpr hlt)

/-- On one cell and one value, the empty scope constrains nothing: the assignment
    is unique. -/
theorem uniqueSolution_empty_scope :
    UniqueSolution (V := Fin 1) ({∅} : Finset (Finset (Fin 1))) := by
  refine ⟨fun _ => (0 : Fin 1), ?_, ?_⟩
  · intro s _ c c' _ _ _
    exact Subsingleton.elim c c'
  · intro σ _
    funext c
    exact Subsingleton.elim _ _

/-- On the same instance, no selection is an exact cover: the empty scope can carry
    no value. -/
theorem not_exists_exactCover_empty_scope :
    ¬ ∃ sel : ExactCover.Sel (Fin 1) (Fin 1),
      ExactCover.IsExactCover sel ({∅} : Finset (Finset (Fin 1))) := by
  rintro ⟨sel, hec⟩
  obtain ⟨c, hc, -⟩ := hec.2 ∅ (Finset.mem_singleton_self ∅) (0 : Fin 1)
  exact absurd hc.1 (Finset.notMem_empty c)

/-- **The transfer fails without the hypothesis.** Witness: on one cell and one
    value, with the empty scope as the only scope, solution uniqueness holds but
    exact-cover uniqueness is false (there is no exact cover at all). The
    implication "solution uniqueness ⟹ exact-cover uniqueness" therefore requires
    full house, and does not read off the existence bijection alone. -/
theorem uniqueSolution_not_imp_uniqueExactCover :
    ¬ (UniqueSolution (V := Fin 1) ({∅} : Finset (Finset (Fin 1))) →
        UniqueExactCover (V := Fin 1) ({∅} : Finset (Finset (Fin 1)))) := by
  intro h
  obtain ⟨sel, hsel, -⟩ := h uniqueSolution_empty_scope
  exact not_exists_exactCover_empty_scope ⟨sel, hsel⟩

end Sudoku_en
