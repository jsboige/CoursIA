import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Tactic.Linarith

namespace CompactnessLean_en

/-!
# Section 3 — the infinitesimal does not exist in the reals

Section 3 of fold 1 of #35214 (Sheydvasser, *Calculus and Second-Order Logic*,
19/12/2026). It formalizes what the first-order reading of a real number
misses: in the standard reals there is **no positive infinitesimal**.

The article's argument runs on two halves, both formalized in this module:

* **half 1 (standard reals)** — the reals are *archimedean*: for every
  positive real `x`, some positive integer `n` satisfies `1/n < x`. Thus
  there is no positive real smaller than every positive rational.
* **half 2 (nonstandard reals)** — Mathlib carries the hyperreals `ℝ*`
  (`Mathlib/Analysis/Real/Hyperreal.lean`, pinned at `db584cd6`): `ε` is a
  strictly positive infinitesimal there, smaller than every strictly positive
  standard real. Moreover, the image of the standard reals in `ℝ*` is bounded
  but has no least upper bound: if `B` bounds it, `B - 1` still bounds it.

This module formalizes both halves. The other two results below are
elementary order facts about `ℝ`, not witnesses to the failure of
completeness in a nonstandard model. This distinction matters: `{x : ℝ | x
< 1}` does have `1` as its least upper bound, including in a nonstandard
model — the set with no least upper bound is the image of the standard
reals in `ℝ*`.

The module assumes no axiom beyond Lean's classical ones (`propext`,
`Classical.choice`, `Quot.sound`): `#print axioms` verifies this in the
VERIF-09 notebook.
-/

/-- The reals are archimedean: for every positive `x`, some positive
integer `n` satisfies `1 / n < x`. Hence `ℝ` has no positive infinitesimal. -/
theorem pas_d_infinitesimal_positif (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ 1 / (n : ℝ) < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine ⟨n + 1, by positivity, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hn

/-- `1` is the **least upper bound** of the elements strictly below `1`: it
bounds them all, and every upper bound `M` of those elements satisfies
`1 ≤ M`. This is an elementary order fact about `ℝ`, true in a nonstandard
model as well: the set with no least upper bound is the image of the
standard reals, not `{x | x < 1}`. -/
theorem majorant_minimal_des_inferieurs :
    IsLUB {x : ℝ | x < 1} 1 := by
  constructor
  · intro x hx
    exact le_of_lt hx
  · intro M hM
    by_cases h : M < 1
    · -- `M` itself is below `1`, so it is bounded by `M`; but the midpoint of
      -- `M` and `1` is below `1` and strictly above `M`: contradiction.
      have hx : (M + 1) / 2 < 1 := by linarith
      have hle : (M + 1) / 2 ≤ M := hM hx
      linarith
    · exact le_of_not_gt h

/-- The elements strictly below `1` have **no greatest element**: for every
`x < 1` there is a strictly greater element still below `1`. Together with
`majorant_minimal_des_inferieurs`, this says the set `{x | x < 1}` has a
least upper bound and no greatest element — the standard-reals picture. -/
theorem pas_de_plus_grand_inferieur (x : ℝ) (hx : x < 1) :
    ∃ y : ℝ, x < y ∧ y < 1 :=
  ⟨(x + 1) / 2, by linarith, by linarith⟩

/-- In Mathlib's hyperreals, `ε` is a strictly positive infinitesimal,
smaller than every strictly positive standard real. -/
theorem infinitesimal_positif_hyperreel :
    0 < Hyperreal.epsilon ∧ ∀ r : ℝ, 0 < r → Hyperreal.epsilon < (r : ℝ*) :=
  ⟨Hyperreal.epsilon_pos, fun r hr => Hyperreal.epsilon_lt_of_pos hr⟩

/-- The image of the standard reals in `ℝ*` has no least upper bound: if
`B` bounds every standard real viewed in `ℝ*`, then `B - 1` bounds them
too and is strictly smaller than `B`. -/
theorem image_reels_standard_sans_majorant_minimal (B : ℝ*)
    (hB : ∀ r : ℝ, (r : ℝ*) ≤ B) :
    ∃ B' : ℝ*, B' < B ∧ ∀ r : ℝ, (r : ℝ*) ≤ B' := by
  refine ⟨B - 1, by linarith, fun r => ?_⟩
  have h := hB (r + 1)
  push_cast at h
  linarith

end CompactnessLean_en
