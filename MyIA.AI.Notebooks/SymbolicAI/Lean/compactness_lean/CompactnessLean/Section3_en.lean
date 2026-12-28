import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace CompactnessLean_en

/-!
# Section 3 — the infinitesimal does not exist in the reals

Section 3 of fold 1 of #35214 (Sheydvasser, *Calculus and Second-Order Logic*,
19/12/2026). It formalizes what the first-order reading of a real number
misses: in the standard reals there is **no positive infinitesimal**.

The article's argument runs on two halves, and this module proves the half
that is true of `ℝ`:

* **half 1 (this module)** — the reals are *archimedean*: for every positive
  real `x`, some positive integer `n` satisfies `1/n < x`. Thus there is no
  positive real smaller than every positive rational.
* **half 2 (the model-theoretic side)** — in a *nonstandard* model of the
  reals there **is** an element smaller than every positive rational. Also,
  the embedded standard reals are bounded by an infinite element but have no
  least upper bound: if `B` bounds them, `B - 1` still bounds them. Mathlib has
  no nonstandard model of the reals, so this half is illustrated in the
  notebook, not formalized here.

This module formalizes exactly the **standard case** of the first property.
The other two results below are elementary order facts about `ℝ`, not
witnesses to the failure of completeness in a nonstandard model. This
 distinction matters: `{x : ℝ | x < 1}` does have `1` as its least upper bound,
including in a nonstandard model.

The module assumes no axiom beyond Lean's classical ones (`propext`,
`Classical.choice`, `Quot.sound`): `#print axioms` verifies this in the
Lean-49 notebook.
-/

/-- The reals are archimedean: for every positive `x`, some positive
integer `n` satisfies `1 / n < x`. Hence `ℝ` has no positive infinitesimal. -/
theorem pas_d_infinitesimal_positif (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ 1 / (n : ℝ) < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine ⟨n + 1, by positivity, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hn

/-- The elements strictly below `1` have `1` as a **least** upper bound: any
`M` bounding them from above satisfies `1 ≤ M`. This is the property a
nonstandard model of the reals fails: there, the elements below `1` have an
upper bound with no least upper bound. -/
theorem majorant_minimal_des_inferieurs (M : ℝ) (hM : ∀ x : ℝ, x < 1 → x ≤ M) :
    1 ≤ M := by
  by_cases h : M < 1
  · -- `M` itself is below `1`, so it is bounded by `M`; but the midpoint of
    -- `M` and `1` is below `1` and strictly above `M`: contradiction.
    have hx : (M + 1) / 2 < 1 := by linarith
    have hle : (M + 1) / 2 ≤ M := hM _ hx
    linarith
  · exact le_of_not_gt h

/-- The elements strictly below `1` have **no greatest element**: for every
`x < 1` there is a strictly smaller element still below `1`. Together with
`majorant_minimal_des_inferieurs`, this says the set `{x | x < 1}` has a least
upper bound and no greatest element — the standard-reals picture. -/
theorem pas_de_plus_grand_inferieur (x : ℝ) (hx : x < 1) :
    ∃ y : ℝ, y < x ∧ y < 1 := by
  refine ⟨x - 1, by linarith, by linarith⟩

end CompactnessLean_en
