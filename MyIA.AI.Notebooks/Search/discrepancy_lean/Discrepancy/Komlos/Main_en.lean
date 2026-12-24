import Discrepancy.Komlos.GridCase_en

/-!
# Komlós assembly: radius of the summation box

The summation box used by `GridCase` contains the translates of the support
by every clause. The result below gives the consequence for a family of
identical columns: this box cannot have a radius independent of the number
of columns. It does not contradict a discrepancy bound; it distinguishes the
summation box from the effective support.
-/

namespace Discrepancy.Komlos_en

open Finset

/-- For one-dimensional columns all equal to 1, the extreme clauses force
the box containing their translates to have radius at least `6 * n`.
Unit mass ensures that the effective support is nonempty. -/
theorem clause_box_radius_ge (n : ℕ) (S : Finset (Fin 1 → ℤ))
    (P : (Fin 1 → ℤ) → ℝ) (R : ℝ)
    (hmass : ∑ x ∈ S, P x = 1)
    (hbox : ∀ x ∈ S, ∀ j, |(x j : ℝ)| ≤ R)
    (hB : SupportContained S P (clauseSet (fun _ : Fin n => fun _ : Fin 1 => 1))) :
    6 * (n : ℝ) ≤ R := by
  classical
  have hex : ∃ z, P z ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hmass
  obtain ⟨z, hz⟩ := hex
  let v : Fin n → (Fin 1 → ℤ) := fun _ _ => 1
  have hp : (∑ i : Fin n, (2 : ℤ) • (3 • v i)) ∈ clauseSet v :=
    clauseSet_clauses v (fun _ => 2) (by intro i; norm_num)
  have hm : (∑ i : Fin n, (-2 : ℤ) • (3 • v i)) ∈ clauseSet v :=
    clauseSet_clauses v (fun _ => -2) (by intro i; norm_num)
  have hpbox := hbox _ (hB z hz _ hp) 0
  have hmbox := hbox _ (hB z hz _ hm) 0
  have hp' := (abs_le.mp hpbox).2
  have hm' := (abs_le.mp hmbox).1
  simp [v, Finset.sum_const, nsmul_eq_mul] at hp' hm'
  linarith

end Discrepancy.Komlos_en
