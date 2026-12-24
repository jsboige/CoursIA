import Discrepancy.Komlos.GridCase

/-!
# Assemblage Komlós : borne de la boîte de sommation

La boîte de sommation utilisée par `GridCase` contient les translatés du
support par toutes les clauses. Le résultat ci-dessous précise la conséquence
pour une famille de colonnes identiques : cette boîte ne peut pas avoir un
rayon indépendant du nombre de colonnes. Il ne contredit pas une borne sur la
discrépance ; il distingue la boîte de sommation du support effectif.
-/

namespace Discrepancy.Komlos

open Finset

/-- Pour des colonnes unidimensionnelles toutes égales à 1, les clauses
extrêmes obligent la boîte contenant leurs translatés à avoir rayon au moins
`6 * n`. La masse unitaire assure que le support effectif n'est pas vide. -/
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

end Discrepancy.Komlos
