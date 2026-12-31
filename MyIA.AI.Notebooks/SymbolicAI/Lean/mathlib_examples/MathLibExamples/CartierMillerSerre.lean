import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator
import MathLibExamples.CartierMillerTrace

/-!
# La formule de Serre pour `y² = x³ + x`

Sur `ZMod p`, on identifie le coefficient de `X^(p - 1)` de
`(X³ + X)^((p - 1)/2)` à la trace de Frobenius réduite modulo `p`. La preuve
a deux temps, et le premier ne compte aucun point :

1. **Coefficients ↔ valeurs** — pour tout premier impair, le coefficient de
   `X^(p - 1)` est l'opposée de la somme des valeurs du polynôme sur `ZMod p`
   (`scalaireCartierE1728_eq_neg_somme`) : on développe, on somme les monômes,
   et la borne de degré ne laisse qu'un terme non nul (`sum_eval_eq_neg_coeff`).
2. **La trace** — la couche `Trace` lit la somme de puissances comme une somme
   de caractère (critère d'Euler, `quadraticChar_zmod_eq_pow`), puis la somme de
   caractère comme la trace (`traceE1728_eq`) : c'est la formule de Serre
   (`serre_e1728`).

Le scalaire associé à `dx/y` est ici représenté par un coefficient polynomial ;
le module ne construit ni les différentielles de la courbe ni l'action géométrique
sur celles-ci. Il ne prouve pas la formule générale de Serre, le cas exceptionnel
`τ = χ` ni l'identité explicite du manuscrit de la campagne #19452.
-/

open Polynomial Finset

namespace CartierMillerSerre

/-! ### Sommes de puissances et extraction du coefficient -/

/-- Pour un exposant positif, le terme en zéro disparaît ; la somme sur les unités
vaut `-1` si `p - 1` divise l'exposant et `0` sinon. -/
private theorem sum_pow_zmod_of_ne_zero (p : ℕ) [NeZero p] [Fact p.Prime]
    (m : ℕ) (hm : m ≠ 0) :
    (∑ x : ZMod p, x ^ m) = if (p - 1) ∣ m then -1 else 0 := by
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have he : univ.map e = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! (isUnit_iff_ne_zero (a := x))
  calc
    ∑ x : ZMod p, x ^ m = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ m := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hm, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ m : ZMod p) := by
      rw [← he, sum_map]
      simp [e]
    _ = if (p - 1) ∣ m then -1 else 0 := by
      simpa only [ZMod.card] using FiniteField.sum_pow_units (ZMod p) m

/-- Sous le seuil `2 * (p - 1)`, seule la puissance `p - 1` contribue : la somme
pour l'exposant zéro vaut `p`, donc zéro dans `ZMod p`. Identité entre coefficients
et valeurs d'un polynôme, sans hypothèse de degré autre que la borne. -/
theorem sum_eval_eq_neg_coeff (p : ℕ) [NeZero p] [Fact p.Prime]
    (g : (ZMod p)[X]) (hg : g.natDegree < 2 * (p - 1)) :
    (∑ x : ZMod p, g.eval x) = -g.coeff (p - 1) := by
  simp_rw [eval_eq_sum_range' hg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [sum_pow_zmod_of_ne_zero p _ (by omega), if_pos (dvd_refl _), mul_neg_one]
  · intro m hm hne
    by_cases hz : m = 0
    · subst m
      simp [ZMod.card]
    · have hnd : ¬ (p - 1) ∣ m := by
        intro hd
        obtain ⟨k, hk⟩ := hd
        have hk2 : 2 ≤ k := by
          by_contra! h
          interval_cases k <;> simp_all
        have hle : (p - 1) * 2 ≤ m := hk ▸ Nat.mul_le_mul_left _ hk2
        simp only [mem_range] at hm
        omega
      rw [sum_pow_zmod_of_ne_zero p m hz, if_neg hnd, mul_zero]
  · simp [mem_range, show p - 1 < 2 * (p - 1) by omega]

/-! ### Le scalaire de Cartier : coefficients, valeurs, trace -/

/-- Le scalaire associé à `dx/y` : le coefficient de `X^(p - 1)` dans
`(X³ + X)^((p - 1)/2)`. -/
noncomputable def scalaireCartierE1728 (p : ℕ) [NeZero p] : ZMod p :=
  ((X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2)).coeff (p - 1)

/-- Borne de degré de la couche : pour `p` premier impair, la puissance
`(p - 1) / 2` d'un polynôme de degré au plus `3` reste sous `2 * (p - 1)`. -/
theorem natDegree_pow_half_lt (p : ℕ) [NeZero p] [Fact p.Prime] (hp2 : p ≠ 2)
    (P : (ZMod p)[X]) (hP : P.natDegree ≤ 3) :
    (P ^ ((p - 1) / 2)).natDegree < 2 * (p - 1) := by
  have h3 : 3 ≤ p := by
    have h1p : 1 < p := (Fact.out : Nat.Prime p).one_lt
    omega
  rw [natDegree_pow]
  have hbound : 3 * ((p - 1) / 2) < 2 * (p - 1) := by omega
  rw [Nat.mul_comm ((p - 1) / 2)]
  exact (Nat.mul_le_mul_right ((p - 1) / 2) hP).trans_lt hbound

/-- **Identité coefficients ↔ valeurs** : le coefficient de `X^(p - 1)` est
l'opposée de la somme des valeurs du polynôme sur `ZMod p`. Pour tout premier
impair, sans comptage des points et sans caractère quadratique. -/
theorem scalaireCartierE1728_eq_neg_somme (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp2 : p ≠ 2) :
    scalaireCartierE1728 p = -∑ x : ZMod p, (x ^ 3 + x) ^ ((p - 1) / 2) := by
  have hg := natDegree_pow_half_lt p hp2 (X ^ 3 + X : (ZMod p)[X])
    ((natDegree_add_le _ _).trans (by simp))
  have heval (x : ZMod p) : ((X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2)).eval x
      = (x ^ 3 + x) ^ ((p - 1) / 2) := by
    simp [eval_pow]
  rw [scalaireCartierE1728]
  simp_rw [← heval]
  rw [sum_eval_eq_neg_coeff p _ hg, neg_neg]

/-- Formule de Serre pour `y² = x³ + x` : le scalaire de Cartier est la trace de
Frobenius dans `ZMod p`, pour tout premier impair. C'est l'identité
coefficients ↔ valeurs, lue en caractère par le critère d'Euler puis en trace. -/
theorem serre_e1728 (p : ℕ) [NeZero p] [Fact p.Prime] (hp2 : p ≠ 2) :
    scalaireCartierE1728 p = (CartierMillerTrace.traceE1728 p : ZMod p) := by
  rw [scalaireCartierE1728_eq_neg_somme p hp2, CartierMillerTrace.traceE1728_eq p hp2,
    Int.cast_neg, Int.cast_sum]
  simp_rw [CartierMillerTrace.quadraticChar_zmod_eq_pow p hp2]

/-- Multiplier par `X²` décale le coefficient `p - 1` à l'indice `p + 1`, celui que
l'opérateur de Cartier polynomial sélectionne au degré `1`. -/
theorem scalaireCartierE1728_eq_cartier (p : ℕ) [NeZero p] (hp : 0 < p) :
    scalaireCartierE1728 p =
      (CartierMillerOperator.cartier p hp
        (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1 := by
  rw [CartierMillerOperator.coeff_cartier, scalaireCartierE1728]
  rw [show p * 1 + 1 = p - 1 + 2 by omega, coeff_X_pow_mul]

/-! ### L'exemple `p = 97` -/

/-- Le scalaire vaut `18` dans `ZMod 97`, par transport de la trace déjà calculée
par le noyau ; ce n'est pas un calcul indépendant du polynôme. -/
theorem scalaireCartierE1728_97 : scalaireCartierE1728 97 = 18 := by
  let : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [serre_e1728 97 (by norm_num), CartierMillerTrace.traceE1728_97]
  norm_num

end CartierMillerSerre
