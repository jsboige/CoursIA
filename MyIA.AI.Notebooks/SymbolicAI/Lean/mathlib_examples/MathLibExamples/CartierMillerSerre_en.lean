import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator_en
import MathLibExamples.CartierMillerTrace_en

/-!
# Serre's formula for `y² = x³ + x`

Over `ZMod p`, the coefficient of `X^(p - 1)` in `(X³ + X)^((p - 1)/2)`
is the Frobenius trace reduced modulo `p`. The proof starts with the point count,
applies Euler's criterion, and sums monomials over the finite field. The degree
bound leaves only one term with nonzero sum.

The scalar associated with `dx/y` is represented here by a polynomial coefficient;
the module constructs neither the curve's differentials nor the geometric action
on them. It does not prove the general Serre formula, the exceptional case `τ = χ`,
or the explicit identity of the manuscript in campaign #19452.
-/

open Polynomial Finset

namespace CartierMillerSerre_en

/-! ### Power sums and coefficient extraction -/

/-- For a positive exponent the term at zero vanishes; the sum over units is
`-1` if `p - 1` divides the exponent and `0` otherwise. -/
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

/-- Below `2 * (p - 1)`, only the power `p - 1` contributes: the sum for exponent
zero is `p`, hence zero in `ZMod p`. -/
private theorem sum_eval_eq_neg_coeff (p : ℕ) [NeZero p] [Fact p.Prime]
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

/-! ### Frobenius trace and Cartier scalar -/

/-- The scalar associated with `dx/y`: the coefficient of `X^(p - 1)` in
`(X³ + X)^((p - 1)/2)`. -/
noncomputable def scalaireCartierE1728 (p : ℕ) [NeZero p] : ZMod p :=
  ((X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2)).coeff (p - 1)

/-- Serre's formula for `y² = x³ + x`: the Cartier scalar is the Frobenius trace
in `ZMod p`. -/
theorem serre_e1728 (p : ℕ) [NeZero p] [Fact p.Prime] (hp5 : 5 ≤ p) :
    scalaireCartierE1728 p = (CartierMillerTrace_en.traceE1728 p : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hhalf : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
    omega
  have hchi (y : ZMod p) : (quadraticChar (ZMod p) y : ZMod p) = y ^ ((p - 1) / 2) := by
    simpa only [ZMod.card, hhalf] using quadraticChar_eq_pow_of_char_ne_two' hc y
  let g : (ZMod p)[X] := (X ^ 3 + X) ^ ((p - 1) / 2)
  have hbase : (X ^ 3 + X : (ZMod p)[X]).natDegree ≤ 3 := by
    exact (natDegree_add_le _ _).trans (by simp)
  have hg : g.natDegree < 2 * (p - 1) := by
    dsimp only [g]
    rw [natDegree_pow]
    have hbound : 3 * ((p - 1) / 2) < 2 * (p - 1) := by omega
    rw [Nat.mul_comm ((p - 1) / 2)]
    exact (Nat.mul_le_mul_right ((p - 1) / 2) hbase).trans_lt hbound
  rw [CartierMillerTrace_en.traceE1728_eq p hp2, Int.cast_neg, Int.cast_sum]
  simp_rw [hchi]
  change g.coeff (p - 1) = _
  have heval (x : ZMod p) : g.eval x = (x ^ 3 + x) ^ ((p - 1) / 2) := by
    simp [g, eval_pow]
  simp_rw [← heval]
  rw [sum_eval_eq_neg_coeff p g hg, neg_neg]

/-- Multiplication by `X²` shifts the coefficient at `p - 1` to index `p + 1`,
which the polynomial Cartier operator selects at degree `1`. -/
theorem scalaireCartierE1728_eq_cartier (p : ℕ) [NeZero p] (hp : 0 < p) :
    scalaireCartierE1728 p =
      (CartierMillerOperator_en.cartier p hp
        (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1 := by
  rw [CartierMillerOperator_en.coeff_cartier, scalaireCartierE1728]
  rw [show p * 1 + 1 = p - 1 + 2 by omega, coeff_X_pow_mul]

/-! ### The example `p = 97` -/

/-- The scalar is `18` in `ZMod 97`, by transport of the trace already computed
by the kernel; this is not an independent computation of the polynomial. -/
theorem scalaireCartierE1728_97 : scalaireCartierE1728 97 = 18 := by
  let : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [serre_e1728 97 (by norm_num), CartierMillerTrace_en.traceE1728_97]
  norm_num

end CartierMillerSerre_en
