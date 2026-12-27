import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator_en
import MathLibExamples.CartierMillerSerre_en
import MathLibExamples.CartierMillerTrace_en

/-!
# Prefix ↔ trace reduction for `y² = x³ + x` (last P3+ link of #19452)

This module is the last link of the P3+ sequence of the #19452 survey
(Cartier–Miller distillation, Jordan, *Cartier–Miller evaluation of
genus-one coefficient sums*, unrefereed draft, AI-assisted, archived in
the shared repository, pinned commit `37a9b727dfd5034af0b8aa8185246d58008b9e5c`).

Campaign guards, stated up front: unrefereed manuscript, never to be
canonized without specialist review; numerical validation ≠ proof; the
distillation formalizes the coherence identity ↔ code ↔ validation, it
does not produce the missing proofs nor arbitrate the literature.

## What is proved here

The reduction, on the curve `j = 1728`, of the polynomial Cartier scalar
at degree `1` to the quadratic character sum over the abscissae, then to
the Frobenius trace in `ZMod p`:

* `cartier_scalaire_eq_sommeCaractere`: the degree-`1` coefficient of
  `C(X² · (X³ + X)^((p - 1)/2))` equals the opposite of the power sum
  `∑ x, (x³ + x)^((p - 1)/2)`;
* `cartier_descente_e1728`: Cartier descent along the curve polynomial,
  `C((X³ + X)ᵖ · g) = (X³ + X) · C(g)`;
* the supersingular case `p ≡ 3 (mod 4)`: the Cartier scalar is zero,
  and the worked case `p = 97` by transport of the already computed trace.

The chain rests on three results already delivered: `serre_e1728`
(Serre's formula on `j = 1728`), `traceE1728_eq` (trace = opposite of
the character sum) and `cartier_pow_mul` (Cartier descent on powers).

## What is not proved

The manuscript's explicit identity (Theorem 1, uniform evaluation): for a
general genus-one curve, a non-branch evaluation argument `μ` and an
annihilator `τ` of a divisor class, the value `τ(μ)` is read as a
coefficient sum truncated at degree `p - 1`, up to an explicit scalar, in
`O(log p)` operations after exact trace preparation. The general statement,
the normalization of the exceptional case `τ = χ` in characteristic `p`
on a general curve and the additive transfer linking them remain out of
scope for this module: they are stated here for reference, not formalized.
What is proved is the `j = 1728` reduction above, i.e. the honest
fragment of the identity that the campaign modules make accessible.
-/

open Polynomial Finset

namespace CartierMillerIdentity_en

/-- The quadratic character sum over the abscissae of `y² = x³ + x`,
written as a power sum: for `y ∈ ZMod p` with `p` odd,
`χ(y) = y^((p - 1)/2)` by Euler's criterion. -/
noncomputable def sommeCaractereE1728 (p : ℕ) [NeZero p] : ZMod p :=
  ∑ x : ZMod p, (x ^ 3 + x) ^ ((p - 1) / 2)

/-- The character sum is the opposite of the Frobenius trace reduced
modulo `p`. The quadratic character is converted to a power by Euler's
criterion, then `traceE1728_eq` is applied. -/
theorem sommeCaractereE1728_eq_neg_trace (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp5 : 5 ≤ p) :
    sommeCaractereE1728 p = -(CartierMillerTrace_en.traceE1728 p : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hhalf : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
    omega
  have hchi (y : ZMod p) : (quadraticChar (ZMod p) y : ZMod p)
      = y ^ ((p - 1) / 2) := by
    simpa only [ZMod.card, hhalf] using quadraticChar_eq_pow_of_char_ne_two' hc y
  rw [CartierMillerTrace_en.traceE1728_eq p hp2, Int.cast_neg, Int.cast_sum]
  simp_rw [hchi]
  simp [sommeCaractereE1728]

/-- The degree-`1` Cartier scalar is the opposite of the character sum:
the prefix ↔ trace reduction on `j = 1728`. Chain:
`scalaireCartierE1728_eq_cartier` (bridge to the operator), `serre_e1728`
(Serre's formula), `sommeCaractereE1728_eq_neg_trace`. -/
theorem cartier_scalaire_eq_sommeCaractere (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp5 : 5 ≤ p) (hp : 0 < p) :
    (CartierMillerOperator_en.cartier p hp
      (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1
      = -sommeCaractereE1728 p := by
  calc (CartierMillerOperator_en.cartier p hp
        (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1
      = CartierMillerSerre_en.scalaireCartierE1728 p :=
        (CartierMillerSerre_en.scalaireCartierE1728_eq_cartier p hp).symm
    _ = (CartierMillerTrace_en.traceE1728 p : ZMod p) :=
        CartierMillerSerre_en.serre_e1728 p hp5
    _ = -sommeCaractereE1728 p := by
        rw [sommeCaractereE1728_eq_neg_trace p hp5, neg_neg]

/-- Cartier descent along the curve polynomial: multiplying by
`(X³ + X)ᵖ` before `C` amounts to multiplying by `X³ + X` afterwards.
This is `cartier_pow_mul` specialized to the polynomial `X³ + X`. -/
theorem cartier_descente_e1728 (p : ℕ) [Fact p.Prime] (hp : 1 < p)
    (g : (ZMod p)[X]) :
    CartierMillerOperator_en.cartier p (Nat.zero_lt_of_lt hp)
        ((X ^ 3 + X : (ZMod p)[X]) ^ p * g)
      = (X ^ 3 + X : (ZMod p)[X])
          * CartierMillerOperator_en.cartier p (Nat.zero_lt_of_lt hp) g :=
  CartierMillerOperator_en.cartier_pow_mul p hp (X ^ 3 + X) g

/-- If `p ≡ 3 (mod 4)`, the curve is supersingular: the trace is zero
and the degree-`1` Cartier scalar is therefore zero. -/
theorem cartier_scalaire_eq_zero_of_mod_four_eq_three (p : ℕ) [NeZero p]
    [Fact p.Prime] (hp5 : 5 ≤ p) (hp4 : p % 4 = 3) (hp : 0 < p) :
    (CartierMillerOperator_en.cartier p hp
      (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1 = 0 := by
  have hz : (CartierMillerTrace_en.traceE1728 p : ZMod p) = 0 := by
    have h := CartierMillerTrace_en.traceE1728_eq_zero_of_mod_four_eq_three p
      (by omega) hp4
    rw [h]
    exact Int.cast_zero
  rw [← CartierMillerSerre_en.scalaireCartierE1728_eq_cartier p hp,
    CartierMillerSerre_en.serre_e1728 p hp5, hz]

/-- The character sum equals `-18` in `ZMod 97`, by transport of the
trace already computed by the kernel; this is not an independent
computation of the sum. -/
theorem sommeCaractereE1728_97 : sommeCaractereE1728 97 = -18 := by
  let : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [sommeCaractereE1728_eq_neg_trace 97 (by norm_num),
    CartierMillerTrace_en.traceE1728_97]
  norm_num

end CartierMillerIdentity_en
