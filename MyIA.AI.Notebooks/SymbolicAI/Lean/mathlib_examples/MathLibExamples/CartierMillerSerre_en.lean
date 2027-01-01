import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathLibExamples.CartierMillerCoefficients
import MathLibExamples.CartierMillerOperator_en
import MathLibExamples.CartierMillerTrace_en

/-!
# Serre's formula for `y² = x³ + x`

Over `ZMod p`, the coefficient of `X^(p - 1)` in `(X³ + X)^((p - 1)/2)`
is the Frobenius trace reduced modulo `p`. The proof has two steps, and the
first one counts no point:

1. **Coefficients ↔ values** — for every odd prime, the coefficient of
   `X^(p - 1)` is the opposite of the sum of the values of the polynomial over
   `ZMod p` (`scalaireCartierE1728_eq_neg_somme`): expand, sum the monomials,
   and the degree bound leaves a single nonzero term (`sum_eval_eq_neg_coeff`).
2. **The trace** — the `Trace` layer reads the power sum as a character sum
   (Euler's criterion, `quadraticChar_zmod_eq_pow`), then the character sum as
   the trace (`traceE1728_eq`): this is Serre's formula (`serre_e1728`).

The scalar associated with `dx/y` is represented here by a polynomial coefficient;
the module constructs neither the curve's differentials nor the geometric action
on them. It does not prove the general Serre formula, the exceptional case `τ = χ`,
or the explicit identity of the manuscript on a general curve.

The layer adds two results on the central binomial coefficient, which carry the
congruence the manuscript calls (37):

3. **The central coefficient** — the degree-`4n` term of `(X³ + X)^(2n)` is
   `C(2n,n)` (`coeff_pow_e1728`): the identity is algebraic, with no point count.
4. **The congruence** — for every prime `p = 4n + 1`, the central binomial
   coefficient `C(2n,n)` is congruent to the Frobenius trace modulo `p`
   (`gauss_e1728`), and the term `a_n` of the binomial sequence satisfies
   `a_n · 8ⁿ = a_p` (`binomialSeq_mul_pow_eq_trace`). The criterion
   (`binomialSeq_eq_trace_iff`) says when `a_n` and `a_p` coincide: exactly when
   `8ⁿ = 1` modulo `p`, or when the trace is zero.

Congruence (37) of the manuscript is written with the coordinate `2u` of complex
multiplication theory (`p = u² + q²`, `a_p = 2u`). This module establishes its
trace form: `C(2n,n) ≡ a_p` and `a_n · 8ⁿ ≡ a_p`, for every prime `p = 4n + 1`,
with no complex multiplication. Going from `a_p` to `2u`, the non-vanishing of the
trace for `p ≡ 1 (mod 4)`, and the description of the primes where `8ⁿ = 1` remain
outside the layer. The prose sentence of the manuscript — the trace is the even
integer of the Hasse interval with residue `a_n` — is therefore exact only on the
primes where `8ⁿ = 1` modulo `p`.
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
zero is `p`, hence zero in `ZMod p`. An identity between the coefficients and the
values of a polynomial, with no degree assumption beyond the bound. -/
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

/-! ### The Cartier scalar: coefficients, values, trace -/

/-- The scalar associated with `dx/y`: the coefficient of `X^(p - 1)` in
`(X³ + X)^((p - 1)/2)`. -/
noncomputable def scalaireCartierE1728 (p : ℕ) [NeZero p] : ZMod p :=
  ((X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2)).coeff (p - 1)

/-- Degree bound of the layer: for an odd prime `p`, the `(p - 1) / 2`-th power
of a polynomial of degree at most `3` stays below `2 * (p - 1)`. -/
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

/-- **Coefficients ↔ values identity**: the coefficient of `X^(p - 1)` is the
opposite of the sum of the values of the polynomial over `ZMod p`. For every odd
prime, with no point count and no quadratic character. -/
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

/-- Serre's formula for `y² = x³ + x`: the Cartier scalar is the Frobenius trace
in `ZMod p`, for every odd prime. This is the coefficients ↔ values identity,
read as a character by Euler's criterion, then as the trace. -/
theorem serre_e1728 (p : ℕ) [NeZero p] [Fact p.Prime] (hp2 : p ≠ 2) :
    scalaireCartierE1728 p = (CartierMillerTrace_en.traceE1728 p : ZMod p) := by
  rw [scalaireCartierE1728_eq_neg_somme p hp2, CartierMillerTrace_en.traceE1728_eq p hp2,
    Int.cast_neg, Int.cast_sum]
  simp_rw [CartierMillerTrace_en.quadraticChar_zmod_eq_pow p hp2]

/-- Multiplication by `X²` shifts the coefficient at `p - 1` to index `p + 1`,
which the polynomial Cartier operator selects at degree `1`. -/
theorem scalaireCartierE1728_eq_cartier (p : ℕ) [NeZero p] (hp : 0 < p) :
    scalaireCartierE1728 p =
      (CartierMillerOperator_en.cartier p hp
        (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1 := by
  rw [CartierMillerOperator_en.coeff_cartier, scalaireCartierE1728]
  rw [show p * 1 + 1 = p - 1 + 2 by omega, coeff_X_pow_mul]

/-! ### The central binomial coefficient and its congruence with the trace -/

/-- **The central binomial coefficient.** In every commutative semiring, the
degree-`4n` term of `(X³ + X)^(2n)` is `C(2n,n)`. The identity is algebraic:
`(X³ + X)^(2n) = X^(2n) · (X² + 1)^(2n)`, and the sought term is the degree-`2n`
one in the second factor. No point is counted. -/
theorem coeff_pow_e1728 (R : Type*) [CommSemiring R] (n : ℕ) :
    ((X ^ 3 + X : R[X]) ^ (2 * n)).coeff (4 * n) = ((2 * n).choose n : R) := by
  have h : (X ^ 3 + X : R[X]) ^ (2 * n)
      = X ^ (2 * n) * expand R 2 ((X + 1) ^ (2 * n)) := by
    rw [map_pow, map_add, expand_X, map_one, ← mul_pow]
    congr 1
    ring
  rw [h, show 4 * n = n * 2 + 2 * n by omega, coeff_X_pow_mul,
    coeff_expand_mul (by norm_num), coeff_X_add_one_pow]

/-- **The congruence of the central coefficient with the trace.** For every prime
`p = 4n + 1`, the central binomial coefficient `C(2n,n)` is congruent to the
Frobenius trace modulo `p`: the degree-`p - 1` term of `(X³ + X)^((p - 1) / 2)` is
`C(2n,n)` (`coeff_pow_e1728`), and this term is the trace reduced modulo `p` by
Serre's formula. This is the trace form of congruence (37) of the manuscript. -/
theorem gauss_e1728 (p : ℕ) [NeZero p] [Fact p.Prime] (n : ℕ) (hp : p = 4 * n + 1) :
    ((2 * n).choose n : ZMod p) = (CartierMillerTrace_en.traceE1728 p : ZMod p) := by
  have hp2 : p ≠ 2 := by
    rw [hp]
    omega
  have h : scalaireCartierE1728 p = ((2 * n).choose n : ZMod p) := by
    rw [scalaireCartierE1728, show (p - 1) / 2 = 2 * n by omega,
      show p - 1 = 4 * n by omega, coeff_pow_e1728]
  rw [← h, serre_e1728 p hp2]

/-- **The term of the sequence multiplied by `8ⁿ`.** For every prime `p = 4n + 1`,
the term `a_n = C(2n,n) · 8⁻ⁿ` of the binomial sequence satisfies `a_n · 8ⁿ = a_p`
in `ZMod p`. This is the form the manuscript's statement carries: the congruence
relates `a_n` to the trace **up to `8ⁿ`**, not directly. -/
theorem binomialSeq_mul_pow_eq_trace (p : ℕ) [NeZero p] [Fact p.Prime] (n : ℕ)
    (hp : p = 4 * n + 1) :
    CartierMillerCoefficients.binomialSeq (F := ZMod p) n * 8 ^ n
      = (CartierMillerTrace_en.traceE1728 p : ZMod p) := by
  have hp2 : p ≠ 2 := by
    rw [hp]
    omega
  have h8 : (8 : ZMod p) ≠ 0 :=
    CartierMillerCoefficients.eight_ne_zero_zmod p (Fact.out) hp2
  rw [CartierMillerCoefficients.binomialSeq, mul_assoc, ← mul_pow, inv_mul_cancel₀ h8,
    one_pow, mul_one, gauss_e1728 p n hp]

/-- **The criterion.** For every prime `p = 4n + 1`, the term `a_n` of the binomial
sequence equals the Frobenius trace in `ZMod p` if and only if `8ⁿ = 1` modulo `p`,
or the trace is zero. The identification `a_n = a_p` is therefore not an open
question: it is false as soon as `8ⁿ ≠ 1` and `a_p ≠ 0`, and this is the case at
`p = 97`. Settling the disjunction asks for more: that the trace does not vanish
for `p ≡ 1 (mod 4)` belongs to the theory of complex multiplication, outside the
layer, and the description of the primes where `8ⁿ = 1` is no more part of it. -/
theorem binomialSeq_eq_trace_iff (p : ℕ) [NeZero p] [Fact p.Prime] (n : ℕ)
    (hp : p = 4 * n + 1) :
    CartierMillerCoefficients.binomialSeq (F := ZMod p) n
        = (CartierMillerTrace_en.traceE1728 p : ZMod p)
      ↔ (8 ^ n : ZMod p) = 1 ∨ (CartierMillerTrace_en.traceE1728 p : ZMod p) = 0 := by
  have hp2 : p ≠ 2 := by
    rw [hp]
    omega
  have h8 : (8 : ZMod p) ≠ 0 :=
    CartierMillerCoefficients.eight_ne_zero_zmod p (Fact.out) hp2
  have h := binomialSeq_mul_pow_eq_trace p n hp
  constructor
  · intro heq
    have hzero : CartierMillerCoefficients.binomialSeq (F := ZMod p) n
        * ((8 ^ n : ZMod p) - 1) = 0 := by
      have h' : CartierMillerCoefficients.binomialSeq (F := ZMod p) n * (8 ^ n : ZMod p)
          = CartierMillerCoefficients.binomialSeq (F := ZMod p) n := by
        rw [h, heq]
      rw [mul_sub, mul_one, h', sub_self]
    rcases mul_eq_zero.mp hzero with hzero' | hunit
    · right
      rw [← heq]
      exact hzero'
    · left
      exact sub_eq_zero.mp hunit
  · rintro (hunit | htrace)
    · have h' := h
      rw [hunit, mul_one] at h'
      exact h'
    · have h' : CartierMillerCoefficients.binomialSeq (F := ZMod p) n
        * (8 ^ n : ZMod p) = 0 := by
        rw [h, htrace]
      rcases mul_eq_zero.mp h' with hzero' | hunit
      · rw [hzero', htrace]
      · exact (pow_ne_zero n h8 hunit).elim

/-! ### The example `p = 97` -/

/-- The scalar is `18` in `ZMod 97`, by transport of the trace already computed
by the kernel; this is not an independent computation of the polynomial. -/
theorem scalaireCartierE1728_97 : scalaireCartierE1728 97 = 18 := by
  let : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [serre_e1728 97 (by norm_num), CartierMillerTrace_en.traceE1728_97]
  norm_num

end CartierMillerSerre_en
