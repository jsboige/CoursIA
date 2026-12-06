import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

/-!
# The Cartier operator on `F_p[X]`

First pillar of the Cartier–Miller program (issue #19452): **Cartier descent**. The
campaign modules already present here build the quarter-point coefficients
(`CartierMiller`, `CartierMillerCoefficients`); the quarter point itself and the
Frobenius trace of the curve `j = 1728` belong to other bricks of the plan. None of
them defines the operator that gives the method its name.

Over a field of characteristic `p`, the Cartier operator of a polynomial is defined on
the monomial basis by

`C(∑ aₘ Xᵐ) = ∑ a_{pk+1} Xᵏ`,

that is, it keeps only the exponents congruent to `1` modulo `p`, then divides the
exponent by `p`. Its characteristic property is the descent identity

`C(expand_p(f) · g) = f · C(g)`,

where `expand_p` is the Frobenius endomorphism on polynomials
(`Polynomial.expand`), that is, `f ↦ f(Xᵖ)`.

**Established here**: the definition of the operator on `R[X]` for any commutative
semiring `R` (`cartier`), the reading of its coefficients (`coeff_cartier`), its
linearity (`cartier_add`, `cartier_C_mul`), the combinatorial reindexing
(`sum_range_filter_dvd`), the descent identity (`cartier_expand_mul`), its corollary
`C(Xᵖ · g) = X · C(g)` (`cartier_X_pow_mul`), the fact that the image of `expand` lies
in the kernel of `C` (`cartier_expand`), the action on the monomial `X ^ (p * k + 1)`
(`cartier_X_pow_succ`), and, over `F_p`, the identification `expand_p(f) = fᵖ`
(`expand_zmod`) followed by the descent identity written on powers
(`cartier_pow_mul`).

**Not established here, and not to be read into these statements**: the
identification of this operator with the evaluation `T_f(µ) = ∑ c_m µᵐ` of the
manuscript, the `O(log p)` complexity bound of the method, and any statement about
elliptic curves. Those attachments are the next step of the plan of issue #19452.

The source manuscript is an *unrefereed draft* with AI assistance, pinned at `37a9b72`;
the Cartier operator is a classical object (Cartier 1957), recalled in the plan of the
issue. No statement in this file depends on the manuscript: they all bear on the
`Polynomial` object of Mathlib and on its `expand`.
-/

open Polynomial Finset

namespace CartierMillerOperator_en

variable {R : Type*} [CommSemiring R]

/-! ### The definition, and the reading of its coefficients -/

/-- The Cartier operator, defined on the coefficients: `C(∑ aₘ Xᵐ) = ∑ a_{pk+1} Xᵏ`.
The support copy is the one of `Finsupp.comapDomain`; the injectivity of
`k ↦ p * k + 1` is the one of multiplication by a nonzero `p`. -/
noncomputable def cartier (p : ℕ) (hp : 0 < p) (f : R[X]) : R[X] :=
  Polynomial.ofFinsupp
    ⟨Finsupp.comapDomain (fun k : ℕ => p * k + 1) f.toFinsupp.coeff
      (fun _ _ _ _ h => Nat.mul_left_cancel hp (Nat.add_right_cancel h))⟩

/-- The coefficient `k` of `C(f)` is the coefficient `p * k + 1` of `f`: the definition
is exactly "keep only the exponents congruent to `1` modulo `p`, then divide the
exponent by `p`". No degree hypothesis is needed. -/
@[simp]
theorem coeff_cartier (p : ℕ) (hp : 0 < p) (f : R[X]) (k : ℕ) :
    (cartier p hp f).coeff k = f.coeff (p * k + 1) := by
  cases f with
  | ofFinsupp q => rfl

/-- `C` is additive. -/
theorem cartier_add (p : ℕ) (hp : 0 < p) (f g : R[X]) :
    cartier p hp (f + g) = cartier p hp f + cartier p hp g := by
  ext k
  simp [coeff_add]

/-- `C` is `R`-linear: multiplication by a constant comes out of the operator. -/
theorem cartier_C_mul (p : ℕ) (hp : 0 < p) (c : R) (f : R[X]) :
    cartier p hp (C c * f) = C c * cartier p hp f := by
  ext k
  simp

/-! ### The reindexing: summing over the exponents congruent to `1` modulo `p` -/

/-- Reindexing. The sum over `range (p * n + 1 + 1)` of a term that lives only on the
indices divisible by `p`, read at `i / p`, is the sum over `range (n + 1)`, read at
`j` and `p * j`. This is the only combinatorial manipulation of the descent identity. -/
theorem sum_range_filter_dvd {M : Type*} [AddCommMonoid M] (p n : ℕ) (hp : 1 < p)
    (F : ℕ → ℕ → M) :
    (∑ i ∈ range (p * n + 1 + 1), if p ∣ i then F (i / p) i else 0) =
      ∑ j ∈ range (n + 1), F j (p * j) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  rw [← sum_filter]
  refine sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · -- the image lies in `range (n + 1)`
    intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hi2, hdiv⟩ := hi
    have hle : i ≤ p * n := by
      rcases Nat.lt_or_ge i (p * n + 1) with h | h
      · omega
      · exfalso
        have heq : i = p * n + 1 := by omega
        rw [heq] at hdiv
        have h1 : p ∣ (p * n + 1) - p * n := Nat.dvd_sub hdiv (dvd_mul_right p n)
        rw [Nat.add_sub_cancel_left] at h1
        have hp1 : p = 1 := Nat.dvd_one.mp h1
        omega
    have hdiv_le : i / p ≤ n := Nat.div_le_of_le_mul hle
    simp only [mem_range]
    exact Nat.lt_succ_of_le hdiv_le
  · -- the map is injective on the filter
    intro a ha b hb heq
    simp only [mem_filter] at ha hb
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, heq]
  · -- it is surjective
    intro j hj
    simp only [mem_range] at hj
    refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp0⟩
    simp only [mem_filter, mem_range]
    refine ⟨?_, dvd_mul_right p j⟩
    have : p * j ≤ p * n := Nat.mul_le_mul (le_refl p) (by omega)
    omega
  · -- and it carries the term
    intro a ha
    simp only [mem_filter] at ha
    rw [Nat.mul_div_cancel' ha.2]

/-- `C` lowers by one step the monomial whose exponent equals `1` modulo `p`:
`C(X ^ (p * k + 1)) = X ^ k`. -/
theorem cartier_X_pow_succ (p : ℕ) (hp : 1 < p) (k : ℕ) :
    cartier p (Nat.zero_lt_of_lt hp) (X ^ (p * k + 1) : R[X]) = X ^ k := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext j
  simp only [coeff_cartier, coeff_X_pow]
  by_cases hkj : k = j
  · subst hkj
    simp
  · have hjk : j ≠ k := fun h => hkj h.symm
    have hpne : p ≠ 0 := by omega
    simp [hjk, hpne]

/-! ### The descent identity -/

/-- **Cartier descent identity**: `C(expand_p(f) · g) = f · C(g)`. The statement is
general in `R` (no characteristic hypothesis) because `expand` is defined
combinatorially; over `F_p`, `expand_p(f) = fᵖ`, which `expand_zmod` establishes below.
The constraint `1 < p` is the one of the reindexing: for `p = 1`, `expand` is the
identity and the statement is false. -/
theorem cartier_expand_mul (p : ℕ) (hp : 1 < p) (f g : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (expand R p f * g) =
      f * cartier p (Nat.zero_lt_of_lt hp) g := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext k
  simp only [coeff_cartier, coeff_mul, coeff_expand hp0, ite_mul, zero_mul]
  -- `coeff_mul` sums over the antidiagonal; the reindexing is read on `range`.
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => if p ∣ i then f.coeff (i / p) * g.coeff j else 0),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i * g.coeff (p * j + 1))]
  simp only [Nat.succ_eq_add_one]
  rw [sum_range_filter_dvd p k hp (fun j i => f.coeff j * g.coeff (p * k + 1 - i))]
  refine sum_congr rfl (fun j hj => ?_)
  simp only [mem_range] at hj
  refine congrArg (fun t => f.coeff j * g.coeff t) ?_
  rw [Nat.mul_sub_left_distrib]
  have hle : p * j ≤ p * k := Nat.mul_le_mul (le_refl p) (by omega)
  omega

/-- The corollary `f = X`: `C(Xᵖ · g) = X · C(g)`. This is the form in which descent
reads on series: multiplying by `Xᵖ` before `C` amounts to multiplying by `X` after. -/
theorem cartier_X_pow_mul (p : ℕ) (hp : 1 < p) (g : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (X ^ p * g) = X * cartier p (Nat.zero_lt_of_lt hp) g := by
  have h := cartier_expand_mul (R := R) p hp (X : R[X]) g
  simpa using h

/-- The image of `expand` lies in the kernel of `C`: `C(expand_p(f)) = 0`. This is the
observation, on polynomials, that `C` keeps no exponent multiple of `p`. -/
theorem cartier_expand (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (expand R p f) = 0 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext k
  rw [coeff_cartier, coeff_expand hp0, coeff_zero]
  have hnd : ¬ p ∣ p * k + 1 := by
    intro hd
    have h1 : p ∣ (p * k + 1) - p * k := Nat.dvd_sub hd (dvd_mul_right p k)
    rw [Nat.add_sub_cancel_left] at h1
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    omega
  simp [hnd]

/-! ### Over `F_p`: `expand_p(f) = fᵖ` -/

/-- Over `F_p`, the endomorphism `expand_p` coincides with raising to the power `p`.
The proof follows the monomial decomposition: the constant is fixed by `ZMod.pow_card`,
`add_pow_char` handles the sum, and `monomial_pow` the monomial. -/
theorem expand_zmod (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    expand (ZMod p) p f = f ^ p := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, add_pow_char]
  | monomial n a => rw [expand_monomial, monomial_pow, ZMod.pow_card]

/-- The descent identity written on powers, over `F_p`: `C(fᵖ · g) = f · C(g)`. This is
the form used by the Cartier–Miller method, where `fᵖ` is the Frobenius image of the
coefficients. -/
theorem cartier_pow_mul (p : ℕ) [Fact p.Prime] (hp : 1 < p) (f g : (ZMod p)[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (f ^ p * g) = f * cartier p (Nat.zero_lt_of_lt hp) g := by
  rw [← expand_zmod p f]
  exact cartier_expand_mul (R := ZMod p) p hp f g

end CartierMillerOperator_en
