import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator_en

/-!
# The Cartier operator is a split surjection

Second layer of the "Cartier descent" pillar of the Cartier--Miller programme
(issue #19452). The module `CartierMillerOperator_en` defines the operator `C` and
establishes the descent identity `C(expand_p(f) * g) = f * C(g)`. Here, nothing else
enters: from the sole definition `C(f).coeff k = f.coeff (p * k + 1)`, this module
draws what can be said of `C` as a linear map, independently of any curve and of any
trace.

The structural result is that **`C` admits a section**, namely `f |-> X * expand_p(f)`,
and that the polynomial ring is thereby split:

`R[X] = ker C (+) X * expand_p(R[X])`.

In other words: a polynomial is determined by its class modulo the kernel, the rest is
recovered by gluing the coefficients whose exponents are congruent to `1` modulo `p`.

**Established here**: the section (`cartier_X_mul_expand`), surjectivity
(`cartier_surjective`), the description of the kernel through the coefficients
(`cartier_eq_zero_iff`), linearity on opposites and differences (`cartier_neg`,
`cartier_sub`), existence and uniqueness of the splitting (`cartier_split_exists`,
`cartier_split_unique`), idempotence of the associated projection
(`section_idempotent`), the iterated descent over `F_p` (`cartier_X_pow_pow_mul`) and
the effect of `C` on polynomials of degree `< p` (`cartier_of_natDegree_lt`).

**Not established here, and not to be read into these statements**: the identification
of `C` with the evaluation `T_f(mu) = sum c_m mu^m` of the manuscript, the `O(log p)`
complexity bound of the method, and any statement about elliptic curves. Those
connections are the continuation of the plan of issue #19452.

The source manuscript is an *unrefereed draft* assisted by AI, pinned at `37a9b72`.
No statement of this file depends on the manuscript: they all bear on Mathlib's
`Polynomial` object and on its `expand`, and are proved without any characteristic
assumption, except `cartier_X_pow_pow_mul` which works in `F_p`.
-/

open Polynomial Finset

namespace CartierMillerSection_en

open CartierMillerOperator_en

variable {R : Type*} [CommRing R]

/-! ### The section of `C` -/

/-- **The section of the Cartier operator**: `C(X * expand_p(f)) = f`. Multiplying by
`X` shifts the exponents by `1`: they all fall into the class that `C` keeps, and `C`
brings them back exactly to their quotient by `p`. The statement asks for no
characteristic assumption. -/
theorem cartier_X_mul_expand (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (X * expand R p f) = f := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext k
  rw [coeff_cartier, coeff_X_mul, coeff_expand hp0, if_pos (dvd_mul_right p k),
    Nat.mul_div_cancel_left k hp0]

/-- `C` is surjective: every polynomial is the image by `C` of a polynomial of the
form `X * expand_p(g)`. The descent says that `C` kills the image of `expand`; the
section says that `C` kills exactly that, no more and no less, once shifted by one
step. -/
theorem cartier_surjective (p : ℕ) (hp : 1 < p) :
    Function.Surjective (cartier (R := R) p (Nat.zero_lt_of_lt hp)) := by
  intro g
  exact ⟨X * expand R p g, cartier_X_mul_expand p hp g⟩

/-- **The kernel of `C`, coefficient by coefficient**: `C(f) = 0` if and only if all
the coefficients of exponent `p * k + 1` of `f` are zero. This is the immediate reading
of the definition; it is the starting point of the splitting. -/
theorem cartier_eq_zero_iff (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) f = 0 ↔ ∀ k, f.coeff (p * k + 1) = 0 := by
  constructor
  · intro h k
    have hk := congrArg (fun g : R[X] => g.coeff k) h
    simpa using hk
  · intro h
    ext k
    simp only [coeff_cartier, coeff_zero]
    exact h k

/-! ### Linearity on opposites and differences -/

/-- `C` is linear on opposites: `C(-f) = -C(f)`. This is the linearity already
established in `CartierMillerOperator_en`, applied to the constant `-1`. -/
theorem cartier_neg (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (-f) = -cartier p (Nat.zero_lt_of_lt hp) f := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hC : (C (-1 : R)) * f = -f := by rw [map_neg, map_one, neg_one_mul]
  rw [← hC, cartier_C_mul p hp0, map_neg, map_one, neg_one_mul]

/-- `C` passes to differences: `C(f - g) = C(f) - C(g)`. -/
theorem cartier_sub (p : ℕ) (hp : 1 < p) (f g : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (f - g) =
      cartier p (Nat.zero_lt_of_lt hp) f - cartier p (Nat.zero_lt_of_lt hp) g := by
  ext k
  simp only [coeff_cartier, coeff_sub]

/-! ### The splitting of `R[X]` along `C` -/

/-- **Existence of the splitting**: every polynomial `f` writes up as
`f = g + X * expand_p(h)` with `C(g) = 0`, by taking `h = C(f)` and
`g = f - X * expand_p(C(f))`. -/
theorem cartier_split_exists (p : ℕ) (hp : 1 < p) (f : R[X]) :
    ∃ g h : R[X], f = g + X * expand R p h ∧ cartier p (Nat.zero_lt_of_lt hp) g = 0 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  refine Exists.intro (f - X * expand R p (cartier p hp0 f)) ?_
  refine Exists.intro (cartier p hp0 f) ?_
  refine And.intro ?_ ?_
  · ring
  · rw [cartier_sub p hp, cartier_X_mul_expand p hp, sub_self]

/-- **Uniqueness of the splitting**: if `f = g + X * expand_p(h)` with `C(g) = 0`, then
`h = C(f)` and `g = f - X * expand_p(C(f))`. The section determines `h`, then `g` by
difference. -/
theorem cartier_split_unique (p : ℕ) (hp : 1 < p) (f g h g' h' : R[X])
    (e : f = g + X * expand R p h) (hg : cartier p (Nat.zero_lt_of_lt hp) g = 0)
    (e' : f = g' + X * expand R p h') (hg' : cartier p (Nat.zero_lt_of_lt hp) g' = 0) :
    g = g' ∧ h = h' := by
  have key : h = h' := by
    have c : cartier p (Nat.zero_lt_of_lt hp) f = h := by
      rw [e, cartier_add p (Nat.zero_lt_of_lt hp), cartier_X_mul_expand p hp, hg, zero_add]
    have c' : cartier p (Nat.zero_lt_of_lt hp) f = h' := by
      rw [e', cartier_add p (Nat.zero_lt_of_lt hp), cartier_X_mul_expand p hp, hg', zero_add]
    rw [← c, c']
  subst h'
  refine ⟨?_, rfl⟩
  exact add_right_cancel (by rw [← e, ← e'])

/-- **The associated projection is idempotent**: the map `S(f) = X * expand_p(C(f))`
satisfies `S . S = S`. It is the projection onto the factor `X * expand_p(R[X])` along
the kernel of `C`. -/
theorem section_idempotent (p : ℕ) (hp : 1 < p) (f : R[X]) :
    X * expand R p (cartier p (Nat.zero_lt_of_lt hp) (X * expand R p (cartier p (Nat.zero_lt_of_lt hp) f))) =
      X * expand R p (cartier p (Nat.zero_lt_of_lt hp) f) := by
  rw [cartier_X_mul_expand p hp]

/-! ### Over `F_p`: the descent iterates -/

/-- **The iterated descent**: in `F_p`, `C(X^(p^n) * g) = X^(p^(n-1)) * C(g)` for every
`n >= 1`. This is the descent identity applied to `X^(p^(n-1))`, whose `p`-th power is
`X^(p^n)`. -/
theorem cartier_X_pow_pow_mul (p : ℕ) [Fact p.Prime] (hp : 1 < p) (n : ℕ) (hn : 1 ≤ n)
    (g : (ZMod p)[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (X ^ (p ^ n) * g) =
      X ^ (p ^ (n - 1)) * cartier p (Nat.zero_lt_of_lt hp) g := by
  have hpow : p ^ (n - 1) * p = p ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [← hpow, pow_mul]
  exact cartier_pow_mul p hp (X ^ (p ^ (n - 1))) g

/-! ### On polynomials of degree below `p` -/

/-- If `deg f < p`, then `C(f)` is the constant polynomial equal to the coefficient of
`X` of `f`: the only exponent congruent to `1` modulo `p` that `f` can carry is `1`
itself. -/
theorem cartier_of_natDegree_lt (p : ℕ) (hp : 1 < p) (f : R[X]) (hdeg : f.natDegree < p) :
    cartier p (Nat.zero_lt_of_lt hp) f = C (f.coeff 1) := by
  ext k
  rw [coeff_cartier]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hmul : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
    have hlt : f.natDegree < p * k + 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    simp only [Polynomial.coeff_C, if_neg hk]

end CartierMillerSection_en
