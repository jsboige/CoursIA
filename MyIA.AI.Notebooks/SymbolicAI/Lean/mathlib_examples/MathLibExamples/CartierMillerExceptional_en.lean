import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import MathLibExamples.CartierMiller_en
import MathLibExamples.CartierMillerTrace_en

/-!
# The exceptional case `tau = ±1` is vacuous for `y² = x³ + x`

The Cartier-Miller distillation campaign (#19452) left one line open in its cartography:
the exceptional case `tau = ± 1` of Lemma 3 of the manuscript. P0 declares it
"not located", P1 integration (§4, note 6) declares it "NOT implemented" in
`elliptic_prefix.quarter` and "not empirically tested" on the primes of the paper.
The manuscript itself (archived copy, sentence quoted at line 514 of the extraction)
states that "the exceptional traces ±1 do not occur in this particular application" —
a prose sentence, with no formal statement.

This module turns it into a theorem, for the curve `y² = x³ + x` (`j = 1728`):

* the affine point `(0, 0)` is a 2-torsion point of the `WeierstrassCurve.Affine.Point` object;
* it follows that `#E(F_p)` is even, hence that `a_p = p + 1 - #E(F_p)` is even;
* therefore `a_p != 1` and `a_p != -1`: the hypothesis `tau = ± 1` of Lemma 3 is never
  satisfied, and the exceptional normalisation is **vacuous** in this application.

## What this module does not establish

Nothing about a general curve: over a curve or its twist, `tau = ± 1` does occur (anomalous
curve, `#E(F_p) = p`), and that is where Lemma 3 has its content. This module proves neither
the exceptional normalisation, nor the explicit identity of the manuscript, nor the
identification of `a_p` with the Frobenius trace beyond what `CartierMillerTrace` already
establishes. The numerical validation of the campaign remains a corroboration, never a proof.
-/

namespace CartierMillerExceptional_en

open WeierstrassCurve

/-- The point `(0, 0)` is nonsingular on `y² = x³ + x`: the partial derivative in `x`
there equals `a₄ = 1`, nonzero in `ZMod p` for `p` prime. -/
theorem nonsingular_zero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    (CartierMiller_en.E1728 (ZMod p)).toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_zero]
  simp

/-- The affine point `(0, 0)` of `y² = x³ + x` over `ZMod p`: the solution `x = 0, y = 0`
gives a point of order two. -/
def pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    (CartierMiller_en.E1728 (ZMod p)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 (nonsingular_zero p)

/-- `(0, 0)` is its own opposite: on `y = 0`, the opposite `(x, -y)` is the point
itself. -/
theorem neg_pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    -pointZero p = pointZero p := by
  simp [pointZero, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.negY]

/-- `(0, 0)` is a 2-torsion point: `2 . (0, 0) = 0`. -/
theorem two_nsmul_pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    (2 : ℕ) • pointZero p = 0 := by
  rw [two_nsmul]
  nth_rewrite 2 [← neg_pointZero p]
  exact add_neg_cancel _

/-- The point `(0, 0)` is not the point at infinity. -/
theorem pointZero_ne_zero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    pointZero p ≠ 0 := by
  rw [pointZero]
  exact WeierstrassCurve.Affine.Point.some_ne_zero (nonsingular_zero p)

/-- The additive order of `(0, 0)` is two: the point is not the point at infinity and it
is its own opposite. -/
theorem addOrderOf_pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    addOrderOf (pointZero p) = 2 := by
  exact addOrderOf_eq_prime (two_nsmul_pointZero p) (pointZero_ne_zero p)

/-- The number of points of `y² = x³ + x` over `ZMod p`, point at infinity included, is
even for every odd prime: a 2-torsion point gives a factor 2 by Lagrange. -/
theorem even_nombrePointsE1728 (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Even (CartierMillerTrace_en.nombrePointsE1728 p) := by
  have hdvd : 2 ∣ Nat.card (CartierMiller_en.E1728 (ZMod p)).toAffine.Point := by
    rw [← addOrderOf_pointZero p]
    exact addOrderOf_dvd_natCard (pointZero p)
  rw [CartierMillerTrace_en.natCard_pointE1728 p hp2] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by omega⟩

/-- The Frobenius trace `a_p = p + 1 - #E(F_p)` is even for every odd prime:
`p + 1` is even and so is `#E(F_p)`. -/
theorem even_traceE1728 (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Even (CartierMillerTrace_en.traceE1728 p) := by
  obtain ⟨k, hk⟩ := even_nombrePointsE1728 p hp2
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  refine ⟨(m : ℤ) + 1 - (k : ℤ), ?_⟩
  unfold CartierMillerTrace_en.traceE1728
  rw [hk, hm]
  push_cast
  ring

/-- The trace is never `1`: this is the hypothesis `tau = 1` of Lemma 3. -/
theorem traceE1728_ne_one (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    CartierMillerTrace_en.traceE1728 p ≠ 1 := by
  intro h
  have hEven := even_traceE1728 p hp2
  rw [h] at hEven
  obtain ⟨r, hr⟩ := hEven
  omega

/-- The trace is never `-1`: this is the hypothesis `tau = -1` of Lemma 3. -/
theorem traceE1728_ne_neg_one (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    CartierMillerTrace_en.traceE1728 p ≠ -1 := by
  intro h
  have hEven := even_traceE1728 p hp2
  rw [h] at hEven
  obtain ⟨r, hr⟩ := hEven
  omega

/-- **The exceptional case is vacuous in the quarter-point application**: neither `tau = 1`
nor `tau = -1` occurs on `y² = x³ + x`. This is the manuscript sentence (archived copy,
l. 514) stated as a theorem. -/
theorem exceptional_case_vacuous (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    CartierMillerTrace_en.traceE1728 p ≠ 1 ∧ CartierMillerTrace_en.traceE1728 p ≠ -1 :=
  ⟨traceE1728_ne_one p hp2, traceE1728_ne_neg_one p hp2⟩

/-- The "anomalous curve" reading of the exception: `tau = 1` is equivalent to
`#E(F_p) = p`. -/
theorem traceE1728_eq_one_iff_nombrePoints_eq (p : ℕ) [NeZero p] :
    CartierMillerTrace_en.traceE1728 p = 1 ↔
      CartierMillerTrace_en.nombrePointsE1728 p = p := by
  unfold CartierMillerTrace_en.traceE1728
  constructor
  · intro h
    have h' : (CartierMillerTrace_en.nombrePointsE1728 p : ℤ) = (p : ℤ) := by omega
    exact_mod_cast h'
  · intro h
    rw [h]
    ring

end CartierMillerExceptional_en