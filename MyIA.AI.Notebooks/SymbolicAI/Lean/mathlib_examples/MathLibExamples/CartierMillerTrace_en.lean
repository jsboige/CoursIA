import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic
import MathLibExamples.CartierMiller_en
import MathLibExamples.CartierMillerCoefficients_en
import MathLibExamples.CartierMillerQuarterPoint_en

/-!
# The Frobenius trace of the `j = 1728` curve

The elliptic side of the #19452 campaign, built on Mathlib's object rather than on a
local convention: the curve `y² = x³ + x` (`E1728`), its rational points
`WeierstrassCurve.Affine.Point` (point at infinity included), and its Frobenius trace
`a_p = p + 1 - #E(F_p)`.

Three tiers:

1. **The count** — the cardinality of the points of Mathlib's object is that of the
   equation, point at infinity included (`natCard_pointE1728`); the square fibre is
   taken from Mathlib (`quadraticChar_card_sqrts`), not proved again.
2. **The identity** — `a_p = -∑ x, χ (x³ + x)` (`traceE1728_eq`) for every odd prime,
   hence the supersingular case `p ≡ 3 (mod 4)`, where `a_p = 0`
   (`traceE1728_eq_zero_of_mod_four_eq_three`). Euler's criterion over `ZMod p`
   (`quadraticChar_zmod_eq_pow`) has its single home here: the `Serre` and
   `Identity` layers import it instead of copying it.
3. **The anchor** — at `p = 97`, the manuscript's worked example: the kernel computes
   `a_97 = 18` (`traceE1728_97`), so the residue of the trace is `C(48,24) ≡ 18`
   (`trace_97_residu_corrige`), and not `a_24 ≡ 79`: the recipe of the manuscript's
   sentence picks out `-18` (`trace_97_hors_recette_manuscrit`). The
   `CartierMillerQuarterPoint` brick established that conclusion at the level of
   residues, while declaring the trace **not constructed**; it is constructed here.

**Canonical home of the trace/character identity** over `ZMod p`:
`Serre100/HasseComputee.lean`, `Serre100.trace_eg_moins_somme_caractere` (a
self-contained proof, by cases on the square fibre, over a `Finset` of pairs). Declared
duplicate in the sense of the lake doctrine (R4): the two statements coexist, neither is
a copy of the other. The comparison, both ways:

- **More general on the canonical side**: every curve `y² = x³ + ax + b`, singular ones
  included, with no primality assumption. Here a single curve (`a = 1`, `b = 0`), under
  an odd prime `p`.
- **More general here, for the count**: `card_sq_fiber` and `card_sq_solutions` hold over
  any finite field of odd characteristic.
- **Another object**: the cardinality is that of Mathlib's `WeierstrassCurve.Affine.Point`,
  point at infinity included, not that of a local equation `Finset`.
- **Another route**: the square fibre is taken from
  `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar`, not proved again.

What each strategy teaches: the canonical statement shows the mechanism of counting by
fibres, from scratch; this one shows how to anchor that count on the library's elliptic
curve object.

**Not established here, and not to be read into these statements**: the integer value
of the trace for `p ≡ 1 (mod 4)`, which CM theory writes `a_p = 2u` for `p = u² + v²`
and which Mathlib does not carry; the only formal anchor of this connection is the
`p = 97` instance. Gauss's congruence `C(2n,n) ≡ a_p (mod p)`, on the other hand, is
proved, in the `CartierMillerSerre` module (`gauss_e1728`), with its form for the
binomial sequence, `a_n · 8ⁿ ≡ a_p`, and the criterion `binomialSeq_eq_trace_iff`:
`a_n = a_p` in `ZMod p` if and only if `8ⁿ = 1` or the trace is zero. The
identification `a_n = a_p` is therefore not a general statement: it is false at
`p = 97`. The count at `p = 97` is made by the kernel; the character sum follows
from it by the identity — this is **not** a second independent measurement. The source
manuscript is an unrefereed preprint, pinned at `37a9b72`.
-/

namespace CartierMillerTrace_en

open Finset

/-! ### The square fibre, taken from Mathlib -/

section Fibres

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For `v` in a finite field of odd characteristic, the number of `y` such that
`y² = v` is `1 + χ v`. A direct consequence of `quadraticChar_card_sqrts`: none of the
three regimes (zero, nonzero square, nonsquare) is proved again here. -/
theorem card_sq_fiber (hF : ringChar F ≠ 2) (v : F) :
    ((univ.filter (fun y : F => y ^ 2 = v)).card : ℤ) = 1 + quadraticChar F v := by
  have hset : (univ.filter (fun y : F => y ^ 2 = v)) = {y : F | y ^ 2 = v}.toFinset := by
    ext y
    simp
  have h := quadraticChar_card_sqrts (F := F) hF v
  rw [hset, h]
  ring

/-- Counting by fibres: the solutions of `y² = f x` are counted by summing over `x`
the number of `y` in the square fibre. -/
theorem card_sq_solutions (hF : ringChar F ≠ 2) (f : F → F) :
    ((univ.filter (fun xy : F × F => xy.2 ^ 2 = f xy.1)).card : ℤ)
      = (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f x) := by
  have hsum : (univ.filter (fun xy : F × F => xy.2 ^ 2 = f xy.1)).card
      = ∑ x : F, (univ.filter (fun y : F => y ^ 2 = f x)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ∑ y ∈ (univ : Finset F), (if y ^ 2 = f x then (1 : ℕ) else 0) =
      (univ.filter (fun y : F => y ^ 2 = f x)).card
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [hsum, Nat.cast_sum]
  have hfib : ∀ x : F, ((univ.filter (fun y : F => y ^ 2 = f x)).card : ℤ)
      = 1 + quadraticChar F (f x) := fun x => card_sq_fiber hF (f x)
  calc (∑ x : F, ((univ.filter (fun y : F => y ^ 2 = f x)).card : ℤ))
      = ∑ x : F, (1 + quadraticChar F (f x)) := Finset.sum_congr rfl fun x _ => hfib x
    _ = (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f x) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one]

end Fibres

/-! ### `E1728` as an elliptic curve over `ZMod p` -/

/-- The discriminant of `y² = x³ + x` is `-64`, over any field: it is what carries
ellipticity, and it does not depend on the characteristic. -/
theorem e1728_delta (K : Type*) [Field K] : (CartierMiller_en.E1728 K).Δ = -64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- `64` is nonzero in `ZMod p` for an odd prime `p`. -/
theorem sixtyfour_ne_zero_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    (64 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 64 := (CharP.cast_eq_zero_iff (ZMod p) p 64).mp h
  have hdvd : p ∣ 2 ^ 6 := by simpa using hd
  have h2 : p ∣ 2 := (Fact.out : Nat.Prime p).dvd_of_dvd_pow hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  have hge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

/-- `y² = x³ + x` is elliptic over `ZMod p` for an odd prime `p`: `Δ = -64` is a unit
there. -/
theorem e1728_is_elliptic_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    WeierstrassCurve.IsElliptic (CartierMiller_en.E1728 (ZMod p)) :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [e1728_delta]
    exact neg_ne_zero.mpr (sixtyfour_ne_zero_zmod p hp2))⟩

/-! ### Counting the points, and the Frobenius trace -/

/-- Affine points of `y² = x³ + x` over `ZMod p`, in computable form: the filter that
serves the kernel checks. -/
def pointsAffinesE1728 (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + xy.1)

/-- The number of points of `y² = x³ + x` over `ZMod p`, point at infinity included. -/
def nombrePointsE1728 (p : ℕ) [NeZero p] : ℕ := 1 + (pointsAffinesE1728 p).card

/-- The Frobenius trace of `y² = x³ + x` at `p`: `a_p = p + 1 - #E(F_p)`. -/
def traceE1728 (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - (nombrePointsE1728 p : ℤ)

/-- The number of points of Mathlib's object — `WeierstrassCurve.Affine.Point`, point at
infinity included — is that of the equation. Mathlib's equivalence `pointEquiv` carries
the point at infinity, and `Equation` reduces to `y² = x³ + x`. -/
theorem natCard_pointE1728 (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Nat.card (CartierMiller_en.E1728 (ZMod p)).toAffine.Point = nombrePointsE1728 p := by
  have hEll : WeierstrassCurve.IsElliptic (CartierMiller_en.E1728 (ZMod p)) :=
    e1728_is_elliptic_zmod p hp2
  have e := @WeierstrassCurve.Affine.pointEquiv (ZMod p) _ _ _ hEll
  have H : ∀ x : ZMod p × ZMod p, x ∈ pointsAffinesE1728 p ↔
      x ∈ {xy : ZMod p × ZMod p |
          (CartierMiller_en.E1728 (ZMod p)).toAffine.Equation xy.1 xy.2} := by
    intro xy
    simp [pointsAffinesE1728, WeierstrassCurve.Affine.equation_iff]
  -- The `Fintype` and `Finite` instances of the subtype are carried by the `Finset`
  -- itself: automatic search does not unfold `Equation`.
  have hs : Nat.card {xy : ZMod p × ZMod p //
      (CartierMiller_en.E1728 (ZMod p)).toAffine.Equation xy.1 xy.2}
      = (pointsAffinesE1728 p).card :=
    (@Nat.card_eq_fintype_card _ (Fintype.ofFinset (pointsAffinesE1728 p) H)).trans
      (Fintype.card_ofFinset (pointsAffinesE1728 p) H)
  refine Eq.trans (Nat.card_congr e) ?_
  refine Eq.trans
    (@Finite.card_option _
      (@Finite.of_fintype _ (Fintype.ofFinset (pointsAffinesE1728 p) H))) ?_
  rw [hs, nombrePointsE1728]
  omega

/-- Euler's criterion over `ZMod p`: for an odd prime `p`, the quadratic
character is the power `(p - 1) / 2`. A single home for the whole campaign: the
`Serre` and `Identity` layers import it to read a character sum as a power sum. -/
theorem quadraticChar_zmod_eq_pow (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) (y : ZMod p) :
    (quadraticChar (ZMod p) y : ZMod p) = y ^ ((p - 1) / 2) := by
  have hc : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hhalf : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
    omega
  simpa only [ZMod.card, hhalf] using quadraticChar_eq_pow_of_char_ne_two' hc y

/-- The Frobenius trace is the opposite of the quadratic-character sum over the
abscissae: `a_p = -∑ x, χ (x³ + x)`, for every odd prime. -/
theorem traceE1728_eq (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    traceE1728 p = -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have h := card_sq_solutions (F := ZMod p) hF (fun x : ZMod p => x ^ 3 + x)
  have hcard : ((pointsAffinesE1728 p).card : ℤ)
      = (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x) := by
    rw [show pointsAffinesE1728 p = univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = (fun x : ZMod p => x ^ 3 + x) xy.1) from rfl]
    rw [h, ZMod.card]
  unfold traceE1728 nombrePointsE1728
  push_cast
  rw [hcard]
  ring

/-- If `p ≡ 3 (mod 4)`, the curve `y² = x³ + x` is supersingular: `a_p = 0`.
The argument: `x ↦ -x` sends `x³ + x` to its opposite, and `χ (-1) = -1`, so the
character sum is its own opposite. -/
theorem traceE1728_eq_zero_of_mod_four_eq_three (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) (hp4 : p % 4 = 3) : traceE1728 p = 0 := by
  rw [traceE1728_eq p hp2]
  have hchi : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]
    intro hsq
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card] at hsq
    exact hsq hp4
  have hsymm : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x))
      = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 + -x) := by
    refine Fintype.sum_equiv
      ⟨fun x : ZMod p => -x, fun x : ZMod p => -x, fun x => neg_neg x,
        fun x => neg_neg x⟩
      (fun x : ZMod p => quadraticChar (ZMod p) (x ^ 3 + x))
      (fun x : ZMod p => quadraticChar (ZMod p) ((-x) ^ 3 + -x)) (fun x => ?_)
    simp
  have hneg : ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 + -x)
      = -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x)) := by
    calc ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 + -x)
        = ∑ x : ZMod p, quadraticChar (ZMod p) (-(x ^ 3 + x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show (-x) ^ 3 + -x = -(x ^ 3 + x) from by ring]
      _ = ∑ x : ZMod p, quadraticChar (ZMod p) ((-1) * (x ^ 3 + x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [neg_eq_neg_one_mul]
      _ = ∑ x : ZMod p,
            quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (x ^ 3 + x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_mul]
      _ = -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x)) := by
          rw [← Finset.mul_sum, hchi]
          ring
  have hzero : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x)) = 0 := by
    have h1 : (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x))
        = -(∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + x)) := hsymm.trans hneg
    omega
  rw [hzero]
  ring

/-! ### The manuscript's worked example: `p = 97`, `n = 24` -/

/-- At `p = 97`, the Hasse bound `⌊√(4p)⌋` is `19`. -/
theorem hasseBound_97 : ((Nat.sqrt (4 * 97) : ℕ) : ℤ) = 19 := by
  norm_num

/-- The recipe of the manuscript's sentence, for a given Hasse bound `B`: the **even**
integer of the interval `[-B, B]` whose residue modulo `p` is `r`. At `p = 97` the
bound is `19` (`hasseBound_97`). -/
noncomputable def recetteManuscrit (B : ℤ) (p : ℕ) (r : ℤ) : Finset ℤ :=
  (Finset.Icc (-B) B).filter (fun k => k % 2 = 0 ∧ k % (p : ℤ) = r % (p : ℤ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A kernel count: `y² = x³ + x` has 79 affine points over `F_97`. -/
theorem pointsAffinesE1728_97 : (pointsAffinesE1728 97).card = 79 := by
  decide

local instance : NeZero 97 := ⟨by norm_num⟩

/-- `#E(F_97) = 80`, point at infinity included. -/
theorem nombrePointsE1728_97 : nombrePointsE1728 97 = 80 := by
  unfold nombrePointsE1728
  rw [pointsAffinesE1728_97]

/-- The Frobenius trace at `97` is `18`, computed by the kernel. -/
theorem traceE1728_97 : traceE1728 97 = 18 := by
  unfold traceE1728
  rw [nombrePointsE1728_97]
  norm_num

/-- The quadratic-character sum at `p = 97` is `-18`: a consequence of the identity,
not a second independent measurement. -/
theorem sum_quadraticChar_97 :
    (∑ x : ZMod 97, quadraticChar (ZMod 97) (x ^ 3 + x)) = -18 := by
  have h := traceE1728_eq 97 (by norm_num)
  rw [traceE1728_97] at h
  omega

/-- At `p = 97`, the recipe applied to the residue of `a_24` (`79`) picks out `-18`. -/
theorem recette_97_a24 : recetteManuscrit 19 97 79 = {-18} := by
  decide

/-- At `p = 97`, the recipe applied to the residue of `C(48,24)` (`18`) picks out `18`,
that is, the trace. -/
theorem recette_97_central : recetteManuscrit 19 97 18 = {18} := by
  decide

/-- **The trace is the corrected residue**: at `p = 97`, the residue of the Frobenius
trace is that of `C(48,24)` — the corrected P4 statement, on the constructed object. -/
theorem trace_97_residu_corrige :
    (traceE1728 97 : ZMod 97) = ((Nat.choose 48 24 : ℕ) : ZMod 97) := by
  rw [traceE1728_97, CartierMillerQuarterPoint_en.choose_48_24_zmod97]
  norm_num

/-- The trace satisfies the corrected recipe: it lies in the set that the residue
`C(48,24)` picks out — and that set is exactly `{18}`. -/
theorem trace_97_dans_recette_corrigee :
    traceE1728 97 ∈ recetteManuscrit 19 97 ((Nat.choose 48 24 : ℕ) : ℤ) := by
  rw [traceE1728_97]
  decide

/-- **The manuscript's sentence is false on its own example**: the residue of `a_24`
(`79`) picks out `-18` by the recipe, whereas the trace is `18` and its residue (`18`)
picks out `18`. No value satisfies both readings. -/
theorem trace_97_hors_recette_manuscrit :
    traceE1728 97 ∉
      recetteManuscrit 19 97
        ((CartierMillerCoefficients_en.binomialSeq (F := ZMod 97) 24).val : ℤ) := by
  have hval : (CartierMillerCoefficients_en.binomialSeq (F := ZMod 97) 24).val = 79 := by
    rw [CartierMillerQuarterPoint_en.binomialSeq_24_zmod97,
      CartierMillerQuarterPoint_en.choose_48_24_zmod97]
    decide
  have hval' : ((CartierMillerCoefficients_en.binomialSeq (F := ZMod 97) 24).val : ℤ) = 79 := by
    rw [hval]
    norm_num
  rw [hval', recette_97_a24, traceE1728_97]
  decide

end CartierMillerTrace_en
