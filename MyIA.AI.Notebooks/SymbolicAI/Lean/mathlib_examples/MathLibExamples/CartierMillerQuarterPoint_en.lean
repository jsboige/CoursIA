import MathLibExamples.CartierMillerCoefficients_en

/-!
# The factor `8⁻ⁿ` between the two quarter-point statements

The `CartierMillerCoefficients` module builds the sequence `a_n = C(2n,n)·8⁻ⁿ` and
proves its quarter-point identity in `ZMod p` for every prime `p ≡ 1 (mod 4)`.
This module isolates the single term that separates that sequence from the central
coefficient: `a_n · 8ⁿ = C(2n,n)`. The factor `8⁻ⁿ` is therefore the whole gap
between two statements that the manuscript uses interchangeably under the name
"trace":

- the one the manuscript writes, "the unique even integer in the Hasse interval with
  residue `a_n`";
- the one brick P4 measured as correct, "with residue `C(2n,n)`".

Under the corrected congruence `τ ≡ C(2n,n)`, the manuscript's statement `τ ≡ a_n`
is equivalent to `8ⁿ ≡ 1` or `C(2n,n) ≡ 0 (mod p)`: that is the exact form of the
defect P4 observed over 43 primes (`τ ≡ a_n ⟺ 8ⁿ ≡ 1`, 43/43), proved here rather
than merely observed. The manuscript's worked example (`p = 97`, `n = 24`) is the
sharpest counterexample: `8²⁴ ≡ -1` and `C(48,24) ≡ 18`, hence `a_24 ≡ 79 ≡ -18` —
no `τ` carries both residues at once.

Established here: the identity `a_n · 8ⁿ = C(2n,n)`, the general equivalence (an
arbitrary field, then `ZMod p`), and the case `p = 97`.

Not established here, and not to be read into these statements: the identification
of `τ` with the Frobenius trace of the curve of invariant `j = 1728`. The inventory
of issue #19452 measures zero `frTrace`, `frobeniusTrace` or `traceOfFrobenius` in
the `EllipticCurve` modules of Mathlib: that identification is only formalisable if
it is built, and no statement in this file assumes it.

The numeric observations quoted here (`43/43`, `p = 97`) come from brick P4
(`scripts/cartier_miller/verify_trace_identification.py`, PR #29302): they are
execution corroborations, never proofs. The source manuscript is an *unrefereed
draft* with AI assistance, pinned at `37a9b72`.
-/

namespace CartierMillerQuarterPoint_en

open CartierMillerCoefficients_en

variable {F : Type*} [Field F]

/-! ### The binomial sequence is the central coefficient divided by `8ⁿ` -/

/-- `a_n · 8ⁿ = C(2n,n)`: the central coefficient is exactly the binomial sequence
multiplied back by `8ⁿ`. This is the inverse form of definition (32), and the
multiplied form of `binomialSeq_eq_division` (`a_n = C(2n,n) / 8ⁿ`, same source
module): the product isolates the factor `8⁻ⁿ` without dividing. -/
theorem binomialSeq_mul_eight_pow (n : ℕ) (h8 : (8 : F) ≠ 0) :
    binomialSeq (F := F) n * 8 ^ n = (Nat.choose (2 * n) n : F) := by
  simp only [binomialSeq]
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h8, one_pow, mul_one]

/-- The binomial sequence vanishes exactly when the central coefficient vanishes:
the factor `8⁻ⁿ` is invertible. -/
theorem binomialSeq_eq_zero_iff (n : ℕ) (h8 : (8 : F) ≠ 0) :
    binomialSeq (F := F) n = 0 ↔ (Nat.choose (2 * n) n : F) = 0 := by
  constructor
  · intro h
    rw [← binomialSeq_mul_eight_pow (F := F) n h8, h, zero_mul]
  · intro h
    simp only [binomialSeq]
    rw [h, zero_mul]

/-- When `8ⁿ = 1`, both formulations coincide: `a_n = C(2n,n)`. That is the only
case where the factor `8⁻ⁿ` disappears without annihilating the central
coefficient. -/
theorem binomialSeq_eq_choose_of_eight_pow_eq_one (n : ℕ) (h8 : (8 : F) ≠ 0)
    (h : (8 : F) ^ n = 1) :
    binomialSeq (F := F) n = (Nat.choose (2 * n) n : F) := by
  have hmul := binomialSeq_mul_eight_pow (F := F) n h8
  rwa [h, mul_one] at hmul

/-! ### The equivalence between the manuscript's statement and the corrected one -/

/-- Under the corrected congruence `τ ≡ C(2n,n)`, the manuscript's statement
`τ ≡ a_n` is equivalent to `8ⁿ = 1` or `C(2n,n) = 0`. The central coefficient is
the only term that can absorb the factor `8⁻ⁿ`; the rest of the time, the two
residues differ by exactly that factor. -/
theorem manuscript_iff_eight_pow (n : ℕ) (h8 : (8 : F) ≠ 0) (τ : F)
    (hcorr : τ = (Nat.choose (2 * n) n : F)) :
    τ = binomialSeq (F := F) n ↔ (8 : F) ^ n = 1 ∨ (Nat.choose (2 * n) n : F) = 0 := by
  have h8n : (8 : F) ^ n ≠ 0 := pow_ne_zero n h8
  constructor
  · intro hτ
    have ha : binomialSeq (F := F) n = (Nat.choose (2 * n) n : F) := hτ.symm.trans hcorr
    have hmul := binomialSeq_mul_eight_pow (F := F) n h8
    rw [ha] at hmul
    have hzero : (Nat.choose (2 * n) n : F) * ((8 : F) ^ n - 1) = 0 := by
      rw [mul_sub, mul_one, hmul, sub_self]
    rcases mul_eq_zero.mp hzero with hC | h8n1
    · exact Or.inr hC
    · exact Or.inl (sub_eq_zero.mp h8n1)
  · rintro (h1 | hC)
    · have hmul := binomialSeq_mul_eight_pow (F := F) n h8
      rw [h1, mul_one] at hmul
      exact hcorr.trans hmul.symm
    · have ha : binomialSeq (F := F) n = 0 := by
        have hmul := binomialSeq_mul_eight_pow (F := F) n h8
        rw [hC] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right h8n
      exact hcorr.trans (hC.trans ha.symm)

/-- The same equivalence in `ZMod p`, for an odd prime: `2`, `4` and `8` are
invertible there. -/
theorem manuscript_iff_eight_pow_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (n : ℕ) (τ : ZMod p) (hcorr : τ = (Nat.choose (2 * n) n : ZMod p)) :
    τ = binomialSeq (F := ZMod p) n ↔
      (8 : ZMod p) ^ n = 1 ∨ (Nat.choose (2 * n) n : ZMod p) = 0 :=
  manuscript_iff_eight_pow (F := ZMod p) n (eight_ne_zero_zmod p Fact.out hp2) τ hcorr

/-! ### The manuscript's worked example: `p = 97`, `n = 24` -/

/-- `8²⁴ ≡ -1 (mod 97)`: at the manuscript's worked example, the factor `8⁻²⁴`
is `-1`, so the sequence and the central coefficient are opposite. -/
theorem eight_pow_24_zmod97 : (8 : ZMod 97) ^ 24 = -1 := by
  decide

/-- At the worked example, `a_24 = -C(48,24)`: the sequence is the opposite of the
central coefficient, not the central coefficient itself. -/
theorem binomialSeq_24_zmod97 :
    binomialSeq (F := ZMod 97) 24 = -((Nat.choose 48 24 : ℕ) : ZMod 97) := by
  have h8 : (8 : ZMod 97) ≠ 0 := eight_ne_zero_zmod 97 (by decide) (by decide)
  have hmul := binomialSeq_mul_eight_pow (F := ZMod 97) 24 h8
  rw [eight_pow_24_zmod97] at hmul
  have hneg : -binomialSeq (F := ZMod 97) 24 = ((Nat.choose 48 24 : ℕ) : ZMod 97) := by
    simpa using hmul
  simpa using congrArg Neg.neg hneg

/-- The central coefficient `C(48,24) ≡ 18 (mod 97)`, consistent with `a_24 ≡ 79`. -/
theorem choose_48_24_zmod97 :
    ((Nat.choose 48 24 : ℕ) : ZMod 97) = 18 := by
  have h8 : (8 : ZMod 97) ≠ 0 := eight_ne_zero_zmod 97 (by decide) (by decide)
  have hmul := binomialSeq_mul_eight_pow (F := ZMod 97) 24 h8
  rw [eight_pow_24_zmod97, mul_neg, mul_one] at hmul
  rw [binomialSeq_eq_oracle97] at hmul
  have hv : CartierMiller_en.oracle97 24 = 79 := CartierMiller_en.oracle97_values.1
  rw [hv] at hmul
  rw [show (2 * 24 : ℕ) = 48 from by decide] at hmul
  rw [← hmul]
  decide

/-- The manuscript's statement **fails** at its own worked example: under the
corrected congruence `τ ≡ C(48,24) ≡ 18` and `a_24 ≡ 79 ≡ -18`, no `τ` carries
both residues. No value of `τ` can therefore satisfy the corrected statement and
the manuscript's statement at once at `p = 97`, `n = 24`. -/
theorem manuscript_fails_97 :
    ¬ ∃ τ : ZMod 97,
        τ = ((Nat.choose 48 24 : ℕ) : ZMod 97) ∧
          τ = binomialSeq (F := ZMod 97) 24 := by
  rintro ⟨τ, hτC, hτa⟩
  rw [choose_48_24_zmod97] at hτC
  rw [binomialSeq_24_zmod97, choose_48_24_zmod97] at hτa
  exact absurd (hτC.symm.trans hτa) (by decide)

end CartierMillerQuarterPoint_en
