import MathLibExamples.CartierMillerCoefficients

/-!
# Le facteur `8⁻ⁿ` entre les deux énoncés du point de quart

Le module `CartierMillerCoefficients` construit la suite `a_n = C(2n,n)·8⁻ⁿ` et
prouve son identité de point de quart en `ZMod p` pour tout premier `p ≡ 1 (mod 4)`.
Ce module-ci isole le seul terme qui sépare cette suite du coefficient central :
`a_n · 8ⁿ = C(2n,n)`. Le facteur `8⁻ⁿ` est donc tout l'écart entre deux énoncés que
le manuscrit emploie l'un pour l'autre sous le nom de « trace » :

- celui que le manuscrit écrit, « the unique even integer in the Hasse interval with
  residue `a_n` » ;
- celui que la brique P4 a mesuré correct, « de résidu `C(2n,n)` ».

Sous la congruence corrigée `τ ≡ C(2n,n)`, l'énoncé du manuscrit `τ ≡ a_n` équivaut
à `8ⁿ ≡ 1` ou `C(2n,n) ≡ 0 (mod p)` : c'est la forme exacte du défaut que P4 a
observé sur 43 premiers (`τ ≡ a_n ⟺ 8ⁿ ≡ 1`, 43/43), ici prouvée au lieu d'être
constatée. Le cas chiffré du manuscrit (`p = 97`, `n = 24`) est le contre-exemple
le plus net : `8²⁴ ≡ -1` et `C(48,24) ≡ 18`, donc `a_24 ≡ 79 ≡ -18` — aucun `τ`
ne porte les deux résidus à la fois.

Établi ici : l'identité `a_n · 8ⁿ = C(2n,n)`, l'équivalence générale (corps
arbitraire puis `ZMod p`), et le cas `p = 97`.

Non établi ici, et à ne pas lire dans ces énoncés : l'identification de `τ` à la
trace de Frobenius de la courbe d'invariant `j = 1728`. L'inventaire de l'issue
#19452 mesure zéro `frTrace`, `frobeniusTrace` ou `traceOfFrobenius` dans les
modules `EllipticCurve` de Mathlib : cette identification n'est formalisable que
si elle est construite, et aucun énoncé de ce fichier ne la suppose.

Les observations numériques citées (`43/43`, `p = 97`) viennent de la brique P4
(`scripts/cartier_miller/verify_trace_identification.py`, PR #29302) : ce sont des
corroborations d'exécution, jamais des preuves. Le manuscrit source est un
*unrefereed draft* assisté par IA, épinglé à `37a9b72`.
-/

namespace CartierMillerQuarterPoint

open CartierMillerCoefficients

variable {F : Type*} [Field F]

/-! ### La suite binomiale est le coefficient central divisé par `8ⁿ` -/

/-- `a_n · 8ⁿ = C(2n,n)` : le coefficient central est exactement la suite
binomiale remultipliée par `8ⁿ`. C'est la forme inverse de la définition (32), et la
forme multipliée de `binomialSeq_eq_division` (`a_n = C(2n,n) / 8ⁿ`, même module
d'origine) : le produit isole le facteur `8⁻ⁿ` sans diviser. -/
theorem binomialSeq_mul_eight_pow (n : ℕ) (h8 : (8 : F) ≠ 0) :
    binomialSeq (F := F) n * 8 ^ n = (Nat.choose (2 * n) n : F) := by
  simp only [binomialSeq]
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h8, one_pow, mul_one]

/-- La suite binomiale s'annule exactement quand le coefficient central s'annule :
le facteur `8⁻ⁿ` est inversible. -/
theorem binomialSeq_eq_zero_iff (n : ℕ) (h8 : (8 : F) ≠ 0) :
    binomialSeq (F := F) n = 0 ↔ (Nat.choose (2 * n) n : F) = 0 := by
  constructor
  · intro h
    rw [← binomialSeq_mul_eight_pow (F := F) n h8, h, zero_mul]
  · intro h
    simp only [binomialSeq]
    rw [h, zero_mul]

/-- Quand `8ⁿ = 1`, les deux formulations coïncident : `a_n = C(2n,n)`. C'est le
seul cas où le facteur `8⁻ⁿ` disparaît sans annuler le coefficient central. -/
theorem binomialSeq_eq_choose_of_eight_pow_eq_one (n : ℕ) (h8 : (8 : F) ≠ 0)
    (h : (8 : F) ^ n = 1) :
    binomialSeq (F := F) n = (Nat.choose (2 * n) n : F) := by
  have hmul := binomialSeq_mul_eight_pow (F := F) n h8
  rwa [h, mul_one] at hmul

/-! ### L'équivalence entre l'énoncé du manuscrit et l'énoncé corrigé -/

/-- Sous la congruence corrigée `τ ≡ C(2n,n)`, l'énoncé du manuscrit `τ ≡ a_n`
équivaut à `8ⁿ = 1` ou `C(2n,n) = 0`. Le coefficient central est le seul terme
qui peut absorber le facteur `8⁻ⁿ` ; le reste du temps, les deux résidus
diffèrent exactement de ce facteur. -/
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

/-- La même équivalence en `ZMod p`, pour un premier impair : `2`, `4` et `8` y sont
inversibles. -/
theorem manuscript_iff_eight_pow_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (n : ℕ) (τ : ZMod p) (hcorr : τ = (Nat.choose (2 * n) n : ZMod p)) :
    τ = binomialSeq (F := ZMod p) n ↔
      (8 : ZMod p) ^ n = 1 ∨ (Nat.choose (2 * n) n : ZMod p) = 0 :=
  manuscript_iff_eight_pow (F := ZMod p) n (eight_ne_zero_zmod p Fact.out hp2) τ hcorr

/-! ### Le cas chiffré du manuscrit : `p = 97`, `n = 24` -/

/-- `8²⁴ ≡ -1 (mod 97)` : au cas chiffré du manuscrit, le facteur `8⁻²⁴` vaut
`-1`, donc la suite et le coefficient central sont opposés. -/
theorem eight_pow_24_zmod97 : (8 : ZMod 97) ^ 24 = -1 := by
  decide

/-- Au cas chiffré, `a_24 = -C(48,24)` : la suite est l'opposé du coefficient
central, et non le coefficient central lui-même. -/
theorem binomialSeq_24_zmod97 :
    binomialSeq (F := ZMod 97) 24 = -((Nat.choose 48 24 : ℕ) : ZMod 97) := by
  have h8 : (8 : ZMod 97) ≠ 0 := eight_ne_zero_zmod 97 (by decide) (by decide)
  have hmul := binomialSeq_mul_eight_pow (F := ZMod 97) 24 h8
  rw [eight_pow_24_zmod97] at hmul
  have hneg : -binomialSeq (F := ZMod 97) 24 = ((Nat.choose 48 24 : ℕ) : ZMod 97) := by
    simpa using hmul
  simpa using congrArg Neg.neg hneg

/-- Le coefficient central `C(48,24) ≡ 18 (mod 97)`, cohérent avec `a_24 ≡ 79`. -/
theorem choose_48_24_zmod97 :
    ((Nat.choose 48 24 : ℕ) : ZMod 97) = 18 := by
  have h8 : (8 : ZMod 97) ≠ 0 := eight_ne_zero_zmod 97 (by decide) (by decide)
  have hmul := binomialSeq_mul_eight_pow (F := ZMod 97) 24 h8
  rw [eight_pow_24_zmod97, mul_neg, mul_one] at hmul
  rw [binomialSeq_eq_oracle97] at hmul
  have hv : CartierMiller.oracle97 24 = 79 := CartierMiller.oracle97_values.1
  rw [hv] at hmul
  rw [show (2 * 24 : ℕ) = 48 from by decide] at hmul
  rw [← hmul]
  decide

/-- L'énoncé du manuscrit **échoue** à son propre cas chiffré : sous la congruence
corrigée `τ ≡ C(48,24) ≡ 18` et `a_24 ≡ 79 ≡ -18`, aucun `τ` ne porte les deux
résidus. Aucune valeur de `τ` ne peut donc satisfaire à la fois l'énoncé corrigé
et l'énoncé du manuscrit à `p = 97`, `n = 24`. -/
theorem manuscript_fails_97 :
    ¬ ∃ τ : ZMod 97,
        τ = ((Nat.choose 48 24 : ℕ) : ZMod 97) ∧
          τ = binomialSeq (F := ZMod 97) 24 := by
  rintro ⟨τ, hτC, hτa⟩
  rw [choose_48_24_zmod97] at hτC
  rw [binomialSeq_24_zmod97, choose_48_24_zmod97] at hτa
  exact absurd (hτC.symm.trans hτa) (by decide)

end CartierMillerQuarterPoint
