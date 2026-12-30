/-
Copyright (c) 2026 CoursIA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## CHSH inequality: classical shared randomness

The deterministic bound alone does not describe a local model with shared
randomness: Alice and Bob may jointly sample a profile before receiving their
settings. In the finite CHSH scenario, such a model is a probability
distribution over the 16 deterministic profiles.

This module formalizes rational-weight distributions, their expected score,
and the fact that every convex combination preserves the classical bound `2`.
A Dirac profile saturates the bound, while an equal mixture of two opposite
profiles cancels the score. Classical shared randomness therefore fills the
interval without crossing its boundary.

This second slice of the quantum pilot from Epic #13106 remains strictly
classical. It formalizes neither quantum states nor Hermitian observables and
does not rederive Tsirelson's bound `2√2`, already available as
`Mathlib.Algebra.Star.CHSH.tsirelson_inequality`.
-/

import Conway.CHSH_en
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod

namespace Conway_en
namespace CHSHRandomized_en

open CHSH_en

/-- The binary outcome space is finite; this instance enumerates its two
constructors so profiles can be summed. -/
instance : Fintype Outcome where
  elems := {.negative, .positive}
  complete x := by cases x <;> simp

/-- Deterministic local profile: two predetermined responses for each party.
The product contains exactly `2⁴ = 16` profiles. -/
abbrev Strategy := Outcome × Outcome × Outcome × Outcome

/-- Score of a profile, obtained by unpacking its four responses. -/
def strategyScore (s : Strategy) : ℤ :=
  score s.1 s.2.1 s.2.2.1 s.2.2.2

/-- The deterministic bound from `CHSH_en.classical_abs_score` holds for every
profile. -/
theorem strategy_abs_score (s : Strategy) : |strategyScore s| = 2 := by
  exact classical_abs_score s.1 s.2.1 s.2.2.1 s.2.2.2

/-- Randomized classical strategy: a rational distribution over deterministic
local profiles. The weights are nonnegative and sum to one. -/
structure Mixture where
  weight : Strategy → ℚ
  weight_nonneg : ∀ s, 0 ≤ weight s
  weight_sum : ∑ s, weight s = 1

/-- Expected CHSH score of a randomized classical strategy. -/
def Mixture.expectedScore (μ : Mixture) : ℚ :=
  ∑ s, μ.weight s * strategyScore s

/-- **Randomized classical boundary.** Arbitrary finite-support shared
randomness cannot exceed the classical CHSH bound. -/
theorem Mixture.abs_expectedScore_le (μ : Mixture) : |μ.expectedScore| ≤ 2 := by
  rw [Mixture.expectedScore]
  calc
    |∑ s, μ.weight s * strategyScore s| ≤
        ∑ s, |μ.weight s * strategyScore s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, μ.weight s * 2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [abs_mul, abs_of_nonneg (μ.weight_nonneg s)]
      have hs : |(strategyScore s : ℚ)| = 2 := by
        rcases s with ⟨a₀, a₁, b₀, b₁⟩
        cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
          norm_num [strategyScore, score, Outcome.value]
      rw [hs]
    _ = 2 := by
      rw [← Finset.sum_mul, μ.weight_sum]
      norm_num

/-- All-positive profile, attaining score `+2`. -/
def positiveStrategy : Strategy :=
  (.positive, .positive, .positive, .positive)

/-- Dirac distribution on the all-positive profile. -/
def positiveDirac : Mixture where
  weight s := if s = positiveStrategy then 1 else 0
  weight_nonneg := by
    intro s
    split <;> norm_num
  weight_sum := by
    classical
    rw [Finset.sum_ite_eq']
    simp

/-- The randomized bound is tight: a Dirac distribution attains `2`. -/
theorem positiveDirac_expectedScore : positiveDirac.expectedScore = 2 := by
  classical
  simp only [Mixture.expectedScore, positiveDirac, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  norm_num [positiveStrategy, strategyScore, score, Outcome.value]

/-- Profile attaining score `-2`. -/
def negativeStrategy : Strategy :=
  (.negative, .negative, .positive, .positive)

/-- Equal mixture of the explicit profiles with scores `+2` and `-2`. -/
def balancedMixture : Mixture where
  weight s :=
    (if s = positiveStrategy then (1 / 2 : ℚ) else 0) +
      if s = negativeStrategy then (1 / 2 : ℚ) else 0
  weight_nonneg := by
    intro s
    have hhalf : 0 ≤ (1 / 2 : ℚ) := div_nonneg zero_le_one (by norm_num)
    apply add_nonneg
    · split
      · exact hhalf
      · exact le_refl 0
    · split
      · exact hhalf
      · exact le_refl 0
  weight_sum := by
    classical
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    norm_num

/-- Two opposite deterministic strategies can cancel their mean score. -/
theorem balancedMixture_expectedScore : balancedMixture.expectedScore = 0 := by
  classical
  simp only [Mixture.expectedScore, balancedMixture, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  norm_num [positiveStrategy, negativeStrategy, strategyScore, score, Outcome.value]

end CHSHRandomized_en
end Conway_en
