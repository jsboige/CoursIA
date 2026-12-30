/-
Copyright (c) 2026 CoursIA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

## Inégalité CHSH : randomité partagée classique

La borne déterministe ne suffit pas, à elle seule, à décrire un modèle local
avec randomité partagée : Alice et Bob peuvent tirer conjointement un profil
avant de recevoir leurs réglages. Dans le scénario CHSH fini, un tel modèle est
une distribution de probabilité sur les 16 profils déterministes.

Ce module formalise les distributions à poids rationnels, leur score espéré et
le fait que toute combinaison convexe conserve la borne classique `2`. Un
profil de Dirac sature la borne, tandis qu'un mélange équilibré de deux profils
opposés annule le score. La randomité partagée classique remplit donc
l'intervalle sans franchir sa frontière.

Cette deuxième tranche du pilote quantique de l'Epic #13106 reste strictement
classique. Elle ne formalise ni états quantiques ni observables hermitiennes et
ne redérive pas la borne de Tsirelson `2√2`, déjà disponible dans
`Mathlib.Algebra.Star.CHSH.tsirelson_inequality`.
-/

import Conway.CHSH
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod

namespace Conway
namespace CHSHRandomized

open CHSH

/-- L'espace binaire des résultats est fini ; cette instance énumère ses deux
constructeurs afin que les profils puissent être sommés. -/
instance : Fintype Outcome where
  elems := {.negative, .positive}
  complete x := by cases x <;> simp

/-- Profil local déterministe : deux réponses prédéterminées pour chaque
partie. Le produit contient exactement `2⁴ = 16` profils. -/
abbrev Strategy := Outcome × Outcome × Outcome × Outcome

/-- Score du profil, obtenu en dépaquetant ses quatre réponses. -/
def strategyScore (s : Strategy) : ℤ :=
  score s.1 s.2.1 s.2.2.1 s.2.2.2

/-- La borne déterministe de `CHSH.classical_abs_score` vaut pour tout profil. -/
theorem strategy_abs_score (s : Strategy) : |strategyScore s| = 2 := by
  exact classical_abs_score s.1 s.2.1 s.2.2.1 s.2.2.2

/-- Stratégie classique randomisée : distribution rationnelle sur les profils
locaux déterministes. Les poids sont non négatifs et de somme un. -/
structure Mixture where
  weight : Strategy → ℚ
  weight_nonneg : ∀ s, 0 ≤ weight s
  weight_sum : ∑ s, weight s = 1

/-- Score CHSH espéré d'une stratégie classique randomisée. -/
def Mixture.expectedScore (μ : Mixture) : ℚ :=
  ∑ s, μ.weight s * strategyScore s

/-- **Frontière classique randomisée.** Une randomité partagée arbitraire à
support fini ne permet pas de dépasser la borne CHSH classique. -/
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

/-- Profil tout positif, qui atteint le score `+2`. -/
def positiveStrategy : Strategy :=
  (.positive, .positive, .positive, .positive)

/-- Distribution de Dirac sur le profil tout positif. -/
def positiveDirac : Mixture where
  weight s := if s = positiveStrategy then 1 else 0
  weight_nonneg := by
    intro s
    split <;> norm_num
  weight_sum := by
    classical
    rw [Finset.sum_ite_eq']
    simp

/-- La borne randomisée est serrée : une distribution de Dirac atteint `2`. -/
theorem positiveDirac_expectedScore : positiveDirac.expectedScore = 2 := by
  classical
  simp only [Mixture.expectedScore, positiveDirac, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  norm_num [positiveStrategy, strategyScore, score, Outcome.value]

/-- Profil qui atteint le score `-2`. -/
def negativeStrategy : Strategy :=
  (.negative, .negative, .positive, .positive)

/-- Mélange équilibré des profils explicites de scores `+2` et `-2`. -/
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

/-- Deux stratégies déterministes opposées peuvent annuler leur score moyen. -/
theorem balancedMixture_expectedScore : balancedMixture.expectedScore = 0 := by
  classical
  simp only [Mixture.expectedScore, balancedMixture, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  norm_num [positiveStrategy, negativeStrategy, strategyScore, score, Outcome.value]

end CHSHRandomized
end Conway
