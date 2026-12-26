import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator
import MathLibExamples.CartierMillerSerre
import MathLibExamples.CartierMillerTrace

/-!
# Réduction préfixe ↔ trace sur `y² = x³ + x` (dernier maillon P3+ de #19452)

Ce module est le dernier maillon de la séquence P3+ du survey de la campagne
#19452 (distillation Cartier–Miller, Jordan, *Cartier–Miller evaluation of
genus-one coefficient sums*, brouillon non référé, assisté IA, copié
archivée au gisement, commit épinglé `37a9b727dfd5034af0b8aa8185246d58008b9e5c`).

Gardes de campagne, portées en tête : manuscrit non référé, jamais
canonisé sans revue spécialiste ; validation numérique ≠ preuve ; la
distillation formalise la cohérence identité ↔ code ↔ validation, elle ne
produit pas les preuves manquantes ni n'arbitre la littérature.

## Ce qui est prouvé ici

La réduction, sur la courbe `j = 1728`, du scalaire de Cartier polynomial
au degré `1` à la somme de caractère quadratique sur les abscisses, puis à
la trace de Frobenius dans `ZMod p` :

* `cartier_scalaire_eq_sommeCaractere` : le coefficient de degré `1` de
  `C(X² · (X³ + X)^((p - 1)/2))` vaut l'opposée de la somme de puissances
  `∑ x, (x³ + x)^((p - 1)/2)` ;
* `cartier_descente_e1728` : la descente de Cartier le long du polynôme de
  la courbe, `C((X³ + X)ᵖ · g) = (X³ + X) · C(g)` ;
* le cas supersingulier `p ≡ 3 (mod 4)` : le scalaire de Cartier est nul,
  et le cas chiffré `p = 97` par transport de la trace déjà calculée.

La chaîne repose sur trois résultats déjà livrés : `serre_e1728`
(formule de Serre sur `j = 1728`), `traceE1728_eq` (trace = opposée de la
somme du caractère) et `cartier_pow_mul` (descente de Cartier sur les
puissances).

## Ce qui n'est pas prouvé

L'identité explicite du manuscrit (théorème 1, évaluation uniforme) :
pour une courbe de genre un générale, un argument d'évaluation `μ`
non-ramifié et un annihilateur `τ` de la classe d'un diviseur, la valeur
`τ(μ)` se lit comme une somme de coefficients tronquée au degré `p - 1`,
à un scalaire explicite près, en `O(log p)` opérations après préparation
de la trace exacte. L'énoncé général, la normalisation du cas exceptionnel
`τ = χ` en caractéristique `p` sur une courbe générale et le transfert
additif qui les relie restent hors portée de ce module : ils sont énoncés
ici à titre de référence, non formalisés. Ce qui est prouvé est la
réduction `j = 1728` ci-dessus, c'est-à-dire le fragment honnête de
l'identité que les modules de la campagne rendent accessible.
-/

open Polynomial Finset

namespace CartierMillerIdentity

/-- La somme de caractère quadratique sur les abscisses de `y² = x³ + x`,
écrite comme somme de puissances : pour `y ∈ ZMod p` avec `p` impair,
`χ(y) = y^((p - 1)/2)` par le critère d'Euler. -/
noncomputable def sommeCaractereE1728 (p : ℕ) [NeZero p] : ZMod p :=
  ∑ x : ZMod p, (x ^ 3 + x) ^ ((p - 1) / 2)

/-- La somme de caractère est l'opposée de la trace de Frobenius réduite
modulo `p`. On convertit le caractère quadratique en puissance par le
critère d'Euler, puis on applique `traceE1728_eq`. -/
theorem sommeCaractereE1728_eq_neg_trace (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp5 : 5 ≤ p) :
    sommeCaractereE1728 p = -(CartierMillerTrace.traceE1728 p : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hhalf : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
    omega
  have hchi (y : ZMod p) : (quadraticChar (ZMod p) y : ZMod p)
      = y ^ ((p - 1) / 2) := by
    simpa only [ZMod.card, hhalf] using quadraticChar_eq_pow_of_char_ne_two' hc y
  rw [CartierMillerTrace.traceE1728_eq p hp2, Int.cast_neg, Int.cast_sum]
  simp_rw [hchi]
  simp [sommeCaractereE1728]

/-- Le scalaire de Cartier au degré `1` est l'opposée de la somme de
caractère : la réduction préfixe ↔ trace sur `j = 1728`. Chaîne :
`scalaireCartierE1728_eq_cartier` (raccord à l'opérateur), `serre_e1728`
(formule de Serre), `sommeCaractereE1728_eq_neg_trace`. -/
theorem cartier_scalaire_eq_sommeCaractere (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp5 : 5 ≤ p) (hp : 0 < p) :
    (CartierMillerOperator.cartier p hp
      (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1
      = -sommeCaractereE1728 p := by
  calc (CartierMillerOperator.cartier p hp
        (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1
      = CartierMillerSerre.scalaireCartierE1728 p :=
        (CartierMillerSerre.scalaireCartierE1728_eq_cartier p hp).symm
    _ = (CartierMillerTrace.traceE1728 p : ZMod p) :=
        CartierMillerSerre.serre_e1728 p hp5
    _ = -sommeCaractereE1728 p := by
        rw [sommeCaractereE1728_eq_neg_trace p hp5, neg_neg]

/-- Descente de Cartier le long du polynôme de la courbe : multiplier par
`(X³ + X)ᵖ` avant `C` revient à multiplier par `X³ + X` après. C'est
`cartier_pow_mul` spécialisé au polynôme `X³ + X`. -/
theorem cartier_descente_e1728 (p : ℕ) [Fact p.Prime] (hp : 1 < p)
    (g : (ZMod p)[X]) :
    CartierMillerOperator.cartier p (Nat.zero_lt_of_lt hp)
        ((X ^ 3 + X : (ZMod p)[X]) ^ p * g)
      = (X ^ 3 + X : (ZMod p)[X])
          * CartierMillerOperator.cartier p (Nat.zero_lt_of_lt hp) g :=
  CartierMillerOperator.cartier_pow_mul p hp (X ^ 3 + X) g

/-- Si `p ≡ 3 (mod 4)`, la courbe est supersingulière : la trace est nulle
et le scalaire de Cartier au degré `1` est donc nul. -/
theorem cartier_scalaire_eq_zero_of_mod_four_eq_three (p : ℕ) [NeZero p]
    [Fact p.Prime] (hp5 : 5 ≤ p) (hp4 : p % 4 = 3) (hp : 0 < p) :
    (CartierMillerOperator.cartier p hp
      (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1 = 0 := by
  have hz : (CartierMillerTrace.traceE1728 p : ZMod p) = 0 := by
    have h := CartierMillerTrace.traceE1728_eq_zero_of_mod_four_eq_three p
      (by omega) hp4
    rw [h]
    exact Int.cast_zero
  rw [← CartierMillerSerre.scalaireCartierE1728_eq_cartier p hp,
    CartierMillerSerre.serre_e1728 p hp5, hz]

/-- La somme de caractère vaut `-18` dans `ZMod 97`, par transport de la
trace déjà calculée par le noyau ; ce n'est pas un calcul indépendant de
la somme. -/
theorem sommeCaractereE1728_97 : sommeCaractereE1728 97 = -18 := by
  let : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [sommeCaractereE1728_eq_neg_trace 97 (by norm_num),
    CartierMillerTrace.traceE1728_97]
  norm_num

end CartierMillerIdentity
