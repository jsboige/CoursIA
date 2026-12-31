import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator
import MathLibExamples.CartierMillerSerre
import MathLibExamples.CartierMillerTrace

/-!
# Réduction du scalaire de Cartier ↔ trace sur `y² = x³ + x` (dernier maillon P3+ de #19452)

Ce module est le dernier maillon de la séquence P3+ du survey de la campagne
#19452 (distillation Cartier–Miller, Jordan, *Cartier–Miller evaluation of
genus-one coefficient sums*, brouillon non référé, assisté IA, copié
archivée au gisement, commit épinglé `37a9b727dfd5034af0b8aa8185246d58008b9e5c`).

Gardes de campagne, portées en tête : manuscrit non référé, jamais
canonisé sans revue spécialiste ; validation numérique ≠ preuve ; la
distillation formalise la cohérence identité ↔ code ↔ validation, elle ne
produit pas les preuves manquantes ni n'arbitre la littérature.

## Ce qui est prouvé ici

Sur la courbe `j = 1728`, le scalaire de Cartier polynomial au degré `1`
(l'opérateur `CartierMillerOperator.cartier`), l'opposée de la somme de
caractère quadratique sur les abscisses et la trace de Frobenius dans `ZMod p`
sont un seul nombre, pour tout premier impair :

* `cartier_scalaire_eq_sommeCaractere` : le coefficient de degré `1` de
  `C(X² · (X³ + X)^((p - 1)/2))` vaut l'opposée de la somme de puissances
  `∑ x, (x³ + x)^((p - 1)/2)`. Route directe, en trois pas, qui ne compte aucun
  point : `coeff_cartier` (degré `1` → coefficient en `p + 1`), `coeff_X_pow_mul`
  (→ coefficient en `p - 1`), puis l'identité coefficients ↔ valeurs de la couche
  `Serre` (`scalaireCartierE1728_eq_neg_somme`) ;
* `sommeCaractereE1728_eq_neg_trace` : la somme de caractère est l'opposée de la
  trace de Frobenius réduite modulo `p` ;
* `cartier_descente_e1728` : la descente de Cartier le long du polynôme de
  la courbe, `C((X³ + X)ᵖ · g) = (X³ + X) · C(g)` ;
* le cas supersingulier `p ≡ 3 (mod 4)` : le scalaire de Cartier est nul,
  et le cas chiffré `p = 97` par transport de la trace déjà calculée.

Les deux routes se rejoignent : `serre_e1728` (formule de Serre sur `j = 1728`)
identifie le même scalaire à la trace en passant par le comptage des points,
`traceE1728_eq` (trace = opposée de la somme du caractère) et le critère d'Euler
(`CartierMillerTrace.quadraticChar_zmod_eq_pow`) ; `cartier_descente_e1728` est
`cartier_pow_mul` sur le polynôme de la courbe.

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
modulo `p`, pour tout premier impair. On convertit le caractère quadratique en
puissance par le critère d'Euler (`CartierMillerTrace.quadraticChar_zmod_eq_pow`),
puis on applique `traceE1728_eq`. -/
theorem sommeCaractereE1728_eq_neg_trace (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp2 : p ≠ 2) :
    sommeCaractereE1728 p = -(CartierMillerTrace.traceE1728 p : ZMod p) := by
  rw [CartierMillerTrace.traceE1728_eq p hp2, Int.cast_neg, Int.cast_sum]
  simp_rw [CartierMillerTrace.quadraticChar_zmod_eq_pow p hp2]
  simp [sommeCaractereE1728]

/-- Le scalaire de Cartier au degré `1` est l'opposée de la somme de
caractère : la réduction du scalaire de Cartier ↔ somme de caractère sur
`j = 1728`, pour tout premier impair. Route directe, sans comptage des points :
`coeff_cartier` (degré `1` → coefficient en `p + 1`), `coeff_X_pow_mul`
(→ coefficient en `p - 1`), par le raccord `scalaireCartierE1728_eq_cartier`,
puis l'identité coefficients ↔ valeurs `scalaireCartierE1728_eq_neg_somme`. -/
theorem cartier_scalaire_eq_sommeCaractere (p : ℕ) [NeZero p] [Fact p.Prime]
    (hp2 : p ≠ 2) (hp : 0 < p) :
    (CartierMillerOperator.cartier p hp
      (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1
      = -sommeCaractereE1728 p := by
  rw [← CartierMillerSerre.scalaireCartierE1728_eq_cartier p hp,
    CartierMillerSerre.scalaireCartierE1728_eq_neg_somme p hp2]
  rfl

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
et le scalaire de Cartier au degré `1` est donc nul, pour tout premier impair. -/
theorem cartier_scalaire_eq_zero_of_mod_four_eq_three (p : ℕ) [NeZero p]
    [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) (hp : 0 < p) :
    (CartierMillerOperator.cartier p hp
      (X ^ 2 * (X ^ 3 + X : (ZMod p)[X]) ^ ((p - 1) / 2))).coeff 1 = 0 := by
  have hz : (CartierMillerTrace.traceE1728 p : ZMod p) = 0 := by
    have h := CartierMillerTrace.traceE1728_eq_zero_of_mod_four_eq_three p hp2 hp4
    rw [h]
    exact Int.cast_zero
  rw [← CartierMillerSerre.scalaireCartierE1728_eq_cartier p hp,
    CartierMillerSerre.serre_e1728 p hp2, hz]

/-- La somme de caractère vaut `-18` dans `ZMod 97`, par transport de la
trace déjà calculée par le noyau ; ce n'est pas un calcul indépendant de
la somme. -/
theorem sommeCaractereE1728_97 : sommeCaractereE1728 97 = -18 := by
  let : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [sommeCaractereE1728_eq_neg_trace 97 (by norm_num),
    CartierMillerTrace.traceE1728_97]
  norm_num

end CartierMillerIdentity
