import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import MathLibExamples.CartierMiller
import MathLibExamples.CartierMillerTrace

/-!
# Le cas exceptionnel `tau = ±1` est vide pour `y² = x³ + x`

La campagne de distillation Cartier-Miller (#19452) laissait une ligne ouverte dans sa
cartographie : le cas exceptionnel `tau = ± 1` de Lemma 3 du manuscrit. P0 le declare
« non localise », P1 integration (§4, note 6) le declare « NON implemente » dans
`elliptic_prefix.quarter` et « non teste empiriquement » sur les premiers du papier.
Le manuscrit lui-meme (copie archivee, phrase citee ligne 514 de l'extraction) affirme
que « les traces exceptionnelles ±1 n'apparaissent pas dans cette application
particuliere » — une phrase de prose, sans enonce formel.

Ce module en fait un theoreme, pour la courbe `y² = x³ + x` (`j = 1728`) :

* le point affine `(0, 0)` est une 2-torsion de l'objet `WeierstrassCurve.Affine.Point` ;
* il en resulte que `#E(F_p)` est pair, donc que `a_p = p + 1 - #E(F_p)` est pair ;
* donc `a_p != 1` et `a_p != -1` : l'hypothese `tau = ± 1` de Lemma 3 n'est jamais
  satisfaite, et la normalisation exceptionnelle est **vacuous** dans cette application.

## Ce que ce module n'etablit pas

Rien sur une courbe generale : sur une courbe ou son twist, `tau = ± 1` existe (courbe
anomale, `#E(F_p) = p`), et c'est la que Lemma 3 a son contenu. Ce module ne prouve ni
la normalisation exceptionnelle, ni l'identite explicite du manuscrit, ni l'identification
de `a_p` a la trace de Frobenius au-dela de ce que `CartierMillerTrace` etablit deja.
La validation numerique de la campagne reste une corroboration, jamais une preuve.
-/

namespace CartierMillerExceptional

open WeierstrassCurve

/-- Le point `(0, 0)` est non singulier sur `y² = x³ + x` : la derivee partielle en `x`
y vaut `a₄ = 1`, non nul dans `ZMod p` pour `p` premier. -/
theorem nonsingular_zero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    (CartierMiller.E1728 (ZMod p)).toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_zero]
  simp

/-- Le point affine `(0, 0)` de `y² = x³ + x` sur `ZMod p` : la solution `x = 0, y = 0`
donne un point d'ordre deux. -/
def pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    (CartierMiller.E1728 (ZMod p)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 (nonsingular_zero p)

/-- `(0, 0)` est sa propre opposee : sur `y = 0`, l'oppose `(x, -y)` est le point
lui-meme. -/
theorem neg_pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    -pointZero p = pointZero p := by
  simp [pointZero, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.negY]

/-- `(0, 0)` est une 2-torsion : `2 . (0, 0) = 0`. -/
theorem two_nsmul_pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    (2 : ℕ) • pointZero p = 0 := by
  rw [two_nsmul]
  nth_rewrite 2 [← neg_pointZero p]
  exact add_neg_cancel _

/-- Le point `(0, 0)` n'est pas le point a l'infini. -/
theorem pointZero_ne_zero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    pointZero p ≠ 0 := by
  rw [pointZero]
  exact WeierstrassCurve.Affine.Point.some_ne_zero (nonsingular_zero p)

/-- L'ordre additif de `(0, 0)` est deux : le point n'est pas l'infini et il est sa
propre opposee. -/
theorem addOrderOf_pointZero (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] :
    addOrderOf (pointZero p) = 2 := by
  exact addOrderOf_eq_prime (two_nsmul_pointZero p) (pointZero_ne_zero p)

/-- Le nombre de points de `y² = x³ + x` sur `ZMod p`, point a l'infini compris, est pair
pour tout premier impair : une 2-torsion donne un facteur 2 par Lagrange. -/
theorem even_nombrePointsE1728 (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Even (CartierMillerTrace.nombrePointsE1728 p) := by
  have hdvd : 2 ∣ Nat.card (CartierMiller.E1728 (ZMod p)).toAffine.Point := by
    rw [← addOrderOf_pointZero p]
    exact addOrderOf_dvd_natCard (pointZero p)
  rw [CartierMillerTrace.natCard_pointE1728 p hp2] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by omega⟩

/-- La trace de Frobenius `a_p = p + 1 - #E(F_p)` est paire pour tout premier impair :
`p + 1` est pair et `#E(F_p)` aussi. -/
theorem even_traceE1728 (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Even (CartierMillerTrace.traceE1728 p) := by
  obtain ⟨k, hk⟩ := even_nombrePointsE1728 p hp2
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  refine ⟨(m : ℤ) + 1 - (k : ℤ), ?_⟩
  unfold CartierMillerTrace.traceE1728
  rw [hk, hm]
  push_cast
  ring

/-- La trace n'est jamais `1` : c'est l'hypothese `tau = 1` de Lemma 3. -/
theorem traceE1728_ne_one (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    CartierMillerTrace.traceE1728 p ≠ 1 := by
  intro h
  have hEven := even_traceE1728 p hp2
  rw [h] at hEven
  obtain ⟨r, hr⟩ := hEven
  omega

/-- La trace n'est jamais `-1` : c'est l'hypothese `tau = -1` de Lemma 3. -/
theorem traceE1728_ne_neg_one (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    CartierMillerTrace.traceE1728 p ≠ -1 := by
  intro h
  have hEven := even_traceE1728 p hp2
  rw [h] at hEven
  obtain ⟨r, hr⟩ := hEven
  omega

/-- **Le cas exceptionnel est vide dans l'application quarter-point** : ni `tau = 1` ni
`tau = -1` ne se presentent sur `y² = x³ + x`. C'est la phrase du manuscrit (copie
archivee, l. 514) enoncee comme un theoreme. -/
theorem exceptional_case_vacuous (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    CartierMillerTrace.traceE1728 p ≠ 1 ∧ CartierMillerTrace.traceE1728 p ≠ -1 :=
  ⟨traceE1728_ne_one p hp2, traceE1728_ne_neg_one p hp2⟩

/-- La lecture « courbe anomale » de l'exception : `tau = 1` equivaut a `#E(F_p) = p`. -/
theorem traceE1728_eq_one_iff_nombrePoints_eq (p : ℕ) [NeZero p] :
    CartierMillerTrace.traceE1728 p = 1 ↔
      CartierMillerTrace.nombrePointsE1728 p = p := by
  unfold CartierMillerTrace.traceE1728
  constructor
  · intro h
    have h' : (CartierMillerTrace.nombrePointsE1728 p : ℤ) = (p : ℤ) := by omega
    exact_mod_cast h'
  · intro h
    rw [h]
    ring

end CartierMillerExceptional