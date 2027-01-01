import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic
import MathLibExamples.CartierMiller
import MathLibExamples.CartierMillerCoefficients
import MathLibExamples.CartierMillerQuarterPoint

/-!
# La trace de Frobenius de la courbe `j = 1728`

Le versant elliptique de la campagne #19452, construit sur l'objet de Mathlib et non
sur une convention locale : la courbe `y² = x³ + x` (`E1728`), ses points rationnels
`WeierstrassCurve.Affine.Point` (point à l'infini compris), et sa trace de Frobenius
`a_p = p + 1 - #E(F_p)`.

Trois étages :

1. **Le comptage** — le cardinal des points de l'objet Mathlib est celui de
   l'équation, point à l'infini compris (`natCard_pointE1728`) ; la fibre du carré est
   prise dans Mathlib (`quadraticChar_card_sqrts`), pas re-démontrée.
2. **L'identité** — `a_p = -∑ x, χ (x³ + x)` (`traceE1728_eq`) pour tout premier
   impair, d'où le cas supersingulier `p ≡ 3 (mod 4)`, où `a_p = 0`
   (`traceE1728_eq_zero_of_mod_four_eq_three`). Le critère d'Euler sur `ZMod p`
   (`quadraticChar_zmod_eq_pow`) y a sa maison unique : les couches `Serre` et
   `Identity` l'importent au lieu de le recopier.
3. **L'ancrage** — à `p = 97`, l'exemple chiffré du manuscrit : le noyau calcule
   `a_97 = 18` (`traceE1728_97`), le résidu de la trace est donc `C(48,24) ≡ 18`
   (`trace_97_residu_corrige`), et non `a_24 ≡ 79` : la recette de la phrase du
   manuscrit désigne `-18` (`trace_97_hors_recette_manuscrit`). La brique
   `CartierMillerQuarterPoint` établissait cette conclusion au niveau des résidus,
   en déclarant la trace **non construite** ; elle l'est ici.

**Maison canonique de l'identité trace/caractère** sur `ZMod p` :
`Serre100/HasseComputee.lean`, `Serre100.trace_eg_moins_somme_caractere` (preuve
autonome, par cas sur la fibre du carré, sur un `Finset` de couples). Doublon
déclaré au sens de la doctrine des lakes (R4) : les deux énoncés coexistent, aucun
n'est une copie de l'autre. Comparaison, dans les deux sens :

- **Plus général côté canonique** : toute courbe `y² = x³ + ax + b`, singulière
  comprise, sans hypothèse de primalité. Ici une seule courbe (`a = 1`, `b = 0`),
  sous `p` premier impair.
- **Plus général ici, pour le comptage** : `card_sq_fiber` et `card_sq_solutions`
  valent sur tout corps fini de caractéristique impaire.
- **Autre objet** : le cardinal est celui de `WeierstrassCurve.Affine.Point` de
  Mathlib, point à l'infini compris, et non d'un `Finset` d'équation local.
- **Autre chemin** : la fibre du carré est prise dans
  `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar`, elle n'est pas re-démontrée.

Ce qu'enseigne chaque stratégie : l'énoncé canonique montre le mécanisme du comptage
par fibres, à partir de rien ; celui-ci montre comment ancrer ce comptage sur l'objet de
courbe elliptique de la bibliothèque.

**Non établi ici, et à ne pas lire dans ces énoncés** : la valeur entière de la
trace pour `p ≡ 1 (mod 4)`, que la théorie CM écrit `a_p = 2u` pour `p = u² + v²`
et que Mathlib ne porte pas ; le seul ancrage formel de ce branchement est
l'instance `p = 97`. La congruence de Gauss `C(2n,n) ≡ a_p (mod p)` est en revanche
prouvée, dans le module `CartierMillerSerre` (`gauss_e1728`), avec sa forme pour la
suite binomiale, `a_n · 8ⁿ ≡ a_p`, et le critère `binomialSeq_eq_trace_iff` :
`a_n = a_p` dans `ZMod p` si et seulement si `8ⁿ = 1` ou la trace est nulle.
L'identification `a_n = a_p` n'est donc pas un énoncé général : elle est fausse
à `p = 97`. Le comptage à `p = 97` est fait par le noyau ; la somme de caractères en
découle par l'identité — ce n'est **pas** une seconde mesure indépendante. Le
manuscrit source est un preprint non référé, épinglé à `37a9b72`.
-/

namespace CartierMillerTrace

open Finset

/-! ### La fibre du carré, prise dans Mathlib -/

section Fibres

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Pour `v` dans un corps fini de caractéristique impaire, le nombre de `y` tels que
`y² = v` vaut `1 + χ v`. Conséquence directe de `quadraticChar_card_sqrts` : aucun
des trois régimes (zéro, carré non nul, non-carré) n'est re-démontré ici. -/
theorem card_sq_fiber (hF : ringChar F ≠ 2) (v : F) :
    ((univ.filter (fun y : F => y ^ 2 = v)).card : ℤ) = 1 + quadraticChar F v := by
  have hset : (univ.filter (fun y : F => y ^ 2 = v)) = {y : F | y ^ 2 = v}.toFinset := by
    ext y
    simp
  have h := quadraticChar_card_sqrts (F := F) hF v
  rw [hset, h]
  ring

/-- Comptage par fibres : les solutions de `y² = f x` se comptent en sommant sur `x`
le nombre de `y` dans la fibre du carré. -/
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

/-! ### `E1728` comme courbe elliptique sur `ZMod p` -/

/-- Le discriminant de `y² = x³ + x` vaut `-64`, dans tout corps : c'est lui qui porte
l'ellipticité, et il ne dépend pas de la caractéristique. -/
theorem e1728_delta (K : Type*) [Field K] : (CartierMiller.E1728 K).Δ = -64 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- `64` n'est pas nul dans `ZMod p` pour `p` premier impair. -/
theorem sixtyfour_ne_zero_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    (64 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 64 := (CharP.cast_eq_zero_iff (ZMod p) p 64).mp h
  have hdvd : p ∣ 2 ^ 6 := by simpa using hd
  have h2 : p ∣ 2 := (Fact.out : Nat.Prime p).dvd_of_dvd_pow hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  have hge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

/-- `y² = x³ + x` est elliptique sur `ZMod p` pour `p` premier impair : `Δ = -64` y
est inversible. -/
theorem e1728_is_elliptic_zmod (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    WeierstrassCurve.IsElliptic (CartierMiller.E1728 (ZMod p)) :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [e1728_delta]
    exact neg_ne_zero.mpr (sixtyfour_ne_zero_zmod p hp2))⟩

/-! ### Le comptage des points, et la trace de Frobenius -/

/-- Points affines de `y² = x³ + x` sur `ZMod p`, sous forme calculable : le filtre
qui sert aux vérifications par le noyau. -/
def pointsAffinesE1728 (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + xy.1)

/-- Le nombre de points de `y² = x³ + x` sur `ZMod p`, point à l'infini compris. -/
def nombrePointsE1728 (p : ℕ) [NeZero p] : ℕ := 1 + (pointsAffinesE1728 p).card

/-- La trace de Frobenius de `y² = x³ + x` en `p` : `a_p = p + 1 - #E(F_p)`. -/
def traceE1728 (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - (nombrePointsE1728 p : ℤ)

/-- Le nombre de points de l'objet Mathlib — `WeierstrassCurve.Affine.Point`, point à
l'infini compris — est celui de l'équation. C'est l'équivalence `pointEquiv` de
Mathlib qui porte le point à l'infini, et `Equation` qui se réduit à `y² = x³ + x`. -/
theorem natCard_pointE1728 (p : ℕ) [NeZero p] [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    Nat.card (CartierMiller.E1728 (ZMod p)).toAffine.Point = nombrePointsE1728 p := by
  have hEll : WeierstrassCurve.IsElliptic (CartierMiller.E1728 (ZMod p)) :=
    e1728_is_elliptic_zmod p hp2
  have e := @WeierstrassCurve.Affine.pointEquiv (ZMod p) _ _ _ hEll
  have H : ∀ x : ZMod p × ZMod p, x ∈ pointsAffinesE1728 p ↔
      x ∈ {xy : ZMod p × ZMod p |
          (CartierMiller.E1728 (ZMod p)).toAffine.Equation xy.1 xy.2} := by
    intro xy
    simp [pointsAffinesE1728, WeierstrassCurve.Affine.equation_iff]
  -- Les instances `Fintype` et `Finite` du sous-type sont portées par le `Finset`
  -- lui-même : la recherche automatique ne déploie pas `Equation`.
  have hs : Nat.card {xy : ZMod p × ZMod p //
      (CartierMiller.E1728 (ZMod p)).toAffine.Equation xy.1 xy.2}
      = (pointsAffinesE1728 p).card :=
    (@Nat.card_eq_fintype_card _ (Fintype.ofFinset (pointsAffinesE1728 p) H)).trans
      (Fintype.card_ofFinset (pointsAffinesE1728 p) H)
  refine Eq.trans (Nat.card_congr e) ?_
  refine Eq.trans
    (@Finite.card_option _
      (@Finite.of_fintype _ (Fintype.ofFinset (pointsAffinesE1728 p) H))) ?_
  rw [hs, nombrePointsE1728]
  omega

/-- Critère d'Euler sur `ZMod p` : pour `p` premier impair, le caractère
quadratique est la puissance `(p - 1) / 2`. Une seule maison pour toute la
campagne : les couches `Serre` et `Identity` l'importent pour lire une somme de
caractère comme une somme de puissances. -/
theorem quadraticChar_zmod_eq_pow (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) (y : ZMod p) :
    (quadraticChar (ZMod p) y : ZMod p) = y ^ ((p - 1) / 2) := by
  have hc : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hhalf : p / 2 = (p - 1) / 2 := by
    obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
    omega
  simpa only [ZMod.card, hhalf] using quadraticChar_eq_pow_of_char_ne_two' hc y

/-- La trace de Frobenius est l'opposée de la somme du caractère quadratique sur les
abscisses : `a_p = -∑ x, χ (x³ + x)`, pour tout premier impair. -/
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

/-- Si `p ≡ 3 (mod 4)`, la courbe `y² = x³ + x` est supersingulière : `a_p = 0`.
L'argument : `x ↦ -x` envoie `x³ + x` sur son opposé, et `χ (-1) = -1`, donc la somme
du caractère est son propre opposé. -/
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

/-! ### L'exemple chiffré du manuscrit : `p = 97`, `n = 24` -/

/-- À `p = 97`, la borne de Hasse `⌊√(4p)⌋` vaut `19`. -/
theorem hasseBound_97 : ((Nat.sqrt (4 * 97) : ℕ) : ℤ) = 19 := by
  norm_num

/-- La recette de la phrase du manuscrit, pour une borne de Hasse `B` : l'entier
**pair** de l'intervalle `[-B, B]` dont le résidu modulo `p` est `r`. À `p = 97`, la
borne vaut `19` (`hasseBound_97`). -/
noncomputable def recetteManuscrit (B : ℤ) (p : ℕ) (r : ℤ) : Finset ℤ :=
  (Finset.Icc (-B) B).filter (fun k => k % 2 = 0 ∧ k % (p : ℤ) = r % (p : ℤ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Comptage par le noyau : `y² = x³ + x` porte 79 points affines sur `F_97`. -/
theorem pointsAffinesE1728_97 : (pointsAffinesE1728 97).card = 79 := by
  decide

local instance : NeZero 97 := ⟨by norm_num⟩

/-- `#E(F_97) = 80`, point à l'infini compris. -/
theorem nombrePointsE1728_97 : nombrePointsE1728 97 = 80 := by
  unfold nombrePointsE1728
  rw [pointsAffinesE1728_97]

/-- La trace de Frobenius en `97` vaut `18`, calculée par le noyau. -/
theorem traceE1728_97 : traceE1728 97 = 18 := by
  unfold traceE1728
  rw [nombrePointsE1728_97]
  norm_num

/-- La somme du caractère quadratique à `p = 97` vaut `-18` : conséquence de
l'identité, pas une seconde mesure indépendante. -/
theorem sum_quadraticChar_97 :
    (∑ x : ZMod 97, quadraticChar (ZMod 97) (x ^ 3 + x)) = -18 := by
  have h := traceE1728_eq 97 (by norm_num)
  rw [traceE1728_97] at h
  omega

/-- À `p = 97`, la recette appliquée au résidu de `a_24` (`79`) désigne `-18`. -/
theorem recette_97_a24 : recetteManuscrit 19 97 79 = {-18} := by
  decide

/-- À `p = 97`, la recette appliquée au résidu de `C(48,24)` (`18`) désigne `18`,
c'est-à-dire la trace. -/
theorem recette_97_central : recetteManuscrit 19 97 18 = {18} := by
  decide

/-- **La trace est le résidu corrigé** : à `p = 97`, le résidu de la trace de
Frobenius est celui de `C(48,24)` — l'énoncé corrigé de P4, sur l'objet construit. -/
theorem trace_97_residu_corrige :
    (traceE1728 97 : ZMod 97) = ((Nat.choose 48 24 : ℕ) : ZMod 97) := by
  rw [traceE1728_97, CartierMillerQuarterPoint.choose_48_24_zmod97]
  norm_num

/-- La trace satisfait la recette corrigée : elle est dans l'ensemble que le résidu
`C(48,24)` désigne — et cet ensemble est exactement `{18}`. -/
theorem trace_97_dans_recette_corrigee :
    traceE1728 97 ∈ recetteManuscrit 19 97 ((Nat.choose 48 24 : ℕ) : ℤ) := by
  rw [traceE1728_97]
  decide

/-- **La phrase du manuscrit est fausse à son propre exemple** : le résidu de `a_24`
(`79`) désigne `-18` par la recette, alors que la trace vaut `18` et que son résidu
(`18`) désigne `18`. Aucune valeur ne satisfait les deux lectures. -/
theorem trace_97_hors_recette_manuscrit :
    traceE1728 97 ∉
      recetteManuscrit 19 97
        ((CartierMillerCoefficients.binomialSeq (F := ZMod 97) 24).val : ℤ) := by
  have hval : (CartierMillerCoefficients.binomialSeq (F := ZMod 97) 24).val = 79 := by
    rw [CartierMillerQuarterPoint.binomialSeq_24_zmod97,
      CartierMillerQuarterPoint.choose_48_24_zmod97]
    decide
  have hval' : ((CartierMillerCoefficients.binomialSeq (F := ZMod 97) 24).val : ℤ) = 79 := by
    rw [hval]
    norm_num
  rw [hval', recette_97_a24, traceE1728_97]
  decide

end CartierMillerTrace
