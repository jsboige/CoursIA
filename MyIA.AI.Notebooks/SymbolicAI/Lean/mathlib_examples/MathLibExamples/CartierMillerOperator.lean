import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

/-!
# L'opérateur de Cartier sur `F_p[X]`

Premier pilier du programme Cartier–Miller (issue #19452) : la **descente de
Cartier**. Les modules de la campagne déjà présents ici construisent les coefficients
du point de quart (`CartierMiller`, `CartierMillerCoefficients`) ; le point de quart
et la trace de Frobenius de la courbe `j = 1728` relèvent d'autres briques du plan.
Aucun d'eux ne définit l'opérateur qui donne son nom à la méthode.

Sur un corps de caractéristique `p`, l'opérateur de Cartier d'un polynôme est défini
sur la base des monômes par

`C(∑ aₘ Xᵐ) = ∑ a_{pk+1} Xᵏ`,

c'est-à-dire qu'il ne garde que les exposants congrus à `1` modulo `p`, puis divise
l'exposant par `p`. Sa propriété caractéristique est l'identité de descente

`C(expand_p(f) · g) = f · C(g)`,

où `expand_p` est l'endomorphisme de Frobenius sur les polynômes
(`Polynomial.expand`), c'est-à-dire `f ↦ f(Xᵖ)`.

**Établi ici** : la définition de l'opérateur sur `R[X]` pour tout semi-anneau
commutatif `R` (`cartier`), la lecture de ses coefficients (`coeff_cartier`), sa
linéarité (`cartier_add`, `cartier_C_mul`), la réindexation combinatoire
(`sum_range_filter_dvd`), l'identité de descente (`cartier_expand_mul`), son
corollaire `C(Xᵖ · g) = X · C(g)` (`cartier_X_pow_mul`), le fait que l'image de
`expand` est dans le noyau de `C` (`cartier_expand`), l'action sur le monôme
`X ^ (p * k + 1)` (`cartier_X_pow_succ`), et, sur `F_p`, l'identification
`expand_p(f) = fᵖ` (`expand_zmod`) puis l'identité de descente écrite sur les
puissances (`cartier_pow_mul`).

**Non établi ici, et à ne pas lire dans ces énoncés** : l'identification de cet
opérateur à l'évaluation `T_f(µ) = ∑ c_m µᵐ` du manuscrit, la borne de complexité
`O(log p)` de la méthode, et tout énoncé sur les courbes elliptiques. Ces
branchements sont la suite du plan de l'issue #19452.

Le manuscrit source est un *unrefereed draft* assisté par IA, épinglé à `37a9b72` ;
l'opérateur de Cartier est un objet classique (Cartier 1957), rappelé dans le plan de
l'issue. Aucun énoncé de ce fichier ne dépend du manuscrit : ils portent tous sur
l'objet `Polynomial` de Mathlib et sur son `expand`.
-/

open Polynomial Finset

namespace CartierMillerOperator

variable {R : Type*} [CommSemiring R]

/-! ### La définition, et la lecture de ses coefficients -/

/-- L'opérateur de Cartier, défini sur les coefficients : `C(∑ aₘ Xᵐ) = ∑ a_{pk+1} Xᵏ`.
La copie de support est celle de `Finsupp.comapDomain` ; l'injectivité de
`k ↦ p * k + 1` est celle de la multiplication par `p` non nul. -/
noncomputable def cartier (p : ℕ) (hp : 0 < p) (f : R[X]) : R[X] :=
  Polynomial.ofFinsupp
    ⟨Finsupp.comapDomain (fun k : ℕ => p * k + 1) f.toFinsupp.coeff
      (fun _ _ _ _ h => Nat.mul_left_cancel hp (Nat.add_right_cancel h))⟩

/-- Le coefficient `k` de `C(f)` est le coefficient `p * k + 1` de `f` : la définition
est exactement « ne garder que les exposants congrus à `1` modulo `p`, puis diviser
l'exposant par `p` ». Aucune hypothèse de degré n'est nécessaire. -/
@[simp]
theorem coeff_cartier (p : ℕ) (hp : 0 < p) (f : R[X]) (k : ℕ) :
    (cartier p hp f).coeff k = f.coeff (p * k + 1) := by
  cases f with
  | ofFinsupp q => rfl

/-- `C` est additive. -/
theorem cartier_add (p : ℕ) (hp : 0 < p) (f g : R[X]) :
    cartier p hp (f + g) = cartier p hp f + cartier p hp g := by
  ext k
  simp [coeff_add]

/-- `C` est `R`-linéaire : la multiplication par une constante sort de l'opérateur. -/
theorem cartier_C_mul (p : ℕ) (hp : 0 < p) (c : R) (f : R[X]) :
    cartier p hp (C c * f) = C c * cartier p hp f := by
  ext k
  simp

/-! ### La réindexation : sommer sur les exposants congrus à `1` modulo `p` -/

/-- Réindexation. La somme sur `range (p * n + 1 + 1)` d'un terme qui ne vit que sur
les indices divisibles par `p`, lu en `i / p`, est la somme sur `range (n + 1)`, lu en
`j` et `p * j`. C'est la seule manipulation combinatoire de l'identité de descente. -/
theorem sum_range_filter_dvd {M : Type*} [AddCommMonoid M] (p n : ℕ) (hp : 1 < p)
    (F : ℕ → ℕ → M) :
    (∑ i ∈ range (p * n + 1 + 1), if p ∣ i then F (i / p) i else 0) =
      ∑ j ∈ range (n + 1), F j (p * j) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  rw [← sum_filter]
  refine sum_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · -- l'image est dans `range (n + 1)`
    intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hi2, hdiv⟩ := hi
    have hle : i ≤ p * n := by
      rcases Nat.lt_or_ge i (p * n + 1) with h | h
      · omega
      · exfalso
        have heq : i = p * n + 1 := by omega
        rw [heq] at hdiv
        have h1 : p ∣ (p * n + 1) - p * n := Nat.dvd_sub hdiv (dvd_mul_right p n)
        rw [Nat.add_sub_cancel_left] at h1
        have hp1 : p = 1 := Nat.dvd_one.mp h1
        omega
    have hdiv_le : i / p ≤ n := Nat.div_le_of_le_mul hle
    simp only [mem_range]
    exact Nat.lt_succ_of_le hdiv_le
  · -- l'application est injective sur le filtre
    intro a ha b hb heq
    simp only [mem_filter] at ha hb
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, heq]
  · -- elle est surjective
    intro j hj
    simp only [mem_range] at hj
    refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp0⟩
    simp only [mem_filter, mem_range]
    refine ⟨?_, dvd_mul_right p j⟩
    have : p * j ≤ p * n := Nat.mul_le_mul (le_refl p) (by omega)
    omega
  · -- et elle transporte le terme
    intro a ha
    simp only [mem_filter] at ha
    rw [Nat.mul_div_cancel' ha.2]

/-- `C` abaisse d'un cran le monôme dont l'exposant vaut `1` modulo `p` :
`C(X ^ (p * k + 1)) = X ^ k`. -/
theorem cartier_X_pow_succ (p : ℕ) (hp : 1 < p) (k : ℕ) :
    cartier p (Nat.zero_lt_of_lt hp) (X ^ (p * k + 1) : R[X]) = X ^ k := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext j
  simp only [coeff_cartier, coeff_X_pow]
  by_cases hkj : k = j
  · subst hkj
    simp
  · have hjk : j ≠ k := fun h => hkj h.symm
    have hpne : p ≠ 0 := by omega
    simp [hjk, hpne]

/-! ### L'identité de descente -/

/-- **Identité de descente de Cartier** : `C(expand_p(f) · g) = f · C(g)`. L'énoncé est
général en `R` (aucune hypothèse de caractéristique) parce que `expand` est défini
combinatoirement ; sur `F_p`, `expand_p(f) = fᵖ`, ce que `expand_zmod` établit plus bas.
La contrainte `1 < p` est celle de la réindexation : pour `p = 1`, `expand` est
l'identité et l'énoncé est faux. -/
theorem cartier_expand_mul (p : ℕ) (hp : 1 < p) (f g : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (expand R p f * g) =
      f * cartier p (Nat.zero_lt_of_lt hp) g := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext k
  simp only [coeff_cartier, coeff_mul, coeff_expand hp0, ite_mul, zero_mul]
  -- `coeff_mul` somme sur l'antidiagonale ; la réindexation se lit sur `range`.
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => if p ∣ i then f.coeff (i / p) * g.coeff j else 0),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i * g.coeff (p * j + 1))]
  simp only [Nat.succ_eq_add_one]
  rw [sum_range_filter_dvd p k hp (fun j i => f.coeff j * g.coeff (p * k + 1 - i))]
  refine sum_congr rfl (fun j hj => ?_)
  simp only [mem_range] at hj
  refine congrArg (fun t => f.coeff j * g.coeff t) ?_
  rw [Nat.mul_sub_left_distrib]
  have hle : p * j ≤ p * k := Nat.mul_le_mul (le_refl p) (by omega)
  omega

/-- Le corollaire `f = X` : `C(Xᵖ · g) = X · C(g)`. C'est la forme sous laquelle la
descente se lit sur les séries : multiplier par `Xᵖ` avant `C` revient à multiplier
par `X` après. -/
theorem cartier_X_pow_mul (p : ℕ) (hp : 1 < p) (g : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (X ^ p * g) = X * cartier p (Nat.zero_lt_of_lt hp) g := by
  have h := cartier_expand_mul (R := R) p hp (X : R[X]) g
  simpa using h

/-- L'image de `expand` est dans le noyau de `C` : `C(expand_p(f)) = 0`. C'est le
constat, sur les polynômes, que `C` ne garde aucun exposant multiple de `p`. -/
theorem cartier_expand (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (expand R p f) = 0 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext k
  rw [coeff_cartier, coeff_expand hp0, coeff_zero]
  have hnd : ¬ p ∣ p * k + 1 := by
    intro hd
    have h1 : p ∣ (p * k + 1) - p * k := Nat.dvd_sub hd (dvd_mul_right p k)
    rw [Nat.add_sub_cancel_left] at h1
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    omega
  simp [hnd]

/-! ### Sur `F_p` : `expand_p(f) = fᵖ` -/

/-- Sur `F_p`, l'endomorphisme `expand_p` coïncide avec l'élévation à la puissance `p`.
La preuve suit la décomposition en monômes : la constante est fixe par
`ZMod.pow_card`, `add_pow_char` traite la somme, et `monomial_pow` la monomiale. -/
theorem expand_zmod (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    expand (ZMod p) p f = f ^ p := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, add_pow_char]
  | monomial n a => rw [expand_monomial, monomial_pow, ZMod.pow_card]

/-- L'identité de descente écrite sur les puissances, dans `F_p` :
`C(fᵖ · g) = f · C(g)`. C'est la forme employée par la méthode de Cartier–Miller, où
`fᵖ` est l'image de Frobenius des coefficients. -/
theorem cartier_pow_mul (p : ℕ) [Fact p.Prime] (hp : 1 < p) (f g : (ZMod p)[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (f ^ p * g) = f * cartier p (Nat.zero_lt_of_lt hp) g := by
  rw [← expand_zmod p f]
  exact cartier_expand_mul (R := ZMod p) p hp f g

end CartierMillerOperator
