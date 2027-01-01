import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import MathLibExamples.CartierMillerOperator

/-!
# L'opérateur de Cartier est une surjection scindée

Deuxième couche du pilier « descente de Cartier » du programme Cartier–Miller
(issue #19452). Le module `CartierMillerOperator` définit l'opérateur `C` et établit
l'identité de descente `C(expand_p(f) · g) = f · C(g)`. Ici, rien d'autre n'entre :
de la seule définition `C(f).coeff k = f.coeff (p * k + 1)`, ce module tire ce que
l'on peut dire de `C` comme application linéaire, indépendamment de toute courbe et
de toute trace.

Le résultat structurel est qu'**`C` admet une section**, à savoir `f ↦ X · expand_p(f)`,
et que l'anneau des polynômes s'en trouve scindé :

`R[X] = ker C ⊕ X · expand_p(R[X])`.

Autrement dit : un polynôme est déterminé par sa classe modulo le noyau, le reste
s'obtient en recollant les coefficients d'exposants congrus à `1` modulo `p`.

**Établi ici** : la section (`cartier_X_mul_expand`), la surjectivité
(`cartier_surjective`), la description du noyau par les coefficients
(`cartier_eq_zero_iff`), la linéarité sur les opposés et les différences
(`cartier_neg`, `cartier_sub`), l'existence et l'unicité du scindement
(`cartier_split_exists`, `cartier_split_unique`), l'idempotence de la projection
associée (`section_idempotent`), la descente itérée sur `F_p`
(`cartier_X_pow_pow_mul`) et l'effet de `C` sur les polynômes de degré `< p`
(`cartier_of_natDegree_lt`).

**Non établi ici, et à ne pas lire dans ces énoncés** : l'identification de `C` à
l'évaluation `T_f(µ) = ∑ c_m µᵐ` du manuscrit, la borne de complexité `O(log p)` de
la méthode, et tout énoncé sur les courbes elliptiques. Ces branchements sont la
suite du plan de l'issue #19452.

Le manuscrit source est un *unrefereed draft* assisté par IA, épinglé à `37a9b72`.
Aucun énoncé de ce fichier ne dépend du manuscrit : ils portent tous sur l'objet
`Polynomial` de Mathlib et sur son `expand`, et se démontrent sans hypothèse de
caractéristique, sauf `cartier_X_pow_pow_mul` qui travaille dans `F_p`.
-/

open Polynomial Finset

namespace CartierMillerSection

open CartierMillerOperator

variable {R : Type*} [CommRing R]

/-! ### La section de `C` -/

/-- **La section de l'opérateur de Cartier** : `C(X · expand_p(f)) = f`. Précéder
`expand` d'une multiplication par `X` décale les exposants de `1` : ils tombent tous
dans la classe que `C` garde, et `C` les ramène exactement à leurs quotient par `p`.
L'énoncé ne demande aucune hypothèse de caractéristique. -/
theorem cartier_X_mul_expand (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (X * expand R p f) = f := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  ext k
  rw [coeff_cartier, coeff_X_mul, coeff_expand hp0, if_pos (dvd_mul_right p k),
    Nat.mul_div_cancel_left k hp0]

/-- `C` est surjective : tout polynôme est l'image par `C` d'un polynôme de la forme
`X · expand_p(g)`. La descente dit que `C` tue l'image de `expand` ; la section dit
que `C` tue exactement cela, ni plus ni moins, une fois décalé d'un cran. -/
theorem cartier_surjective (p : ℕ) (hp : 1 < p) :
    Function.Surjective (cartier (R := R) p (Nat.zero_lt_of_lt hp)) := by
  intro g
  exact ⟨X * expand R p g, cartier_X_mul_expand p hp g⟩

/-- **Le noyau de `C`, coefficient par coefficient** : `C(f) = 0` si et seulement si
tous les coefficients d'exposant `p * k + 1` de `f` sont nuls. C'est la lecture
immédiate de la définition ; elle est le point de départ du scindement. -/
theorem cartier_eq_zero_iff (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) f = 0 ↔ ∀ k, f.coeff (p * k + 1) = 0 := by
  constructor
  · intro h k
    have hk := congrArg (fun g : R[X] => g.coeff k) h
    simpa using hk
  · intro h
    ext k
    simp only [coeff_cartier, coeff_zero]
    exact h k

/-! ### La linéarité sur les opposés et les différences -/

/-- `C` est linéaire sur les opposés : `C(-f) = -C(f)`. C'est la linéarité déjà
établie dans `CartierMillerOperator`, appliquée à la constante `-1`. -/
theorem cartier_neg (p : ℕ) (hp : 1 < p) (f : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (-f) = -cartier p (Nat.zero_lt_of_lt hp) f := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hC : (C (-1 : R)) * f = -f := by rw [map_neg, map_one, neg_one_mul]
  rw [← hC, cartier_C_mul p hp0, map_neg, map_one, neg_one_mul]

/-- `C` passe aux différences : `C(f - g) = C(f) - C(g)`. -/
theorem cartier_sub (p : ℕ) (hp : 1 < p) (f g : R[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (f - g) =
      cartier p (Nat.zero_lt_of_lt hp) f - cartier p (Nat.zero_lt_of_lt hp) g := by
  ext k
  simp only [coeff_cartier, coeff_sub]

/-! ### Le scindement de `R[X]` le long de `C` -/

/-- **Existence du scindement** : tout polynôme `f` s'écrit `f = g + X · expand_p(h)`
avec `C(g) = 0`, en prenant `h = C(f)` et `g = f - X · expand_p(C(f))`. -/
theorem cartier_split_exists (p : ℕ) (hp : 1 < p) (f : R[X]) :
    ∃ g h : R[X], f = g + X * expand R p h ∧ cartier p (Nat.zero_lt_of_lt hp) g = 0 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  refine Exists.intro (f - X * expand R p (cartier p hp0 f)) ?_
  refine Exists.intro (cartier p hp0 f) ?_
  refine And.intro ?_ ?_
  · ring
  · rw [cartier_sub p hp, cartier_X_mul_expand p hp, sub_self]

/-- **Unicité du scindement** : si `f = g + X · expand_p(h)` avec `C(g) = 0`, alors
`h = C(f)` et `g = f - X · expand_p(C(f))`. La section détermine `h`, puis `g` par
différence. -/
theorem cartier_split_unique (p : ℕ) (hp : 1 < p) (f g h g' h' : R[X])
    (e : f = g + X * expand R p h) (hg : cartier p (Nat.zero_lt_of_lt hp) g = 0)
    (e' : f = g' + X * expand R p h') (hg' : cartier p (Nat.zero_lt_of_lt hp) g' = 0) :
    g = g' ∧ h = h' := by
  have key : h = h' := by
    have c : cartier p (Nat.zero_lt_of_lt hp) f = h := by
      rw [e, cartier_add p (Nat.zero_lt_of_lt hp), cartier_X_mul_expand p hp, hg, zero_add]
    have c' : cartier p (Nat.zero_lt_of_lt hp) f = h' := by
      rw [e', cartier_add p (Nat.zero_lt_of_lt hp), cartier_X_mul_expand p hp, hg', zero_add]
    rw [← c, c']
  subst h'
  refine ⟨?_, rfl⟩
  exact add_right_cancel (by rw [← e, ← e'])

/-- **La projection associée est idempotente** : l'application `S(f) = X · expand_p(C(f))`
vérifie `S ∘ S = S`. C'est la projection sur le facteur `X · expand_p(R[X])` le long
du noyau de `C`. -/
theorem section_idempotent (p : ℕ) (hp : 1 < p) (f : R[X]) :
    X * expand R p (cartier p (Nat.zero_lt_of_lt hp) (X * expand R p (cartier p (Nat.zero_lt_of_lt hp) f))) =
      X * expand R p (cartier p (Nat.zero_lt_of_lt hp) f) := by
  rw [cartier_X_mul_expand p hp]

/-! ### Sur `F_p` : la descente s'itère -/

/-- **La descente itérée** : dans `F_p`, `C(X^(p^n) · g) = X^(p^(n-1)) · C(g)` pour
tout `n ≥ 1`. C'est l'identité de descente appliquée à `X^(p^(n-1))`, dont la
puissance `p`-ième est `X^(p^n)`. -/
theorem cartier_X_pow_pow_mul (p : ℕ) [Fact p.Prime] (hp : 1 < p) (n : ℕ) (hn : 1 ≤ n)
    (g : (ZMod p)[X]) :
    cartier p (Nat.zero_lt_of_lt hp) (X ^ (p ^ n) * g) =
      X ^ (p ^ (n - 1)) * cartier p (Nat.zero_lt_of_lt hp) g := by
  have hpow : p ^ (n - 1) * p = p ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [← hpow, pow_mul]
  exact cartier_pow_mul p hp (X ^ (p ^ (n - 1))) g

/-! ### Sur les polynômes de degré inférieur à `p` -/

/-- Si `deg f < p`, alors `C(f)` est le polynôme constant égal au coefficient de `X`
de `f` : le seul exposant congru à `1` modulo `p` que `f` puisse porter est `1`
lui-même. -/
theorem cartier_of_natDegree_lt (p : ℕ) (hp : 1 < p) (f : R[X]) (hdeg : f.natDegree < p) :
    cartier p (Nat.zero_lt_of_lt hp) f = C (f.coeff 1) := by
  ext k
  rw [coeff_cartier]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hmul : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
    have hlt : f.natDegree < p * k + 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    simp only [Polynomial.coeff_C, if_neg hk]

end CartierMillerSection
