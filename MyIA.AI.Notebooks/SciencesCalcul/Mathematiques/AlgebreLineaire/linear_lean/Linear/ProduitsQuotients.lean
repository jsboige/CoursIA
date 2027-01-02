/-
  Linear.ProduitsQuotients — marche 3.E (chapitre 3 d'Axler, section 3.E)
  ======================================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Pedagogie-Proves\2024 -
  Axler - Linear Algebra Done Right (Springer, 4e edition, CC BY-NC 4.0,
  version 30 oct 2026).pdf`. Chaque énoncé cite son numéro dans le livre ;
  la numérotation suit la 4e édition (elle diffère de la 3e).

  Périmètre de cette marche : 3.E (produits et quotients d'espaces
  vectoriels, 3.87-3.107). Les marches voisines livrées portent 3.A/3.B/3.D
  (`Linear.ApplicationsLineaires`), 3.C (`Linear.Matrices`) et 4.6
  (`Linear.Polynomes`). Reste pour des tranches suivantes : 3.F (dualité).

  Ce fichier distille l'ORDRE d'Axler, pas son texte : les définitions
  d'Axler sont portées par les organes natifs de Mathlib, que la marche
  déclare et cite, jamais redéfinies. Aucune ligne n'est recopiée des
  compagnons (rkirov/linear-algebra-done-right-lean, Apache-2.0 déclaré
  dans son README amont ; blanketism/Axler-Solutions, CC BY 4.0 déclarée
  dans son README amont), consultés seulement pour comparer les
  progressions.

  Correspondance Axler → Mathlib :
  - produit `V × W` (Axler 3.87) → le produit de types, muni de l'instance
    `Module K (V × W)` ;
  - `dim(V × W) = dim V + dim W` (Axler 3.92, cas m = 2) →
    `Module.finrank_prod` ;
  - somme directe (Axler 3.93/3.94, cas m = 2) → `Disjoint p q` ;
  - espace quotient `V / U` (Axler 3.99, 3.102, 3.103) → `V ⧸ p` pour
    `p : Submodule K V`, muni de l'instance `Module K (V ⧸ p)` ;
  - translaté `v + U` (Axler 3.95) → la classe `Submodule.Quotient.mk v` ;
  - application quotient `π` (Axler 3.104) → `Submodule.mkQ` ;
  - application induite `T̄` (Axler 3.106) → `Submodule.liftQ`.

  La dimension finie (3.92, 3.94, 3.105) suppose `[Module.Finite K V]` —
  la traduction de « finite-dimensional » retenue par la marche 1.

  Cette tranche est FR seule ; les jumeaux `_en` (convention #4980) sont
  une tranche suivante, comme pour les marches précédentes.
-/
import Mathlib

namespace Linear

-- Mêmes ouvertures que les marches précédentes : les organes cités vivent
-- sous `Submodule` (quotient, finrank) et `Module` (finrank).
open Submodule Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-! ### Produits d'espaces vectoriels (Axler 3.87-3.94)

Axler définit le produit `V₁ × ⋯ × Vₘ` par les opérations point par
point (3.87) et constate qu'il est un espace vectoriel (3.89). Dans
Mathlib, tout cela est porté par l'instance `Module K (V × W)` : la marche
l'énonce sous son numéro d'Axler et délègue. -/

/-- **Axler 3.89** (« product of vector spaces is a vector space ») : le
produit `V × W`, avec l'addition et la multiplication par scalaire point
par point de 3.87, est un espace vectoriel sur `K`. Organe Mathlib : la
structure `Module K (V × W)` héritée du produit de types. -/
example : Module K (V × W) := inferInstance

/-- **Axler 3.92** (« dimension of a product is the sum of dimensions »,
cas m = 2) : si `V` et `W` sont de dimension finie, le produit est de
dimension finie et `dim(V × W) = dim V + dim W`. Organe Mathlib :
`Module.finrank_prod`. -/
theorem dimension_produit [Module.Finite K V] [Module.Finite K W] :
    finrank K (V × W) = finrank K V + finrank K W :=
  Module.finrank_prod

/-- **Axler 3.94** (« a sum is a direct sum if and only if dimensions add
up », cas m = 2) : pour `p` et `q` sous-espaces d'un espace `V` de
dimension finie, `p + q` est une somme directe si et seulement si
`dim(p + q) = dim p + dim q`. En Mathlib, « somme directe » pour deux
sous-espaces est `Disjoint p q` (l'intersection est `{0}`).
Organe Mathlib : `Submodule.finrank_sup_add_finrank_inf_eq`. -/
theorem somme_directe_iff_dimensions_somment [Module.Finite K V]
    {p q : Submodule K V} :
    Disjoint p q ↔ finrank K ↥(p ⊔ q) = finrank K p + finrank K q := by
  constructor
  · intro h
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq p q
    rw [h.eq_bot, finrank_bot, add_zero] at h2
    exact h2
  · intro h
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq p q
    rw [h] at h2
    have h0 : finrank K ↥(p ⊓ q) = 0 := by omega
    exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp h0)

/-! ### Espaces quotients (Axler 3.95-3.105)

Axler définit `v + U` (3.95) puis l'espace quotient `V / U` comme
l'ensemble des translatés de `U` (3.99), avec les opérations de 3.102.
Dans Mathlib, `V ⧸ p` porte déjà ces opérations et l'instance de module :
la marche énonce les résultats sous leurs numéros d'Axler et délègue. -/

variable {p : Submodule K V}

/-- **Axler 3.101** (« two translates of a subspace are equal or disjoint
») : `v - w ∈ U` si et seulement si les translatés `v + U` et `w + U`
sont égaux. En Mathlib, le translaté `v + U` est la classe
`Submodule.Quotient.mk v`. Organe Mathlib : `Submodule.Quotient.eq`. -/
theorem translatés_égaux_sse_différence_dans (v w : V) :
    v - w ∈ p ↔ (Submodule.Quotient.mk v : V ⧸ p) = Submodule.Quotient.mk w := by
  rw [Submodule.Quotient.eq]

/-- **Axler 3.101** (deuxième alternative) : si `v - w ∉ U`, les translatés
`v + U` et `w + U` sont disjoints : aucun élément `x` n'appartient aux
deux. En effet `x - v ∈ U` et `x - w ∈ U` impliqueraient
`v - w = (x - w) - (x - v) ∈ U`. -/
theorem translatés_disjoints_si_différence_hors (v w : V) (h : v - w ∉ p) :
    ∀ x : V, x - v ∈ p → x - w ∉ p := by
  intro x hx hxw
  apply h
  have heq : v - w = (x - w) - (x - v) := by abel
  rw [heq]
  exact sub_mem hxw hx

/-- **Axler 3.103** (« quotient space is a vector space ») : l'espace
quotient `V / U`, avec les opérations définies en 3.102, est un espace
vectoriel sur `K`. Organe Mathlib : la structure `Module K (V ⧸ p)`
héritée du quotient de modules. -/
example : Module K (V ⧸ p) := inferInstance

/-- **Axler 3.105** (« dimension of quotient space ») : si `V` est de
dimension finie et `U` un sous-espace, alors
`dim(V / U) = dim V - dim U`. Organe Mathlib :
`Submodule.finrank_quotient_add_finrank` (rank-nullité pour le quotient). -/
theorem dimension_quotient [Module.Finite K V] :
    finrank K (V ⧸ p) = finrank K V - finrank K p := by
  have h := p.finrank_quotient_add_finrank
  omega

/-! ### L'application induite (Axler 3.106-3.107)

Chaque application linéaire `T` sur `V` induit une application `T̄` sur
`V / null T` (3.106), qui est injective et a la même image que `T`
(3.107). Dans Mathlib, l'application induite est `Submodule.liftQ` : la
marche la déclare sous le nom d'Axler et énonce 3.107 en quatre volets. -/

variable {W : Type*} [AddCommGroup W] [Module K W] (T : V →ₗ[K] W)

/-- **Axler 3.106** (notation `T̄`) : l'application induite sur
`V / null T`, définie par `T̄(v + null T) = T(v)`. Organe Mathlib :
`Submodule.liftQ T (le_refl _)` (le noyau est inclus dans lui-même). -/
noncomputable def application_induite : (V ⧸ LinearMap.ker T) →ₗ[K] W :=
  (LinearMap.ker T).liftQ T le_rfl

/-- **Axler 3.106** (définition) : `T̄(v + null T) = T v`. Organe
Mathlib : `Submodule.liftQ_apply`. -/
theorem application_induite_apply (v : V) :
    application_induite T (Submodule.Quotient.mk v) = T v :=
  (LinearMap.ker T).liftQ_apply T v

/-- Même énoncé avec la classe `Quotient.mk` (la forme que produit
`Quotient.inductionOn`) : la même égalité, par définition de
`Submodule.Quotient.mk`. -/
theorem application_induite_apply_mk (v : V) :
    application_induite T (Quotient.mk _ v : V ⧸ LinearMap.ker T) = T v :=
  application_induite_apply T v

/-- **Axler 3.107(a)** : `T̄ ∘ π = T`, où `π` est l'application quotient
(Axler 3.104, `Submodule.mkQ`). Organe Mathlib :
`Submodule.liftQ_apply` appliqué classe par classe. -/
theorem application_induite_comp_quotient_map :
    (application_induite T).comp (Submodule.mkQ (LinearMap.ker T)) = T :=
  (LinearMap.ker T).liftQ_mkQ T le_rfl

/-- **Axler 3.107(b)** : `T̄` est injective. -/
theorem application_induite_injective : Function.Injective (application_induite T) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | h v =>
    induction y using Quotient.inductionOn with
    | h w =>
      simp only [application_induite_apply_mk] at hxy
      have hvw : T (v - w) = 0 := by rw [map_sub, hxy, sub_self]
      exact (Submodule.Quotient.eq (LinearMap.ker T)).mpr hvw

/-- **Axler 3.107(c)** : `range T̄ = range T`. -/
theorem range_application_induite :
    LinearMap.range (application_induite T) = LinearMap.range T := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h v => exact ⟨v, (application_induite_apply T v).symm⟩
  · rintro y ⟨v, rfl⟩
    exact ⟨Submodule.Quotient.mk v, application_induite_apply T v⟩

/-- **Axler 3.107(d)** : `V / null T` et `range T` sont isomorphes, via
`T̄` vue comme une bijection sur son image. Organe Mathlib :
`LinearEquiv.ofBijective` appliqué à `application_induite T` restreinte
à `range T`. -/
noncomputable def quotient_ker_equiv_range :
    (V ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T := by
  have hmem : ∀ x, application_induite T x ∈ LinearMap.range T := by
    intro x
    induction x using Quotient.inductionOn with
    | h v => exact ⟨v, (application_induite_apply T v).symm⟩
  apply LinearEquiv.ofBijective ((application_induite T).codRestrict _ hmem)
  constructor
  · intro x y hxy
    have h2 : application_induite T x = application_induite T y :=
      congrArg Subtype.val hxy
    exact application_induite_injective T h2
  · intro y
    obtain ⟨v, hv⟩ := y.2
    exact ⟨Submodule.Quotient.mk v, by
      apply Subtype.ext
      show application_induite T (Submodule.Quotient.mk v) = ↑y
      rw [application_induite_apply]
      exact hv⟩

end Linear
