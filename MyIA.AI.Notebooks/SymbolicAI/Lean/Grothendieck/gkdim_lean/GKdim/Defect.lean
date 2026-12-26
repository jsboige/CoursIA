import Mathlib

/-!
# Sou-modularité du défaut de capacité

Le **défaut de capacité** d'un sous-espace `W` d'une `K`-algèbre `R` relativement
à un sous-espace `S` contenant `1` mesure la dimension que le produit `S·W`
ajoute à `W` :

`defect(S, W) = dim(S·W) − dim(W)`

(la notation de l'issue #31928 est `defaut` ; les noms Lean suivent la
convention anglaise du lac, cf. `hilbert_poly1`, `growthAtMost`).

Ce module prouve que ce défaut est **sou-modulaire** : pour deux sous-espaces
`W₁`, `W₂` de `R`,

`defect(S, W₁ ⊓ W₂) + defect(S, W₁ ⊔ W₂) ≤ defect(S, W₁) + defect(S, W₂)`

La preuve est une application directe de la formule de dimension de Grassmann
`finrank(K, s ⊔ t) + finrank(K, s ⊓ t) = finrank(K, s) + finrank(K, t)`
utilisée deux fois — une fois sur `W₁`, `W₂`, une fois sur les produits
`S·W₁`, `S·W₂` — combinée à la monotonie des produits
(`S·(W₁ ⊓ W₂) ≤ S·W₁ ∩ S·W₂` et `S·(W₁ ⊔ W₂) ≤ S·W₁ + S·W₂`) et à l'arithmétique
sur `ℕ`. L'hypothèse `1 ∈ S` garantit `W ≤ S·W`, donc la nullité des découpages
naturels et la finitude de toutes les dimensions impliquées.

Résultat local du jalon #31928 (partie de #29869) : à date de pin `db584cd6`,
Mathlib ne contient aucune notion de dimension de Gelfand-Kirillov, et la
sou-modularité du rang matroïdal (`Matroid.eRk_submod`) ne s'applique pas
directement aux sous-espaces d'une algèbre graduée.
-/

namespace GKdim

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- La multiplication d'une `K`-algèbre, sous forme curryfiée de map
`K`-bilinéaire : `mulLinMap x y = x * y`. -/
noncomputable def mulLinMap : R →ₗ[K] R →ₗ[K] R where
  toFun := fun x =>
    { toFun := fun y => x * y
      map_add' := fun a b => mul_add x a b
      map_smul' := fun c a => Algebra.mul_smul_comm c x a }
  map_add' := fun x y => LinearMap.ext fun z => add_mul x y z
  map_smul' := fun c x => LinearMap.ext fun z => Algebra.smul_mul_assoc c x z

/-- L'évaluation de `mulLinMap` est la multiplication de `R`. -/
@[simp] theorem mulLinMap_apply (x y : R) : mulLinMap (K := K) x y = x * y := rfl

/-- Le **produit** de deux sous-modules `S` et `W` d'une `K`-algèbre `R` :
`S·W`, calculé comme `Submodule.map₂` de `mulLinMap`. -/
noncomputable def prod (S W : Submodule K R) : Submodule K R :=
  Submodule.map₂ mulLinMap S W

/-- Le **défaut de capacité** d'un sous-espace `W` relativement à `S`
(notation `defaut` de l'issue #31928) : `dim(S·W) − dim(W)`. -/
noncomputable def defect (S W : Submodule K R) : ℕ :=
  Module.finrank K (prod S W) - Module.finrank K W

/-- Si `1 ∈ S` alors `W ≤ S·W` : tout `w ∈ W` s'écrit `w = 1 * w`. -/
theorem le_prod_of_one_mem {S V : Submodule K R} (h1 : (1 : R) ∈ S) :
    V ≤ prod S V := by
  intro x hx
  have h : mulLinMap (1 : R) x ∈ prod S V :=
    Submodule.apply_mem_map₂ mulLinMap h1 hx
  rwa [mulLinMap_apply, one_mul] at h

/-- Monotonie du produit pour l'intersection : `S·(W₁ ⊓ W₂) ≤ S·W₁ ∩ S·W₂`. -/
theorem prod_inf_le {S W₁ W₂ : Submodule K R} :
    prod S (W₁ ⊓ W₂) ≤ prod S W₁ ⊓ prod S W₂ :=
  le_inf
    (Submodule.map₂_le.mpr fun _m hm _n hn =>
      Submodule.apply_mem_map₂ mulLinMap hm ((Submodule.mem_inf.mp hn).1))
    (Submodule.map₂_le.mpr fun _m hm _n hn =>
      Submodule.apply_mem_map₂ mulLinMap hm ((Submodule.mem_inf.mp hn).2))

/-- Monotonie du produit pour la somme : `S·(W₁ ⊔ W₂) ≤ S·W₁ + S·W₂`, par
linearité de la multiplication dans le second facteur. -/
theorem prod_sup_le {S W₁ W₂ : Submodule K R} :
    prod S (W₁ ⊔ W₂) ≤ prod S W₁ ⊔ prod S W₂ :=
  Submodule.map₂_le.mpr fun m hm n hn => by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hn
    have hkey : mulLinMap (K := K) m n = mulLinMap (K := K) m a + mulLinMap (K := K) m b := by
      rw [← hab]
      exact (mulLinMap (K := K) m).map_add a b
    rw [hkey]
    exact Submodule.mem_sup.mpr
      ⟨mulLinMap (K := K) m a, Submodule.apply_mem_map₂ mulLinMap hm ha,
       mulLinMap (K := K) m b, Submodule.apply_mem_map₂ mulLinMap hm hb, rfl⟩

/-- Finitude du produit : si `S` et `W` sont de dimension finie, `S·W` l'est
aussi — il est engendré par les produits d'une famille génératrice finie de `S`
et d'une famille génératrice finie de `W`. -/
instance finiteDimensional_prod {S W : Submodule K R}
    [FiniteDimensional K S] [FiniteDimensional K W] : FiniteDimensional K (prod S W) := by
  obtain ⟨s, hs⟩ := Submodule.FG.of_finite (N := S)
  obtain ⟨w, hw⟩ := Submodule.FG.of_finite (N := W)
  have h : prod S W =
      Submodule.span K
        (Set.image2 (fun m n => mulLinMap (K := K) m n) (↑s : Set R) (↑w : Set R)) := by
    simp only [prod, ← hs, ← hw, Submodule.map₂_span_span]
  rw [h]
  exact FiniteDimensional.span_of_finite K
    (Set.Finite.image2 (fun m n => mulLinMap (K := K) m n) s.finite_toSet w.finite_toSet)

/-- **Sou-modularité du défaut de capacité** (issue #31928, partie de #29869) :
pour deux sous-espaces `W₁`, `W₂` d'une `K`-algèbre `R` et un sous-espace `S`
contenant `1`,

`defect(S, W₁ ⊓ W₂) + defect(S, W₁ ⊔ W₂) ≤ defect(S, W₁) + defect(S, W₂)`.

La preuve applique deux fois la formule de dimension de Grassmann — sur `W₁`,
`W₂` puis sur les produits `S·W₁`, `S·W₂` — combinée à la monotonie des
produits et à l'arithmétique sur `ℕ` (`omega`). -/
theorem defect_inter_add_defect_union_le
    {S W₁ W₂ : Submodule K R}
    [FiniteDimensional K S] [FiniteDimensional K W₁] [FiniteDimensional K W₂]
    (h1 : (1 : R) ∈ S) :
    defect S (W₁ ⊓ W₂) + defect S (W₁ ⊔ W₂) ≤ defect S W₁ + defect S W₂ := by
  -- `Module.finrank` attend un TYPE (coercion `↥` depuis `Submodule`) : une
  -- ascription élaborerait `⊓`/`⊔` au mauvais niveau. Les implicites de
  -- `prod_inf_le`/`prod_sup_le` sont épinglés pour que `finrank_mono` infère
  -- sans metavariables (sinon `Algebra ?m ?m` bloqué).
  have ha := Submodule.finrank_mono
    (prod_inf_le (K := K) (R := R) (S := S) (W₁ := W₁) (W₂ := W₂))
  have hc := Submodule.finrank_mono
    (prod_sup_le (K := K) (R := R) (S := S) (W₁ := W₁) (W₂ := W₂))
  have g1 := Submodule.finrank_sup_add_finrank_inf_eq (prod S W₁) (prod S W₂)
  have g2 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hb1 := Submodule.finrank_mono (le_prod_of_one_mem (V := W₁) h1)
  have hb2 := Submodule.finrank_mono (le_prod_of_one_mem (V := W₂) h1)
  have hb12 := Submodule.finrank_mono (le_prod_of_one_mem (V := W₁ ⊓ W₂) h1)
  have hb12' := Submodule.finrank_mono (le_prod_of_one_mem (V := W₁ ⊔ W₂) h1)
  simp only [defect]
  omega

end GKdim