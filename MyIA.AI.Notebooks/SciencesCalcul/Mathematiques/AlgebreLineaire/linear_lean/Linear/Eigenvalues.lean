/-
  Linear.Eigenvalues — marche 5 (chapitre 5 d'Axler)
  ====================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé ; voir le README du lake pour le chemin et la provenance.

  Cette marche suit le début du chapitre 5 : opérateurs et sous-espaces
  invariants (5.1–5.2), valeurs propres et vecteurs propres (5.5–5.8),
  indépendance des vecteurs propres (5.11), borne sur le nombre de valeurs
  propres (5.12), puis existence d'une valeur propre sur `ℂ` (5.19),
  polynômes appliqués à un opérateur (5.15–5.18) et polynôme minimal
  (5.22, 5.27). Mathlib porte déjà l'API native
  (`Module.End.HasEigenvalue`, `Module.End.HasEigenvector`,
  `Module.End.eigenspace`) ; ce module y délègue les résultats et n'ajoute
  que la forme d'Axler et les énoncés de comptage.
-/
import Mathlib

namespace Linear

noncomputable section

open Module.End Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- **Axler 5.1** : un opérateur est une application linéaire de `V` dans
-- `V`, c'est-à-dire un élément de `Module.End K V = (V →ₗ[K] V)`:

/-- **Axler 5.2** : si un sous-module `p` est invariant sous `f`
(`f` envoie `p` dans `p`), alors `f` restreint à `p` est un opérateur de
`p` dans `p`. Délégation à `LinearMap.restrict`. -/
theorem operateur_restriction (f : Module.End K V) (p : Submodule K V)
    (hinv : ∀ x ∈ p, f x ∈ p) : ∃ g : p →ₗ[K] p, ∀ x : p, (g x : V) = f x.1 :=
  ⟨LinearMap.restrict f hinv, fun x => rfl⟩

/-- **Axler 5.5** : `μ` est une valeur propre de `f` s'il existe un vecteur
non nul `v` avec `f v = μ • v`. Forme d'Axler de
`Module.End.HasEigenvalue`, via `Module.End.hasEigenvalue_iff` et
`Module.End.mem_eigenspace_iff`. -/
theorem valeur_propre_iff (f : Module.End K V) (μ : K) :
    f.HasEigenvalue μ ↔ ∃ v : V, v ≠ 0 ∧ f v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hasEigenvalue_iff.mp h)
    exact ⟨v, hne, mem_eigenspace_iff.mp hv⟩
  · rintro ⟨v, hne, hv⟩
    exact hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨v, mem_eigenspace_iff.mpr hv, hne⟩)

/-- **Axler 5.8** : `v` est un vecteur propre de `f` pour la valeur propre
`μ` s'il appartient à l'espace propre `f.eigenspace μ` et est non nul.
Délégation à `Module.End.hasEigenvector_iff`. -/
theorem vecteur_propre_iff (f : Module.End K V) (μ : K) (v : V) :
    f.HasEigenvector μ v ↔ v ∈ f.eigenspace μ ∧ v ≠ 0 :=
  hasEigenvector_iff

/-- **Axler 5.11** : des vecteurs propres associés à des valeurs propres
distinctes sont linéairement indépendants. Délégation à
`Module.End.eigenvectors_linearIndependent'`. -/
theorem vecteurs_propres_distincts_libres {ι : Type*} [IsDomain K] [Module.IsTorsionFree K V]
    (f : Module.End K V) (μ : ι → K) (hμ : Function.Injective μ) (v : ι → V)
    (h_eigenvec : ∀ i, f.HasEigenvector (μ i) (v i)) : LinearIndependent K v :=
  eigenvectors_linearIndependent' f μ hμ v h_eigenvec

/-- **Axler 5.12** : dans un espace de dimension finie, le nombre de valeurs
propres de `f` est borné par la dimension de `V`. Pour toute famille finie
`s` de valeurs propres, on choisit un vecteur propre pour chacune, on
applique 5.11 et la borne de dimension sur les familles libres. -/
theorem nombre_valeurs_propres_le_dimension [FiniteDimensional K V]
    (f : Module.End K V) (s : Finset K) (hs : ∀ μ ∈ s, f.HasEigenvalue μ) :
    s.card ≤ Module.finrank K V := by
  classical
  choose v hv using fun μ (hμ : μ ∈ s) => valeur_propre_iff f μ |>.mp (hs μ hμ)
  have hli : LinearIndependent K (fun i : s => v i.1 i.2) :=
    eigenvectors_linearIndependent' f (fun i : s => i.1) Subtype.coe_injective
      (fun i : s => v i.1 i.2) (fun i => vecteur_propre_iff f i.1 (v i.1 i.2) |>.mpr
        ⟨mem_eigenspace_iff.mpr (hv i.1 i.2).2, (hv i.1 i.2).1⟩)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Module.finrank K V := hli.fintype_card_le_finrank

/-- **Axler 5.19** : tout opérateur sur un espace vectoriel complexe de
dimension finie et non trivial possède une valeur propre. Délégation à
`Module.End.exists_eigenvalue` (Mathlib cite 5.19 d'Axler). -/
theorem valeur_propre_existe [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : Module.End ℂ V) : ∃ μ : ℂ, f.HasEigenvalue μ :=
  Module.End.exists_eigenvalue f

/-! ### 5.15–5.22 — polynômes appliqués à un opérateur, polynôme minimal

Pour un polynôme `p`, on écrit `p(f)` pour `Polynomial.aeval f p`. Les
propriétés multiplicatives et additives de 5.17 sont celles d'un
homomorphisme d'algèbres. Le polynôme minimal est le polynôme minimal de
Mathlib (`minpoly K f`) : monique, annulant `f`, divisant tout polynôme
annulant `f`, de degré borné par la dimension. -/

-- **Axler 5.14** : appliquer un polynôme `p` à un opérateur `f` donne un
-- opérateur, via `Polynomial.aeval f p` :

/-- **Axler 5.17, produit** : `(p * q)(f) = p(f) * q(f)`. -/
theorem aeval_mul_polynome (f : Module.End K V) (p q : K[X]) :
    Polynomial.aeval f (p * q) = Polynomial.aeval f p * Polynomial.aeval f q :=
  map_mul _ _ _

/-- **Somme** : `(p + q)(f) = p(f) + q(f)`. 5.17 ne parle que du produit. -/
theorem aeval_add_polynome (f : Module.End K V) (p q : K[X]) :
    Polynomial.aeval f (p + q) = Polynomial.aeval f p + Polynomial.aeval f q :=
  map_add _ _ _

/-- **Axler 5.17(b), cas `q = X`** : `p(f)` commute avec `f`, car
`f = X(f)` et les produits de polynômes commutent. -/
theorem aeval_commute (f : Module.End K V) (p : K[X]) :
    Polynomial.aeval f p * f = f * Polynomial.aeval f p := by
  have hX : Polynomial.aeval f (X : K[X]) = f := Polynomial.aeval_X f
  calc Polynomial.aeval f p * f
      = Polynomial.aeval f p * Polynomial.aeval f X := by rw [hX]
    _ = Polynomial.aeval f (p * X) := (map_mul _ _ _).symm
    _ = Polynomial.aeval f (X * p) := by rw [mul_comm]
    _ = Polynomial.aeval f X * Polynomial.aeval f p := map_mul _ _ _
    _ = f * Polynomial.aeval f p := by rw [hX]

/-- **Axler 5.18, noyau** : le noyau de `p(f)` est invariant sous `f`. -/
theorem noyau_aeval_invariant (f : Module.End K V) (p : K[X])
    {v : V} (hv : Polynomial.aeval f p v = 0) : Polynomial.aeval f p (f v) = 0 := by
  have h := congrFun (congrArg DFunLike.coe (aeval_commute f p)) v
  simp only [Module.End.mul_apply] at h
  rw [hv, map_zero] at h
  exact h

/-- **Axler 5.18, image** : l'image de `p(f)` est invariante sous `f` : si
`w = p(f) v`, alors `f w = p(f) (f v)` est encore dans l'image. -/
theorem image_aeval_invariant (f : Module.End K V) (p : K[X]) {v : V} :
    ∃ u : V, Polynomial.aeval f p u = f (Polynomial.aeval f p v) :=
  ⟨f v, by
    have h := congrFun (congrArg DFunLike.coe (aeval_commute f p)) v
    simp only [Module.End.mul_apply] at h
    exact h⟩

/-- **Axler 5.22, annulation** : le polynôme minimal de `f` annule `f`. -/
theorem polynome_minimal_annule [FiniteDimensional K V] (f : Module.End K V) :
    Polynomial.aeval f (minpoly K f) = 0 :=
  minpoly.aeval K f

/-- **Axler 5.22, monicité** : le polynôme minimal de `f` est monique. -/
theorem polynome_minimal_monic [FiniteDimensional K V] (f : Module.End K V) :
    (minpoly K f).Monic :=
  minpoly.monic (A := K) (LinearMap.isIntegral f)

/-- **Axler 5.22, divisibilité universelle** : le polynôme minimal de `f`
divise tout polynôme qui annule `f`. -/
theorem polynome_minimal_dvd [FiniteDimensional K V] (f : Module.End K V)
    {q : K[X]} (hq : Polynomial.aeval f q = 0) : minpoly K f ∣ q :=
  minpoly.dvd K f hq

/-- **Axler 5.22, unicité** : le polynôme minimal de `f` est l'unique
polynôme monique de degré minimal annulant `f`. Délégation à
`minpoly.unique_of_degree_le_degree_minpoly`. -/
theorem polynome_minimal_unique [FiniteDimensional K V] (f : Module.End K V)
    {q : K[X]} (hqmonic : q.Monic) (hq : Polynomial.aeval f q = 0)
    (hdeg : q.degree ≤ (minpoly K f).degree) : q = minpoly K f :=
  minpoly.unique_of_degree_le_degree_minpoly K f hqmonic hq hdeg

/-- **Axler 5.22, degré** : le degré du polynôme minimal de `f` est borné
par la dimension de `V`. Le polynôme minimal divise le polynôme
caractéristique (`LinearMap.minpoly_dvd_charpoly`), dont le degré est la
dimension (`LinearMap.charpoly_natDegree`). -/
theorem polynome_minimal_natDegree_le [FiniteDimensional K V] (f : Module.End K V) :
    (minpoly K f).natDegree ≤ Module.finrank K V :=
  calc (minpoly K f).natDegree
      ≤ f.charpoly.natDegree :=
        Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly f)
          (LinearMap.charpoly_monic f).ne_zero
    _ = Module.finrank K V := LinearMap.charpoly_natDegree f

/-- **Axler 5.27** : les valeurs propres de `f` sont exactement les zéros
de son polynôme minimal. Délégation à
`Module.End.hasEigenvalue_iff_isRoot`. -/
theorem valeur_propre_iff_zero_polynome_minimal [FiniteDimensional K V]
    (f : Module.End K V) (μ : K) :
    f.HasEigenvalue μ ↔ (minpoly K f).IsRoot μ :=
  Module.End.hasEigenvalue_iff_isRoot

end
end Linear
