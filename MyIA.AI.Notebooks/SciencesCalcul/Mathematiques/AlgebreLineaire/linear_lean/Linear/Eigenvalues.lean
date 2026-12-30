/-
  Linear.Eigenvalues — marche 5 (chapitre 5 d'Axler)
  ====================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé ; voir le README du lake pour le chemin et la provenance.

  Cette marche suit le début du chapitre 5 : opérateurs et sous-espaces
  invariants (5.1–5.2), valeurs propres et vecteurs propres (5.5–5.8),
  indépendance des vecteurs propres (5.11), borne sur le nombre de valeurs
  propres (5.12), puis existence d'une valeur propre sur `ℂ` (5.19).
  Mathlib porte déjà l'API native (`Module.End.HasEigenvalue`,
  `Module.End.HasEigenvector`, `Module.End.eigenspace`) ; ce module y
  délègue les résultats et n'ajoute que la forme d'Axler et les
  énoncés de comptage. Les polynômes appliqués à un opérateur (5.15–5.18)
  et le polynôme minimal (5.21–5.27) sont des marches suivantes.
-/
import Mathlib

namespace Linear

noncomputable section

open Module.End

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

end
end Linear
