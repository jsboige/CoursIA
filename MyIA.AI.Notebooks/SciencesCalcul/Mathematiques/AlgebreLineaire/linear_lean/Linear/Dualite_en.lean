/-
  Linear.Dualite_en — walk 3.F (chapter 3 of Axler)
  ============================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer 2024,
  licence CC BY-NC 4.0, version of 30 October 2026. Archived copy in the
  shared repository (path in `Linear/EspacesVectoriels.lean`). The order
  follows section 3.F « Duality » (pp. 105–114): dual space and dual map
  (3.110–3.120), annihilator (3.121–3.127), kernel and image of the dual map
  (3.128–3.130), matrix of the dual map and rank equality (3.132–3.133).

  Same discipline as the previous walks: Axler's definitions are carried by
  Mathlib, stated here under their number and delegated —
  - dual space (Axler 3.110) → `Module.Dual` ;
  - dual basis (Axler 3.112, 3.116) → `Basis.dualBasis` ;
  - dual map (Axler 3.118) → `LinearMap.dualMap` ;
  - annihilator (Axler 3.121) → `Submodule.dualAnnihilator` ;
  - matrix of the dual map (Axler 3.132) → `LinearMap.toMatrix` ;
  - matrix rank (Axler 3.133) → `Matrix.rank`, `Matrix.rank_transpose`.
-/
import Mathlib

namespace Linear_en

-- The Mathlib organs cited in this file live under `Submodule` (basis,
-- annihilator) and `Module` (`Dual`, `Basis`, `finrank`): opening them avoids
-- qualifying each statement and keeps the docstrings below readable as they
-- are. The dimension lemmas on the annihilator live under `Subspace` and are
-- qualified explicitly where they serve.
open Submodule Module
open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂]

/-! ### 3.110 — Dual space (Axler 3.110, 3.111)

The dual space `V*` is the space of linear maps from `V` into `K` ; Mathlib
carries it as `Module.Dual K V`, already equipped with its module structure.
The walk states this structure and its dimension. -/

/-- **Axler 3.110**: the dual space `V*` is a vector space. Mathlib organ:
the module instance carried by `Module.Dual`. -/
@[instance_reducible]
def espace_dual_est_module : Module K (Module.Dual K V) :=
  inferInstance

/-- **Axler 3.111** (dimension): the dimension of the dual space equals that
of `V`. Mathlib organ: `Subspace.dual_finrank_eq`. -/
theorem dimension_espace_dual [FiniteDimensional K V] :
    finrank K (Module.Dual K V) = finrank K V :=
  Subspace.dual_finrank_eq

/-! ### 3.112, 3.114, 3.116 — Dual basis

To a basis `(v i)` of `V` corresponds its dual basis `(v* i)` of `V*`,
defined by `v* i (v j) = δ i j` (Axler 3.112). Mathlib carries it by
`Basis.dualBasis`; the walk states the biorthogonality, the reading of the
coefficients and the fact that it is indeed a basis. -/

variable {ι : Type*} [Finite ι] [DecidableEq ι] {b : Basis ι K V}

/-- **Axler 3.112** (biorthogonality): the `i`-th functional of the dual
basis is `1` on `v i` and `0` on the other vectors of the basis. Mathlib
organ: `Module.Basis.dualBasis_apply_self`. -/
theorem base_duale_biorthogonale (i j : ι) :
    b.dualBasis i (b j) = if j = i then 1 else 0 :=
  b.dualBasis_apply_self i j

/-- **Axler 3.116**: the dual basis is a basis of `V*`. Mathlib organ:
`Module.Basis.dualBasis`. -/
noncomputable def base_duale_est_base : Basis ι K (Module.Dual K V) :=
  b.dualBasis

/-- **Axler 3.114**: the `i`-th coordinate of a functional `l` in the dual
basis is its value at `v i`. Mathlib organ: `Module.Basis.dualBasis_repr`. -/
theorem coefficients_base_duale (l : Module.Dual K V) (i : ι) :
    b.dualBasis.repr l i = l (b i) :=
  b.dualBasis_repr l i

/-- **Axler 3.115**: every functional is the linear combination of the dual
basis weighted by its values on the basis. Mathlib organ:
`Basis.sum_repr` applied to the dual basis, with `Basis.dualBasis_repr`. -/
theorem developpement_base_duale [Fintype ι] (l : Module.Dual K V) :
    ∑ i, l (b i) • b.dualBasis i = l := by
  have h := b.dualBasis.sum_repr l
  simp only [Module.Basis.dualBasis_repr] at h
  exact h

/-! ### 3.118, 3.120 — Dual map

The dual map `T*` of `T : V₁ → V₂` sends `φ ∈ V₂*` to `φ ∘ T ∈ V₁*`
(Axler 3.118). Mathlib carries it by `LinearMap.dualMap`; the walk states
its definition and its algebraic properties (3.120). -/

variable (f : V₁ →ₗ[K] V₂)

/-- **Axler 3.118**: `T* φ` is the functional `x ↦ φ (T x)`. Mathlib
organ: `LinearMap.dualMap_apply`. -/
theorem application_duale_def (φ : Module.Dual K V₂) (x : V₁) :
    f.dualMap φ x = φ (f x) :=
  LinearMap.dualMap_apply f φ x

/-- **Axler 3.120** (addition): the dual of a sum is the sum of the duals.
Proof by evaluation on `V₁`, with `LinearMap.dualMap_apply`. -/
theorem duale_somme (g : V₁ →ₗ[K] V₂) :
    (f + g).dualMap = f.dualMap + g.dualMap := by
  ext φ x
  simp [LinearMap.dualMap_apply]

/-- **Axler 3.120** (scalar): the dual of a scalar multiple is the scalar
multiple of the dual. Proof by evaluation on `V₁`, with
`LinearMap.dualMap_apply`. -/
theorem duale_scalaire (c : K) :
    (c • f).dualMap = c • f.dualMap := by
  ext φ x
  simp [LinearMap.dualMap_apply]

/-- **Axler 3.120** (composition): the dual of a composition is the
composition of the duals, in reverse order. Mathlib organ:
`LinearMap.dualMap_comp_dualMap`. -/
theorem duale_composition (g : V₂ →ₗ[K] V) :
    (g ∘ₗ f).dualMap = f.dualMap ∘ₗ g.dualMap :=
  (LinearMap.dualMap_comp_dualMap f g).symm

/-! ### 3.121–3.127 — Annihilator

The annihilator of a subspace `W` is the set of functionals vanishing on
`W` (Axler 3.121). Mathlib carries it by `Submodule.dualAnnihilator`; the
walk states its characterization, its dimension and the two extreme
criteria (3.125–3.127). -/

variable {W : Submodule K V}

/-- **Axler 3.121**: a functional belongs to the annihilator of `W` if and
only if it vanishes on `W`. Mathlib organ:
`Submodule.mem_dualAnnihilator`. -/
theorem annihilateur_caracterisation (φ : Module.Dual K V) :
    φ ∈ W.dualAnnihilator ↔ ∀ w ∈ W, φ w = 0 :=
  Submodule.mem_dualAnnihilator φ

/-- **Axler 3.125**: the dimension of the annihilator completes that of `W`
into that of `V`. Mathlib organ:
`Subspace.finrank_add_finrank_dualAnnihilator_eq`. -/
theorem dimension_annihilateur [FiniteDimensional K V] :
    finrank K W.dualAnnihilator = finrank K V - finrank K W := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

/-- **Consequence of Axler 3.125 and 3.130 (not a numbered statement of
the book)**: the dimension of the image of `T` plus that of the
annihilator of the image of the dual map equals the dimension of `V₁` — the
annihilator of `range T*` is taken in `V**`, whose dimension equals that of
`V₁` by 3.111, which avoids any identification `V** ≅ V`. Combination of the
Grassmann formula (`LinearMap.finrank_range_add_finrank_ker`), of 3.125
applied to the kernel and to `range T*`, of 3.130 (`image_duale`) and of
`Subspace.dual_finrank_eq`. -/
theorem rang_plus_annihilateur_duale [FiniteDimensional K V₁] :
    finrank K (LinearMap.range f)
      + finrank K (LinearMap.range f.dualMap).dualAnnihilator = finrank K V₁ := by
  have h1 : finrank K (LinearMap.range f) + finrank K (LinearMap.ker f)
      = finrank K V₁ :=
    LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank K (LinearMap.ker f)
      + finrank K (LinearMap.ker f).dualAnnihilator = finrank K V₁ :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have h3 : LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator :=
    LinearMap.range_dualMap_eq_dualAnnihilator_ker f
  have h4 : finrank K (LinearMap.range f.dualMap)
      + finrank K (LinearMap.range f.dualMap).dualAnnihilator
      = finrank K (Module.Dual K V₁) :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f.dualMap)
  have h5 : finrank K (Module.Dual K V₁) = finrank K V₁ :=
    Subspace.dual_finrank_eq
  rw [h3]
  rw [h3] at h4
  omega

/-- **Axler 3.127** (first criterion): the annihilator of `W` is zero if and
only if `W` is the whole space. Mathlib organ:
`Submodule.dualAnnihilator_eq_bot_iff`. -/
theorem annihilateur_bot_iff :
    W.dualAnnihilator = ⊥ ↔ W = ⊤ :=
  Submodule.dualAnnihilator_eq_bot_iff

/-- **Axler 3.127** (second criterion): the annihilator of `W` is the whole
dual space if and only if `W` is zero. Mathlib organ:
`Submodule.dualAnnihilator_eq_top_iff`. -/
theorem annihilateur_top_iff :
    W.dualAnnihilator = ⊤ ↔ W = ⊥ :=
  Submodule.dualAnnihilator_eq_top_iff

/-! ### 3.128, 3.129, 3.130 — Kernel and image of the dual map

The kernel of `T*` is the annihilator of the image of `T` (3.128); `T` is
surjective if and only if `T*` is injective (3.129); the image of `T*` is
the annihilator of the kernel of `T` (3.130). -/

/-- **Axler 3.128**: the kernel of the dual map is the annihilator of the
image of `T`. Mathlib organ: `LinearMap.ker_dualMap_eq_dualAnnihilator_range`. -/
theorem noyau_duale :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator :=
  LinearMap.ker_dualMap_eq_dualAnnihilator_range f

/-- **Axler 3.129**: `T` is surjective if and only if its dual map is
injective. Mathlib organ: `LinearMap.dualMap_injective_iff`. -/
theorem surjective_iff_duale_injective :
    Function.Surjective f ↔ Function.Injective f.dualMap :=
  LinearMap.dualMap_injective_iff.symm

/-- **Axler 3.130**: the image of the dual map is the annihilator of the
kernel of `T`. Mathlib organ: `LinearMap.range_dualMap_eq_dualAnnihilator_ker`. -/
theorem image_duale :
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker f

/-! ### 3.132, 3.133 — Matrix of the dual map, ranks

Against the dual bases, the matrix of `T*` is the transpose of that of `T`
(3.132); the rows of the transpose being the columns of the matrix, the
column rank equals the row rank (3.133). -/

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
variable {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
variable {b₁ : Basis ι₁ K V₁} {b₂ : Basis ι₂ K V₂}

/-- **Axler 3.132**: the matrix of the dual map, against the dual bases, is
the transpose of the matrix of `T`. Entry-by-entry proof, with
`LinearMap.toMatrix_apply`, `Basis.dualBasis_repr`,
`LinearMap.dualMap_apply` and `Basis.dualBasis_apply`. -/
theorem matrice_duale_transpose :
    LinearMap.toMatrix b₂.dualBasis b₁.dualBasis f.dualMap
      = (LinearMap.toMatrix b₁ b₂ f)ᵀ := by
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.transpose_apply, Module.Basis.dualBasis_repr,
    LinearMap.dualMap_apply]

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n K}

/-- **Axler 3.133**: the rank of the transpose equals the rank of the matrix
— the rows of the transpose are the columns of the matrix, so the column
rank equals the row rank. Mathlib organ: `Matrix.rank_transpose`. -/
theorem rang_colonne_egal_rang_ligne : Aᵀ.rank = A.rank :=
  Matrix.rank_transpose A

end Linear_en
