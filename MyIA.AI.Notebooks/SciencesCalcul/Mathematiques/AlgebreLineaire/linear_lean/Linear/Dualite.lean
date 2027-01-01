/-
  Linear.Dualite — marche 3.F (chapitre 3 d'Axler)
  ============================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé (chemin dans `Linear/EspacesVectoriels.lean`). L'ordre suit la
  section 3.F « Duality » (pp. 105–114) : espace dual et application duale
  (3.110–3.120), annihilateur (3.121–3.127), noyau et image de l'application
  duale (3.128–3.130), matrice de l'application duale et égalité des rangs
  (3.132–3.133).

  Même discipline que les marches précédentes : les définitions d'Axler sont
  portées par Mathlib, énoncées ici sous leur numéro et déléguées —
  - espace dual (Axler 3.110) → `Module.Dual` ;
  - base duale (Axler 3.112, 3.116) → `Basis.dualBasis` ;
  - application duale (Axler 3.118) → `LinearMap.dualMap` ;
  - annihilateur (Axler 3.121) → `Submodule.dualAnnihilator` ;
  - matrice de l'application duale (Axler 3.132) → `LinearMap.toMatrix` ;
  - rang d'une matrice (Axler 3.133) → `Matrix.rank`, `Matrix.rank_transpose`.
-/
import Mathlib

namespace Linear

-- Les organes Mathlib cités dans ce fichier vivent sous `Submodule` (base,
-- annihilateur) et `Module` (`Dual`, `Basis`, `finrank`) : les ouvrir évite
-- de qualifier chaque énoncé et rend les docstrings ci-dessous lisibles
-- telles quelles. Les lemmes de dimension sur l'annihilateur vivent sous
-- `Subspace` et sont qualifiés explicitement là où ils servent.
open Submodule Module
open scoped Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂]

/-! ### 3.110 — Espace dual (Axler 3.110, 3.111)

L'espace dual `V*` est l'espace des applications linéaires de `V` dans `K` ;
Mathlib le porte comme `Module.Dual K V`, déjà muni de sa structure de
module. La marche énonce cette structure et sa dimension. -/

/-- **Axler 3.110** : l'espace dual `V*` est un espace vectoriel. Organe
Mathlib : l'instance de module portée par `Module.Dual`. -/
@[instance_reducible]
def espace_dual_est_module : Module K (Module.Dual K V) :=
  inferInstance

/-- **Axler 3.111** (dimension) : la dimension de l'espace dual égale celle
de `V`. Organe Mathlib : `Subspace.dual_finrank_eq`. -/
theorem dimension_espace_dual [FiniteDimensional K V] :
    finrank K (Module.Dual K V) = finrank K V :=
  Subspace.dual_finrank_eq

/-! ### 3.112, 3.114, 3.116 — Base duale

À une base `(v i)` de `V` correspond sa base duale `(v* i)` de `V*`, définie
par `v* i (v j) = δ i j` (Axler 3.112). Mathlib la porte par
`Basis.dualBasis` ; la marche énonce la biorthogonalité, la lecture des
coefficients et le fait que c'est bien une base. -/

variable {ι : Type*} [Finite ι] [DecidableEq ι] {b : Basis ι K V}

/-- **Axler 3.112** (biorthogonalité) : la `i`-ème fonctionnelle de la base
duale vaut `1` sur `v i` et `0` sur les autres vecteurs de la base. Organe
Mathlib : `Module.Basis.dualBasis_apply_self`. -/
theorem base_duale_biorthogonale (i j : ι) :
    b.dualBasis i (b j) = if j = i then 1 else 0 :=
  b.dualBasis_apply_self i j

/-- **Axler 3.116** : la base duale est une base de `V*`. Organe Mathlib :
`Module.Basis.dualBasis`. -/
noncomputable def base_duale_est_base : Basis ι K (Module.Dual K V) :=
  b.dualBasis

/-- **Axler 3.114** : la `i`-ème coordonnée d'une fonctionnelle `l` dans la
base duale est sa valeur en `v i`. Organe Mathlib : `Module.Basis.dualBasis_repr`. -/
theorem coefficients_base_duale (l : Module.Dual K V) (i : ι) :
    b.dualBasis.repr l i = l (b i) :=
  b.dualBasis_repr l i

/-- **Axler 3.115** : toute fonctionnelle est la combinaison linéaire de la
base duale pondérée par ses valeurs sur la base. Organe Mathlib :
`Basis.sum_repr` appliquée à la base duale, avec `Basis.dualBasis_repr`. -/
theorem developpement_base_duale [Fintype ι] (l : Module.Dual K V) :
    ∑ i, l (b i) • b.dualBasis i = l := by
  have h := b.dualBasis.sum_repr l
  simp only [Module.Basis.dualBasis_repr] at h
  exact h

/-! ### 3.118, 3.120 — Application duale

L'application duale `T*` de `T : V₁ → V₂` envoie `φ ∈ V₂*` sur `φ ∘ T ∈ V₁*`
(Axler 3.118). Mathlib la porte par `LinearMap.dualMap` ; la marche énonce
sa définition et ses propriétés algébriques (3.120). -/

variable (f : V₁ →ₗ[K] V₂)

/-- **Axler 3.118** : `T* φ` est la fonctionnelle `x ↦ φ (T x)`. Organe
Mathlib : `LinearMap.dualMap_apply`. -/
theorem application_duale_def (φ : Module.Dual K V₂) (x : V₁) :
    f.dualMap φ x = φ (f x) :=
  LinearMap.dualMap_apply f φ x

/-- **Axler 3.120** (addition) : la duale d'une somme est la somme des
duales. Preuve par évaluation sur `V₁`, avec `LinearMap.dualMap_apply`. -/
theorem duale_somme (g : V₁ →ₗ[K] V₂) :
    (f + g).dualMap = f.dualMap + g.dualMap := by
  ext φ x
  simp [LinearMap.dualMap_apply]

/-- **Axler 3.120** (scalaire) : la duale d'un produit scalaire est le
produit scalaire de la duale. Preuve par évaluation sur `V₁`, avec
`LinearMap.dualMap_apply`. -/
theorem duale_scalaire (c : K) :
    (c • f).dualMap = c • f.dualMap := by
  ext φ x
  simp [LinearMap.dualMap_apply]

/-- **Axler 3.120** (composition) : la duale d'une composition est la
composition des duales, dans l'ordre inverse. Organe Mathlib :
`LinearMap.dualMap_comp_dualMap`. -/
theorem duale_composition (g : V₂ →ₗ[K] V) :
    (g ∘ₗ f).dualMap = f.dualMap ∘ₗ g.dualMap :=
  (LinearMap.dualMap_comp_dualMap f g).symm

/-! ### 3.121–3.127 — Annihilateur

L'annihilateur d'un sous-espace `W` est l'ensemble des fonctionnelles
nulles sur `W` (Axler 3.121). Mathlib le porte par
`Submodule.dualAnnihilator` ; la marche énonce sa caractérisation, sa
dimension et les deux critères extrêmes (3.125–3.127). -/

variable {W : Submodule K V}

/-- **Axler 3.121** : une fonctionnelle appartient à l'annihilateur de `W`
si et seulement si elle est nulle sur `W`. Organe Mathlib :
`Submodule.mem_dualAnnihilator`. -/
theorem annihilateur_caracterisation (φ : Module.Dual K V) :
    φ ∈ W.dualAnnihilator ↔ ∀ w ∈ W, φ w = 0 :=
  Submodule.mem_dualAnnihilator φ

/-- **Axler 3.125** : la dimension de l'annihilateur complète celle de `W`
dans celle de `V`. Organe Mathlib :
`Subspace.finrank_add_finrank_dualAnnihilator_eq`. -/
theorem dimension_annihilateur [FiniteDimensional K V] :
    finrank K W.dualAnnihilator = finrank K V - finrank K W := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

/-- **Conséquence d'Axler 3.125 et 3.130, qui n'est pas un énoncé
numéroté du livre** : la dimension de l'image de `T`
plus celle de l'annihilateur de l'image de l'application duale égale la
dimension de `V₁` — l'annihilateur de `range T*` est pris dans `V**`,
dont la dimension égale celle de `V₁` par 3.111, ce qui évite toute
identification `V** ≅ V`. Combinaison de la formule de Grassmann
(`LinearMap.finrank_range_add_finrank_ker`), de 3.125 appliquée au noyau
et à `range T*`, de 3.130 (`image_duale`) et de
`Subspace.dual_finrank_eq`. Ce n'est pas l'énoncé de 3.126, qui porte
sur `ker T*`. -/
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

/-- **Axler 3.127** (premier critère) : l'annihilateur de `W` est nul si et
seulement si `W` est l'espace entier. Organe Mathlib :
`Submodule.dualAnnihilator_eq_bot_iff`. -/
theorem annihilateur_bot_iff :
    W.dualAnnihilator = ⊥ ↔ W = ⊤ :=
  Submodule.dualAnnihilator_eq_bot_iff

/-- **Axler 3.127** (second critère) : l'annihilateur de `W` est l'espace
dual entier si et seulement si `W` est nul. Organe Mathlib :
`Submodule.dualAnnihilator_eq_top_iff`. -/
theorem annihilateur_top_iff :
    W.dualAnnihilator = ⊤ ↔ W = ⊥ :=
  Submodule.dualAnnihilator_eq_top_iff

/-! ### 3.128, 3.129, 3.130 — Noyau et image de l'application duale

Le noyau de `T*` est l'annihilateur de l'image de `T` (3.128) ; `T` est
surjective si et seulement si `T*` est injective (3.129) ; l'image de `T*`
est l'annihilateur du noyau de `T` (3.130). -/

/-- **Axler 3.128** : le noyau de l'application duale est l'annihilateur de
l'image de `T`. Organe Mathlib : `LinearMap.ker_dualMap_eq_dualAnnihilator_range`. -/
theorem noyau_duale :
    LinearMap.ker f.dualMap = (LinearMap.range f).dualAnnihilator :=
  LinearMap.ker_dualMap_eq_dualAnnihilator_range f

/-- **Axler 3.129** : `T` est surjective si et seulement si son application
duale est injective. Organe Mathlib : `LinearMap.dualMap_injective_iff`. -/
theorem surjective_iff_duale_injective :
    Function.Surjective f ↔ Function.Injective f.dualMap :=
  LinearMap.dualMap_injective_iff.symm

/-- **Axler 3.130** : l'image de l'application duale est l'annihilateur du
noyau de `T`. Organe Mathlib : `LinearMap.range_dualMap_eq_dualAnnihilator_ker`. -/
theorem image_duale :
    LinearMap.range f.dualMap = (LinearMap.ker f).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker f

/-! ### 3.132, 3.133 — Matrice de l'application duale, rangs

Contre les bases duales, la matrice de `T*` est la transposée de celle de
`T` (3.132) ; les lignes de la transposée étant les colonnes de la matrice,
le rang colonne égale le rang ligne (3.133). -/

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
variable {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
variable {b₁ : Basis ι₁ K V₁} {b₂ : Basis ι₂ K V₂}

/-- **Axler 3.132** : la matrice de l'application duale, contre les bases
duales, est la transposée de la matrice de `T`. Preuve entrée par entrée,
avec `LinearMap.toMatrix_apply`, `Basis.dualBasis_repr`,
`LinearMap.dualMap_apply` et `Basis.dualBasis_apply`. -/
theorem matrice_duale_transpose :
    LinearMap.toMatrix b₂.dualBasis b₁.dualBasis f.dualMap
      = (LinearMap.toMatrix b₁ b₂ f)ᵀ := by
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.transpose_apply, Module.Basis.dualBasis_repr,
    LinearMap.dualMap_apply]

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n K}

/-- **Axler 3.133** : le rang de la transposée égale le rang de la matrice
— les lignes de la transposée sont les colonnes de la matrice, donc le
rang colonne égale le rang ligne. Organe Mathlib : `Matrix.rank_transpose`. -/
theorem rang_colonne_egal_rang_ligne : Aᵀ.rank = A.rank :=
  Matrix.rank_transpose A

end Linear
