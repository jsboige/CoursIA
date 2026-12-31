/-
  Linear.OperateursProduitScalaire — chapitre 7 d'Axler
  ======================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé ; voir le README du lake pour le chemin et la provenance.

  Ce module couvre le chapitre 7 : adjoints (7.1, 7.4, 7.5, 7.6, 7.9),
  opérateurs auto-adjoints (7.10, 7.12, 7.14, 7.16), opérateurs normaux
  (7.18, 7.20, 7.21, 7.22) et un exemple normal non auto-adjoint (7.19),
  parties réelle et imaginaire (7.23), expressions quadratiques (7.26),
  polynôme minimal d'un opérateur auto-adjoint (7.27), théorème spectral
  (7.29) et son exemple sur `ℝ³` (7.30), théorème spectral complexe,
  direction (c) ⇒ (a) (7.31), base orthonormée de vecteurs propres de
  l'opérateur de 7.19 sur `ℂ²` (7.33), opérateurs positifs (7.34 ;
  7.38, sens (a) ⇒ (b) et (f) ⇒ (a) ; 7.43), isométries et opérateurs
  unitaires (7.44, 7.49, 7.51, 7.53), valeurs singulières (7.64 (b),
  7.65, 7.68 (a), 7.69 sens direct, paire de Schmidt de l'exercice 7E.2)
  et décomposition en valeurs singulières (7.70), puis les normes
  d'opérateurs (7.86), les exercices 7F.1 et 7F.5, et 7.82–7.85
  (norme = racine de la plus grande valeur propre de `T* ∘ₗ T`).
  Restent à écrire : l'autre direction de 7.31 (un opérateur normal sur
  `ℂ` est diagonalisable dans une base orthonormée, par le théorème de
  Schur 6.38).

  Les espaces sont de dimension finie : Mathlib y fournit l'adjoint d'une
  application linéaire (`LinearMap.adjoint`, `≃ₗ⋆`) et l'algèbre de star
  induite sur les endomorphismes (`LinearMap.star_eq_adjoint`). Chaque
  énoncé est donc délégué à ces organes ; ce module n'ajoute que la forme
  d'Axler — produit scalaire linéaire dans la première place, via le pont
  `produitScalaire` de la marche 6 (`star (inner 𝕜 v w)`). Tranche FR seule ;
  le jumeau `_en` est une tranche ultérieure (convention #4980).
-/
import Linear.ProduitScalaire

namespace Linear

noncomputable section

open scoped Matrix

section Adjoint

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- **Axler 7.1** — équation définissant l'adjoint, dans la convention
d'Axler (linéaire dans la première place) : `⟨Ax, y⟩ = ⟨x, A† y⟩`.
Délégation à `LinearMap.adjoint_inner_right` par le pont `produitScalaire`. -/
theorem adjoint_def (A : E →ₗ[𝕜] F) (x : E) (y : F) :
    produitScalaire (𝕜 := 𝕜) (A x) y
      = produitScalaire (𝕜 := 𝕜) x (LinearMap.adjoint A y) := by
  show star (inner 𝕜 (A x) y) = star (inner 𝕜 x (LinearMap.adjoint A y))
  rw [LinearMap.adjoint_inner_right]

/-- **Axler 7.5(a)** — l'adjoint d'une somme est la somme des adjoints.
L'équivalence `LinearMap.adjoint` est additive (`map_add`). -/
theorem adjoint_add (A B : E →ₗ[𝕜] F) :
    LinearMap.adjoint (A + B) = LinearMap.adjoint A + LinearMap.adjoint B :=
  map_add _ _ _

/-- **Axler 7.5(b)** — l'adjoint d'un multiple scalaire est le multiple
scalaire conjugué : `adjoint (c • A) = conj c • adjoint A`. L'équivalence
est semi-linéaire en `starRingEnd 𝕜` (`map_smulₛₗ`). -/
theorem adjoint_smul (c : 𝕜) (A : E →ₗ[𝕜] F) :
    LinearMap.adjoint (c • A) = starRingEnd 𝕜 c • LinearMap.adjoint A :=
  map_smulₛₗ _ _ _

/-- **Axler 7.5(c)** — l'adjoint est involutif. Délégation à
`LinearMap.adjoint_adjoint`. -/
theorem adjoint_adjoint (A : E →ₗ[𝕜] F) : LinearMap.adjoint (LinearMap.adjoint A) = A :=
  LinearMap.adjoint_adjoint A

/-- **Axler 7.5(d)** — l'adjoint d'une composée est la composée des adjoints,
dans l'ordre inverse. Délégation à `LinearMap.adjoint_comp`. -/
theorem adjoint_comp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) :
    LinearMap.adjoint (A ∘ₗ B) = LinearMap.adjoint B ∘ₗ LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

/-- **Axler 7.5(e)** — l'adjoint de l'application identité est l'identité.
Délégation à `LinearMap.adjoint_id`. -/
theorem adjoint_id : LinearMap.adjoint (LinearMap.id : E →ₗ[𝕜] E)
    = (LinearMap.id : E →ₗ[𝕜] E) :=
  LinearMap.adjoint_id

/-- **Axler 7.5(f)** — si `A` est inversible (avec `B` pour inverse bilatère),
alors `adjoint A` est inversible, d'inverse `adjoint B`. Par 7.5(d) et
7.5(e) appliqués à `A ∘ₗ B = id` et `B ∘ₗ A = id`. -/
theorem adjoint_inv {A B : E →ₗ[𝕜] E} (hAB : A ∘ₗ B = LinearMap.id)
    (hBA : B ∘ₗ A = LinearMap.id) :
    LinearMap.adjoint B ∘ₗ LinearMap.adjoint A = LinearMap.id ∧
      LinearMap.adjoint A ∘ₗ LinearMap.adjoint B = LinearMap.id := by
  constructor
  · rw [← LinearMap.adjoint_comp, hAB, LinearMap.adjoint_id]
  · rw [← LinearMap.adjoint_comp, hBA, LinearMap.adjoint_id]

/-- **Axler 7.6(a)** — le noyau de l'adjoint est l'orthogonal de l'image.
Délégation à `LinearMap.orthogonal_range`. -/
theorem null_adjoint_eq_orth_range (A : E →ₗ[𝕜] F) :
    (LinearMap.adjoint A).ker = A.rangeᗮ :=
  (LinearMap.orthogonal_range A).symm

/-- Orthogonalité double en dimension finie : `Kᗮᗮ = K`, via la clôture
topologique (`Submodule.orthogonal_orthogonal_eq_closure`) et le fait qu'un
sous-module de dimension finie est fermé. -/
theorem orth_orth_eq (K : Submodule 𝕜 E) : Kᗮᗮ = K := by
  have := FiniteDimensional.complete 𝕜 E
  rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.topologicalClosure_eq_self]

/-- **Axler 7.6(b)** — l'image est l'orthogonal du noyau de l'adjoint,
par orthogonalité double en dimension finie. -/
theorem range_eq_orth_null_adjoint (A : E →ₗ[𝕜] F) :
    A.range = (LinearMap.adjoint A).kerᗮ := by
  rw [← LinearMap.orthogonal_range A, orth_orth_eq]

/-- **Axler 7.6(c)** — le noyau est l'orthogonal de l'image de l'adjoint.
Délégation à `LinearMap.orthogonal_ker` et orthogonalité double. -/
theorem null_eq_orth_range_adjoint (A : E →ₗ[𝕜] F) :
    A.ker = (LinearMap.adjoint A).rangeᗮ := by
  rw [← LinearMap.orthogonal_ker A, orth_orth_eq]

/-- **Axler 7.6(d)** — l'image de l'adjoint est l'orthogonal du noyau.
Délégation à `LinearMap.orthogonal_ker`. -/
theorem range_adjoint_eq_orth_null (A : E →ₗ[𝕜] F) :
    (LinearMap.adjoint A).range = A.kerᗮ :=
  (LinearMap.orthogonal_ker A).symm

/-- **Axler 7.9** — la matrice de l'adjoint, relativement à des bases
orthonormées, est la transposée conjuguée de la matrice de l'application.
Délégation à `LinearMap.toMatrix_adjoint`. -/
theorem toMatrix_adjoint {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (b₁ : OrthonormalBasis ι₁ 𝕜 E)
    (b₂ : OrthonormalBasis ι₂ 𝕜 F) (A : E →ₗ[𝕜] F) :
    LinearMap.toMatrix b₂.toBasis b₁.toBasis (LinearMap.adjoint A)
      = (LinearMap.toMatrix b₁.toBasis b₂.toBasis A)ᴴ :=
  LinearMap.toMatrix_adjoint b₁ b₂ A

end Adjoint

section AutoAdjoint

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Axler 7.10** — un opérateur est auto-adjoint si son adjoint est lui-même,
c'est-à-dire `IsSelfAdjoint T` dans Mathlib. -/
def auto_adjoint (T : E →ₗ[𝕜] E) : Prop := IsSelfAdjoint T

/-- Critère 7.10 — `T` est auto-adjoint si et seulement si son adjoint est
lui-même. Délégation à `LinearMap.isSelfAdjoint_iff'`. -/
theorem auto_adjoint_iff_adjoint (T : E →ₗ[𝕜] E) :
    auto_adjoint T ↔ LinearMap.adjoint T = T :=
  LinearMap.isSelfAdjoint_iff'

/-- Critère 7.10 — `T` est auto-adjoint si et seulement si
`⟨Tx, y⟩ = ⟨x, Ty⟩` pour tous `x, y` (convention d'Axler). Délégation à
`LinearMap.eq_adjoint_iff` par le pont `produitScalaire`. -/
theorem auto_adjoint_iff_inner (T : E →ₗ[𝕜] E) :
    auto_adjoint T ↔ ∀ x y, produitScalaire (𝕜 := 𝕜) (T x) y
      = produitScalaire (𝕜 := 𝕜) x (T y) := by
  rw [auto_adjoint_iff_adjoint, eq_comm]
  constructor
  · intro h x y
    show star (inner 𝕜 (T x) y) = star (inner 𝕜 x (T y))
    have := (LinearMap.eq_adjoint_iff T T).mp h x y
    rw [this]
  · intro h
    apply (LinearMap.eq_adjoint_iff T T).mpr
    intro x y
    have hxy := h x y
    show inner 𝕜 (T x) y = inner 𝕜 x (T y)
    exact star_injective hxy

/-- Équivalence avec la symétrie de Mathlib (`LinearMap.IsSymmetric`). -/
theorem auto_adjoint_iff_isSymmetric (T : E →ₗ[𝕜] E) :
    auto_adjoint T ↔ LinearMap.IsSymmetric T :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint T).symm

/-- **Axler 7.12** — les valeurs propres d'un opérateur auto-adjoint sont
réelles, c'est-à-dire fixes par la conjugaison. Délégation à
`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`. -/
theorem valeur_propre_auto_adjoint (T : E →ₗ[𝕜] E) (hT : auto_adjoint T) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue T μ) : star μ = μ := by
  have h := ((auto_adjoint_iff_isSymmetric T).mp hT).conj_eigenvalue_eq_self hμ
  simp only [starRingEnd_apply] at h
  exact h

/-- **Axler 7.14** (sur `ℂ`) — `T` est auto-adjoint si et seulement si
`⟨Tx, x⟩` est réel pour tout `x`. Délégation à
`LinearMap.isSymmetric_iff_inner_map_self_real`. -/
theorem auto_adjoint_iff_inner_map_self_real {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    auto_adjoint T ↔ ∀ v, star (inner ℂ (T v) v) = inner ℂ (T v) v :=
  (auto_adjoint_iff_isSymmetric T).trans (LinearMap.isSymmetric_iff_inner_map_self_real T)

/-- **Axler 7.16** — un opérateur auto-adjoint dont `⟨Tx, x⟩ = 0` pour tout
`x` est nul. Délégation à `LinearMap.IsSymmetric.inner_map_self_eq_zero`. -/
theorem auto_adjoint_inner_map_self_eq_zero (T : E →ₗ[𝕜] E) (hT : auto_adjoint T) :
    (∀ x, inner 𝕜 (T x) x = 0) → T = 0 :=
  ((auto_adjoint_iff_isSymmetric T).mp hT).inner_map_self_eq_zero.mp

end AutoAdjoint

section Normal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Axler 7.18** — un opérateur est normal s'il commute avec son adjoint,
c'est-à-dire `IsStarNormal T` (l'étoile des endomorphismes est l'adjoint,
`LinearMap.star_eq_adjoint`). -/
def normal (T : E →ₗ[𝕜] E) : Prop := IsStarNormal T

/-- Critère de commutation — `T` est normal si et seulement si
`T * T† = T† * T`. Délégation à `isStarNormal_iff` et
`LinearMap.star_eq_adjoint`. -/
theorem normal_iff_commute (T : E →ₗ[𝕜] E) :
    normal T ↔ T * LinearMap.adjoint T = LinearMap.adjoint T * T := by
  rw [normal, isStarNormal_iff, LinearMap.star_eq_adjoint]
  constructor
  · intro h; exact h.symm
  · intro h; exact h.symm

/-- **Axler 7.20** — `T` est normal si et seulement si `‖Tx‖ = ‖T† x‖`
pour tout `x`. Sens direct : la commutation donne
`⟪Tx, Tx⟫ = ⟪x, T†(Tx)⟫ = ⟪x, T(T† x)⟫ = ⟪T† x, T† x⟫`. Réciproque :
`T† ∘ₗ T - T ∘ₗ T†` est auto-adjoint et son produit scalaire diagonal
s'annule, donc il est nul par 7.16. -/
theorem normal_iff_norm (T : E →ₗ[𝕜] E) :
    normal T ↔ ∀ x, ‖T x‖ = ‖LinearMap.adjoint T x‖ := by
  constructor
  · intro hT x
    have hcomm : T * LinearMap.adjoint T = LinearMap.adjoint T * T :=
      (normal_iff_commute T).mp hT
    have hxy : LinearMap.adjoint T (T x) = T (LinearMap.adjoint T x) := by
      have h := DFunLike.congr_fun hcomm x
      simpa [Module.End.mul_apply] using h.symm
    have hinner : inner 𝕜 (T x) (T x)
        = inner 𝕜 (LinearMap.adjoint T x) (LinearMap.adjoint T x) := by
      rw [← LinearMap.adjoint_inner_right T x (T x), hxy,
        ← LinearMap.adjoint_inner_right (LinearMap.adjoint T) x (LinearMap.adjoint T x),
        LinearMap.adjoint_adjoint]
    have hsq : (‖T x‖ : 𝕜) ^ 2 = (‖LinearMap.adjoint T x‖ : 𝕜) ^ 2 := by
      rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (T x),
        ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (LinearMap.adjoint T x), hinner]
    have hreal : ‖T x‖ ^ 2 = ‖LinearMap.adjoint T x‖ ^ 2 := by exact_mod_cast hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hreal
  · intro hnorm
    rw [normal_iff_commute]
    -- L'opérateur `S = T† ∘ₗ T - T ∘ₗ T†` est auto-adjoint.
    have hSym : LinearMap.IsSymmetric (LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T) := by
      rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
        map_sub, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
        LinearMap.adjoint_adjoint]
    have hdiag : ∀ x, inner 𝕜 ((LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T) x) x = 0 := by
      intro x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left]
      rw [LinearMap.adjoint_inner_left T x (T x),
        ← LinearMap.adjoint_inner_right T (LinearMap.adjoint T x) x,
        inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (T x),
        inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (LinearMap.adjoint T x), hnorm x, sub_self]
    have hS : LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T = 0 :=
      hSym.inner_map_self_eq_zero.mp hdiag
    have hmul : ∀ x, (LinearMap.adjoint T ∘ₗ T) x = (T ∘ₗ LinearMap.adjoint T) x := by
      intro x
      have hx := DFunLike.congr_fun hS x
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, sub_eq_zero] at hx
      exact hx
    ext x
    simp only [Module.End.mul_apply]
    exact (hmul x).symm

/-- **Axler 7.21(a)** — pour un opérateur normal, `null T = null T†`.
Délégation à 7.20 et `norm_eq_zero`. -/
theorem normal_null_eq_null_adjoint (T : E →ₗ[𝕜] E) (hT : normal T) :
    T.ker = (LinearMap.adjoint T).ker := by
  ext x
  simp only [LinearMap.mem_ker]
  rw [← norm_eq_zero (a := T x), ← norm_eq_zero (a := (LinearMap.adjoint T) x),
    (normal_iff_norm T).mp hT x]

/-- **Axler 7.21(b)** — pour un opérateur normal, `range T = range T†`,
par les orthogonaux (7.6 et 7.21(a)). -/
theorem normal_range_eq_range_adjoint (T : E →ₗ[𝕜] E) (hT : normal T) :
    T.range = (LinearMap.adjoint T).range := by
  have h1 : (LinearMap.adjoint T).range = T.kerᗮ := by
    have h := range_eq_orth_null_adjoint (LinearMap.adjoint T)
    rwa [LinearMap.adjoint_adjoint] at h
  rw [h1, range_eq_orth_null_adjoint T, normal_null_eq_null_adjoint T hT]

/-- **Axler 7.21(c)** — le noyau et l'image d'un opérateur normal forment
une somme directe orthogonale : `range T = (null T)ᗮ` (par 7.21(b) et
7.6(d)), donc `IsCompl (null T) (range T)`. -/
theorem normal_isCompl_null_range (T : E →ₗ[𝕜] E) (hT : normal T) :
    IsCompl T.ker T.range := by
  have hr : T.range = T.kerᗮ := by
    rw [normal_range_eq_range_adjoint T hT, range_adjoint_eq_orth_null T]
  rw [hr]
  exact Submodule.isCompl_orthogonal _

/-- **Axler 7.21(d)** — la translation d'un opérateur normal par un
multiple scalaire de l'identité reste normale. Écriture en algèbre de
star : `star (T - c • 1) = star T - conj c • 1`, puis expansion. -/
theorem normal_sub_smul_one (T : E →ₗ[𝕜] E) (hT : normal T) (c : 𝕜) :
    normal (T - c • (1 : E →ₗ[𝕜] E)) := by
  have hstar : star (T - c • (1 : E →ₗ[𝕜] E))
      = star T - star c • (1 : E →ₗ[𝕜] E) := by
    simp
  have hcomm : T * star T = star T * T := by
    rw [LinearMap.star_eq_adjoint]
    exact (normal_iff_commute T).mp hT
  rw [normal, isStarNormal_iff, hstar]
  unfold Commute SemiconjBy
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hcomm]
  module

/-- **Axler 7.21(e)** — les vecteurs propres de `T` sont vecteurs propres
de `T†` pour la valeur propre conjuguée. Preuve par 7.21(d) et 7.20 :
`T - μ • 1` est normal et annule `v`, donc son adjoint l'annule aussi. -/
theorem normal_adjoint_eigenvector (T : E →ₗ[𝕜] E) {μ : 𝕜} {v : E}
    (hT : normal T) (hv : Module.End.HasEigenvector T μ v) :
    Module.End.HasEigenvector (LinearMap.adjoint T) (star μ) v := by
  obtain ⟨hv_mem, hv_ne⟩ := Module.End.hasEigenvector_iff.mp hv
  have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hS : normal (T - μ • (1 : E →ₗ[𝕜] E)) := normal_sub_smul_one T hT μ
  have hSv : (T - μ • (1 : E →ₗ[𝕜] E)) v = 0 := by
    simp [hv_eq]
  have hnorm := (normal_iff_norm (T - μ • (1 : E →ₗ[𝕜] E))).mp hS v
  rw [hSv] at hnorm
  simp only [norm_zero] at hnorm
  have hadj : LinearMap.adjoint (T - μ • (1 : E →ₗ[𝕜] E)) v = 0 := by
    rw [← norm_eq_zero]
    exact hnorm.symm
  have hstar : LinearMap.adjoint (T - μ • (1 : E →ₗ[𝕜] E))
      = LinearMap.adjoint T - starRingEnd 𝕜 μ • (1 : E →ₗ[𝕜] E) := by
    rw [map_sub, adjoint_smul, LinearMap.adjoint_one]
  rw [hstar] at hadj
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hadj
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, hv_ne⟩
  rw [Module.End.mem_eigenspace_iff]
  -- `hadj : T† v - starRingEnd μ • v = 0`
  have hvv : LinearMap.adjoint T v = (starRingEnd 𝕜 μ) • v := sub_eq_zero.mp hadj
  rw [starRingEnd_apply] at hvv
  exact hvv

/-- **Axler 7.21(e), réciproque** — la normalité passe à l'adjoint, et le
théorème précédent appliqué à `T†` donne le sens manquant : `v` est vecteur
propre de `T†` pour `conj μ` si et seulement si `v` est vecteur propre de
`T` pour `μ`. -/
theorem normal_adjoint_eigenvector_iff (T : E →ₗ[𝕜] E) (hT : normal T)
    {μ : 𝕜} {v : E} :
    Module.End.HasEigenvector T μ v ↔
      Module.End.HasEigenvector (LinearMap.adjoint T) (star μ) v := by
  constructor
  · exact normal_adjoint_eigenvector T hT
  · intro h
    have hTadj : normal (LinearMap.adjoint T) := by
      have : IsStarNormal T := hT
      rw [normal, ← LinearMap.star_eq_adjoint]
      infer_instance
    have h' := normal_adjoint_eigenvector (LinearMap.adjoint T) hTadj h
    rwa [LinearMap.adjoint_adjoint, star_star] at h'

/-- **Axler 7.22** — les vecteurs propres d'un opérateur normal associés
à des valeurs propres distinctes sont orthogonaux. Preuve par 7.21(e) :
`μ • ⟨v, w⟩ = ⟨Tv, w⟩ = ⟨v, T† w⟩ = conj ν • ⟨v, w⟩`. -/
theorem normal_orthogonal_eigenvectors (T : E →ₗ[𝕜] E) {μ ν : 𝕜} {v w : E}
    (hT : normal T) (hv : Module.End.HasEigenvector T μ v)
    (hw : Module.End.HasEigenvector T ν w) (hμν : μ ≠ ν) :
    produitScalaire (𝕜 := 𝕜) v w = 0 := by
  have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hv).1
  have hw_adj : LinearMap.adjoint T w = star ν • w :=
    Module.End.mem_eigenspace_iff.mp
      (Module.End.hasEigenvector_iff.mp (normal_adjoint_eigenvector T hT hw)).1
  have h1 : inner 𝕜 (T v) w = star μ * inner 𝕜 v w := by
    rw [hv_eq, inner_smul_left, starRingEnd_apply]
  have h2 : inner 𝕜 (T v) w = star ν * inner 𝕜 v w := by
    rw [← LinearMap.adjoint_inner_right T v w, hw_adj, inner_smul_right]
  have h3 : (star μ - star ν) * inner 𝕜 v w = 0 := by
    rw [sub_mul, ← h1, ← h2, sub_self]
  have hne : star μ - star ν ≠ 0 := by
    have hstar : star μ ≠ star ν := by
      intro h
      apply hμν
      rw [← starRingEnd_apply, ← starRingEnd_apply] at h
      exact (starRingEnd 𝕜).injective h
    exact sub_ne_zero.mpr hstar
  have hvw : inner 𝕜 v w = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hne
    · exact h
  show star (inner 𝕜 v w) = 0
  rw [hvw, star_zero]

end Normal

section PartiesReelles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- **Axler 7.23** — partie réelle d'un opérateur sur un espace à produit
scalaire complexe : `T₁ = (T + T†) / 2`, auto-adjointe. -/
noncomputable def partie_reelle (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (2 : ℂ)⁻¹ • (T + LinearMap.adjoint T)

/-- **Axler 7.23** — partie imaginaire : `T₂ = (T - T†) / (2i)`,
auto-adjointe. -/
noncomputable def partie_imaginaire (T : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (2 * Complex.I)⁻¹ • (T - LinearMap.adjoint T)

theorem adjoint_partie_reelle (T : V →ₗ[ℂ] V) :
    LinearMap.adjoint (partie_reelle T) = partie_reelle T := by
  have hstar : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [starRingEnd_apply, star_inv₀, Complex.star_def, Complex.conj_ofNat]
  unfold partie_reelle
  rw [map_smulₛₗ, hstar, map_add, LinearMap.adjoint_adjoint,
    add_comm (LinearMap.adjoint T) T]

theorem adjoint_partie_imaginaire (T : V →ₗ[ℂ] V) :
    LinearMap.adjoint (partie_imaginaire T) = partie_imaginaire T := by
  have hstar : (starRingEnd ℂ) ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) := by
    rw [starRingEnd_apply, star_inv₀, star_mul, Complex.star_def, Complex.conj_ofNat,
      Complex.conj_I, mul_comm (-Complex.I) (2 : ℂ), mul_neg, inv_neg]
  unfold partie_imaginaire
  rw [map_smulₛₗ, hstar, map_sub, LinearMap.adjoint_adjoint, neg_smul]
  have hsub : LinearMap.adjoint T - T = -(T - LinearMap.adjoint T) := by abel
  rw [hsub, smul_neg, neg_neg]

theorem decomposition_parties (T : V →ₗ[ℂ] V) :
    T = partie_reelle T + Complex.I • partie_imaginaire T := by
  have hI : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
  rw [partie_reelle, partie_imaginaire]
  ext x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_add, smul_sub, smul_smul]
  rw [hI]
  module

theorem adjoint_decomposition (T : V →ₗ[ℂ] V) :
    LinearMap.adjoint T = partie_reelle T - Complex.I • partie_imaginaire T := by
  conv_lhs => rw [decomposition_parties T]
  rw [map_add, adjoint_partie_reelle, map_smulₛₗ, adjoint_partie_imaginaire,
    starRingEnd_apply, Complex.star_def, Complex.conj_I]
  rw [sub_eq_add_neg, neg_smul]

/-- **Axler 7.23** — un opérateur complexe est normal si et seulement si
ses parties réelle et imaginaire commutent. -/
theorem normal_iff_parties_commute (T : V →ₗ[ℂ] V) :
    normal T ↔ partie_reelle T * partie_imaginaire T
      = partie_imaginaire T * partie_reelle T := by
  have hdiff : T * LinearMap.adjoint T - LinearMap.adjoint T * T
      = (Complex.I : ℂ) • ((2 : ℂ) • (partie_imaginaire T * partie_reelle T
          - partie_reelle T * partie_imaginaire T)) := by
    have hT := decomposition_parties T
    have hTadj := adjoint_decomposition T
    set A := partie_reelle T with hAdef
    set B := partie_imaginaire T with hBdef
    rw [hTadj, hT]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub]
    module
  constructor
  · intro hT
    have hzero : T * LinearMap.adjoint T - LinearMap.adjoint T * T = 0 :=
      sub_eq_zero.mpr ((normal_iff_commute T).mp hT)
    rw [hdiff] at hzero
    rcases smul_eq_zero.mp hzero with hI | h2
    · exact absurd hI Complex.I_ne_zero
    · rcases smul_eq_zero.mp h2 with h2' | hsub
      · norm_num at h2'
      · exact (sub_eq_zero.mp hsub).symm
  · intro hab
    have hcomm : T * LinearMap.adjoint T = LinearMap.adjoint T * T := by
      rw [← sub_eq_zero, hdiff, hab, sub_self, smul_zero, smul_zero]
    exact (normal_iff_commute T).mpr hcomm

/-- **Axler 7.23, cas général** — si `A` et `B` sont auto-adjoints, alors
l'adjoint de `A + i • B` est `A - i • B`, par 7.5 et la conjugaison de `i`. -/
theorem adjoint_decomposition_of_auto_adjoint {A B : V →ₗ[ℂ] V}
    (hA : auto_adjoint A) (hB : auto_adjoint B) :
    LinearMap.adjoint (A + Complex.I • B) = A - Complex.I • B := by
  rw [map_add, adjoint_smul, starRingEnd_apply, Complex.star_def, Complex.conj_I,
    (auto_adjoint_iff_adjoint A).mp hA, (auto_adjoint_iff_adjoint B).mp hB,
    sub_eq_add_neg, neg_smul]

/-- **Axler 7.23, réciproque pour des parties quelconques** — si `A` et
`B` sont auto-adjoints et commutent, alors `A + i • B` est normal :
par `adjoint_decomposition_of_auto_adjoint`, le commutateur ne retient
que `i • (B * A - A * B)`. -/
theorem normal_of_decomposition {A B : V →ₗ[ℂ] V}
    (hA : auto_adjoint A) (hB : auto_adjoint B) (hAB : A * B = B * A) :
    normal (A + Complex.I • B) := by
  rw [normal_iff_commute, adjoint_decomposition_of_auto_adjoint hA hB]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  rw [hAB]
  module

end PartiesReelles

section TheoremeSpectral

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Axler 7.29 (a) ⇒ (c)** — un opérateur auto-adjoint admet une base
orthonormée de vecteurs propres, à valeurs propres réelles. Délégation
à l'organe Mathlib `LinearMap.IsSymmetric.eigenvectorBasis`. -/
theorem auto_adjoint_orthonormalBasis_eigenvectors (T : V →ₗ[𝕜] V)
    (hT : auto_adjoint T) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
      (μ : Fin (Module.finrank 𝕜 V) → ℝ), ∀ i, T (b i) = (μ i : 𝕜) • b i := by
  have hsym : T.IsSymmetric := (auto_adjoint_iff_isSymmetric T).mp hT
  exact ⟨hsym.eigenvectorBasis rfl, hsym.eigenvalues rfl,
    fun i => hsym.apply_eigenvectorBasis rfl i⟩

/-- **Axler 7.29 (c) ⇒ (a)** — un opérateur diagonal dans une base
orthonormée, à valeurs propres réelles, est auto-adjoint. La symétrie
se lit dans la double expansion sur la base orthonormée. -/
theorem auto_adjoint_of_orthonormalBasis_eigenvectors {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 V) (μ : Fin n → ℝ) (T : V →ₗ[𝕜] V)
    (hT : ∀ i, T (b i) = (μ i : 𝕜) • b i) : auto_adjoint T := by
  rw [auto_adjoint_iff_isSymmetric]
  intro x y
  have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  have hy : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hT,
    map_smul, smul_smul, starRingEnd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst hij
    have hdiag : inner 𝕜 (b i) (b i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    rw [hdiag, mul_one, mul_one, star_mul, RCLike.star_def, RCLike.conj_ofReal]
    ring
  · have hij' : inner 𝕜 (b i) (b j) = 0 := b.orthonormal.2 hij
    have hij'' : inner 𝕜 (b j) (b i) = 0 := b.orthonormal.2 (Ne.symm hij)
    simp only [hij', hij'', mul_zero]

/-- Conséquence de 7.29 : tout opérateur auto-adjoint sur un espace
nontrivial a une valeur propre. -/
theorem auto_adjoint_hasEigenvalue [Nontrivial V] (T : V →ₗ[𝕜] V)
    (hT : auto_adjoint T) : ∃ μ : 𝕜, Module.End.HasEigenvalue T μ := by
  obtain ⟨b, μ, hμ⟩ := auto_adjoint_orthonormalBasis_eigenvectors T hT
  have hpos : 0 < Module.finrank 𝕜 V := Module.finrank_pos
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hpos
  exact ⟨(μ i : 𝕜), Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (hμ i), b.toBasis.ne_zero i⟩⟩

end TheoremeSpectral

section ExpressionsQuadratiques

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Axler 7.26** — si `T` est auto-adjoint et `β² < 4αγ`, alors
`α • T² + β • T + γ • 1` est inversible : l'expression quadratique
`(α T² + β T + γ I) x` a un produit scalaire avec `x` de signe strict
(discriminant négatif), donc l'opérateur est injectif. -/
theorem invertible_expression_quadratique (T : V →ₗ[𝕜] V) (hT : auto_adjoint T)
    (α β γ : ℝ) (hdisc : β ^ 2 < 4 * α * γ) :
    Function.Bijective
      ((α : 𝕜) • T * T + (β : 𝕜) • T + (γ : 𝕜) • (1 : V →ₗ[𝕜] V)) := by
  have hsym : T.IsSymmetric := (auto_adjoint_iff_isSymmetric T).mp hT
  set S : V →ₗ[𝕜] V := (α : 𝕜) • T * T + (β : 𝕜) • T + (γ : 𝕜) • (1 : V →ₗ[𝕜] V) with hS
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hSx : S x = 0 := hx
    have hinner : inner 𝕜 (S x) x = 0 := by rw [hSx]; simp
    have happly : S x = (α : 𝕜) • T (T x) + (β : 𝕜) • T x + (γ : 𝕜) • x := by
      simp only [hS, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.one_apply]
    rw [happly] at hinner
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply] at hinner
    rw [hsym (T x) x] at hinner
    have hstar : star (inner 𝕜 (T x) x) = inner 𝕜 (T x) x := by
      rw [← starRingEnd_apply, inner_conj_symm x (T x)]
      exact (hsym x x).symm
    have hreal : ((RCLike.re (inner 𝕜 (T x) x) : ℝ) : 𝕜) = inner 𝕜 (T x) x := by
      rw [← RCLike.conj_eq_iff_re]; exact hstar
    have hαstar : star ((α : ℝ) : 𝕜) = (α : ℝ) := by
      rw [RCLike.star_def]; exact RCLike.conj_ofReal α
    have hβstar : star ((β : ℝ) : 𝕜) = (β : ℝ) := by
      rw [RCLike.star_def]; exact RCLike.conj_ofReal β
    have hγstar : star ((γ : ℝ) : 𝕜) = (γ : ℝ) := by
      rw [RCLike.star_def]; exact RCLike.conj_ofReal γ
    rw [hαstar, hβstar, hγstar] at hinner
    -- passer aux réels : α‖Tx‖² + β·re⟨Tx,x⟩ + γ‖x‖² = 0
    have hnorm : inner 𝕜 (T x) (T x) = ((‖T x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; ring
    have hnormx : inner 𝕜 x x = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; ring
    rw [hnorm, ← hreal, hnormx] at hinner
    have hreal_eq : α * ‖T x‖ ^ 2 + β * RCLike.re (inner 𝕜 (T x) x)
        + γ * ‖x‖ ^ 2 = 0 := by
      have h := congrArg RCLike.re hinner
      simpa [RCLike.ofReal_re, map_add, map_mul] using h
    by_contra hx0
    have hc : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have ha : 0 ≤ ‖T x‖ := norm_nonneg _
    have hq : |RCLike.re (inner 𝕜 (T x) x)| ≤ ‖T x‖ * ‖x‖ :=
      le_trans (RCLike.abs_re_le_norm _) (norm_inner_le_norm _ _)
    have hαne : α ≠ 0 := by
      intro hα0
      rw [hα0] at hdisc
      norm_num at hdisc
      linarith [sq_nonneg β]
    have hdisc' : (0:ℝ) < 4 * α * γ - β ^ 2 := by linarith
    have hβq : β * RCLike.re (inner 𝕜 (T x) x) ≤ |β| * (‖T x‖ * ‖x‖) := by
      calc β * RCLike.re (inner 𝕜 (T x) x) ≤ |β * RCLike.re (inner 𝕜 (T x) x)| :=
            le_abs_self _
        _ = |β| * |RCLike.re (inner 𝕜 (T x) x)| := abs_mul _ _
        _ ≤ |β| * (‖T x‖ * ‖x‖) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    have hβq' : -(|β| * (‖T x‖ * ‖x‖)) ≤ β * RCLike.re (inner 𝕜 (T x) x) := by
      have h1 : |β| * |RCLike.re (inner 𝕜 (T x) x)| ≤ |β| * (‖T x‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      have h2 : -|β * RCLike.re (inner 𝕜 (T x) x)| ≤ β * RCLike.re (inner 𝕜 (T x) x) :=
        neg_abs_le _
      rw [abs_mul] at h2
      linarith
    rcases lt_or_gt_of_ne hαne with hα | hα
    · -- α < 0 : alors γ < 0, la forme quadratique est définie négative
      have hγ : γ < 0 := by
        by_contra hγn
        have hγn' : (0:ℝ) ≤ γ := not_lt.mp hγn
        have hαγ : α * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα.le hγn'
        linarith [hdisc, sq_nonneg β]
      have hQ : (0:ℝ) ≤ α * ‖T x‖ ^ 2 + |β| * (‖T x‖ * ‖x‖) + γ * ‖x‖ ^ 2 := by linarith
      have hγQ : γ * (α * ‖T x‖ ^ 2 + |β| * (‖T x‖ * ‖x‖) + γ * ‖x‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hγ.le hQ
      have hsq1_le : (2 * γ * ‖x‖ + |β| * ‖T x‖) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (2 * γ * ‖x‖ + |β| * ‖T x‖),
          mul_nonneg hdisc'.le (sq_nonneg ‖T x‖), hγQ, sq_abs β]
      have hsq0 : (2 * γ * ‖x‖ + |β| * ‖T x‖) ^ 2 = 0 :=
        le_antisymm hsq1_le (sq_nonneg _)
      have hsum0 : 2 * γ * ‖x‖ + |β| * ‖T x‖ = 0 :=
        (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hsq0
      have hdisc_le : (4 * α * γ - β ^ 2) * ‖T x‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (2 * γ * ‖x‖ + |β| * ‖T x‖), hγQ, sq_abs β]
      have ha2 : ‖T x‖ ^ 2 = 0 := by
        nlinarith [hdisc', hdisc_le, sq_nonneg ‖T x‖]
      have ha0 : ‖T x‖ = 0 := by
        by_contra hne
        exact (pow_ne_zero 2 hne) ha2
      rw [ha0] at hsum0
      simp only [mul_zero, add_zero] at hsum0
      exact mul_ne_zero (ne_of_lt hγ) (ne_of_gt hc) (by linarith)
    · -- α > 0 : alors γ > 0, la forme quadratique est définie positive
      have hγ : (0:ℝ) < γ := by
        by_contra hγn
        have hγn' : γ ≤ 0 := not_lt.mp hγn
        have hαγ : α * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hγn'
        linarith [hdisc, sq_nonneg β]
      have hQ : α * ‖T x‖ ^ 2 - |β| * (‖T x‖ * ‖x‖) + γ * ‖x‖ ^ 2 ≤ 0 := by linarith
      have hαQ : α * (α * ‖T x‖ ^ 2 - |β| * (‖T x‖ * ‖x‖) + γ * ‖x‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα.le hQ
      have hpos : (0:ℝ) < (4 * α * γ - β ^ 2) * ‖x‖ ^ 2 := mul_pos hdisc' (pow_pos hc 2)
      nlinarith [hpos, hαQ, sq_nonneg (2 * α * ‖T x‖ - |β| * ‖x‖), sq_abs β]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (rfl : Module.finrank 𝕜 V = Module.finrank 𝕜 V)).mp hinj⟩

end ExpressionsQuadratiques

section OperateursNormaux

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Un vecteur propre de `T` est un vecteur propre de son adjoint,
avec la valeur propre conjuguée. Délégation à
`LinearMap.adjoint_inner_right` et à l'orthogonalité de la base. -/
theorem adjoint_eigenvector_of_orthonormalBasis_eigenvectors {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 V) (μ : Fin n → 𝕜) (T : V →ₗ[𝕜] V)
    (hT : ∀ i, T (b i) = μ i • b i) (i : Fin n) :
    LinearMap.adjoint T (b i) = (starRingEnd 𝕜) (μ i) • b i := by
  apply b.toBasis.ext_elem
  intro j
  show b.repr (LinearMap.adjoint T (b i)) j = b.repr ((starRingEnd 𝕜) (μ i) • b i) j
  rw [b.repr_apply_apply, b.repr_apply_apply, LinearMap.adjoint_inner_right, hT j,
    inner_smul_left, inner_smul_right, starRingEnd_apply]
  by_cases hij : j = i
  · subst hij
    have hdiag : inner 𝕜 (b j) (b j) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; simp
    rw [hdiag, mul_one, mul_one, RCLike.star_def]
  · have hij' : inner 𝕜 (b j) (b i) = 0 := b.orthonormal.2 hij
    simp only [hij', mul_zero]

/-- Axler 7.31, direction (c) ⇒ (a) : un opérateur admettant une base
orthonormée de vecteurs propres est normal, puisque `T` et son adjoint
ont la même base propre et donc commutent. -/
theorem normal_of_orthonormalBasis_eigenvectors {n : ℕ}
    (b : OrthonormalBasis (Fin n) 𝕜 V) (μ : Fin n → 𝕜) (T : V →ₗ[𝕜] V)
    (hT : ∀ i, T (b i) = μ i • b i) : normal T := by
  rw [normal_iff_commute]
  apply b.toBasis.ext
  intro i
  show T (LinearMap.adjoint T (b i)) = LinearMap.adjoint T (T (b i))
  rw [adjoint_eigenvector_of_orthonormalBasis_eigenvectors b μ T hT i,
    map_smul, hT i, map_smul,
    adjoint_eigenvector_of_orthonormalBasis_eigenvectors b μ T hT i,
    smul_smul, smul_smul, mul_comm]

end OperateursNormaux

section PolynomeMinimal

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

omit [FiniteDimensional 𝕜 V] in
/-- Évaluation d'un produit de facteurs linéaires sur un vecteur propre :
`p(T) (b j) = ∏_{a ∈ s} ((μ j : 𝕜) - a) • b j`, par récurrence sur `s`. -/
theorem aeval_prod_X_sub_C_apply {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V)
    (μ : Fin n → ℝ) (T : V →ₗ[𝕜] V) (hT : ∀ i, T (b i) = (μ i : 𝕜) • b i)
    (s : Finset 𝕜) (j : Fin n) :
    Polynomial.aeval (T : Module.End 𝕜 V)
        (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) (b j)
      = (∏ a ∈ s, ((μ j : 𝕜) - a)) • b j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a _ ha ih =>
    have hfac : Polynomial.aeval (T : Module.End 𝕜 V) (Polynomial.X - Polynomial.C a)
        = T - a • (1 : Module.End 𝕜 V) := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
    rw [Finset.prod_insert ha, map_mul, hfac, Module.End.mul_apply, ih]
    simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      smul_smul, hT j, smul_sub, smul_smul]
    rw [Finset.prod_insert ha]
    module

/-- **Axler 7.27** — le polynôme minimal d'un opérateur auto-adjoint est
sans facteur carré et se scinde en facteurs linéaires distincts : il
divise le produit des `X - (μ i : 𝕜)` sur les valeurs propres distinctes,
qui s'annule sur chaque vecteur de la base orthonormée propre. -/
theorem minpoly_auto_adjoint (T : V →ₗ[𝕜] V) (hT : auto_adjoint T) :
    Squarefree (minpoly 𝕜 T) ∧ (minpoly 𝕜 T).Splits := by
  obtain ⟨b, μ, hμ⟩ := auto_adjoint_orthonormalBasis_eigenvectors T hT
  set S : Finset 𝕜 := Finset.univ.image (fun i => (μ i : 𝕜)) with hSdef
  set p : Polynomial 𝕜 := ∏ a ∈ S, (Polynomial.X - Polynomial.C a) with hpdef
  have hp_ne : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a _ => Polynomial.X_sub_C_ne_zero a)
  have hp_aeval : Polynomial.aeval (T : Module.End 𝕜 V) p = 0 := by
    apply b.toBasis.ext
    intro j
    show Polynomial.aeval (T : Module.End 𝕜 V) p (b j) = (0 : Module.End 𝕜 V) (b j)
    rw [LinearMap.zero_apply, aeval_prod_X_sub_C_apply b μ T hμ S j,
      Finset.prod_eq_zero
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) (sub_self _),
      zero_smul]
  have hdvd : minpoly 𝕜 T ∣ p := minpoly.dvd 𝕜 T hp_aeval
  have hp_sq : Squarefree p := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a _ b _ hab
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).isRelPrime
    · intro a _
      exact (Polynomial.irreducible_X_sub_C a).squarefree
  have hp_splits : p.Splits := by
    rw [Polynomial.splits_prod_iff (fun a _ => Polynomial.X_sub_C_ne_zero a)]
    intro a _
    exact Polynomial.Splits.X_sub_C a
  exact ⟨Squarefree.squarefree_of_dvd hdvd hp_sq,
    Polynomial.Splits.of_dvd hp_splits hp_ne hdvd⟩

end PolynomeMinimal

section ExempleNormal

/-- **Axler 7.19** — l'opérateur de `ℂ²` de matrice `[[2, -3], [3, 2]]`
(avec la base euclidienne canonique) : normal mais non auto-adjoint. -/
noncomputable def operateur719 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin !![(2 : ℂ), -3; 3, 2]

theorem adjoint_operateur719 :
    LinearMap.adjoint operateur719 =
      Matrix.toEuclideanLin !![(2 : ℂ), 3; -3, 2] := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint
    (!![(2 : ℂ), -3; 3, 2] : Matrix (Fin 2) (Fin 2) ℂ)
  unfold operateur719
  rw [← h]
  congr 1
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose, starRingEnd_apply]

theorem normal_operateur719 : normal operateur719 := by
  rw [normal_iff_commute, adjoint_operateur719]
  ext v i
  fin_cases i <;>
    simp [operateur719, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_two, Module.End.mul_apply] <;> ring

theorem not_auto_adjoint_operateur719 : ¬ auto_adjoint operateur719 := by
  rw [auto_adjoint_iff_adjoint, adjoint_operateur719]
  intro h
  have hM : (!![(2 : ℂ), 3; -3, 2] : Matrix (Fin 2) (Fin 2) ℂ)
      = !![(2 : ℂ), -3; 3, 2] :=
    LinearEquiv.injective Matrix.toEuclideanLin h
  have h01 := congrFun (congrFun hM 0) 1
  norm_num [Matrix.of_apply] at h01

end ExempleNormal

section Exemple730

/-- **Axler 7.30** — l'opérateur de `ℝ³` de matrice `[[14, -13, 8], [-13, 14, 8],
[8, 8, -7]]` (base euclidienne canonique) : symétrique, donc auto-adjoint,
avec base orthonormée de vecteurs propres `(1,-1,0)/√2`, `(1,1,1)/√3`,
`(1,1,-2)/√6` et valeurs propres `27`, `9`, `-15`. -/
noncomputable def operateur730 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin !![(14 : ℝ), -13, 8; -13, 14, 8; 8, 8, -7]

theorem auto_adjoint_operateur730 : auto_adjoint operateur730 := by
  rw [auto_adjoint_iff_adjoint]
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint
    (!![(14 : ℝ), -13, 8; -13, 14, 8; 8, 8, -7] : Matrix (Fin 3) (Fin 3) ℝ)
  unfold operateur730
  rw [← h]
  congr 1
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose, starRingEnd_apply]

/-- Vecteur propre de valeur propre `27`. -/
theorem operateur730_v1 :
    operateur730 ((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), -1, 0]))
      = (27 : ℝ) • ((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), -1, 0])) := by
  ext i
  fin_cases i <;>
    simp [operateur730, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_three] <;> ring

/-- Vecteur propre de valeur propre `9`. -/
theorem operateur730_v2 :
    operateur730 ((Real.sqrt 3)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, 1]))
      = (9 : ℝ) • ((Real.sqrt 3)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, 1])) := by
  ext i
  fin_cases i <;>
    simp [operateur730, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_three] <;> ring

/-- Vecteur propre de valeur propre `-15`. -/
theorem operateur730_v3 :
    operateur730 ((Real.sqrt 6)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, -2]))
      = (-15 : ℝ) • ((Real.sqrt 6)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, -2])) := by
  ext i
  fin_cases i <;>
    simp [operateur730, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_three] <;> ring

/-- Les trois vecteurs sont de norme `1`. -/
theorem operateur730_normes :
    ‖((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), -1, 0]))‖ = 1 ∧
    ‖((Real.sqrt 3)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, 1]))‖ = 1 ∧
    ‖((Real.sqrt 6)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, -2]))‖ = 1 := by
  have h2 : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
  have h3 : |Real.sqrt 3| = Real.sqrt 3 := abs_of_nonneg (Real.sqrt_nonneg 3)
  have h6 : |Real.sqrt 6| = Real.sqrt 6 := abs_of_nonneg (Real.sqrt_nonneg 6)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, sq, h2, h3, h6,
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)] <;>
    field_simp <;>
    norm_num [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]

/-- Les trois vecteurs sont deux à deux orthogonaux. -/
theorem operateur730_orthogonaux :
    inner ℝ ((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), -1, 0]))
      ((Real.sqrt 3)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, 1])) = 0 ∧
    inner ℝ ((Real.sqrt 2)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), -1, 0]))
      ((Real.sqrt 6)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, -2])) = 0 ∧
    inner ℝ ((Real.sqrt 3)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, 1]))
      ((Real.sqrt 6)⁻¹ • (WithLp.toLp 2 ![(1 : ℝ), 1, -2])) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
      inner_smul_left, inner_smul_right] <;> ring

end Exemple730

section Exemple733

/-- **Axler 7.33** — l'opérateur de `ℂ²` de l'exemple 7.19 (matrice
`[[2, -3], [3, 2]]`) possède la base orthonormée de vecteurs propres
`(i, 1)/√2` et `(-i, 1)/√2`, de valeurs propres `2 + 3i` et `2 - 3i` :
il est diagonal dans cette base. -/
theorem operateur733_v1 :
    operateur719 (WithLp.toLp 2 ![Complex.I, 1])
      = (2 + 3 * Complex.I) • (WithLp.toLp 2 ![Complex.I, 1]) := by
  ext i
  fin_cases i <;>
    simp [operateur719, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;>
    (first | (rw [Complex.I_sq]) | skip) <;>
    ring

/-- Second vecteur propre, de valeur propre `2 - 3i`. -/
theorem operateur733_v2 :
    operateur719 (WithLp.toLp 2 ![-Complex.I, 1])
      = (2 - 3 * Complex.I) • (WithLp.toLp 2 ![-Complex.I, 1]) := by
  ext i
  fin_cases i <;>
    simp [operateur719, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.of_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;>
    (first | (rw [Complex.I_sq]) | skip) <;>
    ring

/-- Les deux vecteurs propres normalisés ont la norme `1`. -/
theorem operateur733_normes :
    ‖(((Real.sqrt 2 : ℂ))⁻¹ • (WithLp.toLp 2 ![Complex.I, 1]))‖ = 1 ∧
    ‖(((Real.sqrt 2 : ℂ))⁻¹ • (WithLp.toLp 2 ![-Complex.I, 1]))‖ = 1 := by
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 := by simp
  refine ⟨?_, ?_⟩ <;>
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, sq, h2] <;>
    field_simp <;>
    norm_num [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- Les deux vecteurs propres sont orthogonaux. -/
theorem operateur733_orthogonaux :
    inner ℂ (((Real.sqrt 2 : ℂ))⁻¹ • (WithLp.toLp 2 ![Complex.I, 1]))
      (((Real.sqrt 2 : ℂ))⁻¹ • (WithLp.toLp 2 ![-Complex.I, 1])) = 0 := by
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply,
    EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, Fin.sum_univ_two, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, star_inv₀] <;> ring

/-- L'opérateur est diagonal dans cette base de vecteurs propres. -/
theorem operateur733_diagonal (a b : ℂ) :
    operateur719 (a • (WithLp.toLp 2 ![Complex.I, 1])
      + b • (WithLp.toLp 2 ![-Complex.I, 1]))
      = a • ((2 + 3 * Complex.I) • (WithLp.toLp 2 ![Complex.I, 1]))
        + b • ((2 - 3 * Complex.I) • (WithLp.toLp 2 ![-Complex.I, 1])) := by
  rw [map_add, map_smul, map_smul, operateur733_v1, operateur733_v2]

end Exemple733

section Positifs

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Axler 7.34** — un opérateur est positif s'il est auto-adjoint et si
`⟨Tx, x⟩` est non négatif pour tout `x`. Délégation à `LinearMap.IsPositive`
de Mathlib, dont la définition porte exactement ces deux conditions. -/
def positif (T : E →ₗ[𝕜] E) : Prop := LinearMap.IsPositive T

/-- Critère 7.34 — positif, c'est auto-adjoint et forme quadratique
non négative. Délégation à `LinearMap.IsPositive` et au pont
`isSymmetric_iff_isSelfAdjoint` (7.10). -/
theorem positif_iff (T : E →ₗ[𝕜] E) :
    positif T ↔ auto_adjoint T ∧ ∀ x, 0 ≤ RCLike.re (inner 𝕜 (T x) x) := by
  constructor
  · intro h
    exact ⟨(LinearMap.isSymmetric_iff_isSelfAdjoint T).mp
      (show LinearMap.IsSymmetric T from h.isSymmetric), h.2⟩
  · rintro ⟨hT, hnn⟩
    exact ⟨(LinearMap.isSymmetric_iff_isSelfAdjoint T).mpr
      (show IsSelfAdjoint T from hT), hnn⟩

/-- **Axler 7.38 (a) ⇒ (b)** — les valeurs propres d'un opérateur positif
sont non négatives. Délégation à `LinearMap.IsPositive.nonneg_eigenvalues`. -/
theorem positif_eigenvalues_nonneg (T : E →ₗ[𝕜] E) (hT : positif T)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    0 ≤ hT.isSymmetric.eigenvalues hn i :=
  hT.nonneg_eigenvalues hn i

/-- **Axler 7.38 (f) ⇒ (a)** — tout opérateur de la forme `R* R` est positif :
`⟨R* R x, x⟩ = ⟨R x, R x⟩ ≥ 0`. Délégation à
`LinearMap.isPositive_adjoint_comp_self`. -/
theorem positif_adjoint_comp_self (R : E →ₗ[𝕜] E) :
    positif (LinearMap.adjoint R ∘ₗ R) :=
  LinearMap.isPositive_adjoint_comp_self R

/-- **Remarque sous 7.34** (par 7.14) — sur `ℂ`, l'auto-adjonction n'a pas à
être supposée : si `⟨Tx, x⟩` est un réel non négatif pour tout `x`, alors `T`
est positif. Délégation à `LinearMap.isPositive_iff_complex` : la réalité de
`⟨Tx, x⟩` (conjonction de gauche) est l'hypothèse qui force
l'auto-adjonction. -/
theorem positif_of_inner_nonneg_complex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V)
    (h : ∀ x, (RCLike.re (inner ℂ (T x) x) : ℂ) = inner ℂ (T x) x ∧
      0 ≤ RCLike.re (inner ℂ (T x) x)) : positif T :=
  LinearMap.isPositive_iff_complex T |>.mpr h

omit [FiniteDimensional 𝕜 E] in
/-- **Axler 7.43** — si `T` est positif et si `⟨Tv, v⟩ = 0`, alors `Tv = 0`.

Axler passe par la racine carrée positive de `T` (7.39). Cette racine n'est pas
encore construite ici ; la preuve utilise la positivité le long d'une droite.
Pour tout réel `t`, avec `w = Tv`,
`0 ≤ ⟨T(v + tw), v + tw⟩ = 2t‖Tv‖² + t²⟨Tw, w⟩`.
Un polynôme en `t` sans terme constant et partout non négatif a un terme
linéaire nul, donc `‖Tv‖² = 0`. -/
theorem positif_apply_eq_zero (T : E →ₗ[𝕜] E) (hT : positif T) (v : E)
    (h : inner 𝕜 (T v) v = 0) : T v = 0 := by
  set a : ℝ := ‖T v‖ ^ 2 with ha
  set c : ℝ := RCLike.re (inner 𝕜 (T (T v)) (T v)) with hc
  have hc0 : 0 ≤ c := hT.2 (T v)
  have hsym : RCLike.re (inner 𝕜 (T (T v)) v) = a := by
    rw [hT.isSymmetric (T v) v, inner_self_eq_norm_sq]
  have hself : RCLike.re (inner 𝕜 (T v) (T v)) = a := inner_self_eq_norm_sq (T v)
  have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * c := by
    intro t
    have h0 := hT.2 (v + (t : 𝕜) • T v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, h, RCLike.conj_ofReal, RCLike.re_ofReal_mul, zero_add, hsym,
      hself, ← hc] at h0
    nlinarith [h0]
  have ha0 : 0 ≤ a := by positivity
  have hlt := key (-a / (c + 1))
  have hcp : 0 < c + 1 := by linarith
  have hval : 2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c
      = -(a ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
    field_simp
    ring
  rw [hval, div_nonneg_iff] at hlt
  have hprod : a ^ 2 * (c + 2) ≤ 0 := by
    rcases hlt with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · nlinarith [pow_pos hcp 2]
  have ha2 : a = 0 := by
    by_contra hne
    have : 0 < a ^ 2 * (c + 2) := by positivity
    linarith
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (ha ▸ ha2))

/-- Conséquence — un opérateur positif dont le carré est nul est nul :
`⟨T²x, x⟩ = ⟨Tx, Tx⟩ = 0` force `Tx = 0`. L'auto-adjonction suffit ; la
positivité n'intervient que par elle. -/
theorem positif_mul_self_eq_zero (T : E →ₗ[𝕜] E) (hT : positif T)
    (h : T * T = 0) : T = 0 := by
  have hadj : LinearMap.adjoint T = T := hT.adjoint_eq
  ext x
  simp only [LinearMap.zero_apply]
  have hxx : inner 𝕜 (T (T x)) x = 0 := by
    rw [← Module.End.mul_apply, h, LinearMap.zero_apply, inner_zero_left]
  have hself : inner 𝕜 (T x) (T x) = 0 := by
    have h2 := LinearMap.adjoint_inner_left T x (T x)
    rw [hadj] at h2
    rw [← h2, hxx]
  exact inner_self_eq_zero.mp hself

end Positifs

section Isometries

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 F]

/-- Auxiliaire : `re ⟪x, x⟫ = re ⟪y, y⟫` force `‖x‖ = ‖y‖`, dans deux
espaces quelconques (réduction par `inner_self_eq_norm_sq`). -/
theorem norm_eq_of_inner_self_re_eq {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 G] [InnerProductSpace 𝕜 H]
    {x : G} {y : H} (h : RCLike.re (inner 𝕜 x x) = RCLike.re (inner 𝕜 y y)) :
    ‖x‖ = ‖y‖ := by
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **Axler 7.44** — une application linéaire `S` est une isométrie si elle
préserve les normes. -/
def isometrie (S : E →ₗ[𝕜] F) : Prop := ∀ v, ‖S v‖ = ‖v‖

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- **Axler 7.44** (remarque) — toute isométrie est injective :
`S v = 0` force `‖v‖ = ‖S v‖ = 0`. -/
theorem isometrie_injective {S : E →ₗ[𝕜] F} (hS : isometrie S) :
    Function.Injective S := by
  intro u v huv
  have h0 : S (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hnorm : ‖u - v‖ = 0 := by
    have h := hS (u - v)
    rw [h0, norm_zero] at h
    exact h.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- **Axler 7.49 (a) ⇒ (b)** — une isométrie vérifie `S* ∘ₗ S = id` :
`id - S* ∘ₗ S` est auto-adjoint (l'adjoint de `S* ∘ₗ S` est lui-même) et
sa forme quadratique est `‖v‖² - ‖S v‖² = 0`, donc il est nul (7.16). -/
theorem isometrie_adjoint_comp {S : E →ₗ[𝕜] F} (hS : isometrie S) :
    LinearMap.adjoint S ∘ₗ S = LinearMap.id := by
  have hsymm : LinearMap.IsSymmetric (LinearMap.id - LinearMap.adjoint S ∘ₗ S) := by
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
    show star _ = _
    rw [LinearMap.star_eq_adjoint, map_sub, LinearMap.adjoint_id,
      LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  have hzero : ∀ x, inner 𝕜 (((LinearMap.id : E →ₗ[𝕜] E) - LinearMap.adjoint S ∘ₗ S) x) x = 0 := by
    intro x
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      inner_sub_left, LinearMap.adjoint_inner_left, sub_eq_zero,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hS x]
  exact (sub_eq_zero.mp ((hsymm.inner_map_self_eq_zero).mp hzero)).symm

/-- **Axler 7.49 (b) ⇒ (a)** — `S* ∘ₗ S = id` implique que `S` est une
isométrie : `⟪S v, S v⟫ = ⟪v, S* (S v)⟫ = ⟪v, v⟫`. -/
theorem isometrie_of_adjoint_comp {S : E →ₗ[𝕜] F}
    (h : LinearMap.adjoint S ∘ₗ S = LinearMap.id) : isometrie S := by
  intro v
  apply norm_eq_of_inner_self_re_eq (𝕜 := 𝕜)
  have h2 := LinearMap.adjoint_inner_right S v (S v)
  rw [← h2, ← LinearMap.comp_apply, h, LinearMap.id_apply]

/-- **Axler 7.49 (a) ⇔ (c)** — `S` est une isométrie si et seulement si
elle préserve le produit scalaire : (a) ⇒ (c) passe par (b), (c) ⇒ (a)
par `u = v`. -/
theorem isometrie_iff_inner {S : E →ₗ[𝕜] F} :
    isometrie S ↔ ∀ u v, inner 𝕜 (S u) (S v) = inner 𝕜 u v := by
  constructor
  · intro h u v
    have hb := isometrie_adjoint_comp h
    have h2 := LinearMap.adjoint_inner_right S u (S v)
    rw [← h2, ← LinearMap.comp_apply, hb, LinearMap.id_apply]
  · intro h v
    exact norm_eq_of_inner_self_re_eq (congrArg RCLike.re (h v v))

/-- **Axler 7.51** — un opérateur `S` est unitaire s'il est une isométrie
inversible. -/
def unitaire (S : E →ₗ[𝕜] E) : Prop := isometrie S ∧ Function.Bijective S

/-- **Axler 7.53 (a) ⇔ (b)** — `S` est unitaire si et seulement si
`S* ∘ₗ S = id` et `S ∘ₗ S* = id` : la seconde égalité suit de la première
par surjectivité, et réciproquement les deux égalités donnent l'isométrie
et la bijectivité. -/
theorem unitaire_iff_adjoint {S : E →ₗ[𝕜] E} :
    unitaire S ↔ LinearMap.adjoint S ∘ₗ S = LinearMap.id
      ∧ S ∘ₗ LinearMap.adjoint S = LinearMap.id := by
  constructor
  · rintro ⟨hiso, hbij⟩
    refine ⟨isometrie_adjoint_comp hiso, ?_⟩
    ext x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    obtain ⟨v, hv⟩ := hbij.2 x
    have h2 : LinearMap.adjoint S (S v) = v := by
      rw [← LinearMap.comp_apply, isometrie_adjoint_comp hiso, LinearMap.id_apply]
    rw [← hv, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨isometrie_of_adjoint_comp h1, ⟨?_, ?_⟩⟩
    · intro u v huv
      have hcomp : LinearMap.adjoint S (S u) = LinearMap.adjoint S (S v) := by rw [huv]
      rw [← LinearMap.comp_apply, h1, LinearMap.id_apply] at hcomp
      rw [← LinearMap.comp_apply, h1, LinearMap.id_apply] at hcomp
      exact hcomp
    · intro x
      exact ⟨LinearMap.adjoint S x, by
        rw [← LinearMap.comp_apply, h2, LinearMap.id_apply]⟩

end Isometries

section ValeursSingulieres

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- **Axler 7.64 (b)** — le noyau de `T* ∘ₗ T` est le noyau de `T` : si
`(T* ∘ₗ T) v = 0`, alors `⟪T v, T v⟫ = ⟪T* (T v), v⟫ = 0`, d'où `T v = 0`. -/
theorem ker_adjoint_comp_self (T : E →ₗ[𝕜] F) :
    LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have h2 : inner 𝕜 (T v) (T v) = 0 := by
      have h3 := LinearMap.adjoint_inner_left T v (T v)
      rw [h, inner_zero_left] at h3
      exact h3.symm
    exact (inner_self_eq_zero).mp h2
  · intro h
    simp [h]

/-- **Axler 7.65** — `s` est une *valeur singulière* de `T` si `s ≥ 0` et
`s²` (vu comme élément de `𝕜`) est une valeur propre de `T* ∘ₗ T`. -/
def valeurSinguliere (T : E →ₗ[𝕜] F) (s : ℝ) : Prop :=
  0 ≤ s ∧ Module.End.HasEigenvalue (LinearMap.adjoint T ∘ₗ T) ((s ^ 2 : ℝ) : 𝕜)

/-- **Axler 7.68 (a)** — `T` est injective si et seulement si `0` n'est pas
une valeur singulière de `T` : via 7.64 (b), `0` est valeur propre de
`T* ∘ₗ T` exactement quand `T* ∘ₗ T` n'est pas injectif. -/
theorem valeurSinguliere_zero_iff (T : E →ₗ[𝕜] F) :
    valeurSinguliere T 0 ↔ ¬ Function.Injective T := by
  have h0 : ((0 ^ 2 : ℝ) : 𝕜) = 0 := by norm_num
  constructor
  · rintro ⟨-, h⟩
    rw [h0] at h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp h)
    have hvT : T v = 0 := by
      have hvec : (LinearMap.adjoint T ∘ₗ T) v = (0 : 𝕜) • v := Module.End.mem_eigenspace_iff.mp hv
      rw [zero_smul] at hvec
      have : v ∈ LinearMap.ker (LinearMap.adjoint T ∘ₗ T) := hvec
      rw [ker_adjoint_comp_self] at this
      exact this
    intro hinj
    exact hv0 (hinj (by rw [hvT, map_zero]))
  · intro h
    obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp h
    refine ⟨le_refl 0, ?_⟩
    have hw : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hTw : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨u - v, ?_, hw⟩
    rw [Module.End.mem_eigenspace_iff]
    simp [LinearMap.comp_apply, hTw, h0]

/-- **Exercice 7E.2 (sens direct)** — si `s ≠ 0` est une valeur singulière
de `T`, il existe une *paire de Schmidt* : des vecteurs non nuls `v, w` avec
`T v = s • w` et `T* w = s • v`. On prend `v` vecteur propre de `T* ∘ₗ T`
et `w = s⁻¹ • T v`. -/
theorem schmidt_pair_of_valeurSinguliere {T : E →ₗ[𝕜] F} {s : ℝ}
    (hs : valeurSinguliere T s) (hs0 : s ≠ 0) :
    ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ T v = (s : 𝕜) • w ∧ LinearMap.adjoint T w = (s : 𝕜) • v := by
  have hsK : ((s : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hs0
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hs.2)
  have hvec : (LinearMap.adjoint T ∘ₗ T) v = ((s ^ 2 : ℝ) : 𝕜) • v :=
    Module.End.mem_eigenspace_iff.mp hv
  rw [LinearMap.comp_apply] at hvec
  refine ⟨v, ((s : ℝ) : 𝕜)⁻¹ • T v, hv0, ?_, ?_, ?_⟩
  · intro hw0
    have h1 : T v = 0 := by
      have hsm : T v = ((s : ℝ) : 𝕜) • (((s : ℝ) : 𝕜)⁻¹ • T v) := by
        rw [smul_smul, mul_inv_cancel₀ hsK, one_smul]
      rw [hw0, smul_zero] at hsm
      exact hsm
    rw [h1, map_zero] at hvec
    have h2 : ((s ^ 2 : ℝ) : 𝕜) • v = 0 := hvec.symm
    rcases (smul_eq_zero.mp h2) with hsq | hv0'
    · rw [RCLike.ofReal_pow] at hsq
      exact pow_ne_zero 2 hsK hsq
    · exact hv0 hv0'
  · rw [smul_smul, mul_inv_cancel₀ hsK, one_smul]
  · rw [map_smul, hvec]
    have hcast : ((s ^ 2 : ℝ) : 𝕜) = ((s : ℝ) : 𝕜) ^ 2 := by
      rw [RCLike.ofReal_pow]
    rw [hcast, smul_smul]
    congr 1
    field_simp

/-- **Exercice 7E.2 (sens réciproque)** — une paire de Schmidt pour `s ≥ 0`
montre que `s` est une valeur singulière de `T` : en appliquant `T*` à
`T v = s • w` on obtient `(T* ∘ₗ T) v = s² • v`. -/
theorem valeurSinguliere_of_schmidt_pair {T : E →ₗ[𝕜] F} {s : ℝ} (hs : 0 ≤ s)
    {v : E} {w : F} (hv : v ≠ 0) (h1 : T v = ((s : ℝ) : 𝕜) • w)
    (h2 : LinearMap.adjoint T w = ((s : ℝ) : 𝕜) • v) :
    valeurSinguliere T s := by
  refine ⟨hs, ?_⟩
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨v, ?_, hv⟩
  rw [Module.End.mem_eigenspace_iff, LinearMap.comp_apply, h1, map_smul, h2, smul_smul,
    RCLike.ofReal_pow, pow_two]

/-- **Axler 7.69 (sens direct)** — si `S` est une isométrie, toute valeur
singulière de `S` vaut `1` : par 7.49, `S* ∘ₗ S = id`, dont la seule valeur
propre est `1`. -/
theorem isometrie_valeursSingulieres_eq_one {S : E →ₗ[𝕜] F} (hS : isometrie S)
    {s : ℝ} (hs : valeurSinguliere S s) : s = 1 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hs.2)
  have hvec : (LinearMap.adjoint S ∘ₗ S) v = ((s ^ 2 : ℝ) : 𝕜) • v :=
    Module.End.mem_eigenspace_iff.mp hv
  rw [isometrie_adjoint_comp hS, LinearMap.id_apply] at hvec
  have hcast : ((s ^ 2 : ℝ) : 𝕜) = ((s : ℝ) : 𝕜) ^ 2 := by rw [RCLike.ofReal_pow]
  have hμ : ((s ^ 2 : ℝ) : 𝕜) = 1 := by
    have hsub : (((s ^ 2 : ℝ) : 𝕜) - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvec]; simp
    rcases (smul_eq_zero.mp hsub) with h | hv0'
    · exact sub_eq_zero.mp h
    · exact absurd hv0' hv0
  have hsq : s ^ 2 = 1 := by
    have : ((s ^ 2 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by rw [hμ]; simp
    exact_mod_cast this
  rcases (sq_eq_one_iff.mp hsq) with h | h
  · exact h
  · have hsle : s ≤ 0 := by rw [h]; norm_num
    exact absurd (le_antisymm hsle hs.1) (by rw [h]; norm_num)

/-- **Vers 7.70** — `T* ∘ₗ T` est auto-adjoint : l'adjoint d'une composée
est la composée renversée des adjoints, et `T** = T`. -/
theorem auto_adjoint_adjoint_comp_self (T : E →ₗ[𝕜] F) :
    auto_adjoint (LinearMap.adjoint T ∘ₗ T) := by
  rw [auto_adjoint_iff_adjoint, adjoint_comp, adjoint_adjoint]

/-- **Vers 7.70** — `T* ∘ₗ T` est positif, pour `T : E →ₗ[𝕜] F` quelconque
(généralisation de 7.38 (f) ⇒ (a) aux opérateurs entre espaces distincts) :
`⟪T* (T x), x⟫ = ⟪T x, T x⟫ ≥ 0`. -/
theorem positif_adjoint_comp_self_general (T : E →ₗ[𝕜] F) :
    positif (LinearMap.adjoint T ∘ₗ T) := by
  rw [positif_iff]
  refine ⟨auto_adjoint_adjoint_comp_self T, fun x => ?_⟩
  have h1 : inner 𝕜 (LinearMap.adjoint T (T x)) x = inner 𝕜 (T x) (T x) := by
    rw [LinearMap.adjoint_inner_left]
  rw [LinearMap.comp_apply, h1, inner_self_eq_norm_sq]
  positivity

/-- **Vers 7.70** — pour un vecteur propre unitaire `v` de `T* ∘ₗ T` de
valeur propre réelle `μ`, `‖T v‖² = μ`. -/
theorem norm_sq_T_of_eigenvector_adjoint_comp_self {T : E →ₗ[𝕜] F} {μ : ℝ}
    {v : E} (hv : (LinearMap.adjoint T ∘ₗ T) v = (μ : 𝕜) • v) (hv1 : ‖v‖ = 1) :
    ‖T v‖ ^ 2 = μ := by
  have h1 : inner 𝕜 (T v) (T v) = inner 𝕜 ((LinearMap.adjoint T) (T v)) v :=
    (LinearMap.adjoint_inner_left T v (T v)).symm
  have hcast : (starRingEnd 𝕜) (μ : 𝕜) = (μ : 𝕜) := by simp
  rw [← LinearMap.comp_apply, hv, inner_smul_left, hcast, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, hv1] at h1
  simp at h1
  exact_mod_cast h1

/-- **Vers 7.70** — les valeurs propres de `T* ∘ₗ T`, lues dans une base
orthonormée de vecteurs propres, sont non négatives : ce sont des carrés
de normes. -/
theorem eigenvalues_adjoint_comp_self_nonneg (T : E →ₗ[𝕜] F) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (μ : Fin (Module.finrank 𝕜 E) → ℝ),
      (∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (μ i : 𝕜) • b i) ∧ ∀ i, 0 ≤ μ i := by
  obtain ⟨b, μ, hμ⟩ :=
    auto_adjoint_orthonormalBasis_eigenvectors (LinearMap.adjoint T ∘ₗ T)
      (auto_adjoint_adjoint_comp_self T)
  refine ⟨b, μ, hμ, fun i => ?_⟩
  have hn := norm_sq_T_of_eigenvector_adjoint_comp_self (hμ i) (b.orthonormal.norm_eq_one i)
  rw [← hn]
  positivity

/-- **Vers 7.70** — les images par `T` de vecteurs propres de `T* ∘ₗ T`
pour des valeurs propres distinctes sont orthogonales :
`⟪T v, T w⟫ = μ ⟪v, w⟫ = ν ⟪v, w⟫`, d'où `⟪v, w⟫ = 0` dès que `μ ≠ ν`. -/
theorem inner_T_of_eigenvectors_adjoint_comp_self {T : E →ₗ[𝕜] F} {μ ν : ℝ}
    {v w : E} (hμ : (LinearMap.adjoint T ∘ₗ T) v = (μ : 𝕜) • v)
    (hν : (LinearMap.adjoint T ∘ₗ T) w = (ν : 𝕜) • w) (hμν : μ ≠ ν) :
    inner 𝕜 (T v) (T w) = 0 := by
  have step : ∀ {a b : E} {ρ : ℝ}, (LinearMap.adjoint T ∘ₗ T) a = (ρ : 𝕜) • a →
      inner 𝕜 (T a) (T b) = (ρ : 𝕜) * inner 𝕜 a b := by
    intro a b ρ ha
    rw [LinearMap.comp_apply] at ha
    have hcast : (starRingEnd 𝕜) (ρ : 𝕜) = (ρ : 𝕜) := by simp
    rw [← LinearMap.adjoint_inner_left T b (T a), ha, inner_smul_left, hcast]
  have h2 := step (b := w) hμ
  have h1 : inner 𝕜 (T v) (T w) = (ν : 𝕜) * inner 𝕜 v w := by
    have hcast : (starRingEnd 𝕜) (ν : 𝕜) = (ν : 𝕜) := by simp
    rw [← inner_conj_symm, step (b := v) hν, map_mul, hcast, inner_conj_symm]
  have hdiff : ((ν : ℝ) : 𝕜) * inner 𝕜 v w = (μ : 𝕜) * inner 𝕜 v w := by rw [← h1, h2]
  have hsub : (((ν : ℝ) : 𝕜) - (μ : 𝕜)) * inner 𝕜 v w = 0 := by
    rw [sub_mul, hdiff, sub_self]
  rcases mul_eq_zero.mp hsub with h | h
  · have : ((ν : ℝ) : 𝕜) = (μ : 𝕜) := sub_eq_zero.mp h
    exact absurd (by exact_mod_cast this : ν = μ) (Ne.symm hμν)
  · rw [h1, h]
    simp

/-- **Vers 7.70** — si `a` est un vecteur propre de `T* ∘ₗ T` de valeur
propre réelle `μ`, alors `⟪T a, T b⟫ = μ ⟪a, b⟫` pour tout `b` :
`⟪T a, T b⟫ = ⟪T* (T a), b⟫`. -/
theorem inner_T_of_eigenvector {T : E →ₗ[𝕜] F} {μ : ℝ} {a : E}
    (ha : (LinearMap.adjoint T ∘ₗ T) a = (μ : 𝕜) • a) (b : E) :
    inner 𝕜 (T a) (T b) = (μ : 𝕜) * inner 𝕜 a b := by
  rw [LinearMap.comp_apply] at ha
  have hcast : (starRingEnd 𝕜) (μ : 𝕜) = (μ : 𝕜) := by simp
  rw [← LinearMap.adjoint_inner_left T b (T a), ha, inner_smul_left, hcast]

/-- **Axler 7.70** — décomposition en valeurs singulières : pour `T : E →ₗ[𝕜] F`
entre espaces de dimension finie, il existe une base orthonormée `e` de `E`,
des nombres réels `s i ≥ 0` et des vecteurs `f i` de `F`, orthonormés sur
l'ensemble des `i` où `s i ≠ 0`, tels que
`T v = ∑ i, (s i : 𝕜) • ⟪e i, v⟫ • f i` pour tout `v`
(coefficient `⟪e i, v⟫`, linéaire en `v`, convention de Mathlib). On prend `e` base
orthonormée de vecteurs propres de `T* ∘ₗ T`, `s i = √μ i` et
`f i = (s i)⁻¹ • T (e i)` quand `s i ≠ 0` (0 sinon) ; les termes à `s i = 0`
s'évanouissent car `‖T (e i)‖² = μ i = 0`. -/
theorem singular_value_decomposition (T : E →ₗ[𝕜] F) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (s : Fin (Module.finrank 𝕜 E) → ℝ) (f : Fin (Module.finrank 𝕜 E) → F),
      (∀ i, 0 ≤ s i) ∧
      (∀ i, s i ≠ 0 → ∀ j, s j ≠ 0 → inner 𝕜 (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ v : E, T v = ∑ i, (s i : 𝕜) • inner 𝕜 (e i) v • f i) := by
  obtain ⟨b, μ, hμ, hμnonneg⟩ := eigenvalues_adjoint_comp_self_nonneg T
  set s : Fin (Module.finrank 𝕜 E) → ℝ := fun i => Real.sqrt (μ i) with hs_def
  set f : Fin (Module.finrank 𝕜 E) → F :=
    fun i => if h : s i ≠ 0 then ((s i : 𝕜))⁻¹ • T (b i) else 0 with hf_def
  have hs : ∀ i, s i = Real.sqrt (μ i) := fun i => rfl
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hμ_eq : ∀ i, μ i = (s i) ^ 2 := fun i => (Real.sq_sqrt (hμnonneg i)).symm
  have hf_pos : ∀ i, s i ≠ 0 → f i = ((s i : 𝕜))⁻¹ • T (b i) :=
    fun i hi => dif_pos hi
  refine ⟨b, s, f, hs_nonneg, ?_, ?_⟩
  · intro i hi j hj
    by_cases hEq : i = j
    · subst hEq
      rw [if_pos rfl]
      have hsK : (s i : 𝕜) ≠ 0 := by exact_mod_cast hi
      have hnorm : inner 𝕜 (T (b i)) (T (b i)) = ((s i : 𝕜)) ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          norm_sq_T_of_eigenvector_adjoint_comp_self (hμ i) (b.orthonormal.norm_eq_one i),
          hμ_eq i, RCLike.ofReal_pow]
      rw [hf_pos i hi, inner_smul_left, inner_smul_right, hnorm]
      have hcast : (starRingEnd 𝕜) (((s i : 𝕜))⁻¹) = ((s i : 𝕜))⁻¹ := by
        rw [map_inv₀]; simp
      rw [hcast]
      field_simp
    · rw [if_neg hEq, hf_pos i hi, hf_pos j hj, inner_smul_left, inner_smul_right,
        inner_T_of_eigenvector (hμ i) (b j), b.orthonormal.2 hEq, mul_zero]
      simp
  · intro v
    have hv : v = ∑ i, inner 𝕜 (b i) v • b i := by
      nth_rewrite 1 [← b.sum_repr v]
      apply Finset.sum_congr rfl
      intro i _
      rw [b.repr_apply_apply]
    nth_rewrite 1 [hv]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    by_cases hi : s i = 0
    · have hμ0 : μ i = 0 := by
        have h : (s i) ^ 2 = μ i := by rw [hs i]; exact Real.sq_sqrt (hμnonneg i)
        rw [hi] at h
        norm_num at h
        exact h.symm
      have hn : ‖T (b i)‖ ^ 2 = μ i :=
        norm_sq_T_of_eigenvector_adjoint_comp_self (hμ i) (b.orthonormal.norm_eq_one i)
      rw [hμ0, sq_eq_zero_iff, norm_eq_zero] at hn
      rw [hn, smul_zero, hi]
      simp
    · have hsK : (s i : 𝕜) ≠ 0 := by exact_mod_cast hi
      rw [hf_pos i hi, smul_smul, smul_smul, mul_comm (s i : 𝕜) (inner 𝕜 (b i) v),
        mul_assoc, mul_inv_cancel₀ hsK, mul_one]

end ValeursSingulieres

section NormesOperateurs

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [FiniteDimensional 𝕜 G]

/-- **Axler 7.86** — la norme d'un opérateur `T ∈ L(E, F)` : le supremum de
`‖T v‖` sur la boule unité. Délégation à la norme d'opérateur de Mathlib
(`ContinuousLinearMap.opNorm`), la section 7F d'Axler n'en donnant pas
d'autre définition ; le passage de `E →ₗ[𝕜] F` à `E →L[𝕜] F` passe par
`LinearMap.toContinuousLinearMap` (espace de dimension finie). -/
def normeOperateur (T : E →ₗ[𝕜] F) : ℝ :=
  ‖(T.toContinuousLinearMap : E →L[𝕜] F)‖

/-- La norme d'un opérateur est non négative. -/
theorem normeOperateur_nonneg (T : E →ₗ[𝕜] F) : 0 ≤ normeOperateur T :=
  norm_nonneg _

/-- **Axler 7.86 (conséquence)** — si `‖T v‖ ≤ M ‖v‖` pour tout `v`, alors
`‖T‖ ≤ M` : c'est la lecture « supremum sur la boule unité » de la
définition. -/
theorem normeOperateur_le_of_bound (T : E →ₗ[𝕜] F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ‖T v‖ ≤ M * ‖v‖) : normeOperateur T ≤ M :=
  ContinuousLinearMap.opNorm_le_bound (T.toContinuousLinearMap : E →L[𝕜] F) hM h

/-- **Exercice 7F.5** — sous-multiplicativité : `‖S ∘ₗ T‖ ≤ ‖S‖ ‖T‖`. -/
theorem normeOperateur_comp_le (S : F →ₗ[𝕜] G) (T : E →ₗ[𝕜] F) :
    normeOperateur (S ∘ₗ T) ≤ normeOperateur S * normeOperateur T := by
  have hcomp : (S ∘ₗ T).toContinuousLinearMap
      = (S.toContinuousLinearMap : F →L[𝕜] G).comp (T.toContinuousLinearMap : E →L[𝕜] F) := by
    ext v
    rfl
  simp only [normeOperateur]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **Exercice 7F.1** — inégalité triangulaire inversée :
`‖S‖ − ‖T‖ ≤ ‖S − T‖`. On écrit `S = (S − T) + T` et on applique
l'inégalité triangulaire, puis le symétrique. -/
theorem normeOperateur_sub_ge (S T : E →ₗ[𝕜] F) :
    normeOperateur S - normeOperateur T ≤ normeOperateur (S - T) := by
  have hsum : (S.toContinuousLinearMap : E →L[𝕜] F)
      = (S - T).toContinuousLinearMap + (T.toContinuousLinearMap : E →L[𝕜] F) := by
    simp only [map_sub]
    rw [sub_add_cancel]
  have h1 : normeOperateur S ≤ normeOperateur (S - T) + normeOperateur T := by
    simp only [normeOperateur]
    rw [hsum]
    exact norm_add_le _ _
  have hsum' : (T.toContinuousLinearMap : E →L[𝕜] F)
      = (T - S).toContinuousLinearMap + (S.toContinuousLinearMap : E →L[𝕜] F) := by
    simp only [map_sub]
    rw [sub_add_cancel]
  have h2 : normeOperateur T ≤ normeOperateur (T - S) + normeOperateur S := by
    simp only [normeOperateur]
    rw [hsum']
    exact norm_add_le _ _
  have hneg : (S - T).toContinuousLinearMap
      = -((T - S).toContinuousLinearMap : E →L[𝕜] F) := by
    simp only [map_sub, neg_sub]
  have heq : normeOperateur (T - S) = normeOperateur (S - T) := by
    simp only [normeOperateur]
    rw [hneg]
    exact (norm_neg _).symm
  linarith

end NormesOperateurs

section ValeursSingulieresMax

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- **7.82 (cœur)** — l'identité spectrale de `T* ∘ₗ T` : si `b` est une base
orthonormée de vecteurs propres de `T* ∘ₗ T` de valeurs propres `μ`, alors
`‖T v‖² = ∑ i, μ i ‖⟪b i, v⟫‖²`. C'est l'égalité que la preuve d'Axler
obtient en développant `T v` dans la décomposition en valeurs singulières ;
elle se démontre ici par le produit scalaire `⟪T* (T v), v⟫ = ‖T v‖²`. -/
theorem norm_sq_T_eq_sum_eigenvalues {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 E}
    {μ : Fin n → ℝ} {T : E →ₗ[𝕜] F}
    (hμ : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (μ i : 𝕜) • b i) (v : E) :
    ‖T v‖ ^ 2 = ∑ i, μ i * ‖inner 𝕜 (b i) v‖ ^ 2 := by
  have hv : v = ∑ i, inner 𝕜 (b i) v • b i := by
    nth_rewrite 1 [← b.sum_repr v]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.repr_apply_apply]
  have hSv : (LinearMap.adjoint T ∘ₗ T) v
      = ∑ i, (inner 𝕜 (b i) v) • ((μ i : 𝕜) • b i) := by
    nth_rewrite 1 [hv]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hμ]
  have hid : inner 𝕜 (T v) (T v) = inner 𝕜 ((LinearMap.adjoint T ∘ₗ T) v) v := by
    rw [LinearMap.comp_apply]
    exact (LinearMap.adjoint_inner_left T v (T v)).symm
  have hinner : inner 𝕜 ((LinearMap.adjoint T ∘ₗ T) v) v
      = ↑(∑ i, μ i * ‖inner 𝕜 (b i) v‖ ^ 2) := by
    rw [hSv, sum_inner]
    calc ∑ i, inner 𝕜 ((inner 𝕜 (b i) v) • ((μ i : 𝕜) • b i)) v
        = ∑ i, ↑(μ i * ‖inner 𝕜 (b i) v‖ ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
            ← mul_assoc, mul_comm (starRingEnd 𝕜 (inner 𝕜 (b i) v)) (μ i : 𝕜),
            mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      _ = ↑(∑ i, μ i * ‖inner 𝕜 (b i) v‖ ^ 2) := by
          rw [← RCLike.ofReal_sum]
  have h2 : (↑‖T v‖ : 𝕜) ^ 2 = ↑(∑ i, μ i * ‖inner 𝕜 (b i) v‖ ^ 2) := by
    rw [← inner_self_eq_norm_sq_to_K, hid, hinner]
  rw [← RCLike.ofReal_pow] at h2
  exact_mod_cast h2

/-- **7.82** — la borne supérieure : si toutes les valeurs propres de
`T* ∘ₗ T` sont majorées par `M`, alors `‖T v‖² ≤ M ‖v‖²` pour tout `v`
(c'est l'inégalité de Bessel appliquée au spectre). -/
theorem norm_sq_T_le_of_eigenvalue_bound {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 E}
    {μ : Fin n → ℝ} {T : E →ₗ[𝕜] F} {M : ℝ}
    (hμ : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (μ i : 𝕜) • b i)
    (hM : ∀ i, μ i ≤ M) (v : E) :
    ‖T v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  rw [norm_sq_T_eq_sum_eigenvalues hμ v]
  calc ∑ i, μ i * ‖inner 𝕜 (b i) v‖ ^ 2
      ≤ ∑ i, M * ‖inner 𝕜 (b i) v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
    _ = M * (∑ i, ‖inner 𝕜 (b i) v‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ = M * ‖v‖ ^ 2 := by rw [b.sum_sq_norm_inner_right]

/-- **7.82 / 7.84** — la norme de l'opérateur est majorée par la racine de la
borne supérieure du spectre de `T* ∘ₗ T`. -/
theorem normeOperateur_le_sqrt_of_bound (T : E →ₗ[𝕜] F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ‖T v‖ ^ 2 ≤ M * ‖v‖ ^ 2) : normeOperateur T ≤ Real.sqrt M := by
  refine normeOperateur_le_of_bound T (Real.sqrt_nonneg M) ?_
  intro v
  have hsq : (Real.sqrt M * ‖v‖) ^ 2 = M * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM]
  have h1 : ‖T v‖ ^ 2 ≤ (Real.sqrt M * ‖v‖) ^ 2 := by
    rw [hsq]
    exact h v
  have hpos : 0 ≤ Real.sqrt M * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg v)
  nlinarith [norm_nonneg (T v)]

/-- **7.82** — même énoncé que `normeOperateur_le_sqrt_of_bound`, avec la
borne `M` donnée comme majorant des valeurs propres de `T* ∘ₗ T`. -/
theorem normeOperateur_le_sqrt_of_eigenvalue_bound {n : ℕ}
    {b : OrthonormalBasis (Fin n) 𝕜 E} {μ : Fin n → ℝ} {T : E →ₗ[𝕜] F} {M : ℝ}
    (hμ : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (μ i : 𝕜) • b i)
    (hM : ∀ i, μ i ≤ M) (hM0 : 0 ≤ M) :
    normeOperateur T ≤ Real.sqrt M :=
  normeOperateur_le_sqrt_of_bound T hM0
    (fun v => norm_sq_T_le_of_eigenvalue_bound hμ hM v)

/-- **7.84 / 7.85 (borne inférieure)** — si `v` est un vecteur propre unitaire
de `T* ∘ₗ T` de valeur propre `μ`, alors `√μ ≤ ‖T‖` : la valeur `‖T v‖` est
atteinte sur la boule unité. -/
theorem sqrt_eigenvalue_le_normeOperateur {T : E →ₗ[𝕜] F} {μ : ℝ} {v : E}
    (hv : (LinearMap.adjoint T ∘ₗ T) v = (μ : 𝕜) • v) (hv1 : ‖v‖ = 1) :
    Real.sqrt μ ≤ normeOperateur T := by
  have hsq : ‖T v‖ ^ 2 = μ :=
    norm_sq_T_of_eigenvector_adjoint_comp_self hv hv1
  have hle : ‖T v‖ ≤ normeOperateur T := by
    have h := ContinuousLinearMap.le_opNorm (T.toContinuousLinearMap : E →L[𝕜] F) v
    rw [hv1, mul_one] at h
    exact h
  have hμ : μ ≤ (normeOperateur T) ^ 2 := by
    rw [← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc Real.sqrt μ ≤ Real.sqrt ((normeOperateur T) ^ 2) := Real.sqrt_le_sqrt hμ
    _ = normeOperateur T := Real.sqrt_sq (normeOperateur_nonneg T)

/-- **7.84 / 7.85** — la norme de l'opérateur vaut la racine de la plus grande
valeur propre de `T* ∘ₗ T` : borne supérieure (7.82) et borne inférieure
atteinte en un vecteur propre unitaire associé. -/
theorem normeOperateur_eq_sqrt_max_eigenvalue {n : ℕ}
    {b : OrthonormalBasis (Fin n) 𝕜 E} {μ : Fin n → ℝ} {T : E →ₗ[𝕜] F}
    (hn : Nonempty (Fin n))
    (hμ : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (μ i : 𝕜) • b i)
    (hμnn : ∀ i, 0 ≤ μ i) :
    ∃ i₀, (∀ i, μ i ≤ μ i₀) ∧ normeOperateur T = Real.sqrt (μ i₀) := by
  haveI := hn
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  refine ⟨i₀, fun i => hi₀ i (Finset.mem_univ i), ?_⟩
  apply le_antisymm
  · exact normeOperateur_le_sqrt_of_eigenvalue_bound hμ
      (fun i => hi₀ i (Finset.mem_univ i)) (hμnn i₀)
  · exact sqrt_eigenvalue_le_normeOperateur (hμ i₀) (b.orthonormal.norm_eq_one i₀)

end ValeursSingulieresMax

end

end Linear
