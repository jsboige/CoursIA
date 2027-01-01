/-
  Linear.Matrices — marche 3 (chapitre 3 d'Axler, section 3.C)
  ============================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Pedagogie-Proves\2024 -
  Axler - Linear Algebra Done Right (Springer, 4e edition, CC BY-NC 4.0,
  version 30 oct 2026).pdf`. Chaque énoncé cite son numéro dans le livre ;
  la numérotation suit la 4e édition (elle diffère de la 3e).

  Périmètre de cette marche : 3.C (matrices : matrice d'une application
  linéaire 3.31, addition et multiplication scalaire 3.34-3.40, produit
  matriciel 3.41-3.51, rang des colonnes et des lignes 3.52, transposée 3.54,
  factorisation colonne-ligne 3.56, égalité des rangs 3.57, rang 3.58). Les
  exercices 3C.8, 3C.9, 3C.11, 3C.12, 3C.14, 3C.15, 3C.16 et 3C.17 sont
  prouvés, ainsi que 3C.5. Restent
  pour des tranches suivantes : 3.E (produits et quotients), 3.F (dualité),
  ainsi que le théorème d'extension 3.4 (`Basis.constr`), qui suppose ce
  vocabulaire.

  Ce fichier distille l'ORDRE d'Axler, pas son texte : les définitions
  d'Axler sont portées par les organes natifs de Mathlib, que la marche
  déclare et cite, jamais redéfinies. Aucune ligne n'est recopiée des
  compagnons (rkirov/linear-algebra-done-right-lean, Apache-2.0 déclaré
  dans son README amont ; blanketism/Axler-Solutions, CC BY 4.0 déclarée
  dans son README amont), consultés seulement pour comparer les
  progressions.

  Correspondance Axler → Mathlib :
  - matrice m×n à coefficients dans K (Axler 3.29) → `Matrix m n K`
    (`m → n → K`), l'entrée A_{j,k} est `A j k` ;
  - matrice ℳ(T) d'une application linéaire (Axler 3.31) →
    `LinearMap.toMatrix v w T` (lignes indexées par la base `w` de W,
    colonnes par la base `v` de V ; `LinearMap.toMatrix_apply`) ;
  - addition et multiplication scalaire (Axler 3.34, 3.36) → les instances
    `Add` / `SMul` de `Matrix`, point par point ;
  - produit matriciel (Axler 3.41) → `Matrix.mul` (`Matrix.mul_apply`) ;
  - rang des colonnes et des lignes (Axler 3.52) → `Matrix.rank`, défini
    comme `finrank K (LinearMap.range A.mulVecLin)` et égal au `finrank` de
    l'envergement des colonnes (`Matrix.rank_eq_finrank_span_cols`) ou des
    lignes (`Matrix.rank_eq_finrank_span_row`) ;
  - transposée (Axler 3.54) → `Matrix.transpose` (notation `Aᵀ`) ;
  - multiplication matrice-vecteur (Axler 3.48, 3.50) → `Matrix.mulVec`
    (notation `A *ᵥ b`) ; vecteur-matrice (Axler 3C.8, 3C.9) →
    `Matrix.vecMul` (notation `a ᵥ* B`).

  Cette tranche est FR seule ; les jumeaux `_en` (convention #4980) sont une
  tranche suivante, comme pour les marches 1 et 2.
-/
import Mathlib

namespace Linear

-- Les organes cités vivent sous `Matrix` (rank, mulVec, vecMul, transpose,
-- row, col), `LinearMap` (toMatrix), `Submodule` (span, finrank) et `Module`
-- (finrank).
open Matrix LinearMap Submodule Module

variable {K : Type*} [Field K]

/-! ### 3.C — Matrices (Axler 3.29-3.58)

Axler définit une matrice (3.29) comme un tableau `m × n` de scalaires et la
matrice `ℳ(T)` d'une application linéaire (3.31) relative à deux bases.
Mathlib porte la même définition (`Matrix m n K`) et l'équivalence linéaire
`LinearMap.toMatrix` entre `ℒ(V, W)` et les matrices ; cette section déclare
les énoncés dans l'ordre du livre. -/

section DimensionMatrices

/-- **Axler 3.40** (« dim F^{m,n} = mn ») : l'espace des matrices `m × n` à
coefficients dans `K` a pour dimension `m * n`. Organe Mathlib :
`Module.finrank_matrix`. -/
theorem dimension_espace_matrices (m n : ℕ) :
    finrank K (Matrix (Fin m) (Fin n) K) = m * n := by
  rw [Module.finrank_matrix (R := K) (M := K) (m := Fin m) (n := Fin n)]
  simp

end DimensionMatrices

section MatriceDUneApplication

variable {m n : ℕ} {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **Axler 3.31** (« matrix of a linear map, ℳ(T) ») : l'entrée `(j, k)` de
la matrice de `T` relative aux bases `v` de `V` et `w` de `W` est le
coefficient de `w j` dans `T (v k)`. Organe Mathlib :
`LinearMap.toMatrix_apply`. -/
theorem entree_matrice_application (v : Basis (Fin n) K V) (w : Basis (Fin m) K W)
    (T : V →ₗ[K] W) (j : Fin m) (k : Fin n) :
    LinearMap.toMatrix v w T j k = w.repr (T (v k)) j :=
  LinearMap.toMatrix_apply v w T j k

/-- **Axler 3.31** (lecture par colonnes) : la `k`-ième colonne de `ℳ(T)` est
la liste des coefficients de `T (v k)` dans la base `w` :
`T (v k) = ∑ j, (ℳ(T))_{j,k} • w j`. Organe Mathlib : `Matrix.toLin_self`
appliqué à `Matrix.toLin_toMatrix`. -/
theorem action_sur_les_bases (v : Basis (Fin n) K V) (w : Basis (Fin m) K W)
    (T : V →ₗ[K] W) (k : Fin n) :
    T (v k) = ∑ j, LinearMap.toMatrix v w T j k • w j := by
  conv_lhs => rw [← Matrix.toLin_toMatrix v w T]
  exact Matrix.toLin_self v w (LinearMap.toMatrix v w T) k

/-- **Axler 3.35** (« matrix of the sum of linear maps ») :
`ℳ(S + T) = ℳ(S) + ℳ(T)`. Organe Mathlib : `LinearMap.toMatrix` est une
équivalence linéaire ; `map_add`. -/
theorem matrice_somme (v : Basis (Fin n) K V) (w : Basis (Fin m) K W)
    (S T : V →ₗ[K] W) :
    LinearMap.toMatrix v w (S + T) = LinearMap.toMatrix v w S + LinearMap.toMatrix v w T :=
  map_add (LinearMap.toMatrix v w) S T

/-- **Axler 3.38** (« the matrix of a scalar times a linear map ») :
`ℳ(λT) = λℳ(T)`. Organe Mathlib : `LinearMap.toMatrix` est linéaire ;
`map_smul`. -/
theorem matrice_scalaire (c : K) (v : Basis (Fin n) K V) (w : Basis (Fin m) K W)
    (T : V →ₗ[K] W) :
    LinearMap.toMatrix v w (c • T) = c • LinearMap.toMatrix v w T :=
  map_smul (LinearMap.toMatrix v w) c T

end MatriceDUneApplication

section OperationsMatricielles

variable {m n p q : ℕ}

/-- **Axler 3.34** (« matrix addition ») : la somme de deux matrices se fait
entrée par entrée, `(A + B)_{j,k} = A_{j,k} + B_{j,k}`. Dans Mathlib,
`Matrix m n K` hérite de l'addition point par point de `m → n → K`
(`LinearAlgebra/Matrix/Defs.lean`, instance `add`). -/
theorem addition_entree_par_entree (A B : Matrix (Fin m) (Fin n) K)
    (j : Fin m) (k : Fin n) :
    (A + B) j k = A j k + B j k := rfl

/-- **Axler 3.36** (« scalar multiplication of a matrix ») : la
multiplication par un scalaire se fait entrée par entrée,
`(λA)_{j,k} = λ A_{j,k}`. -/
theorem scalaire_entree_par_entree (c : K) (A : Matrix (Fin m) (Fin n) K)
    (j : Fin m) (k : Fin n) :
    (c • A) j k = c * A j k := rfl

/-- **Axler 3.41** (« matrix multiplication ») : l'entrée `(j, k)` du
produit `AB` est `∑ r, A_{j,r} B_{r,k}`. Organe Mathlib :
`Matrix.mul_apply`. -/
theorem multiplication_entree (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (j : Fin m) (k : Fin p) :
    (A * B) j k = ∑ r, A j r * B r k :=
  Matrix.mul_apply

/-- **Axler 3.43** (« matrix of product of linear maps ») : pour
`T : U →ₗ V` et `S : V →ₗ W`, `ℳ(ST) = ℳ(S) ℳ(T)` (bases `u`, `v`, `w`
accordées). Organe Mathlib : `LinearMap.toMatrix_comp`. -/
theorem matrice_composition {U V W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (u : Basis (Fin p) K U) (v : Basis (Fin n) K V) (w : Basis (Fin m) K W)
    (T : U →ₗ[K] V) (S : V →ₗ[K] W) :
    LinearMap.toMatrix u w (S.comp T) =
      LinearMap.toMatrix v w S * LinearMap.toMatrix u v T :=
  LinearMap.toMatrix_comp u v w S T

/-- **Axler 3.46** (« entry of matrix product equals row times column ») :
`(AB)_{j,k} = A_{j,·} B_{·,k}`. Voir aussi `Matrix.mul_apply'` (même
entrée, écrite ligne × fonction-colonne) ; ici la preuve déplie
`Matrix.mul_apply`, puis `dotProduct`, `Matrix.row_apply` et
`Matrix.col_apply`. -/
theorem entree_produit_ligne_colonne (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (j : Fin m) (k : Fin p) :
    (A * B) j k = A.row j ⬝ᵥ B.col k := by
  rw [Matrix.mul_apply]
  simp [dotProduct, Matrix.row_apply, Matrix.col_apply]

/-- **Axler 3.48** (« column of matrix product equals matrix times column ») :
`(AB)_{·,k} = A B_{·,k}`. Organe Mathlib : `Matrix.mulVec`. -/
theorem colonne_produit (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (k : Fin p) :
    (A * B).col k = A *ᵥ B.col k := by
  ext j
  simp [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Matrix.col_apply]

/-- **Axler 3.50** (« linear combination of columns ») : `A b` est la
combinaison linéaire des colonnes de `A` de coefficients `b_k`. Organe
Mathlib : `Matrix.mulVec`. -/
theorem combinaison_lineaire_colonnes (A : Matrix (Fin m) (Fin n) K)
    (b : Fin n → K) :
    A *ᵥ b = ∑ k, b k • A.col k := by
  ext j
  simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply,
    Matrix.col_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Axler 3.51(a)** (« matrix multiplication as linear combinations of
columns ») : la `k`-ième colonne de `CR` est la combinaison linéaire des
colonnes de `C` de coefficients la `k`-ième colonne de `R`. -/
theorem produit_combinaison_colonnes (C : Matrix (Fin m) (Fin p) K)
    (R : Matrix (Fin p) (Fin n) K) (k : Fin n) :
    (C * R).col k = ∑ r, R r k • C.col r := by
  rw [colonne_produit C R k]
  simpa [Matrix.col_apply] using combinaison_lineaire_colonnes C (R.col k)

/-- **Axler 3.51(b)** (« matrix multiplication as linear combinations of
rows ») : la `j`-ième ligne de `CR` est la combinaison linéaire des lignes
de `R` de coefficients la `j`-ième ligne de `C`. -/
theorem produit_combinaison_lignes (C : Matrix (Fin m) (Fin p) K)
    (R : Matrix (Fin p) (Fin n) K) (j : Fin m) :
    (C * R).row j = ∑ r, C j r • R.row r := by
  ext k
  simp only [Matrix.row_apply, Matrix.mul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- **Axler 3.52** (« column rank ») : le rang des colonnes de `A` est la
dimension de l'envergement de ses colonnes dans `K^m`. Organe Mathlib :
`Matrix.rank_eq_finrank_span_cols` — le rang `Matrix.rank` de Mathlib
(défini par `finrank K (LinearMap.range A.mulVecLin)`) coïncide avec le rang
des colonnes. -/
theorem rang_egal_rang_colonnes (A : Matrix (Fin m) (Fin n) K) :
    A.rank = finrank K (Submodule.span K (Set.range A.col)) :=
  Matrix.rank_eq_finrank_span_cols A

/-- **Axler 3.52** (« row rank ») : le rang des lignes, dimension de
l'envergement des lignes dans `K^n`. Organe Mathlib :
`Matrix.rank_eq_finrank_span_row`. -/
theorem rang_egal_rang_lignes (A : Matrix (Fin m) (Fin n) K) :
    A.rank = finrank K (Submodule.span K (Set.range A.row)) :=
  Matrix.rank_eq_finrank_span_row A

omit [Field K] in
/-- **Axler 3.54** (« transpose, Aᵗ ») : la transposée échange les indices,
`(Aᵀ)_{k,j} = A_{j,k}`. Organe Mathlib : `Matrix.transpose_apply`. -/
theorem transpose_entree (A : Matrix (Fin m) (Fin n) K) (j : Fin m) (k : Fin n) :
    Aᵀ k j = A j k :=
  Matrix.transpose_apply A k j

/-- **Axler 3.56** (« column–row factorization ») : si le rang des colonnes
`c` de `A` est au moins 1, il existe une matrice `C` de taille `m × c` et une
matrice `R` de taille `c × n` telles que `A = CR`. Preuve : les colonnes de
`C` sont une base de l'espace engendré par les colonnes de `A`
(`Module.finBasisOfFinrankEq` sur `span K (Set.range A.col)`), chaque colonne
de `A` s'écrit dans cette base (`Basis.sum_repr`) et ses coefficients forment
la colonne correspondante de `R`. -/
theorem factorisation_colonne_ligne (A : Matrix (Fin m) (Fin n) K)
    (_hc : 1 ≤ A.rank) :
    ∃ (C : Matrix (Fin m) (Fin A.rank) K) (R : Matrix (Fin A.rank) (Fin n) K),
      A = C * R := by
  classical
  let W : Submodule K (Fin m → K) := Submodule.span K (Set.range A.col)
  have hW : finrank K W = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  let b : Basis (Fin A.rank) K W := Module.finBasisOfFinrankEq K W hW
  have hcol : ∀ k, A.col k ∈ W := fun k => Submodule.subset_span (Set.mem_range_self k)
  refine ⟨Matrix.of (fun j r => ((b r : W) : Fin m → K) j),
    Matrix.of (fun r k => b.repr ⟨A.col k, hcol k⟩ r), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  have hsum : ∑ r, b.repr (⟨A.col k, hcol k⟩ : W) r • ((b r : W) : Fin m → K)
      = A.col k := by
    have h := b.sum_repr (⟨A.col k, hcol k⟩ : W)
    have h' := congrArg (fun y : W => (y : Fin m → K)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    exact h'
  have hjk : ∑ r, b.repr (⟨A.col k, hcol k⟩ : W) r * ((b r : W) : Fin m → K) j
      = A j k := by
    have h := congrFun hsum j
    simpa [Finset.sum_apply, smul_eq_mul, Matrix.col_apply] using h
  simp only [Matrix.of_apply]
  rw [← hjk]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **Axler 3.57** (« column rank equals row rank ») : le rang des colonnes
égale le rang des lignes. Organe Mathlib : les deux caractérisations de
`Matrix.rank` (`Matrix.rank_eq_finrank_span_cols`,
`Matrix.rank_eq_finrank_span_row`). -/
theorem rang_colonnes_egal_rang_lignes (A : Matrix (Fin m) (Fin n) K) :
    finrank K (Submodule.span K (Set.range A.col)) =
      finrank K (Submodule.span K (Set.range A.row)) := by
  rw [← Matrix.rank_eq_finrank_span_cols A, ← Matrix.rank_eq_finrank_span_row A]

/-- **Axler 3.58** (« rank ») : le rang de `A` est le rang de ses colonnes ;
Mathlib le définit comme `finrank K (LinearMap.range A.mulVecLin)`
(`Matrix.rank`). -/
theorem definition_rang (A : Matrix (Fin m) (Fin n) K) :
    A.rank = finrank K (LinearMap.range A.mulVecLin) := rfl

/-- **Axler 3.54/3.57** : la transposition conserve le rang,
`(Aᵀ).rank = A.rank`. Organe Mathlib : `Matrix.rank_transpose`. -/
theorem rang_transposee (A : Matrix (Fin m) (Fin n) K) :
    Aᵀ.rank = A.rank :=
  Matrix.rank_transpose A

end OperationsMatricielles

/-- Base indexée par `Fin (finrank K M)` d'un module de dimension finie :
`Basis.ofVectorSpace` fournit une base à index abstrait ; la
cardinalité de cet index vaut `finrank` (`finrank_eq_card_basis`), donc
`Fintype.equivFinOfCardEq` la re-indexe sur `Fin (finrank K M)`. -/
lemma fin_basis (M : Type*) [AddCommGroup M] [Module K M] [Module.Finite K M] :
    Nonempty (Basis (Fin (finrank K M)) K M) := by
  let b := Basis.ofVectorSpace K M
  have hcard : Fintype.card (Basis.ofVectorSpaceIndex K M) = finrank K M :=
    (finrank_eq_card_basis b).symm
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hcard)⟩

/-! ### Exercices du chapitre 3, section 3.C (Axler, « Exercises 3C »)

Neuf exercices prouvés (3C.8, 3C.9, 3C.11, 3C.12, 3C.14, 3C.15 délégués
aux organes Mathlib, et 3C.5, 3C.16, 3C.17 prouvés ici) ; le lake ne
compte plus de sorry-cible dans ce fichier. -/

section Exercices3C

variable {m n p q : ℕ} {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Exercice **Axler 3C.8** (version ligne de 3.48) : la `j`-ième ligne de
`AB` est le produit de la `j`-ième ligne de `A` par `B`. Organe Mathlib :
`Matrix.mul_apply_eq_vecMul`. -/
theorem exercice_3C_8 (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (j : Fin m) :
    (A * B).row j = A.row j ᵥ* B := by
  ext k
  rw [Matrix.row_apply, Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [Matrix.row_apply]

/-- Exercice **Axler 3C.9** (version ligne de 3.50) : le produit d'un
vecteur-ligne `a` par `B` est la combinaison linéaire des lignes de `B` de
coefficients `a`. -/
theorem exercice_3C_9 (a : Fin m → K) (B : Matrix (Fin m) (Fin n) K) :
    a ᵥ* B = ∑ r, a r • B.row r := by
  ext k
  simp only [Matrix.vecMul_apply_eq_sum, Finset.sum_apply, Pi.smul_apply,
    Matrix.row_apply, smul_eq_mul]

/-- Exercice **Axler 3C.11** (distributivité gauche) : `A(B + C) = AB + AC`. -/
theorem exercice_3C_11_gauche (A : Matrix (Fin m) (Fin n) K)
    (B C : Matrix (Fin n) (Fin p) K) :
    A * (B + C) = A * B + A * C :=
  Matrix.mul_add A B C

/-- Exercice **Axler 3C.11** (distributivité droite) : `(D + E)F = DF + EF`. -/
theorem exercice_3C_11_droite (D E : Matrix (Fin m) (Fin n) K)
    (F : Matrix (Fin n) (Fin p) K) :
    (D + E) * F = D * F + E * F :=
  Matrix.add_mul D E F

/-- Exercice **Axler 3C.12** (associativité) : `(AB)C = A(BC)`. -/
theorem exercice_3C_12 (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin p) (Fin q) K) :
    (A * B) * C = A * (B * C) :=
  Matrix.mul_assoc A B C

/-- Exercice **Axler 3C.14** (linéarité de la transposée, somme) :
`(A + B)ᵀ = Aᵀ + Bᵀ`. -/
theorem exercice_3C_14_somme (A B : Matrix (Fin m) (Fin n) K) :
    (A + B)ᵀ = Aᵀ + Bᵀ :=
  Matrix.transpose_add A B

/-- Exercice **Axler 3C.14** (linéarité de la transposée, scalaire) :
`(λA)ᵀ = λ Aᵀ`. -/
theorem exercice_3C_14_scalaire (c : K) (A : Matrix (Fin m) (Fin n) K) :
    (c • A)ᵀ = c • Aᵀ :=
  Matrix.transpose_smul c A

/-- Exercice **Axler 3C.15** (transposée d'un produit) :
`(AC)ᵀ = Cᵀ Aᵀ`. -/
theorem exercice_3C_15 (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin n) (Fin p) K) :
    (A * C)ᵀ = Cᵀ * Aᵀ :=
  Matrix.transpose_mul A C

/-- Exercice **Axler 3C.5** : pour `T ∈ ℒ(V, W)` avec `V` et `W` de
dimension finie, il existe une base `v` de `V` et une base `w` de `W`
telles que toutes les entrées de `ℳ(T)` soient nulles sauf un bloc
diagonal de `dim range T` entrées égales à 1 : l'entrée `(j, k)` vaut 1 si
`j = k < dim range T`, 0 sinon.

Preuve : compléments `S` de `ker T` et `U` de `range T`. La restriction de
`T` à `S` est une équivalence linéaire sur `range T` ; on transporte une
base de `range T` sur `S`, on combine avec une base de `ker T` (resp. de
`U`) par `Basis.prod` et `Submodule.prodEquivOfIsCompl`, puis on re-indexe
sur `Fin` par `finSumFinEquiv` et le théorème du rang
(`finrank_range_add_finrank_ker`). Les entrées se lisent ensuite par
`Basis.repr_self_apply`. -/
theorem exercice_3C_5 (T : V →ₗ[K] W) [Module.Finite K V] [Module.Finite K W] :
    ∃ (v : Basis (Fin (finrank K V)) K V) (w : Basis (Fin (finrank K W)) K W),
      ∀ (j : Fin (finrank K W)) (k : Fin (finrank K V)),
        LinearMap.toMatrix v w T j k =
          if (j : ℕ) = (k : ℕ) ∧ (j : ℕ) < finrank K (LinearMap.range T) then 1 else 0 := by
  classical
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl T.ker
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl T.range
  obtain ⟨br⟩ := fin_basis (K := K) ↥T.range
  obtain ⟨bk⟩ := fin_basis (K := K) ↥T.ker
  obtain ⟨bu⟩ := fin_basis (K := K) ↥U
  -- La restriction de `T` à `S` est bijective sur `range T`.
  have hinj : Function.Injective (T.rangeRestrict.comp S.subtype) := by
    intro x y hxy
    have hT : T (x : V) = T (y : V) := by
      have h := congrArg Subtype.val hxy
      simpa using h
    have hsub : ((x : V) - (y : V)) ∈ T.ker := by
      rw [LinearMap.mem_ker, map_sub, hT, sub_self]
    have hmem : ((x : V) - (y : V)) ∈ T.ker ⊓ S := ⟨hsub, sub_mem x.2 y.2⟩
    rw [hS.disjoint.eq_bot] at hmem
    have hzero : ((x : V) - (y : V)) = 0 := by simpa using hmem
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective (T.rangeRestrict.comp S.subtype) := by
    intro y
    obtain ⟨x, hx⟩ := y.2
    have hxsup : x ∈ T.ker ⊔ S := by
      rw [hS.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hxsup
    obtain ⟨a, ha, b, hb, hab⟩ := hxsup
    refine ⟨⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.codRestrict_apply]
    have hTb : T b = T x := by
      rw [← hab, map_add, LinearMap.mem_ker.mp ha, zero_add]
    rw [hTb]; exact hx
  let eS : ↥S ≃ₗ[K] ↥T.range :=
    LinearEquiv.ofBijective (T.rangeRestrict.comp S.subtype) ⟨hinj, hsurj⟩
  have heS_apply : ∀ x : ↥S, eS x = ⟨T (x : V), T.mem_range_self _⟩ := by
    intro x
    apply Subtype.ext
    show ((T.rangeRestrict.comp S.subtype) x : W) = T (x : V)
    rfl
  let v0 : Basis (Fin (finrank K ↥T.range) ⊕ Fin (finrank K ↥T.ker)) K V :=
    ((br.map eS.symm).prod bk).map (Submodule.prodEquivOfIsCompl S T.ker hS.symm)
  let w0 : Basis (Fin (finrank K ↥T.range) ⊕ Fin (finrank K ↥U)) K W :=
    (br.prod bu).map (Submodule.prodEquivOfIsCompl T.range U hU)
  let ev : Fin (finrank K ↥T.range) ⊕ Fin (finrank K ↥T.ker) ≃ Fin (finrank K V) :=
    finSumFinEquiv.trans (finCongr (finrank_range_add_finrank_ker T))
  let ew : Fin (finrank K ↥T.range) ⊕ Fin (finrank K ↥U) ≃ Fin (finrank K W) :=
    finSumFinEquiv.trans (finCongr (finrank_add_eq_of_isCompl hU))
  refine ⟨v0.reindex ev, w0.reindex ew, ?_⟩
  -- Valeurs des bases construites, sur les deux parties de la somme.
  have hv_inl : ∀ i, v0.reindex ev (ev (Sum.inl i)) = ((eS.symm (br i) : ↥S) : V) := by
    intro i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, Basis.prod_apply]
    simp [Sum.elim_inl, Function.comp_apply, Basis.map_apply, LinearMap.inl_apply,
      Submodule.coe_prodEquivOfIsCompl']
  have hv_inr : ∀ i, v0.reindex ev (ev (Sum.inr i)) = ((bk i : ↥T.ker) : V) := by
    intro i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, Basis.prod_apply]
    simp [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Submodule.coe_prodEquivOfIsCompl']
  have hw_inl : ∀ i, w0.reindex ew (ew (Sum.inl i)) = ((br i : ↥T.range) : W) := by
    intro i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, Basis.prod_apply]
    simp [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Submodule.coe_prodEquivOfIsCompl']
  have hw_inr : ∀ i, w0.reindex ew (ew (Sum.inr i)) = ((bu i : ↥U) : W) := by
    intro i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, Basis.prod_apply]
    simp [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Submodule.coe_prodEquivOfIsCompl']
  have hT_inl : ∀ i, T ((eS.symm (br i) : ↥S) : V) = ((br i : ↥T.range) : W) := by
    intro i
    have h := congrArg Subtype.val (eS.apply_symm_apply (br i))
    rw [heS_apply] at h
    exact h
  have hT_inr : ∀ i, T ((bk i : ↥T.ker) : V) = 0 :=
    fun i => LinearMap.mem_ker.mp (bk i).2
  -- Valeurs des index `Fin` après re-indexage.
  have hval_inl_ev : ∀ (i : Fin (finrank K ↥T.range)), (ev (Sum.inl i) : ℕ) = i.val := by
    intro i; simp [ev]
  have hval_inl_ew : ∀ (i : Fin (finrank K ↥T.range)), (ew (Sum.inl i) : ℕ) = i.val := by
    intro i; simp [ew]
  have hval_inr_ev : ∀ (i : Fin (finrank K ↥T.ker)),
      (ev (Sum.inr i) : ℕ) = finrank K ↥T.range + i.val := by
    intro i; simp [ev]
  intro j k
  rw [LinearMap.toMatrix_apply]
  rcases h : ev.symm k with i | i
  · have hk : ev (Sum.inl i) = k := by rw [← h]; exact ev.apply_symm_apply k
    subst hk
    rw [hv_inl i, hT_inl i, ← hw_inl i, Basis.repr_self_apply]
    by_cases hj : ew (Sum.inl i) = j
    · rw [if_pos hj, if_pos]
      exact ⟨by rw [← hj, hval_inl_ew, hval_inl_ev], by rw [← hj, hval_inl_ew]; exact i.isLt⟩
    · rw [if_neg hj, if_neg]
      intro hcond
      apply hj
      apply Fin.ext
      rw [hval_inl_ew, hcond.1, hval_inl_ev]
  · have hk : ev (Sum.inr i) = k := by rw [← h]; exact ev.apply_symm_apply k
    subst hk
    rw [hv_inr i, hT_inr i, map_zero, Finsupp.zero_apply]
    symm
    refine if_neg (fun hcond => ?_)
    rw [hval_inr_ev] at hcond
    rw [hcond.1] at hcond
    exact absurd hcond.2 (not_lt.mpr (Nat.le_add_right _ _))

/-- Exercice **Axler 3C.16** : une matrice non nulle `A` est de rang 1 si
et seulement si `A_{j,k} = c_j d_k` pour deux vecteurs `c` et `d`
(`Matrix.vecMulVec c d`).

Preuve : le sens « produit extérieur → rang ≤ 1 » est
`Matrix.rank_vecMulVec_le`, et `A ≠ 0` exclut le rang 0. Réciproquement,
`Matrix.rank_eq_finrank_span_cols` place l'envergement des colonnes en
dimension 1, engendré par une colonne non nulle `c` ; chaque colonne est
alors un multiple `d k • c`. -/
theorem exercice_3C_16 (A : Matrix (Fin m) (Fin n) K) (hA : A ≠ 0) :
    A.rank = 1 ↔ ∃ (c : Fin m → K) (d : Fin n → K), A = Matrix.vecMulVec c d := by
  constructor
  · intro hrank
    rw [Matrix.rank_eq_finrank_span_cols] at hrank
    obtain ⟨j, hj⟩ : ∃ j, A.col j ≠ 0 := by
      by_contra h
      push Not at h
      apply hA
      ext i k
      have hcol := congrFun (h k) i
      simpa [Matrix.col_apply] using hcol
    have hspan : Submodule.span K (Set.range A.col) = K ∙ A.col j :=
      eq_span_singleton_of_mem_of_finrank_eq_one hrank (subset_span ⟨j, rfl⟩) hj
    have hd : ∀ k, ∃ dk, dk • A.col j = A.col k := fun k => by
      have hmem : A.col k ∈ K ∙ A.col j := by
        rw [← hspan]; exact subset_span ⟨k, rfl⟩
      exact mem_span_singleton.mp hmem
    choose d hd using hd
    refine ⟨A.col j, d, ?_⟩
    ext i k
    rw [Matrix.vecMulVec_apply]
    have hik := congrFun (hd k) i
    simp only [Pi.smul_apply, Matrix.col_apply] at hik
    rw [← hik]
    simp [smul_eq_mul, Matrix.col_apply, mul_comm]
  · rintro ⟨c, d, rfl⟩
    have hle : (Matrix.vecMulVec c d).rank ≤ 1 := Matrix.rank_vecMulVec_le c d
    have hne : (Matrix.vecMulVec c d).rank ≠ 0 := by
      intro hr0
      apply hA
      rw [Matrix.rank_eq_finrank_span_cols, finrank_eq_zero] at hr0
      ext i k
      have hcol : (Matrix.vecMulVec c d).col k = 0 := by
        have hmem : (Matrix.vecMulVec c d).col k ∈ (⊥ : Submodule K (Fin m → K)) := by
          rw [← hr0]; exact subset_span ⟨k, rfl⟩
        simpa using hmem
      have hentry := congrFun hcol i
      simpa [Matrix.col_apply] using hentry
    omega

/-- Exercice **Axler 3C.17** : pour `T ∈ ℒ(V)` et deux bases `u`, `v` de
`V`, les cinq propriétés suivantes sont équivalentes :
(a) `T` est injective ; (b) les colonnes de `ℳ(T)` sont libres dans
`K^{n,1}` ; (c) les colonnes de `ℳ(T)` engendrent `K^{n,1}` ; (d) les
lignes de `ℳ(T)` engendrent `K^{1,n}` ; (e) les lignes de `ℳ(T)` sont
libres dans `K^{1,n}`.

Preuve : chaîne de quatre équivalences assemblée par `tfae_cons_cons`.
(a) ↔ (b) par `LinearMap.toMatrix_mulVec_repr` (le noyau de `T` se lit sur
les colonnes) ; (b) ↔ (c) et (d) ↔ (e) par la dimension
(`LinearIndependent.span_eq_top_of_card_eq_finrank'` et
`linearIndependent_of_top_le_span_of_card_eq_finrank`) ; (c) ↔ (d) par 3.57
(`rang_colonnes_egal_rang_lignes`) et `eq_top_of_finrank_eq`. -/
theorem exercice_3C_17 {n : ℕ} (T : V →ₗ[K] V) (u v : Basis (Fin n) K V) :
    List.TFAE [ Function.Injective T,
      LinearIndependent K (LinearMap.toMatrix u v T).col,
      Submodule.span K (Set.range (LinearMap.toMatrix u v T).col) = ⊤,
      Submodule.span K (Set.range (LinearMap.toMatrix u v T).row) = ⊤,
      LinearIndependent K (LinearMap.toMatrix u v T).row ] := by
  set M := LinearMap.toMatrix u v T with hM
  have hcard : Fintype.card (Fin n) = finrank K (Fin n → K) := by
    rw [Module.finrank_pi]
  have hspan : ∀ f : Fin n → (Fin n → K), LinearIndependent K f ↔
      Submodule.span K (Set.range f) = ⊤ := by
    intro f
    constructor
    · intro hf
      exact hf.span_eq_top_of_card_eq_finrank' hcard
    · intro hf
      exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hf.symm) hcard
  have hsum : ∀ g : Fin n → K, (∑ k, g k • M.col k) = M *ᵥ g := by
    intro g
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      Matrix.col_apply, mul_comm]
  have hab : Function.Injective T ↔ LinearIndependent K M.col := by
    constructor
    · intro hT
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [hsum] at hg
      obtain ⟨x, hx⟩ := u.equivFun.surjective g
      rw [← hx] at hg
      rw [hM, Basis.equivFun_apply,
        LinearMap.toMatrix_mulVec_repr (v₁ := u) (v₂ := v) T x] at hg
      have hx0 : x = 0 := by
        have hTx : T x = 0 := by
          apply v.equivFun.injective
          rw [map_zero]
          exact hg
        exact hT (by rw [hTx, map_zero])
      rw [← hx, hx0]
      simp
    · intro hcol a b hab
      have hsub : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hzero : a - b = 0 := by
        have hz : M *ᵥ u.repr (a - b) = 0 := by
          rw [hM, LinearMap.toMatrix_mulVec_repr (v₁ := u) (v₂ := v) T (a - b), hsub,
            map_zero, Finsupp.coe_zero]
        have hsum0 : ∑ k, u.repr (a - b) k • M.col k = 0 := by
          rw [hsum]; exact hz
        have hzero' : u.repr (a - b) = 0 := by
          ext i
          exact (Fintype.linearIndependent_iff.mp hcol) _ hsum0 i
        exact u.repr.injective (by rw [hzero', map_zero])
      exact sub_eq_zero.mp hzero
  have hcd : Submodule.span K (Set.range M.col) = ⊤ ↔
      Submodule.span K (Set.range M.row) = ⊤ := by
    constructor
    · intro h
      apply eq_top_of_finrank_eq
      rw [← rang_colonnes_egal_rang_lignes M, h]
      simp only [finrank_top]
    · intro h
      apply eq_top_of_finrank_eq
      rw [rang_colonnes_egal_rang_lignes M, h]
      simp only [finrank_top]
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons,
    List.tfae_cons_cons]
  exact ⟨hab, hspan M.col, hcd, (hspan M.row).symm, List.tfae_singleton _⟩

end Exercices3C

end Linear