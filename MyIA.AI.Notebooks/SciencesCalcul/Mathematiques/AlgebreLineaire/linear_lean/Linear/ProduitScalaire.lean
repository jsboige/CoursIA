/-
  Linear.ProduitScalaire — marche 6 (chapitre 6 d'Axler)
  =======================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé ; voir le README du lake pour le chemin et la provenance.

  Cette marche suit l'ordre du chapitre 6 : produit scalaire (6.2), propriétés
  de base (6.6), norme (6.7, 6.9), orthogonalité (6.10, 6.11), théorème de
  Pythagore (6.12), décomposition orthogonale (6.13), inégalité de
  Cauchy–Schwarz (6.14), inégalité triangulaire (6.17), égalité du
  parallélogramme (6.21) et familles orthonormées (6.22).

  **Convention d'Axler.** Le produit scalaire d'Axler est linéaire dans la
  **première** place et semi-linéaire (conjugé) dans la seconde. Mathlib
  inverse la convention : `inner` est conjugué-linéaire dans la première place.
  Le pont est explicite : `produitScalaire 𝕜 v w := star (inner 𝕜 v w)`. Chaque
  axiome de 6.2 est traduit par cette conjugaison et délégué aux organes
  Mathlib (`inner_add_left`, `inner_smul_left`, `inner_conj_symm`,
  `inner_self_eq_norm_sq_to_K`, …). Pythagore, Cauchy–Schwarz et le
  parallélogramme sont énoncés sur un corps `𝕜` de type `RCLike` (ℝ ou ℂ),
  comme chez Axler et dans Mathlib ; seule la norme de 6.7, définie par
  `sqrt ⟨v, v⟩`, reste une construction réelle. Aucun code n'est repris
  des compagnons externes. Tranche FR seule ; le jumeau `_en` est une
  tranche ultérieure (convention #4980).
-/
import Mathlib

namespace Linear

noncomputable section

section General

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- **Axler 6.2** — produit scalaire. Axler est linéaire dans la première
place ; Mathlib l'est dans la seconde. Le `star` échange les deux conventions :
`produitScalaire 𝕜 v w = conj (inner 𝕜 v w)`. -/
def produitScalaire (v w : E) : 𝕜 := star (inner 𝕜 v w)

/-! ### 6.2 — Définition d'un produit scalaire

Linéarité dans la première place, conjugué-symétrie et positivité, traduits
depuis les organes Mathlib par la conjugaison ci-dessus. -/

/-- **Axler 6.2(a)** — additivité dans la première place. -/
theorem produitScalaire_add_left (v₁ v₂ w : E) :
    produitScalaire (𝕜 := 𝕜) (v₁ + v₂) w
      = produitScalaire (𝕜 := 𝕜) v₁ w + produitScalaire (𝕜 := 𝕜) v₂ w := by
  simp [produitScalaire, inner_add_left]

/-- **Axler 6.2(b)** — homogénéité dans la première place : le scalaire
multiplie sans conjugaison. -/
theorem produitScalaire_smul_left (a : 𝕜) (v w : E) :
    produitScalaire (𝕜 := 𝕜) (a • v) w = a * produitScalaire (𝕜 := 𝕜) v w := by
  simp [produitScalaire, inner_smul_left, mul_comm]

/-- **Axler 6.2(c)** — conjugué-symétrie. -/
theorem produitScalaire_conj_symm (v w : E) :
    produitScalaire (𝕜 := 𝕜) v w = star (produitScalaire (𝕜 := 𝕜) w v) := by
  simp [produitScalaire, inner_conj_symm]

/-- **Axler 6.2(d)** — `⟨v, v⟩` est un scalaire réel : il vaut la norme au
carré, transportée dans `𝕜`. -/
theorem produitScalaire_self_eq_norm_sq (v : E) :
    produitScalaire (𝕜 := 𝕜) v v = (‖v‖ : 𝕜) ^ 2 := by
  rw [produitScalaire, inner_self_eq_norm_sq_to_K]
  simp

/-- **Axler 6.2(d)** — positivité : la partie réelle de `⟨v, v⟩` est positive. -/
theorem produitScalaire_self_nonneg (v : E) :
    0 ≤ RCLike.re (produitScalaire (𝕜 := 𝕜) v v) := by
  have h : RCLike.re ((‖v‖ : 𝕜) ^ 2) = ‖v‖ ^ 2 := by simp
  rw [produitScalaire_self_eq_norm_sq, h]
  exact sq_nonneg _

/-- **Axler 6.2(d)** — `⟨v, v⟩ = 0` si et seulement si `v = 0`. -/
theorem produitScalaire_self_eq_zero (v : E) :
    produitScalaire (𝕜 := 𝕜) v v = 0 ↔ v = 0 := by
  simp [produitScalaire_self_eq_norm_sq, pow_eq_zero_iff two_ne_zero, norm_eq_zero]

/-! ### 6.6 — Propriétés de base d'un produit scalaire -/

/-- **Axler 6.6(b)** — le vecteur nul est orthogonale à tout vecteur (première
place). -/
theorem produitScalaire_zero_left (w : E) : produitScalaire (𝕜 := 𝕜) 0 w = 0 := by
  simp [produitScalaire, inner_zero_left]

/-- **Axler 6.6(c)** — le vecteur nul est orthogonale à tout vecteur (seconde
place), par conjugué-symétrie et 6.6(b). -/
theorem produitScalaire_zero_right (v : E) : produitScalaire (𝕜 := 𝕜) v 0 = 0 := by
  rw [produitScalaire_conj_symm, produitScalaire_zero_left]
  simp

/-- **Axler 6.6(d)** — additivité dans la seconde place. -/
theorem produitScalaire_add_right (v w₁ w₂ : E) :
    produitScalaire (𝕜 := 𝕜) v (w₁ + w₂)
      = produitScalaire (𝕜 := 𝕜) v w₁ + produitScalaire (𝕜 := 𝕜) v w₂ := by
  rw [produitScalaire_conj_symm v (w₁ + w₂), produitScalaire_conj_symm v w₁,
    produitScalaire_conj_symm v w₂, produitScalaire_add_left, star_add]

/-- Homogénéité par le scalaire `-1` dans la première place. -/
theorem produitScalaire_neg_left (v w : E) :
    produitScalaire (𝕜 := 𝕜) (-v) w = -produitScalaire (𝕜 := 𝕜) v w := by
  rw [← neg_one_smul 𝕜 v, produitScalaire_smul_left]
  simp

/-- **Axler 6.6(e)** — homogénéité double : le scalaire de la seconde place
est conjugué. -/
theorem produitScalaire_smul_smul (a b : 𝕜) (v w : E) :
    produitScalaire (𝕜 := 𝕜) (a • v) (b • w) = a * star b * produitScalaire (𝕜 := 𝕜) v w := by
  calc produitScalaire (𝕜 := 𝕜) (a • v) (b • w)
      = a * produitScalaire (𝕜 := 𝕜) v (b • w) := produitScalaire_smul_left a v (b • w)
    _ = a * star (produitScalaire (𝕜 := 𝕜) (b • w) v) := by rw [produitScalaire_conj_symm]
    _ = a * (star (produitScalaire (𝕜 := 𝕜) w v) * star b) := by
        rw [produitScalaire_smul_left, star_mul]
    _ = a * star b * produitScalaire (𝕜 := 𝕜) v w := by
        rw [produitScalaire_conj_symm v w]; ring

/-- Additivité dans la première place, forme soustraction. -/
theorem produitScalaire_sub_left (v₁ v₂ w : E) :
    produitScalaire (𝕜 := 𝕜) (v₁ - v₂) w
      = produitScalaire (𝕜 := 𝕜) v₁ w - produitScalaire (𝕜 := 𝕜) v₂ w := by
  rw [sub_eq_add_neg, produitScalaire_add_left, produitScalaire_neg_left,
    ← sub_eq_add_neg]

/-! ### 6.10, 6.11 — Orthogonalité

Sur un corps `𝕜` quelconque de type `RCLike`, l'orthogonalité se lit
`⟨v, w⟩ = 0` dans la convention d'Axler. -/

/-- **Axler 6.10** — deux vecteurs sont orthogonaux si leur produit scalaire
est nul. -/
def orthogonaux (v w : E) : Prop := produitScalaire (𝕜 := 𝕜) v w = 0

/-- **Axler 6.11(a)** — le vecteur nul est orthogonal à tout vecteur. -/
theorem orthogonal_zero_left (w : E) : orthogonaux (𝕜 := 𝕜) 0 w :=
  produitScalaire_zero_left w

/-- **Axler 6.11(b)** — le vecteur nul est le seul vecteur orthogonal à lui-même. -/
theorem orthogonaux_self_iff (v : E) : orthogonaux (𝕜 := 𝕜) v v ↔ v = 0 :=
  produitScalaire_self_eq_zero v

/-- **Axler 6.12** — théorème de Pythagore : des vecteurs orthogonaux donnent
une somme de carrés. Organe Mathlib : `norm_add_sq`. -/
theorem pythagore (v w : E) (h : orthogonaux (𝕜 := 𝕜) v w) :
    ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h0 : RCLike.re (inner 𝕜 v w) = 0 := by
    have h' : RCLike.re (produitScalaire (𝕜 := 𝕜) v w) = 0 := by rw [h]; simp
    rw [produitScalaire] at h'
    have hre : RCLike.re (star (inner 𝕜 v w)) = RCLike.re (inner 𝕜 v w) := by
      have hswap : inner 𝕜 v w = star (inner 𝕜 w v) :=
        (inner_conj_symm (𝕜 := 𝕜) v w).symm
      rw [hswap]
      exact RCLike.conj_re _
    rwa [hre] at h'
  rw [@norm_add_sq 𝕜 _ _ _ _ v w, h0]
  simp

/-- **Axler 6.13** — décomposition orthogonale le long d'un vecteur non nul :
`v = c • u + (v - c • u)` avec `c = ⟨v, u⟩ / ⟨u, u⟩` et résidu orthogonal
à `u`. -/
theorem decomposition_orthogonale (v u : E) (hu : u ≠ 0) :
    ∃ c : 𝕜, v = c • u + (v - c • u) ∧ orthogonaux (𝕜 := 𝕜) (v - c • u) u := by
  refine ⟨produitScalaire (𝕜 := 𝕜) v u / produitScalaire (𝕜 := 𝕜) u u, by abel, ?_⟩
  have hpos : produitScalaire (𝕜 := 𝕜) u u ≠ 0 := by
    rw [Ne, produitScalaire_self_eq_zero]; exact hu
  show produitScalaire (𝕜 := 𝕜) (v - (produitScalaire (𝕜 := 𝕜) v u / produitScalaire (𝕜 := 𝕜) u u) • u) u = 0
  rw [produitScalaire_sub_left, produitScalaire_smul_left,
    div_mul_cancel₀ _ hpos, sub_self]

/-- **Axler 6.14** — inégalité de Cauchy–Schwarz : `‖⟨v, w⟩‖ ≤ ‖v‖ * ‖w‖`.
La condition d'égalité (l'un des deux est un multiple scalaire de l'autre)
est portée par la preuve d'Axler via 6.13 ; elle n'est pas énoncée ici.
Organe Mathlib : `norm_inner_le_norm`. -/
theorem cauchy_schwarz (v w : E) : ‖produitScalaire (𝕜 := 𝕜) v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [produitScalaire, norm_star]
  exact norm_inner_le_norm v w

/-- **Axler 6.17** — inégalité triangulaire. -/
theorem inegalite_triangulaire (v w : E) : ‖v + w‖ ≤ ‖v‖ + ‖w‖ :=
  norm_add_le v w

include 𝕜 in
/-- **Axler 6.21** — égalité du parallélogramme. Organe Mathlib :
`parallelogram_law_with_norm`. -/
theorem egalite_parallelogramme (v w : E) :
    ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) :=
  parallelogram_law_with_norm 𝕜 v w

/-! ### 6.22 — Familles orthonormées

Mathlib porte la notion native `Orthonormal` sur les familles indexées
`ι → E` (norme 1, produit scalaire nul entre indices distincts) ; ce module
la lit dans le langage d'Axler 6.22. -/

/-- **Axler 6.22** — dans une famille orthonormée, chaque vecteur est de
norme 1. -/
theorem orthonormale_norme_un {ι : Type*} {v : ι → E} (hs : Orthonormal 𝕜 v)
    (i : ι) : ‖v i‖ = 1 :=
  hs.norm_eq_one i

/-- **Axler 6.22** — dans une famille orthonormée, deux vecteurs d'indices
distincts sont orthogonaux. -/
theorem orthonormale_orthogonaux {ι : Type*} {v : ι → E} (hs : Orthonormal 𝕜 v)
    (i j : ι) (h : i ≠ j) : orthogonaux (𝕜 := 𝕜) (v i) (v j) := by
  show produitScalaire (𝕜 := 𝕜) (v i) (v j) = 0
  simp [produitScalaire, hs.inner_eq_zero h]

end General

/-! ### Cas réel — norme de 6.7

Sur `ℝ` la conjugaison est l'identité : `produitScalaire (𝕜 := ℝ)` coïncide
avec `inner ℝ`, et la norme de 6.7, définie par `sqrt ⟨v, v⟩`, est la norme
native de Mathlib. -/

section Reelle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Sur `ℝ`, la conjugaison est triviale : le produit scalaire d'Axler est
`inner` lui-même. -/
theorem produitScalaire_real_eq_inner (v w : F) :
    produitScalaire (𝕜 := ℝ) v w = inner ℝ v w := by
  simp [produitScalaire]

/-- **Axler 6.7** — norme associée à un produit scalaire : `‖v‖ = sqrt ⟨v, v⟩`. -/
def norme (v : F) : ℝ := Real.sqrt (produitScalaire (𝕜 := ℝ) v v)

/-- La norme de 6.7 est la norme native de Mathlib. -/
theorem norme_eq_norm (v : F) : norme v = ‖v‖ := by
  rw [norme, produitScalaire_real_eq_inner, real_inner_self_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg v)

/-- **Axler 6.9(a)** — `‖v‖ = 0` si et seulement si `v = 0`. -/
theorem norme_eq_zero_iff (v : F) : norme v = 0 ↔ v = 0 := by
  rw [norme_eq_norm, norm_eq_zero]

/-- **Axler 6.9(b)** — homogénéité de la norme : `‖a • v‖ = |a| * ‖v‖`. -/
theorem norme_smul (a : ℝ) (v : F) : norme (a • v) = |a| * norme v := by
  rw [norme_eq_norm, norme_eq_norm, norm_smul, Real.norm_eq_abs]

/-- **Axler 6.17**, énoncée avec la norme de 6.7. -/
theorem inegalite_triangulaire_norme (v w : F) :
    norme (v + w) ≤ norme v + norme w := by
  simpa [norme_eq_norm] using norm_add_le v w

end Reelle

end

end Linear
