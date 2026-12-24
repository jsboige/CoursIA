import Discrepancy.Komlos
import Discrepancy.Komlos.GridApproximation
import Discrepancy.Komlos.GridCase
import Discrepancy.Komlos.NearInvariant

/-!
# Assemblage Komlós : le théorème de Karingula–Lovett, constante `36`

Ce module assemble la voie élémentaire de Karingula–Lovett
(arXiv:2609.20979) : des colonnes de norme euclidienne au plus `1`
admettent une coloration `±1` dont chaque somme de ligne est au plus `36` en
valeur absolue (théorème 1.2, `discrepancy_le_thirtySix`).

Il en déduit les énoncés nommés du lake :

* `komlosConjecture_holds` : la conjecture de Komlós sur `ℚ`, témoin `36` ;
* `beckFialaConjecture_holds` : la conjecture de Beck–Fiala, témoin `72`,
  sans hypothèse de régularité sur la famille ;
* `bansalJiangLargeDegree_holds` : le régime grand degré, qui en est un cas
  particulier ;
* `not_komlosBansalJiangWeak` et `komlosBansalJiangWeak_of_ne_one` : la forme
  affaiblie `C · (log₂ n)²` est fausse telle qu'énoncée à `n = 1` (la borne
  s'annule) et vraie pour tout `n ≠ 1`.

## La boîte de sommation et le support

La boîte sur laquelle on somme contient les translatés du support par toutes
les clauses : son rayon grandit avec le nombre de colonnes
(`clause_box_radius_ge`). La borne `36` ne vient donc pas de la boîte, mais du
**support** : le lemme 1.4 (`exists_colouring_aux`) place le point atteint
dans l'enveloppe convexe des points de masse non nulle, et le poids
`cubeF d (6 * N) ^ 2` vit dans `[-36 N, 36 N]^d` quel que soit le nombre de
colonnes.
-/

namespace Discrepancy.Komlos

open Finset Matrix

/-- Pour des colonnes unidimensionnelles toutes égales à 1, les clauses
extrêmes obligent la boîte contenant leurs translatés à avoir rayon au moins
`6 * n`. La masse unitaire assure que le support effectif n'est pas vide. -/
theorem clause_box_radius_ge (n : ℕ) (S : Finset (Fin 1 → ℤ))
    (P : (Fin 1 → ℤ) → ℝ) (R : ℝ)
    (hmass : ∑ x ∈ S, P x = 1)
    (hbox : ∀ x ∈ S, ∀ j, |(x j : ℝ)| ≤ R)
    (hB : SupportContained S P (clauseSet (fun _ : Fin n => fun _ : Fin 1 => 1))) :
    6 * (n : ℝ) ≤ R := by
  classical
  have hex : ∃ z, P z ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hmass
  obtain ⟨z, hz⟩ := hex
  let v : Fin n → (Fin 1 → ℤ) := fun _ _ => 1
  have hp : (∑ i : Fin n, (2 : ℤ) • (3 • v i)) ∈ clauseSet v :=
    clauseSet_clauses v (fun _ => 2) (by intro i; norm_num)
  have hm : (∑ i : Fin n, (-2 : ℤ) • (3 • v i)) ∈ clauseSet v :=
    clauseSet_clauses v (fun _ => -2) (by intro i; norm_num)
  have hpbox := hbox _ (hB z hz _ hp) 0
  have hmbox := hbox _ (hB z hz _ hm) 0
  have hp' := (abs_le.mp hpbox).2
  have hm' := (abs_le.mp hmbox).1
  simp [v, Finset.sum_const, nsmul_eq_mul] at hp' hm'
  linarith

/-- Lemme 1.4, lu sur le support : le point `moyenne + Σ ε_i v_i` vit dans
l'enveloppe convexe des points de masse non nulle, et pas seulement dans celle
de la boîte de sommation. -/
theorem exists_signs_mem_convexHull_support {n d : ℕ} (S : Finset (Fin d → ℤ))
    (P : (Fin d → ℤ) → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hmass : ∑ x ∈ S, P x = 1)
    (hPS : ∀ x, P x ≠ 0 → x ∈ S) (v : Fin n → (Fin d → ℤ))
    (hB : SupportContained S P (clauseSet v))
    (hv : ∀ i, shiftDistance S P (6 • v i) ≤ 3⁻¹) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (fun j => coordMoment P S j + ∑ i, (ε i : ℝ) * (v i j : ℝ)) ∈
        convexHull ℝ ↑((S.filter fun x => P x ≠ 0).map
          (⟨⇑toReal, toReal_injective⟩ : (Fin d → ℤ) ↪ (Fin d → ℝ))) :=
  exists_colouring_aux n d S (S.filter fun x => P x ≠ 0) P hP0 hmass
    (fun x hx => Finset.mem_filter.2 ⟨hPS x hx, hx⟩) (Finset.filter_subset _ _)
    (clauseSet v) v (fun f hf => clauseSet_clauses v f hf) hB hv

/-- Théorème 1.2 sur la grille, en unités de `N⁻¹` : des vecteurs entiers
`g j` avec `‖g j / N‖₂ ≤ 1` admettent des signes tels que chaque coordonnée de
`Σ ε_j g_j` soit au plus `36 N`. -/
theorem exists_signs_abs_sum_le_thirtySix_mul {d n N : ℕ} (hN : 0 < N)
    (g : Fin n → (Fin d → ℤ)) (hg : ∀ j, ∑ i, ((g j i : ℝ) / N) ^ 2 ≤ 1) :
    ∃ ε : Fin n → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ k, |∑ j, (ε j : ℝ) * (g j k : ℝ)| ≤ 36 * N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM : 0 < 6 * N := by omega
  -- Chaque coordonnée d'une colonne admissible est bornée par `N`.
  have hgN : ∀ j k, |g j k| ≤ (N : ℤ) := by
    intro j k
    have h1 : ((g j k : ℝ) / N) ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (f := fun i => ((g j i : ℝ) / N) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) (hg j)
    have h2 : |(g j k : ℝ) / N| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp h1
    rw [abs_div, abs_of_pos hNpos, div_le_one hNpos, ← Int.cast_abs] at h2
    exact_mod_cast h2
  -- Le poids `cubeF d (6 N) ^ 2` vit dans `[-36 N, 36 N]^d`.
  have hsupp : ∀ x : Fin d → ℤ, cubeF d (6 * N) x ^ 2 ≠ 0 →
      ∀ k, |x k| ≤ (gridM (6 * N) : ℤ) := by
    intro x hx k
    have hk : gridF (6 * N) (x k) ≠ 0 := by
      intro h0
      apply hx
      have hprod : cubeF d (6 * N) x = 0 := by
        rw [cubeF]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0
      rw [hprod, zero_pow two_ne_zero]
    have hmem := support_gridF_subset (6 * N) hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hmem
    exact abs_le.mpr hmem
  have hmemT : ∀ x : Fin d → ℤ, x ∈ nearBox d (6 * N) ↔
      ∀ k, |x k| ≤ ((gridM (6 * N) + 6 * N : ℕ) : ℤ) := by
    intro x
    rw [nearBox, Fintype.mem_piFinset]
    exact forall_congr' fun k => by rw [Finset.mem_Icc, abs_le]
  have hle : (gridM (6 * N) : ℤ) ≤ ((gridM (6 * N) + 6 * N : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_add_right _ _
  have hPT : ∀ x : Fin d → ℤ, cubeF d (6 * N) x ^ 2 ≠ 0 → x ∈ nearBox d (6 * N) :=
    fun x hx => (hmemT x).mpr fun k => le_trans (hsupp x hx k) hle
  have hzero : ∀ x : Fin d → ℤ, x ∉ nearBox d (6 * N) → cubeF d (6 * N) x ^ 2 = 0 := by
    intro x hx
    by_contra h
    exact hx (hPT x h)
  have hmassT : ∑ x ∈ nearBox d (6 * N), cubeF d (6 * N) x ^ 2 = 1 := by
    have hK : Function.support (gridF (6 * N)) ⊆
        Finset.Icc (-(((gridM (6 * N) + 6 * N : ℕ) : ℤ)))
          ((gridM (6 * N) + 6 * N : ℕ) : ℤ) :=
      (support_gridF_subset (6 * N)).trans
        (Finset.coe_subset.mpr (Finset.Icc_subset_Icc (neg_le_neg hle) hle))
    rw [nearBox]
    exact sum_cubeF_sq hM hK
  -- La boîte de sommation : la boîte uniforme et ses translatés par les clauses.
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin d → ℤ), S = nearBox d (6 * N) ∪
      (nearBox d (6 * N) ×ˢ clauseSet g).image (fun p => p.1 + p.2) := ⟨_, rfl⟩
  have hTS : nearBox d (6 * N) ⊆ S := by
    rw [hS]
    exact Finset.subset_union_left
  have hmass : ∑ x ∈ S, cubeF d (6 * N) x ^ 2 = 1 := by
    rw [← Finset.sum_subset hTS fun x _ hx => hzero x hx, hmassT]
  have hB : SupportContained S (fun x => cubeF d (6 * N) x ^ 2) (clauseSet g) := by
    intro z hz w hw
    rw [hS]
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(z, w), Finset.mem_product.mpr ⟨hPT z hz, hw⟩, rfl⟩)
  -- La moyenne est nulle par symétrie de la boîte et du poids.
  have hmean : ∀ k, coordMoment (fun x => cubeF d (6 * N) x ^ 2) S k = 0 := by
    intro k
    unfold coordMoment
    rw [← Finset.sum_subset (f := fun x => cubeF d (6 * N) x ^ 2 * (x k : ℝ)) hTS
      (fun x _ hx => by simp only [hzero x hx, zero_mul])]
    have h1 : ∑ x ∈ nearBox d (6 * N), cubeF d (6 * N) x ^ 2 * (x k : ℝ)
        = ∑ x ∈ nearBox d (6 * N), cubeF d (6 * N) (-x) ^ 2 * (((-x) k : ℤ) : ℝ) := by
      conv_lhs => rw [← nearBox_neg]
      rw [Finset.sum_map]
      rfl
    have h2 : ∑ x ∈ nearBox d (6 * N), cubeF d (6 * N) (-x) ^ 2 * (((-x) k : ℤ) : ℝ)
        = -∑ x ∈ nearBox d (6 * N), cubeF d (6 * N) x ^ 2 * (x k : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [cubeF_neg, Pi.neg_apply, Int.cast_neg, mul_neg]
    linarith
  -- La distance de décalage par `6 g j` est au plus `1/3`.
  have hshift : ∀ j, shiftDistance S (fun x => cubeF d (6 * N) x ^ 2) (6 • g j) ≤ 3⁻¹ := by
    intro j
    have heq : shiftDistance S (fun x => cubeF d (6 * N) x ^ 2) (6 • g j)
        = shiftDistance (nearBox d (6 * N)) (fun x => cubeF d (6 * N) x ^ 2) (6 • g j) := by
      unfold shiftDistance
      congr 1
      refine (Finset.sum_subset hTS fun x _ hx => ?_).symm
      have hx0 : cubeF d (6 * N) x ^ 2 = 0 := hzero x hx
      have hx1 : cubeF d (6 * N) (x + 6 • g j) ^ 2 = 0 := by
        by_contra h
        apply hx
        refine (hmemT x).mpr fun k => ?_
        have h1 := abs_le.mp (hsupp _ h k)
        have h2 := abs_le.mp (hgN j k)
        rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at h1
        rw [abs_le]
        push_cast at h1 ⊢
        constructor <;> omega
      show |cubeF d (6 * N) (x + 6 • g j) ^ 2 - cubeF d (6 * N) x ^ 2| = 0
      rw [hx0, hx1, sub_self, abs_zero]
    rw [heq]
    have hb := shiftDistance_cubeF_sq_le_nearBox (d := d) (N := 6 * N) hM (h := -(6 • g j))
      (fun k => by
        have h1 := abs_le.mp (hgN j k)
        rw [Pi.neg_apply, abs_neg, Pi.smul_apply, nsmul_eq_mul, abs_le]
        push_cast
        constructor <;> omega)
    rw [neg_neg] at hb
    have hsum : (∑ k, ((((-(6 • g j)) k : ℤ) : ℝ) / ((6 * N : ℕ) : ℝ)) ^ 2)
        = ∑ k, ((g j k : ℝ) / N) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      rw [neg_div, mul_div_mul_left _ _ (by norm_num : (6 : ℝ) ≠ 0), neg_sq]
    rw [hsum] at hb
    have hbound : (∑ k, ((g j k : ℝ) / N) ^ 2) / 12 ≤ (3⁻¹ : ℝ) ^ 2 := by
      have h9 : (1 : ℝ) / 12 ≤ (3⁻¹ : ℝ) ^ 2 := by norm_num
      have h12 := div_le_div_of_nonneg_right (hg j) (by norm_num : (0 : ℝ) ≤ 12)
      linarith
    exact (pow_le_pow_iff_left₀ (shiftDistance_nonneg _ _ _)
      (by norm_num : (0 : ℝ) ≤ 3⁻¹) two_ne_zero).mp (hb.trans hbound)
  -- Lemme 1.4 sur le support, puis la boîte du support.
  obtain ⟨ε, hε, hmem⟩ := exists_signs_mem_convexHull_support S
    (fun x => cubeF d (6 * N) x ^ 2) (fun _ => sq_nonneg _) hmass
    (fun x hx => hTS (hPT x hx)) g hB hshift
  refine ⟨ε, hε, fun k => ?_⟩
  have hk : |coordMoment (fun x => cubeF d (6 * N) x ^ 2) S k
      + ∑ j, (ε j : ℝ) * (g j k : ℝ)| ≤ (gridM (6 * N) : ℝ) :=
    convexHull_map_toReal_subset_closedCoordBox
      (S := S.filter fun x => cubeF d (6 * N) x ^ 2 ≠ 0) (R := (gridM (6 * N) : ℝ))
      (fun x hx j => by
        have h := hsupp x (Finset.mem_filter.mp hx).2 j
        rw [← Int.cast_abs]
        exact_mod_cast h) hmem k
  rw [hmean k, zero_add, cast_gridM] at hk
  push_cast at hk
  linarith

/-- **Komlós, constante `36`** (Karingula–Lovett, théorème 1.2) : une matrice
réelle dont les colonnes sont de norme euclidienne au plus `1` est de
discrépance au plus `36`. -/
theorem discrepancy_le_thirtySix {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : discrepancy A ≤ 36 := by
  refine discrepancy_le_of_grid_bound (C := 36) (fun N hN g hg => ?_) A hA
  obtain ⟨ε, hε, hbound⟩ := exists_signs_abs_sum_le_thirtySix_mul hN g hg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine discrepancy_le_iff.mpr ⟨fun j => (ε j : ℝ), fun j => ?_,
    (colouringDiscrepancy_le_iff (by norm_num)).mpr fun i => ?_⟩
  · rcases hε j with h | h <;> simp [h]
  · have h : ∑ j, (Matrix.of fun (i : Fin d) (j : Fin n) ↦ (g j i : ℝ) / N) i j * (ε j : ℝ)
        = (∑ j, (ε j : ℝ) * (g j i : ℝ)) / N := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring
    rw [h, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    exact hbound i

/-- Forme existentielle du théorème 1.2 : une coloration `±1` des colonnes
borne chaque somme de ligne par `36`. -/
theorem exists_signs_abs_sum_le_thirtySix {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) :
    ∃ c : Fin n → ℝ, (∀ j, c j = 1 ∨ c j = -1) ∧ ∀ i, |∑ j, A i j * c j| ≤ 36 := by
  obtain ⟨c, hc, hb⟩ := discrepancy_le_iff.mp (discrepancy_le_thirtySix A hA)
  exact ⟨c, hc, (colouringDiscrepancy_le_iff (by norm_num)).mp hb⟩

/-- Le théorème 1.2 pour des colonnes rationnelles unitaires. -/
theorem exists_signs_rat_abs_sum_le_thirtySix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ j : Fin n, ∑ i, A i j * A i j = 1) :
    ∃ c : Fin n → ℚ, (∀ j : Fin n, c j = 1 ∨ c j = -1) ∧
      ∀ i : Fin m, |∑ j, A i j * c j| ≤ 36 := by
  have hA' : ∀ j : Fin n, ∑ i, ((A i j : ℝ)) ^ 2 ≤ 1 := by
    intro j
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hA j)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_one] at h
    simp only [sq]
    exact h.le
  obtain ⟨c, hc, hbound⟩ :=
    exists_signs_abs_sum_le_thirtySix (Matrix.of fun i j => (A i j : ℝ)) hA'
  refine ⟨fun j => if c j = 1 then 1 else -1, fun j => ?_, fun i => ?_⟩
  · by_cases h : c j = 1 <;> simp [h]
  · have hcast : ∀ j, (((if c j = 1 then 1 else -1 : ℚ)) : ℝ) = c j := by
      intro j
      rcases hc j with h | h
      · simp [h]
      · rw [if_neg (by rw [h]; norm_num), h]
        norm_num
    have hsum : ((∑ j, A i j * (if c j = 1 then 1 else -1 : ℚ) : ℚ) : ℝ)
        = ∑ j, (A i j : ℝ) * c j := by
      rw [Rat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Rat.cast_mul, hcast]
    have h : |∑ j, (A i j : ℝ) * c j| ≤ 36 := hbound i
    rw [← hsum, ← Rat.cast_abs] at h
    show |∑ j, A i j * (if c j = 1 then 1 else -1 : ℚ)| ≤ 36
    exact_mod_cast h

/-- **Conjecture de Komlós**, témoin explicite `C = 36`. -/
theorem komlosConjecture_holds : KomlosConjecture :=
  ⟨36, fun _ _ A hA => exists_signs_rat_abs_sum_le_thirtySix A hA⟩

/-- **Conjecture de Beck–Fiala**, témoin `C = 72` : toute famille de degré au
plus `k` admet une coloration de discrépance au plus `72 √k`. Aucune hypothèse
de régularité : le théorème 1.2 accepte des colonnes de norme **au plus** `1`,
et la matrice d'incidence divisée par `√k` en a. -/
theorem beckFialaConjecture_holds : BeckFialaConjecture := by
  refine ⟨72, fun n k F hk => ?_⟩
  have hdegk : ∀ x : Fin n, degree F x ≤ k := fun x =>
    le_trans (Finset.le_sup (f := fun y => degree F y) (Finset.mem_univ x)) hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- `k = 0` : toutes les parties sont vides.
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    unfold Discrepancy.discrepancy
    refine Finset.sup_le fun a ha => ?_
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp ha
    have hSe : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      have h1 : 0 < degree F x :=
        Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hx⟩⟩
      have h2 := hdegk x
      omega
    simp [hSe]
  · have hk0R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hsk : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk0R
    obtain ⟨e⟩ : Nonempty (Fin F.card ≃ {S // S ∈ F}) := ⟨F.equivFin.symm⟩
    -- Les colonnes de la matrice d'incidence divisée par `√k` sont de norme `≤ 1`.
    have hcol : ∀ j : Fin n, ∑ i : Fin F.card,
        ((if j ∈ (e i).1 then (1 : ℝ) else 0) / Real.sqrt k) ^ 2 ≤ 1 := by
      intro j
      have h1 : ∑ i : Fin F.card, (if j ∈ (e i).1 then (1 : ℝ) else 0)
          = ∑ S ∈ F, (if j ∈ S then (1 : ℝ) else 0) :=
        (Equiv.sum_comp e fun S : {S // S ∈ F} => if j ∈ S.1 then (1 : ℝ) else 0).trans
          (Finset.sum_coe_sort F fun S => if j ∈ S then (1 : ℝ) else 0)
      have h2 : ∀ i : Fin F.card,
          ((if j ∈ (e i).1 then (1 : ℝ) else 0) / Real.sqrt k) ^ 2
            = (if j ∈ (e i).1 then (1 : ℝ) else 0) / k := by
        intro i
        rw [div_pow, Real.sq_sqrt hk0R.le]
        by_cases h : j ∈ (e i).1 <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_div, h1, Finset.sum_boole,
        div_le_one hk0R]
      exact_mod_cast hdegk j
    obtain ⟨c, hc, hbound⟩ := exists_signs_abs_sum_le_thirtySix
      (Matrix.of fun (i : Fin F.card) (j : Fin n) =>
        (if j ∈ (e i).1 then (1 : ℝ) else 0) / Real.sqrt k) hcol
    refine ⟨fun j => if c j = 1 then 1 else -1, fun j => ?_, ?_⟩
    · by_cases h : c j = 1 <;> simp [h]
    · unfold Discrepancy.discrepancy
      refine Finset.sup_le fun a ha => ?_
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i, hi⟩ : ∃ i, (e i).1 = S := ⟨e.symm ⟨S, hS⟩, by simp⟩
      have hrow : ∑ j, ((if j ∈ (e i).1 then (1 : ℝ) else 0) / Real.sqrt k) * c j
          = (∑ j ∈ S, c j) / Real.sqrt k := by
        rw [hi]
        simp only [div_mul_eq_mul_div, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_div, Finset.sum_ite_mem, Finset.univ_inter]
      have h36 : |∑ j, ((if j ∈ (e i).1 then (1 : ℝ) else 0) / Real.sqrt k) * c j| ≤ 36 :=
        hbound i
      rw [hrow, abs_div, abs_of_pos hsk, div_le_iff₀ hsk] at h36
      have hcast : (((∑ j ∈ S, (if c j = 1 then 1 else -1 : ℤ)) : ℤ) : ℝ)
          = ∑ j ∈ S, c j := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hc j with h | h
        · simp [h]
        · rw [if_neg (by rw [h]; norm_num), h]
          norm_num
      have hconv : ∀ x : ℤ, ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := fun x =>
        calc ((x.natAbs : ℕ) : ℝ)
            = (((x.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = ((|x| : ℤ) : ℝ) := by rw [Int.natCast_natAbs]
          _ = |(x : ℝ)| := Int.cast_abs
      have hsqrt : Real.sqrt k ≤ (Nat.sqrt k : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
      have hs1 : (1 : ℝ) ≤ (Nat.sqrt k : ℝ) := by
        exact_mod_cast Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ k)
      have hfin : (((∑ j ∈ S, (if c j = 1 then 1 else -1 : ℤ)).natAbs : ℕ) : ℝ)
          ≤ ((72 * Nat.sqrt k : ℕ) : ℝ) := by
        rw [hconv, hcast]
        push_cast
        linarith
      exact (Nat.cast_le (α := ℝ)).mp hfin

/-- **Bansal–Jiang, régime grand degré** : cas particulier de Beck–Fiala, qui
ne demande aucune hypothèse de taille sur `k`. -/
theorem bansalJiangLargeDegree_holds : BansalJiangLargeDegree := by
  obtain ⟨C, hC⟩ := beckFialaConjecture_holds
  exact ⟨C, fun n k F hk _ => hC n k F hk⟩

/-- La réduction `komlos_oracle_imp_beck_fiala_regular`, nourrie par le
théorème 1.2 : `72 √k` pour les familles régulières. -/
theorem beck_fiala_regular_seventyTwo (n k : ℕ) (hk : 1 ≤ k)
    (F : Finset (Finset (Fin n))) (hreg : ∀ j : Fin n, degree F j = k) :
    ∃ c : Fin n → ℤ, IsColoring c ∧ Discrepancy.discrepancy F c ≤ 72 * Nat.sqrt k := by
  have h := komlos_oracle_imp_beck_fiala_regular 36 (by norm_num)
    (fun _ _ A hA => exists_signs_abs_sum_le_thirtySix A fun j => by
      simp only [sq]
      exact (hA j).le) n k hk F hreg
  have h36 : ⌈(36 : ℝ)⌉₊ = 36 := by norm_num
  rw [h36] at h
  exact h

/-- `KomlosBansalJiangWeak`, telle qu'énoncée, est **fausse** : à `n = 1`,
`Nat.log 2 1 = 0` annule la borne, alors qu'une colonne unitaire impose une
somme de ligne de module `1`. -/
theorem not_komlosBansalJiangWeak : ¬ KomlosBansalJiangWeak := by
  rintro ⟨C, h⟩
  obtain ⟨c, hc, hb⟩ := h 1 1 (Matrix.of fun _ _ => (1 : ℚ)) (fun j => by simp)
  have h0 := hb 0
  rw [Nat.log_one_right] at h0
  simp at h0
  rcases hc 0 with h1 | h1 <;> rw [h1] at h0 <;> norm_num at h0

/-- La forme affaiblie, hors du cas dégénéré `n = 1` : témoin `C = 36`. -/
theorem komlosBansalJiangWeak_of_ne_one :
    ∃ C : ℚ, ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ), n ≠ 1 →
      (∀ j : Fin n, ∑ i, A i j * A i j = 1) →
        ∃ c : Fin n → ℚ, (∀ j : Fin n, c j = 1 ∨ c j = -1) ∧
          ∀ i : Fin m, |∑ j, A i j * c j| ≤ C * ((Nat.log 2 n : ℚ) ^ 2) := by
  refine ⟨36, fun m n A hn hA => ?_⟩
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 0 := by omega
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun i => by simp⟩
  · obtain ⟨c, hc, hb⟩ := exists_signs_rat_abs_sum_le_thirtySix A hA
    refine ⟨c, hc, fun i => (hb i).trans ?_⟩
    have h1 : (1 : ℚ) ≤ (Nat.log 2 n : ℚ) := by
      exact_mod_cast Nat.log_pos one_lt_two h2
    nlinarith

end Discrepancy.Komlos
