/-
  Linear.Polynomes — marche 4 (chapitre 4 d'Axler)
  ==================================================

  Source : Sheldon Axler, *Linear Algebra Done Right*, 4e éd., Springer 2024,
  licence CC BY-NC 4.0, version du 30 octobre 2026. Copie archivée au gisement
  partagé ; voir le README du lake pour le chemin et la provenance.

  Cette marche suit l'ordre du chapitre 4 : zéros et facteurs linéaires (4.6),
  borne sur le nombre de zéros (4.8), division des polynômes (4.9), puis
  factorisations sur `ℂ` et sur `ℝ` (4.12–4.15). Mathlib porte la
  représentation native `Polynomial K` et ses opérations ; ce module y délègue
  les organes (divisibilité par `X - C a`, borne des racines, algèbre
  algébriquement fermée) et n'ajoute que ce qui manque (unicité de la
  division, conjugué d'un zéro, trinôme). Un exemple exact vérifie la
  factorisation sur `ℝ`. Aucun code n'est repris des compagnons externes.
-/
import Mathlib

namespace Linear

noncomputable section

open Polynomial

variable {K : Type*} [Field K]

/-! ### 4.6 — Un facteur linéaire fournit un zéro

Le sens « facteur ⇒ zéro » de la caractérisation d'Axler 4.6 est immédiat dans
Mathlib : l'évaluation en `a` envoie `X - C a` sur zéro, et respecte le produit.
Le sens réciproque est porté par `Polynomial.dvd_iff_isRoot`.
-/

/-- **Axler 4.6, sens « facteur ⇒ zéro »** : si `X - C a` divise `p`, alors `a` est un
zéro de `p`. Forme factorisée, portée par les lois natives d'évaluation. -/
theorem racine_si_facteur (a : K) (q : Polynomial K) :
    eval a ((X - C a) * q) = 0 := by
  simp

/-- **Axler 4.6** : `a` est un zéro de `p` si et seulement si `X - C a`
divise `p`. Organe Mathlib : `Polynomial.dvd_iff_isRoot`. -/
theorem facteur_si_racine (p : Polynomial K) (a : K) :
    IsRoot p a ↔ (X - C a) ∣ p :=
  dvd_iff_isRoot.symm

/-! ### 4.8 — Le degré borne le nombre de zéros

Un polynôme non nul de degré `n` a au plus `n` zéros, comptés avec
multiplicités (`Polynomial.roots`). Organe Mathlib :
`Polynomial.card_roots'`. -/

/-- **Axler 4.8** : le nombre de zéros de `p`, multiplicités comprises,
ne dépasse pas son degré. Organe Mathlib : `Polynomial.card_roots'`. -/
theorem nombre_zeros_le_degre (p : Polynomial K) :
    Multiset.card p.roots ≤ p.natDegree :=
  card_roots' p

/-- **Axler 4.8** (forme ensemble) : le nombre de zéros *distincts* de `p`
ne dépasse pas son degré. -/
theorem nombre_zeros_distincts_le_degre [DecidableEq K] (p : Polynomial K) :
    p.roots.toFinset.card ≤ p.natDegree :=
  le_trans (Multiset.toFinset_card_le _) (card_roots' p)

/-! ### 4.9 — Algorithme de division des polynômes

Pour `d ≠ 0`, tout `p` s'écrit de façon unique `p = q * d + r` avec
`deg r < deg d` — la convention `deg 0 = -∞` est native à `degree`,
de type `WithBot ℕ`. Existence : `EuclideanDomain.div_add_mod` et
`Polynomial.degree_mod_lt` ; unicité : un argument de degré. -/

/-- **Axler 4.9** (existence) : division de `p` par `d ≠ 0` en quotient
et reste de degré strictement inférieur à celui de `d`. -/
theorem division_existence (p d : Polynomial K) (hd : d ≠ 0) :
    ∃ q r : Polynomial K, p = q * d + r ∧ r.degree < d.degree := by
  refine ⟨p / d, p % d, ?_, degree_mod_lt p hd⟩
  rw [mul_comm]; exact (EuclideanDomain.div_add_mod p d).symm

/-- **Axler 4.9** (unicité) : deux divisions de `p` par `d ≠ 0` en
restes de degré inférieur à celui de `d` coïncident. -/
theorem division_unicite (p d q₁ q₂ r₁ r₂ : Polynomial K)
    (hd : d ≠ 0) (h₁ : p = q₁ * d + r₁) (h₂ : p = q₂ * d + r₂)
    (hr₁ : r₁.degree < d.degree) (hr₂ : r₂.degree < d.degree) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hsub : r₁ - r₂ = (q₂ - q₁) * d := by linear_combination -h₁ + h₂
  have hr : r₁ = r₂ := by
    by_contra hne
    have hdvd : d ∣ r₁ - r₂ := ⟨q₂ - q₁, hsub.trans (mul_comm (q₂ - q₁) d)⟩
    have hne' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.degree_le_of_dvd hdvd hne'
    have hdeg : (r₁ - r₂).degree < d.degree :=
      lt_of_le_of_lt (degree_sub_le r₁ r₂) (max_lt hr₁ hr₂)
    exact absurd (hle.trans_lt hdeg) (lt_irrefl _)
  have hq : q₁ * d = q₂ * d := by
    have h : q₁ * d + r₁ = q₂ * d + r₂ := by rw [← h₁, ← h₂]
    rw [hr] at h
    exact add_right_cancel h
  exact ⟨mul_right_cancel₀ hd hq, hr⟩

/-! ### Exemple exact — factoriser avant de lire les zéros

Le polynôme `x² - 3x + 2` se factorise en `(x - 1)(x - 2)`. La factorisation
est vérifiée par calcul formel dans `Polynomial ℝ`, puis l'évaluation en chaque
facteur donne les deux zéros distincts. C'est un exemple de la direction
factorisation → zéros, pas une preuve du théorème général de dénombrement 4.8.
-/

def polynome_exemple : Polynomial ℝ := X ^ 2 - 3 * X + 2

/-- Factorisation exacte de l'exemple (Axler 4.6). -/
theorem factorisation_exemple (x : ℝ) :
    polynome_exemple.eval x = (x - 1) * (x - 2) := by
  simp [polynome_exemple]
  ring

/-- Le premier facteur fournit le zéro 1. -/
theorem zero_un_exemple : polynome_exemple.eval 1 = 0 := by
  rw [factorisation_exemple]
  norm_num

/-- Le second facteur fournit le zéro 2. -/
theorem zero_deux_exemple : polynome_exemple.eval 2 = 0 := by
  rw [factorisation_exemple]
  norm_num

/-- Les deux zéros observés sont distincts. -/
theorem zeros_exemple_distincts : (1 : ℝ) ≠ 2 := by
  norm_num

/-! ### 4.12, 4.13 — Théorème fondamental de l'algèbre

Sur ℂ (corps algébriquement clos), tout polynôme non constant a un zéro
(4.12) et se factorise en facteurs de degré 1 (4.13). La preuve
d'existence repose sur l'analyse ; Mathlib la porte par l'instance
`IsAlgClosed ℂ`, énoncée ici sous les numéros d'Axler. L'unicité de
cette factorisation, au sens du multiset des facteurs de degré 1, n'est
pas énoncée ici. -/

/-- **Axler 4.12** : tout polynôme non constant à coefficients complexes
a un zéro. Organe Mathlib : `IsAlgClosed.exists_root`. -/
theorem zero_complexe_existe (p : Polynomial ℂ) (hp : p.degree ≠ 0) :
    ∃ z : ℂ, IsRoot p z :=
  IsAlgClosed.exists_root p hp

/-- **Axler 4.13** : tout polynôme à coefficients complexes se factorise
en facteurs de degré 1. Forme Mathlib : `Polynomial.Splits`, qui
fournit aussi `Splits.eq_prod_roots`. -/
theorem factorisation_complexe (p : Polynomial ℂ) :
    Splits p :=
  IsAlgClosed.splits p

/-! ### 4.14 — Zéros non réels par paires conjuguées

Pour un polynôme à coefficients réels, si `z` est un zéro alors son
conjugué l'est aussi. La forme Mathlib garde l'hypothèse sur les
coefficients : ils sont *autoconjugués* (`star c = c`), ce que satisfont
les coefficients réels injectés dans ℂ. -/

/-- **Axler 4.14** : si tous les coefficients de `p` sont autoconjugués,
l'évaluation en `star z` est le conjugué de l'évaluation en `z`. -/
theorem eval_star_of_selfConj_coeff (p : Polynomial ℂ)
    (hp : ∀ n, star (p.coeff n) = p.coeff n) (z : ℂ) :
    eval (star z) p = star (eval z p) := by
  simp only [eval_eq_sum_range, star_sum, star_mul, star_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [hp i]; exact mul_comm _ _

/-- **Axler 4.14** (forme zéro) : le conjugué d'un zéro est un zéro,
sous l'hypothèse d'autoconjugaison des coefficients. -/
theorem zero_conjugue_est_zero (p : Polynomial ℂ)
    (hp : ∀ n, star (p.coeff n) = p.coeff n) {z : ℂ} (hz : IsRoot p z) :
    IsRoot p (star z) := by
  rw [IsRoot.def, eval_star_of_selfConj_coeff p hp z, hz, star_zero]

/-! ### 4.15 — Factorisation d'un trinôme

Le trinôme `a x² + b x + c` (avec `a ≠ 0`) se factorise en `(x - r₁)(x - r₂)`
avec `r₁, r₂ ∈ ℝ` si et seulement si le discriminant `b² - 4ac` est positif
ou nul. La direction suffisante est prouvée ici par complétion du carré,
avec `Real.sqrt` ; la direction nécessaire lit les coefficients en
évaluant en `0` et en `1`. -/

/-- **Axler 4.15** (suffisance) : le trinôme `a X² + b X + c` avec
`a ≠ 0` et discriminant `b² - 4ac ≥ 0` se factorise en deux facteurs de
degré 1 à coefficients réels. -/
theorem factorisation_trinome {a b c : ℝ} (ha : a ≠ 0)
    (hd : 0 ≤ b ^ 2 - 4 * a * c) :
    ∃ r₁ r₂ : ℝ, C a * X ^ 2 + C b * X + C c
      = C a * (X - C r₁) * (X - C r₂) := by
  refine ⟨-b / (2 * a) + Real.sqrt (b ^ 2 - 4 * a * c) / (2 * a),
    -b / (2 * a) - Real.sqrt (b ^ 2 - 4 * a * c) / (2 * a), ?_⟩
  have hs : (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 = b ^ 2 - 4 * a * c :=
    Real.sq_sqrt hd
  have hd0 : (4 : ℝ) * a * a ≠ 0 := by
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h4 ha) ha
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  apply mul_right_cancel₀ hd0
  field_simp
  have hs' : (Real.sqrt (b ^ 2 - a * c * 4)) ^ 2 = b ^ 2 - a * c * 4 := by
    rw [show b ^ 2 - a * c * 4 = b ^ 2 - 4 * a * c by ring]
    exact hs
  linear_combination hs'

/-- **Axler 4.15** (équivalence complète) : pour `a ≠ 0`, le trinôme
`a X² + b X + c` se factorise en deux facteurs de degré 1 à coefficients
réels si et seulement si son discriminant `b² - 4ac` est positif ou nul.
La direction suffisante est `factorisation_trinome` ; la nécessaire lit
les coefficients en évaluant en `0` et en `1`. -/
theorem discriminant_nonneg_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∃ r₁ r₂ : ℝ, C a * X ^ 2 + C b * X + C c
      = C a * (X - C r₁) * (X - C r₂)) ↔ 0 ≤ b ^ 2 - 4 * a * c := by
  constructor
  · rintro ⟨r₁, r₂, h⟩
    have h0 := congrArg (fun p : Polynomial ℝ => p.eval 0) h
    have h1 := congrArg (fun p : Polynomial ℝ => p.eval 1) h
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow] at h0 h1
    have hb : b = -a * (r₁ + r₂) := by linear_combination h1 - h0
    have hdisc : b ^ 2 - 4 * a * c = (a * (r₁ - r₂)) ^ 2 := by
      rw [hb]
      linear_combination -4 * a * h0
    rw [hdisc]
    exact sq_nonneg _
  · exact fun hd => factorisation_trinome ha hd

/-- **Axler 4.15** (forme zéro) : si `a ≠ 0` et `b² - 4ac < 0`, le trinôme
`a X² + b X + c` n'a aucun zéro réel. Complétion du carré : un zéro réel
imposerait `(2ax + b)² = b² - 4ac < 0`. -/
theorem pas_de_zero_reel_si_discriminant_negatif {a b c : ℝ} (_ha : a ≠ 0)
    (hd : b ^ 2 - 4 * a * c < 0) (x : ℝ) :
    (C a * X ^ 2 + C b * X + C c).eval x ≠ 0 := by
  intro hx
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hx
  have hkey : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * hx
  nlinarith [sq_nonneg (2 * a * x + b), hkey, hd]

/-! ### 4.16 — Factorisation d'un polynôme sur `ℝ` (existence)

Tout polynôme à coefficients réels non constant se factorise en facteurs
linéaires et quadratiques `X² + bX + c` de discriminant négatif. La preuve
suit Axler : un zéro complexe `z` non réel fournit, avec son conjugué, le
facteur quadratique réel `X² - 2(Re z) X + ‖z‖²`, qui divise `p` ; le
reste de la division, de degré `< 2`, s'annule en `z` et en `star z`
(distincts), donc est nul par 4.8. Induction forte sur le degré. L'unicité
de 4.16 (via 4.13) est différée. -/

/-- Le facteur quadratique réel attaché à un zéro complexe `z` : en forme
`X² + bX + c`, son discriminant est `-4 (Im z)² < 0` si `Im z ≠ 0`. -/
theorem quad_form (z : ℂ) :
    X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
      = X ^ 2 + C (-(2 * z.re)) * X + C (Complex.normSq z) := by
  rw [sub_eq_add_neg, map_neg, neg_mul]

/-- Le facteur quadratique réel s'annule en `z` (et, par symétrie, en
`star z`). -/
theorem eval_quad_zero (z : ℂ) :
    ((X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)).map Complex.ofRealHom).eval z = 0 := by
  rw [eval_map]
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  have hhom : ∀ x : ℝ, Complex.ofRealHom x = (x : ℂ) := fun _ => rfl
  apply Complex.ext <;>
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      hhom, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
      Complex.add_im, Complex.sub_im, Complex.zero_re, Complex.zero_im] <;>
    ring

/-- **Axler 4.16, pas quadratique** : si `z` non réel est un zéro de `p`
vu dans `ℂ[X]`, le facteur quadratique réel `X² - 2(Re z) X + ‖z‖²`
divise `p` dans `ℝ[X]`. -/
theorem dvd_quad_si_zero_non_reel (p : Polynomial ℝ) {z : ℂ}
    (hz : IsRoot (p.map Complex.ofRealHom) z) (hzi : z.im ≠ 0) :
    (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)) ∣ p := by
  set Q : Polynomial ℝ := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) with hQ
  have hQdeg : Q.natDegree = 2 := by
    rw [hQ]; compute_degree!
  have hQne : Q ≠ 0 := by intro h; rw [h] at hQdeg; simp at hQdeg
  have hdeg2 : Q.degree = 2 := by simp [degree_eq_natDegree hQne, hQdeg]
  obtain ⟨q, r, hdiv, hr⟩ := division_existence p Q hQne
  have hmap : (p.map Complex.ofRealHom)
      = (q.map Complex.ofRealHom) * (Q.map Complex.ofRealHom) + r.map Complex.ofRealHom := by
    rw [hdiv]; simp
  have hrdeg : (r.map Complex.ofRealHom).natDegree ≤ 1 := by
    have hle : (r.map Complex.ofRealHom).natDegree ≤ r.natDegree := natDegree_map_le
    have hrnat : r.natDegree < 2 := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · rw [hdeg2] at hr
        exact (natDegree_lt_iff_degree_lt hr0).mpr hr
    omega
  have hrz : IsRoot (r.map Complex.ofRealHom) z := by
    rw [IsRoot.def] at hz ⊢
    have hq := congrArg (fun s : Polynomial ℂ => s.eval z) hmap
    rw [hQ] at hq
    simp only [eval_add, eval_mul, eval_quad_zero] at hq
    linear_combination -hq + hz
  have hstar : IsRoot (p.map Complex.ofRealHom) (star z) := by
    apply zero_conjugue_est_zero _ _ hz
    intro n
    simp
  have hrst : IsRoot (r.map Complex.ofRealHom) (star z) := by
    rw [IsRoot.def] at hstar ⊢
    have hq := congrArg (fun s : Polynomial ℂ => s.eval (star z)) hmap
    have hstarquad : (Q.map Complex.ofRealHom).eval (star z) = 0 := by
      rw [hQ]
      simpa [Complex.normSq_apply] using eval_quad_zero (star z)
    simp only [eval_add, eval_mul, hstarquad] at hq
    linear_combination -hq + hstar
  have hne : star z ≠ z := by
    intro h
    have h2 := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at h2
    have h0 : z.im = 0 := by linarith
    exact hzi h0
  have hr0 : r.map Complex.ofRealHom = 0 := by
    by_contra hrne
    have hmem : ({z, star z} : Finset ℂ) ⊆ (r.map Complex.ofRealHom).roots.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hrne).mpr hrz)
      · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hrne).mpr hrst)
    have hcard : (2 : ℕ) ≤ Multiset.card (r.map Complex.ofRealHom).roots :=
      le_trans (le_trans (Finset.card_pair hne.symm).ge (Finset.card_le_card hmem))
        (Multiset.toFinset_card_le _)
    have := card_roots' (r.map Complex.ofRealHom)
    omega
  have hr_eq : r = 0 := by
    have hinj : Function.Injective (Polynomial.map Complex.ofRealHom) :=
      Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    exact hinj (by rw [hr0]; simp)
  refine ⟨q, ?_⟩
  rw [hdiv, hr_eq, add_zero, mul_comm]

/-- **Axler 4.16** (existence) : tout polynôme à coefficients réels non
constant se factorise en `a` fois un produit de facteurs linéaires
`X - r` et de quadratiques `X² + bX + c` de discriminant `b² - 4c < 0`.
Induction forte sur `natDegree` ; voir le commentaire de section. -/
theorem factorisation_reelle_existence (p : Polynomial ℝ) (hp : p ≠ 0)
    (_hpdeg : p.degree ≠ 0) :
    ∃ (a : ℝ) (rs : List ℝ) (qs : List (ℝ × ℝ)),
      p = C a * (rs.map fun r => X - C r).prod
        * (qs.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod
      ∧ ∀ bc ∈ qs, bc.1 ^ 2 - 4 * bc.2 < 0 := by
  have key : ∀ n : ℕ, ∀ q : Polynomial ℝ, q ≠ 0 → q.natDegree ≤ n →
      ∃ (a : ℝ) (rs : List ℝ) (qs : List (ℝ × ℝ)),
        q = C a * (rs.map fun r => X - C r).prod
          * (qs.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod
        ∧ ∀ bc ∈ qs, bc.1 ^ 2 - 4 * bc.2 < 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q hq hqn
      by_cases h0 : q.natDegree = 0
      · refine ⟨q.coeff 0, [], [], ?_, ?_⟩
        · rw [eq_C_of_natDegree_eq_zero h0]
          simp
        · intro bc hbc; simp at hbc
      · have hdeg0 : q.degree ≠ 0 := by
          intro h
          apply h0
          have h' := Polynomial.degree_eq_natDegree hq
          rw [h] at h'
          simpa using h'.symm
        obtain ⟨z, hz⟩ := zero_complexe_existe (q.map Complex.ofRealHom) (by
          rw [degree_map_eq_of_injective Complex.ofReal_injective]
          exact hdeg0)
        by_cases hreal : ∃ r : ℝ, z = (r : ℂ)
        · obtain ⟨r, rfl⟩ := hreal
          have hroot : IsRoot q r := by
            rw [IsRoot.def] at hz ⊢
            have h : q.eval₂ Complex.ofRealHom (Complex.ofRealHom r) = 0 := by
              rw [← eval_map]; exact hz
            rw [Polynomial.eval₂_at_apply] at h
            exact Complex.ofReal_injective h
          obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hroot
          have hsne : s ≠ 0 := by
            intro h; rw [h, mul_zero] at hs; exact hq hs
          have hsdeg : (X - C r).natDegree = 1 := natDegree_X_sub_C r
          have hfacne : (X - C r) ≠ 0 := by
            intro h; rw [h] at hsdeg; simp at hsdeg
          have hqdeg : q.natDegree = s.natDegree + 1 := by
            rw [hs, natDegree_mul hfacne hsne, hsdeg]
            omega
          obtain ⟨a, rs, qs, hfac, hdisc⟩ := ih s.natDegree (by omega) s hsne (by omega)
          refine ⟨a, r :: rs, qs, ?_, hdisc⟩
          rw [hs, hfac, List.map_cons, List.prod_cons]
          ring
        · push Not at hreal
          have hzi : z.im ≠ 0 := by
            intro him
            apply hreal (z.re)
            apply Complex.ext <;> simp [him]
          have hdvd := dvd_quad_si_zero_non_reel q hz hzi
          obtain ⟨s, hs⟩ := hdvd
          have hqdeg : (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)).natDegree = 2 := by
            compute_degree!
          have hfacne : (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)) ≠ 0 := by
            intro h; rw [h] at hqdeg; simp at hqdeg
          have hsne : s ≠ 0 := by
            intro h; rw [h, mul_zero] at hs; exact hq hs
          have hqdeg2 : q.natDegree = s.natDegree + 2 := by
            rw [hs, natDegree_mul hfacne hsne, hqdeg]
            omega
          obtain ⟨a, rs, qs, hfac, hdisc⟩ := ih s.natDegree (by omega) s hsne (by omega)
          refine ⟨a, rs, qs ++ [(-(2 * z.re), Complex.normSq z)], ?_, ?_⟩
          · rw [hs, hfac, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
              List.map_nil, List.prod_nil, mul_one, quad_form]
            ring
          · intro bc hbc
            simp only [List.mem_append, List.mem_singleton] at hbc
            rcases hbc with hbc | rfl
            · exact hdisc bc hbc
            · simp [Complex.normSq_apply]
              have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzi
              nlinarith
  exact key p.natDegree p hp le_rfl

/-! ### 4.16 (suite) — unicité des facteurs

L'existence de 4.16 est livrée ci-dessus. Axler en donne l'unicité (sauf
ordre des facteurs) par une remarque : un quadratique `x² + bx + c` de
discriminant négatif s'écrit de façon unique `(x - z)(x - star z)`, et deux
factorisations différentes dans `ℝ[x]` donneraient deux factorisations
différentes dans `ℂ[x]`, ce qui contredit 4.13. Cette section formalise la
moitié locale de l'argument : le facteur quadratique est déterminé par le
zéro non réel, et le degré compte les facteurs. L'unicité au sens du
multiset (ordre des facteurs) via 4.13 reste le résidu documenté. -/

/-- Le quadratique `x² + b x + c` à coefficients réels, qui s'annule en un
zéro complexe non réel `z`, a ses coefficients déterminés par `z` :
`b = -2 Re z` et `c = ‖z‖²`. La partie imaginaire donne `b`, la partie
réelle donne `c`. -/
theorem quad_eval_unique {b c : ℝ} {z : ℂ} (hzi : z.im ≠ 0)
    (hz : IsRoot ((X ^ 2 + C b * X + C c).map Complex.ofRealHom) z) :
    b = -2 * z.re ∧ c = Complex.normSq z := by
  rw [IsRoot.def, eval_map] at hz
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  have hhom : ∀ x : ℝ, Complex.ofRealHom x = (x : ℂ) := fun _ => rfl
  simp only [pow_two, Complex.add_re, Complex.mul_re, hhom, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.zero_re,
    Complex.zero_im] at hre him
  have hb : b = -2 * z.re := by
    have hfact : z.im * (2 * z.re + b) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd h hzi
    · linarith
  refine ⟨hb, ?_⟩
  rw [hb] at hre
  simp only [Complex.normSq_apply]
  linear_combination hre

/-- **Axler 4.16, unicité locale du facteur quadratique** : deux quadratiques
à coefficients réels, qui s'annulent tous deux en un même zéro complexe
non réel `z`, sont égaux. En contexte, les deux divisent `p` et ont un
discriminant négatif ; la conclusion ne dépend que du zéro commun. -/
theorem facteur_quadratique_unique {b c b' c' : ℝ} {z : ℂ} (hzi : z.im ≠ 0)
    (hz : IsRoot ((X ^ 2 + C b * X + C c).map Complex.ofRealHom) z)
    (hz' : IsRoot ((X ^ 2 + C b' * X + C c').map Complex.ofRealHom) z) :
    b = b' ∧ c = c' := by
  obtain ⟨hb, hc⟩ := quad_eval_unique hzi hz
  obtain ⟨hb', hc'⟩ := quad_eval_unique hzi hz'
  exact ⟨hb.trans hb'.symm, hc.trans hc'.symm⟩

/-- Le produit des facteurs linéaires `x - r` a pour degré le nombre de
facteurs, et est non nul. -/
theorem natDegree_prod_lineaire (rs : List ℝ) :
    ((rs.map fun r => X - C r).prod).natDegree = rs.length ∧
      (rs.map fun r => X - C r).prod ≠ 0 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨ihdeg, ihne⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, natDegree_mul (X_sub_C_ne_zero r) ihne,
        natDegree_X_sub_C, ihdeg, List.length_cons]
      omega
    · exact mul_ne_zero (X_sub_C_ne_zero r) ihne

/-- Le produit des facteurs quadratiques moniques `x² + b x + c` a pour degré
deux fois le nombre de facteurs, et est non nul. -/
theorem natDegree_prod_quadratique (qs : List (ℝ × ℝ)) :
    ((qs.map fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2).prod).natDegree
        = 2 * qs.length ∧
      (qs.map fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2).prod ≠ 0 := by
  induction qs with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨b, c⟩ := head
    obtain ⟨ihdeg, ihne⟩ := ih
    have hdeg2 : (X ^ 2 + C b * X + C c).natDegree = 2 := by compute_degree!
    have hne : (X ^ 2 + C b * X + C c) ≠ 0 := by
      intro h; rw [h] at hdeg2; simp at hdeg2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, natDegree_mul hne ihne, hdeg2, ihdeg,
        List.length_cons]; ring
    · exact mul_ne_zero hne ihne

/-- Un quadratique monique est non nul. -/
theorem quadratique_ne_zero (b c : ℝ) :
    (X ^ 2 + C b * X + C c : Polynomial ℝ) ≠ 0 := by
  have hdeg : (X ^ 2 + C b * X + C c : Polynomial ℝ).natDegree = 2 := by
    compute_degree!
  intro h; rw [h] at hdeg; simp at hdeg

/-- Un quadratique de discriminant négatif n'a pas de zéro réel : son
multi-ensemble de zéros est vide. -/
theorem roots_quadratique_neg_discr {b c : ℝ} (h : b ^ 2 - 4 * c < 0) :
    (X ^ 2 + C b * X + C c : Polynomial ℝ).roots = 0 := by
  rw [roots_eq_zero_iff_isRoot_eq_bot (quadratique_ne_zero b c)]
  ext x
  change (Polynomial.eval x (X ^ 2 + C b * X + C c : Polynomial ℝ) = 0) ↔ False
  rw [iff_false]
  intro hx
  have heval : Polynomial.eval x (X ^ 2 + C b * X + C c : Polynomial ℝ) = 0 := hx
  simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C] at heval
  have hsq : (2 * x + b) ^ 2 = 4 * (x ^ 2 + b * x + c) + (b ^ 2 - 4 * c) := by ring
  rw [heval] at hsq
  have hnonneg : 0 ≤ (2 * x + b) ^ 2 := sq_nonneg _
  simp at hsq
  linarith

/-- Le produit des facteurs linéaires `x - r` a pour multi-ensemble de zéros
exactement la liste des `r`, avec multiplicités. -/
theorem roots_prod_lineaire (rs : List ℝ) :
    ((rs.map fun r => X - C r).prod).roots = (rs : Multiset ℝ) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero r) (natDegree_prod_lineaire rs).2),
      roots_X_sub_C, ih]
    simp

/-- Le produit de quadratiques de discriminant négatif n'a aucun zéro réel. -/
theorem roots_prod_quadratique (qs : List (ℝ × ℝ))
    (h : ∀ bc ∈ qs, bc.1 ^ 2 - 4 * bc.2 < 0) :
    ((qs.map fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2).prod).roots = 0 := by
  induction qs with
  | nil => simp
  | cons head tail ih =>
    rw [List.map_cons, List.prod_cons,
      roots_mul (mul_ne_zero (quadratique_ne_zero head.1 head.2)
        (natDegree_prod_quadratique tail).2),
      roots_quadratique_neg_discr (h head (by simp)),
      ih (fun bc hbc => h bc (List.mem_cons_of_mem head hbc))]
    simp

/-- **Comptage en zéros, forme générale** : pour **toute** factorisation de
`p` en facteurs linéaires et quadratiques de discriminant négatif, le
multi-ensemble des zéros réels de `p` est exactement la liste `rs` des
facteurs linéaires, avec multiplicités. La preuve n'utilise que `hfac` et
`hdisc` : c'est ce qui fixe `rs` (et donc le nombre de facteurs de chaque
type) là où l'équation de degré seule ne le peut pas. -/
theorem roots_de_factorisation {p : Polynomial ℝ} (hp : p ≠ 0)
    {a : ℝ} {rs : List ℝ} {qs : List (ℝ × ℝ)}
    (hfac : p = C a * (rs.map fun r => X - C r).prod
      * (qs.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod)
    (hdisc : ∀ bc ∈ qs, bc.1 ^ 2 - 4 * bc.2 < 0) :
    p.roots = (rs : Multiset ℝ) := by
  have ha : a ≠ 0 := by
    intro h; rw [h] at hfac; simp at hfac; exact hp hfac
  obtain ⟨_, hlinne⟩ := natDegree_prod_lineaire rs
  obtain ⟨_, hquadne⟩ := natDegree_prod_quadratique qs
  rw [hfac,
    roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) hlinne) hquadne),
    roots_mul (mul_ne_zero (C_ne_zero.mpr ha) hlinne),
    roots_C, roots_prod_lineaire rs, roots_prod_quadratique qs hdisc]
  simp

/-- **Comptage en zéros** : dans la factorisation réelle de `p`, le
multi-ensemble des zéros réels de `p` est exactement la liste `rs` des
facteurs linéaires, avec multiplicités. Corollaire de
`roots_de_factorisation` appliqué à l'existence de la factorisation. -/
theorem roots_factorisation_reelle (p : Polynomial ℝ) (hp : p ≠ 0)
    (_hpdeg : p.degree ≠ 0) :
    ∃ (a : ℝ) (rs : List ℝ) (qs : List (ℝ × ℝ)),
      p = C a * (rs.map fun r => X - C r).prod
        * (qs.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod
      ∧ (∀ bc ∈ qs, bc.1 ^ 2 - 4 * bc.2 < 0)
      ∧ p.roots = (rs : Multiset ℝ) := by
  obtain ⟨a, rs, qs, hfac, hdisc⟩ := factorisation_reelle_existence p hp _hpdeg
  exact ⟨a, rs, qs, hfac, hdisc, roots_de_factorisation hp hfac hdisc⟩

/-- **Axler 4.16, comptage des facteurs** : dans la factorisation réelle de
`p`, le degré de `p` est le nombre de facteurs linéaires plus deux fois le
nombre de facteurs quadratiques. L'équation de degré seule ne détermine ni
le nombre de facteurs linéaires ni celui des quadratiques (par exemple
`X² - 1` et `X² + 1`, tous deux de degré 2) ; ce sont les zéros réels qui
les fixent, voir `roots_factorisation_reelle`. -/
theorem deg_factorisation_reelle (p : Polynomial ℝ) (hp : p ≠ 0)
    (_hpdeg : p.degree ≠ 0) :
    ∃ (a : ℝ) (rs : List ℝ) (qs : List (ℝ × ℝ)),
      p = C a * (rs.map fun r => X - C r).prod
        * (qs.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod
      ∧ (∀ bc ∈ qs, bc.1 ^ 2 - 4 * bc.2 < 0)
      ∧ p.natDegree = rs.length + 2 * qs.length := by
  obtain ⟨a, rs, qs, hfac, hdisc⟩ := factorisation_reelle_existence p hp _hpdeg
  refine ⟨a, rs, qs, hfac, hdisc, ?_⟩
  have ha : a ≠ 0 := by
    intro h; rw [h] at hfac; simp at hfac; exact hp hfac
  obtain ⟨hlin, hlinne⟩ := natDegree_prod_lineaire rs
  obtain ⟨hquad, hquadne⟩ := natDegree_prod_quadratique qs
  rw [hfac, natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha) hlinne) hquadne,
    natDegree_mul (C_ne_zero.mpr ha) hlinne, natDegree_C, hlin, hquad]
  ring

end
end Linear
